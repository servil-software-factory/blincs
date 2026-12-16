"""One loan-end normalization for no-default compact FORS signing.

The two exits both run the *same* first storage end after the loop.
Place it at the end of each exiting arm instead. Charon's Continue
and Break are implicit local control transfers with no user code.
Preserve the backedge, all unwind blocks and the complete execution
order. Validate the inverse and emit two plans for Lean from disk.
"""
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path


def nodes(t):
    if isinstance(t, dict):
        yield t
        t = t.values()
    elif not isinstance(t, list):
        return
    for v in t:
        yield from nodes(v)


def name(decl):
    t = decl['item_meta']['name']
    parts = []
    while t:
        elem = t['Untagged']['elem']
        if 'Ident' in elem:
            ident, suffix = elem['Ident']
            assert suffix == 0
            parts.append(ident)
        else:
            assert 'Impl' in elem
            parts.append('Impl')
        t = t['Untagged']['parent']
    return '::'.join(reversed(parts))


def op(s):
    assert set(s) == {'kind', 'comments_before', 'span', 'id'}
    k = s['kind']
    if isinstance(k, str):
        return k
    key, = k
    return key


def arms(s):
    a, b = s['kind']['Switch']['branches']
    return a['statements'], b['statements']


def loops(seq):
    for i, s in enumerate(seq):
        if op(s) == 'Loop':
            body = s['kind']['Loop']['statements']
            yield seq, i, body
            yield from loops(body)
        elif op(s) == 'Switch':
            for a in arms(s):
                yield from loops(a)


def focus(doc):
    assert doc['charon_version'] == '0.1.341' and doc['has_errors'] is False
    x = doc['translated']
    assert x['crate_name'] == 'blincs' and x['preset'] == 'Aeneas'
    fn, = [f for f in x['fun_decls'] if f and f['item_meta']['is_local'] and
           f['item_meta']['name']['Untagged']['elem'] == {'Ident': ['fors_sign_compact', 0]}]
    assert fn['item_meta']['opacity'] == 'Transparent' and name(fn) == 'blincs::few_time::fors_sign_compact'
    file = x['files'][fn['item_meta']['span']['Untagged']['data']['file_id']]
    assert file['crate_name'] == 'blincs' and file['name'] == {'Local': 'src/few_time.rs'}
    body = fn['body']['Structured']
    all_loops = list(loops(body['body']['statements']))
    assert len(all_loops) == 5
    parent, index, inner = all_loops[-1]
    assert parent is all_loops[-2][2] and parent[-1]['kind'] == inner[-1]['kind'] == {'Continue': 0}
    assert all(op(s) == 'StorageDead' for s in parent[index+1:-1])
    guards = [s for s in inner if op(s) == 'Switch']
    assert len(guards) == 4 and guards[0] is inner[7]
    exits = [arm for s in guards for arm in arms(s) if arm and op(arm[-1]) == 'Break']
    assert len(exits) == 2 and exits[0] is arms(guards[0])[0] and exits[1] is arms(guards[2])[0]
    assert all(arm[-1]['kind'] == {'Break': 0} for arm in exits)
    for key, count in [('Loop', 0), ('Switch', 4), ('Break', 2), ('Continue', 1), ('Return', 0)]:
        assert sum(op(n) == key for n in nodes(inner) if 'comments_before' in n) == count
    return parent, index, inner, exits, body


def loan(doc):
    """Prove the exact temporary identity syntactically. It takes the
    mutable iterator borrow and passes it on solely to Enumerate::next.
    The continuing route already has the same storage end.
    """
    x = doc['translated']
    seq, index, inner, _, body = focus(doc)
    assert len(seq) == index + 12
    dead = seq[index+1]
    tmp = dead['kind']['StorageDead']
    assert dead == inner[-3] | {'id': dead['id']}
    assert [s['kind'] for s in inner[:3]] == [{'StorageLive': i} for i in (tmp-2, tmp-1, tmp)]
    ls = body['locals']['locals']
    assert tmp >= 4 and [local['index'] for local in ls] == list(range(len(ls)))
    assert ls[tmp]['name'] is None and ls[tmp]['mutable'] and not ls[tmp]['borrowck_constraints']
    assert ls[tmp]['drop_flag_for'] is None and ls[tmp-3]['name'] == 'iter'

    def place(i):
        return {'kind': {'Local': i}, 'ty': ls[i]['ty']}

    def iterator(t):
        def single(t, typename):
            adt = t['Untagged']['Adt']
            assert name(x['type_decls'][adt['id']]) == typename
            item, = adt['generics']['types']
            return item

        values = single(t, 'core::iter::adapters::enumerate::Enumerate')
        leaf = single(values, 'core::slice::iter::IterMut')
        ty, n, flags = leaf['Untagged']['Array']
        assert ty == {'Untagged': {'Scalar': {'Integer': {'Unsigned': 'U8'}}}}
        assert n['Untagged']['kind'] == {'Integer': {'Unsigned': ['Usize', '16']}} and flags is None

    iterator(ls[tmp-3]['ty'])
    for i in (tmp, tmp-1):
        _, target, access = ls[i]['ty']['Untagged']['Ref']
        assert access == 'Mut'
        iterator(target)
    dst, src = inner[3]['kind']['Assign']
    assert dst == place(tmp) and src['Ref']['kind'] == 'Mut' and src['Ref']['place'] == place(tmp-3)
    dst2, src2 = inner[4]['kind']['Assign']
    assert dst2 == place(tmp-1) and src2['Ref']['kind'] == 'TwoPhaseMut'
    assert src2['Ref']['place']['kind'] == {'Projection': [place(tmp), 'Deref']}
    iterator(src2['Ref']['place']['ty'])
    call = inner[5]['kind']['Call']
    fn = x['fun_decls'][call['call']['func']['Regular']['kind']['Fun']]
    assert name(fn) == 'core::iter::adapters::enumerate::Impl::next' and fn['body'] == 'Opaque'
    assert call['call']['args'] == [{'Move': place(tmp-1)}] and call['dest'] == place(tmp-2)
    assert inner[6]['kind'] == {'StorageDead': tmp-1}
    assert inner[7]['kind']['Switch']['data']['scrutinee'] == {'Discriminant': place(tmp-2)}
    for tag, count in [('Local', 2), ('StorageLive', 1), ('StorageDead', 2)]:
        assert sum(d.get(tag) == tmp for d in nodes(body['body'])) == count
    largest = max(q['id'] for q in nodes(body) if 'span' in q and 'id' in q)
    return tmp, largest, dead['id']


def move(doc):
    _, label, _ = loan(doc)
    seq, pos, _, exits, _ = focus(doc)
    common = seq.pop(pos+1)
    for i, seq in enumerate(exits, 1):
        seq.insert(-1, deepcopy(common) | {'id': label + i})


def restore(doc, tmp, largest, original_id):
    parent, i, inner, (left, right), _ = focus(doc)
    assert len(parent) == i + 11
    a, b = left.pop(-2), right.pop(-2)
    assert (a['id'], b['id']) == (largest + 1, largest + 2)
    assert a['kind'] == {'StorageDead': tmp}
    assert a == b | {'id': a['id']} == inner[-3] | {'id': a['id']}
    parent.insert(i+1, a | {'id': original_id})


def encode(obj):
    # Keep Charon's field order; do not normalize numbers, labels or spans.
    return json.dumps(obj, separators=(',', ':'), allow_nan=False).encode()


def unique(items):
    obj = dict(items)
    assert len(items) == len(obj)
    return obj


def program(doc, tmp, atoms):
    """Serialize both programs independently from disk, with one table
    keyed by complete instructions, not digests. A call's unwind branch
    is part of its atom; stop on any unfamiliar control transfer.
    """
    parent, index, inner, _, _ = focus(doc)

    def atom(s):
        # Only a copied storage end has a new label. Preserve all other
        # labels, including the labels inside a call's unwind data.
        if s['kind'] == {'StorageDead': tmp}:
            s = s | {'id': None}
        return atoms.setdefault(encode(s), len(atoms))

    def block(items):
        terms, work = [], []

        def flush():
            if work:
                terms.append(f'(.work {work})')
                work.clear()

        for s in items:
            k = op(s)
            if k in ('StorageLive', 'StorageDead', 'Call', 'Assign', 'Borrowck'):
                work.append(atom(s))
                continue
            flush()
            if k == 'Switch':
                switch = s['kind']['Switch']
                a, b = arms(s)
                header = switch | {'branches': [arm | {'statements': []} for arm in switch['branches']]}
                test = atom(s | {'kind': {'Switch': header}})
                terms.append(f'(.branch {test} {block(a)} {block(b)})')
            else:
                assert k in ('Continue', 'Break') and s['kind'] == {k: 0} and s is items[-1]
                terms.append('.leave' if k == 'Break' else '.again')
        flush()
        tail = '(.work [])'
        for term in reversed(terms):
            tail = f'(.seq {term} {tail})'
        return tail

    return f'⟨{block(inner)},\n  {block(parent[index+1:])}⟩'


def validate(source: Path, adapted: Path):
    raw, stored = source.read_bytes(), adapted.read_bytes()
    a, b = [json.loads(blob, object_pairs_hook=unique) for blob in (raw, stored)]
    tmp, high, original = loan(a)
    atoms = {}
    before = program(a, tmp, atoms)
    after = program(b, tmp, atoms)
    assert before != after
    restore(b, tmp, high, original)
    assert encode(a) == encode(b), 'unexpected change to structured loan flow'
    return {'plans': [before, after], 'temporary': tmp,
            'atoms': [sha256(key).hexdigest() for key in atoms],
            'original': sha256(raw).hexdigest(), 'adapted': sha256(stored).hexdigest()}


def adapt(source: Path, adapted: Path):
    doc = json.loads(source.read_bytes(), object_pairs_hook=unique)
    move(doc)
    with adapted.open('xb') as out:
        out.write(encode(doc))
    return validate(source, adapted)


def proof(dev, release):
    text = 'import Exits.Model\nnamespace Source.Compact.Exits\n\n'
    for key, receipt in (('checked', dev), ('wrapping', release)):
        before, after = receipt['plans']
        text += f'''def {key}In : Program := {before}

def {key}Out : Program := {after}

theorem {key} : Preserved {key}In {key}Out := ⟨rfl,rfl,rfl,rfl⟩
#print axioms Source.Compact.Exits.{key}

'''
    return text + 'end Source.Compact.Exits\n'
