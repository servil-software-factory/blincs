"""Generate separate Lean modules for the real Cargo release translations.

Inputs are complete Aeneas Funs.lean files, never a simulation obtained
by substituting operators in a dev file. Types and external templates
must already match. These hashes pin the reviewed release files *before*
any binding, independently of the checked-in development modules.
"""
from hashlib import sha256
from pathlib import Path
import re
import sys

# Use the repository's independent Python reference, not a system b3sum.
REFERENCE = Path(__file__).resolve().parents[2] / 'reference'
sys.path.insert(0, str(REFERENCE))
import blake3
sys.path.pop(0)
assert Path(blake3.__file__).resolve() == REFERENCE / 'blake3.py'

# SHA-256, BLAKE3 of raw Funs.lean, number of Std wrapping sites in
# release, of which shifts. The explicit core.num.*.wrapping_* intrinsics
# are common to both profiles, not part of these counts.
WRAPPING = {
    'Mesh': ('92437f34ad6e5bd0a856d80833a70105e27dead282c6c33ff8d3d39abcb436fb',
             '0f534b7ea23753da60ccede4a6e28a48c5faff88566c4640dca61c0d65e37f21', 14, 2),
    'Relay': ('e6b18ea10a9ccd364f0fb9a8a51b3f376fc64dbe6593480bacb9008067acd35c',
              '6a9480f07902b26b7c732af54525ade55c03cf48f9c3f07b60ea12735189bf60', 29, 21),
    'Restore': ('70578fb1c60486b9b0951b898dea8ecb33ae7a85d128dedb9f86ed8d514f70e1',
                'acdc2cb27af1bc636b2bea3af6a9d1834d8b1ad29cf36f9e63b93b9459e90615', 29, 5),
    'Streams': ('3900f4c6bc2a40a46939d5c3999a3a92cdece8a50c6b010a046c4ad8d16fb90b',
                'b36962f79838640b48f861cf6339ddbb9a20075102eaa5ec4a5a570bcb358db2', 1, 0),
    'Selector': ('8561e1dfbeed92d77f355b831796ed4336d28a3587a3ab37642d9d1fe31624ea',
                 '2abd82826c6654ceae8c421400bc0e9e65e39585f02aa9b89cc39b7732c07402', 7, 4),
    'BlincsVerify': ('ee2ff0eb8c815c80fa3b466537f3c863e9ac4fc4125366871283a8e6ac7e953b',
                     'd54f3b4d6b310ba77c04ce00741c893760524ae4928b715db98db4801952e6fe', 42, 30),
    'Masks': ('da1fcf72089ae7bb174249e87e4273026c2f360baed7838e1a8b5700dc053400',
              'e8022884021fa94db8b6bfb757d42c0458511fb102048225bbe347d92b3ba831', 28, 14),
    'Active': ('8416e34c20629a9cb2c38d21fa232cdfd2703316b5573b8052aee8a55ca66157',
               '6584f42ee9ae6a3d3c767345de11df9e0be10e7e21d7b58602b3a09e3173b862', 14, 4),
    'Wave': ('7239764b498287af347de2630d2749ebbd188c91ee49276218579cd2d231c3d7',
             '2a5ea383c97075d3714a53204130ff7d045f5a7fb6ee667bea54505d008c5047', 47, 10),
    'Blincs': ('527707b2e12542e5d4886c66abf5c49706563404f685f6b644c0e482508ad78b',
               'f3416849deedfcafdb62e6d5b4a2cee39fd6ce8c3adc3b380d68fda689212c05', 48, 41),
    'Host': ('3c32bda55e8b4daac6d765015484aca7a049632e0cd554b939de701768283bbf',
             'e1611743387c72a7a31822f0956207a91b40cbaaaf0247fd035e1f842960db02', 31, 22),
    'Rapid': ('82a8dcc95fefb06c368e3952c93f7c8c86dd3fa18d66e508d35594e624aa9a90',
              '6581feb347b8154cdaa96e3a9566bed5252a34d7bd90c5dd072aebc3c33f4488', 43, 6),
    'Bin': ('454b5fb62a0c5f706ec798b355b35f5c8e6d856aad3c55f80ec662b0e0e4665e',
            '23f6e1e5e715524dae9f93534a7e71204c5349b2b86e52a4d13a314611585778', 39, 14),
    'Cache': ('3060c989f5cc12de766ce9fe6d987a8be679965a06cd447ff227d3f896e99ae7',
              '384f58a39ff4114a3333caf7559a7df968f8c067277e9364303949dec7177fe8', 5, 3),
    'Storage': ('72bbf317857fc7de389541099d1220b5294285ff1090c6002be04773c643536f',
                '21a4c9b417eb2df20421bc29276e6545984bd2f21d422ca1480ed8019ed61f7c', 5, 0),
    'Farms': ('e97541482d67dec5752ce99395681965064798dfb19f17f9fe7425c0b5d0b3ce',
              '103942095a416346c1d296303f65590370c7f52880b55edae67e62d4ae6a51bf', 114, 32),
    'Proofmasks': ('c04278648995f6ce26b391b6ddffd665e4d0830869b9fb4bfcc2027e3cd29986',
                   'c66efda2cd44e8865c9d948b1590c12d933a3b5f40f2ecec31c437d23a65695e', 28, 14),
    'Digits': ('69159d8402174d8f7710fc433d3dc780bb19e189e47e0903eb96a46dfea2a389',
               '378d42dd45cbba64075d35fc91853798668b2f9892f757bbf8fb23f86a800de3', 10, 4),
    'Lanes': ('2c64e39e6c9a56fb2665578a6af21c1972d07523681b1fa2924e1141e2d22412',
              '30082372b29f290b82ec3dccd662fa4e2f73957a11b568bc33118d00818a93b7', 33, 0),
    'Startup': ('844786d73d4aee07940cba9f770f05bc0de2b991891df326a9ee73eb4746167b',
                '9ca12c9c1e6ffa33b5786b65528e86e38ad94f2a863c2aeb15bfe15c2237a329', 2, 1),
    'Office': ('8762005e104ba02234d9fa8770ac94524b15af364489b9cf678bd50d8daf5043',
               'd56f79f7c0fab32e6f73e2437ce262d3987b523f31d2e4198819877d703d4623', 1, 0),
}
# The raw clients and key-draw helper are profile-identical but need the
# release callee bindings. QuickVerify already has its own dual modules.
MODULES = (*WRAPPING, 'Intake', 'Issue')
CALLBACKS = {'BlincsVerify', 'Active', 'Wave', 'Host', 'Cache', 'Rapid', 'Digits',
             'Farms', 'Lanes', 'Intake', 'Issue', 'Restore', 'Relay'}


def imports(sl: str) -> tuple[str, ...]:
    assert sl in MODULES
    return ('Aeneas', sl + '.Types',
            *((sl + '.FunsExternal',) if sl != 'Storage' else ()),
            *(('Rebind.' + sl,) if sl in CALLBACKS else ()))


_OP = rb'\bStd\.U\w+\.wrapping_'
_COUNT = rb'(\bStd\.U\w+\.wrapping_sh[lr]\s+[.\w#]+\s+)'
_ARG = rb'([.\w#]+)'


def audit(sl: str, dev: bytes, rel: bytes) -> None:
    sha, b3, ops, shifts = WRAPPING[sl]
    assert (sha256(rel).hexdigest(), blake3.hash(rel).hex()) == (sha, b3), f'{sl}: unreviewed release translation'
    if sl == 'Streams':
        # Only the addition at the start of verification differs. Both
        # real files compile; no replaced expression is a proof input.
        checked = 'let i ← params.WIRE_SALT_OFF + params.SALT_LEN'.encode()
        wrapped = 'let i ← lift (Std.Usize.wrapping_add params.WIRE_SALT_OFF params.SALT_LEN)'.encode()
        assert dev.count(checked) == rel.count(wrapped) == 1 and dev.replace(checked, wrapped) == rel
    if sl == 'Farms':
        # The dev length assertion checks the product before recomputing it.
        twice = 'let _ ← 8#usize * params.N\n  let i2 ← lift (Std.Usize.wrapping_mul 8#usize params.N)'.encode()
        assert dev.count(twice) == 1 and len(re.findall(_OP, dev)) == 1
    else:
        assert not re.search(_OP, dev), sl
    assert inventory(rel) == (ops, shifts), sl


def inventory(raw: bytes) -> tuple[int, int]:
    ops = len(re.findall(_OP, raw))
    assert len(re.findall(_OP + rb'(?:add|mul|sub|sh[lr])\b', raw)) == ops, 'unexpected wrapping operation'
    return ops, len(re.findall(_OP + rb'sh[lr]\b', raw))


def counts(source: bytes) -> bytes:
    """Convert *only* the right operand of each wrapping shift to U32.

    The prelude requires U32 there even for a Rust mixed-width shift.
    Preserve.lean proves the conversions keep the count modulo every
    Rust unsigned word width, including for negative signed counts.
    """
    def cast(m):
        before, count = m.groups()
        op = b'IScalar.hcast' if count.endswith(b'#i32') else b'UScalar.cast'
        return before + b'(' + op + b' .U32 ' + count + b')'

    bound, n = re.subn(_COUNT + _ARG + rb'(?=\))', cast, source)
    assert n == len(re.findall(_OP + rb'sh[lr]\b', source)), 'review wrapping shift arguments'
    inverse = _COUNT + rb'\((?:IScalar\.hcast|UScalar\.cast) \.U32 ' + _ARG + rb'\)(?=\))'
    assert re.sub(inverse, rb'\1\2', bound) == source
    return bound


def bind(sl: str, original: bytes) -> bytes:
    """After the ordinary binder, scope local declarations under `.release`.

    No expression substitutions except the explicit count conversions
    and requalifying previously disambiguated calls to other local functions.
    """
    expected = [s.encode() for s in imports(sl)]
    (ns,) = re.findall(rb'^namespace (\w+)$', original, re.M)
    scoped = ns + b'.release'
    assert scoped not in original and b'public import Rebind.' not in original
    before = b'namespace ' + ns + b'\n'
    after = b'\nend ' + ns + b'\n'
    assert original.count(before) == original.count(after) == 1
    raw = original.replace(before, b'namespace ' + scoped + b'\n').replace(after, b'\nend ' + scoped + b'\n')
    names = {
        'Startup': (b'platform.Platform.record',),
        'Office': (b'domain.Domain.impl.key', b'domain.Domain.impl.flags', b'platform.SME2_BUSY'),
    }
    for name in names.get(sl, ()):
        qualified = ns + b'.' + name
        assert raw.count(qualified) == 1
        raw = raw.replace(qualified, scoped + b'.' + name)
    if sl in CALLBACKS:
        marker = b'@[expose] public section\n'
        extra = b'public import ' + expected[-1] + b'\n'
        assert raw.count(marker) == 1
        raw = raw.replace(marker, extra + marker)
    else:
        extra = b''
    restored = raw.replace(scoped, ns)
    assert (restored.replace(extra, b'') if extra else restored) == original
    assert re.findall(rb'^public import ([\w.]+)$', raw, re.M) == expected
    return counts(raw)


def write(base: Path, sl: str, bound: bytes) -> str:
    dest = base / 'Rel' / (sl + '.lean')
    dest.parent.mkdir(exist_ok=True, parents=True)
    with dest.open('xb') as f:
        f.write(bound)
    return sha256(bound).hexdigest()
