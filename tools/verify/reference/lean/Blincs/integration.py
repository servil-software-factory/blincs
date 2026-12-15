"""Host-level acceptance tests. Run by check.py inside a new private directory.
These exercise the deployment boundary. They are not premises of any theorem.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import runpy
import stat
import struct
import subprocess
import tempfile


def need(ok, description):
    if not ok:
        raise RuntimeError(description)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('executable', type=Path)
    parser.add_argument('--full-reference', action='store_true')
    args = parser.parse_args()
    exe = args.executable.resolve(strict=True)
    root = Path(__file__).resolve().parents[2]
    reference = runpy.run_path(str(root / 'blincs_ref.py'))
    kat = json.loads((root / 'blincs_v2_kat.json').read_bytes())
    runs = 0

    def cli(status, *argv):
        nonlocal runs
        result = subprocess.run([exe, *argv], capture_output=True, timeout=45, stdin=subprocess.DEVNULL)
        runs += 1
        need(result.returncode == status, f'{argv!r}: expected {status}, got {result.returncode}')
        if status == 2:
            need(not result.stdout and result.stderr, 'missing error indication')
        elif argv[0] == '--help':
            need(b'blincs sign' in result.stdout and not result.stderr, 'help')
        elif argv[0] == 'verify':
            answer = b'valid\n' if status == 0 else b'invalid\n'
            need(result.stdout == answer and not result.stderr, 'verification output')
        else:
            need(not result.stdout and not result.stderr, 'unexpected key or signature output')

    with tempfile.TemporaryDirectory(dir=Path.cwd()) as temp:
        parent = Path.cwd()
        os.chdir(temp)
        try:
            cli(0, '--help')
            cli(2)
            cli(2, 'sign', 'seed', 'pk', 'm', 's', 'extra')
            cli(2, 'verify', 'missing', 'm', 's')
            cli(0, 'keygen', 'pair')
            seed, public = Path('pair/seed'), Path('pair/pk')
            for path, mode in [(seed.parent, 0o700), (seed, 0o600), (public, 0o600)]:
                need(stat.S_IMODE(path.stat().st_mode) == mode, f'permissions: {path}')
            raw, pk = seed.read_bytes(), public.read_bytes()
            need(len(raw) == 64 and len(pk) == 48 and raw[32:] == pk[:32], 'wire sizes and public seed')
            cli(2, 'keygen', 'pair')
            need((seed.read_bytes(), public.read_bytes()) == (raw, pk), 'overwrote keypair')
            cli(0, 'public', seed, 'recovered')
            need(Path('recovered').read_bytes() == pk, 're-derived public key')

            # All byte values, several chunks, uneven final subtree and short last block.
            m = Path('test message.bin')
            payload = bytes(range(256)) * 24 + b'\0\xffA'
            m.write_bytes(payload)
            sig = Path('imprint')
            cli(0, 'sign', seed, public, m, sig)
            bs = sig.read_bytes()
            need(len(bs) == 6656, 'wire signature length')
            cli(0, 'verify', public, m, sig)
            cli(0, 'verify', 'recovered', m, sig)
            cli(0, 'sign', seed, public, m, 'repeat')
            second = Path('repeat').read_bytes()
            need(bs[:32] != second[:32], 'fresh signing test unexpectedly repeated a salt')
            for sample in (bs, second):
                need(reference['verify'](pk, payload, sample), 'Python rejected a fresh native signature')
            cli(2, 'sign', seed, public, m, sig)
            need(sig.read_bytes() == bs, 'overwrote a signature')
            m.write_bytes(payload + b'\0')
            cli(1, 'verify', public, m, sig)
            m.write_bytes(payload)
            bad = Path('bad')
            for wrong in [bs[:6655], bs + b'\0', bytes([bs[0] ^ 1]) + bs[1:]]:
                bad.write_bytes(wrong)
                cli(1, 'verify', public, m, bad)
                need(not reference['verify'](pk, payload, wrong), 'Python accepted malformed signature')
            bad.write_bytes(raw[:-1])
            cli(2, 'public', bad, 'forbidden')
            cli(2, 'sign', bad, public, m, 'forbidden')
            for wrong in [pk[:-1], pk + b'\0', pk[:-1] + bytes([pk[-1] ^ 1])]:
                bad.write_bytes(wrong)
                cli(2, 'sign', seed, bad, m, 'forbidden')
                cli(1, 'verify', bad, m, sig)
            need(not Path('forbidden').exists(), 'abort wrote an output')
            Path('link').symlink_to(m)
            cli(2, 'verify', public, 'link', sig)
            cli(2, 'verify', public, 'pair', sig)
            print('PASS fresh native key, public derivation, hedged signing, Python verification, errors')

            # Independent reference -> CLI, using the public, pinned conformance data.
            Path('known').write_bytes(bytes.fromhex(kat['pk']))
            need(len(kat['vectors']) == 3, 'KAT count')
            for vector in kat['vectors']:
                message, wire = bytes.fromhex(vector['msg_hex']), bytes.fromhex(vector['sig_hex'])
                need(hashlib.sha256(wire).hexdigest() == vector['sig_sha256'], 'KAT SHA-256')
                need(reference['b3_hash_unkeyed'](wire).hex() == vector['sig_blake3'], 'KAT BLAKE3')
                need(reference['verify'](Path('known').read_bytes(), message, wire), 'Python KAT')
                Path('input').write_bytes(message)
                Path('expected').write_bytes(wire)
                cli(0, 'verify', 'known', 'input', 'expected')
            print('PASS 3 independent signature fixtures through CLI and Python')

            if args.full_reference:
                # No prefetched tree, intercepted hash, key import shortcut or mock signer.
                sk, pub = struct.unpack('<8I', raw[:32]), struct.unpack('<8I', raw[32:])
                layers, _ = reference['build_ht_subtree_with_sig'](sk, pub, 2, 0, 14)
                need(layers[-1][0] == pk[32:], 'Python rebuilt a different public root')
                py_sig = reference['sign_with_top_cache'](raw, layers, payload)
                need(reference['verify'](pk, payload, py_sig), 'Python round trip')
                Path('python').write_bytes(py_sig)
                cli(0, 'verify', public, m, 'python')
                print('PASS independent Python full KeyGen tree and fresh signature -> native verifier')
            print(f'PASS {runs} CLI invocations')
        finally:
            os.chdir(parent)


if __name__ == '__main__':
    os.umask(0o077)
    if not __debug__:
        raise SystemExit('run without -O')
    main()
