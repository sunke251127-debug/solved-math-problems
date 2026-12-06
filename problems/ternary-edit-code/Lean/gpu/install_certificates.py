"""Download or open the v0.5.0 matrix certificate ZIP and verify its contents."""

import argparse
from contextlib import contextmanager
from hashlib import sha256
import json
from pathlib import Path
from tempfile import NamedTemporaryFile, TemporaryDirectory
from urllib.request import Request, urlopen
from zipfile import BadZipFile, ZipFile

ASSET = "ternary-edit6-matrix-certificates-v1.zip"
URL = "https://github.com/sunke251127-debug/solved-math-problems/releases/download/v0.5.0/" + ASSET
ARCHIVE_SHA256 = "bbd592fd0c5171eecbad4efb4feeaee5a5b9cb87ad9a0b0029ed80ef7957ffde"
PREFIX = "gpu/certificates/"
BLOCK = 1 << 20


def stream_hash(source, target=None):
    digest = sha256()
    while chunk := source.read(BLOCK):
        digest.update(chunk)
        if target is not None:
            target.write(chunk)
    return digest.hexdigest()


@contextmanager
def verified_archive(local):
    if local is not None:
        with local.open("rb") as stream:
            if stream_hash(stream) != ARCHIVE_SHA256:
                raise ValueError(f"Archive SHA-256 mismatch: {local}")
            stream.seek(0)
            with ZipFile(stream) as archive:
                yield archive
        return
    print(f"Downloading {ASSET} (468 MB) ...", flush=True)
    with TemporaryDirectory() as temp:
        path = Path(temp) / ASSET
        request = Request(URL, headers={"User-Agent": "ternary-edit6-replay/1"})
        with urlopen(request, timeout=90) as response, path.open("wb") as target:
            digest = stream_hash(response, target)
        if digest != ARCHIVE_SHA256:
            raise ValueError("Downloaded archive does not match the release SHA-256")
        with ZipFile(path) as archive:
            yield archive


def install_member(archive, name, target, digest):
    if target.is_symlink():
        raise ValueError(f"Refusing symbolic link: {target}")
    if target.is_file():
        with target.open("rb") as current:
            if stream_hash(current) == digest:
                return
    pending = NamedTemporaryFile(dir=target.parent, delete=False)
    tmp = Path(pending.name)
    try:
        with pending, archive.open(PREFIX + name) as source:
            actual = stream_hash(source, pending)
        if actual != digest:
            raise ValueError(f"Member SHA-256 mismatch: {name}")
        tmp.replace(target)
    finally:
        tmp.unlink(missing_ok=True)


def install(archive, destination):
    raw = archive.read(PREFIX + "manifest.json")
    manifest = json.loads(raw)
    jobs = manifest["gpu_jobs"]
    controls = manifest["control_jobs"]
    if (len(jobs) != 107 or len(set(jobs)) != 107 or controls != [54] or
            sorted(jobs + manifest["cpu_already_compiled"]) != list(range(123))):
        raise ValueError("Unexpected matrix job coverage")
    expected = {"manifest.json"}
    files = []
    for job in sorted(jobs + controls):
        label = f"J{job:03}"
        receipt_name = label + "/receipt.json"
        data = archive.read(PREFIX + receipt_name)
        receipt_digest = manifest["receipt_sha256"][label]
        if sha256(data).hexdigest() != receipt_digest:
            raise ValueError(f"Receipt SHA-256 mismatch: {label}")
        receipt = json.loads(data)
        names = {label + ".bin.idx", label + ".bin.gz"}
        if receipt["job_id"] != job or set(receipt["transfers"]) != names:
            raise ValueError(f"Unexpected transfer manifest: {label}")
        for name in sorted(names):
            entry = label + "/" + name
            expected.add(entry)
            files.append((entry, receipt["transfers"][name]))
        expected.add(receipt_name)
        files.append((receipt_name, receipt_digest))
    members = archive.namelist()
    if len(expected) != len(members) or set(members) != {PREFIX + n for n in expected}:
        raise ValueError("Unexpected archive members")
    destination.mkdir(parents=True, exist_ok=True)
    root = destination.resolve()
    for entry, digest in files:
        path = root / entry
        if path.parent.resolve() != path.parent:
            raise ValueError(f"Refusing linked job directory: {path.parent}")
        path.parent.mkdir(exist_ok=True)
        install_member(archive, entry, path, digest)
    install_member(archive, "manifest.json", root / "manifest.json", sha256(raw).hexdigest())
    print(f"Verified and installed 107 certificates and one control in {root}.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", nargs="?", type=Path,
                        help="local ZIP; omit to download from the GitHub release")
    parser.add_argument("--directory", type=Path, default=Path(__file__).resolve().parent / "certificates",
                        help="output certificate directory (default: gpu/certificates)")
    args = parser.parse_args()
    try:
        with verified_archive(args.archive) as archive:
            install(archive, args.directory)
    except (OSError, ValueError, BadZipFile) as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
