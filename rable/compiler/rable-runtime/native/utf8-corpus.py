"""Generate a deterministic test corpus; Python's strict decoder is the oracle."""
import itertools
import random
import sys
from collections import defaultdict


def corpus():
    records = defaultdict(bytearray)
    counts = defaultdict(int)

    def add(data):
        assert len(data) <= 255
        try:
            data.decode("utf-8", errors="strict")
            expected = 1
        except UnicodeDecodeError:
            expected = 0
        # Group by length so native tests can reuse one initialized owner.
        records[len(data)].extend((len(data), expected))
        records[len(data)].extend(data)
        counts["cases"] += 1
        counts["valid"] += expected

    add(b"")
    for value in range(256):
        add(bytes([value]))
    for first, second in itertools.product(range(256), repeat=2):
        add(bytes([first, second]))

    # Every canonical Unicode scalar encoding. Surrogates are not scalars;
    # invalid encodings of their entire range are supplied separately.
    for scalar in range(0x110000):
        if 0xD800 <= scalar <= 0xDFFF:
            add(chr(scalar).encode("utf-8", errors="surrogatepass"))
        else:
            add(chr(scalar).encode("utf-8"))

    # Variation at all UTF-8 lead/second-byte boundary combinations with
    # representative tails covering continuation bounds, bad leads and ASCII.
    tails = [0x00, 0x7F, 0x80, 0x8F, 0x9F, 0xA0, 0xBF, 0xC0, 0xFF]
    for first, second, third in itertools.product(range(0xE0, 0xF0), range(256), tails):
        add(bytes([first, second, third]))
    for first, second, third, fourth in itertools.product(range(0xF0, 256), range(256), tails, tails):
        add(bytes([first, second, third, fourth]))

    rng = random.Random(0x5241424C45)
    for _ in range(20_000):
        add(rng.randbytes(rng.randrange(65)))
        scalars = []
        for _ in range(rng.randrange(16)):
            code = rng.randrange(0x110000 - 0x800)
            if code >= 0xD800:
                code += 0x800
            scalars.append(chr(code))
        data = "".join(scalars).encode("utf-8")
        add(data)
        if data:
            # Mutate one byte or truncate inside a randomly chosen sequence.
            mutation = bytearray(data)
            mutation[rng.randrange(len(mutation))] = rng.randrange(256)
            add(bytes(mutation))
            add(data[:rng.randrange(len(data))])
    for length in sorted(records):
        sys.stdout.buffer.write(records[length])
    print(f"{counts['cases']} cases, {counts['valid']} valid", file=sys.stderr)


if __name__ == "__main__":
    corpus()
