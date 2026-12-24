"""Independent pure specification checks, not a Rable execution."""
TRUNCATED = 65536
BAD_WINDOW = 65537
MAX_U64 = (1 << 64) - 1
CAP = 64


def field_at(active, offset):
    if offset > len(active) or len(active) - offset < 2:
        return TRUNCATED
    return int.from_bytes(active[offset:offset+2], "big")


def field_in_window(active, lo, hi, offset):
    if lo > hi or hi > len(active):
        return BAD_WINDOW
    # The received view's logical extent is the only parent extent.
    return field_at(active[lo:hi], offset)


def check_main():
    parent = bytes([99, 10, 1, 2, 255, 255, 8, 7, 88])[1:8]
    before = bytes(parent)
    assert field_in_window(parent, 1, 5, 0) == 258
    # The deliberately wrong modular postcondition ignores the selected
    # window offset. Its concrete expected value differs, even if the
    # proof engine conservatively reports Unknown instead of replaying it.
    assert field_at(parent, 0) == 2561
    assert field_in_window(parent, 1, 5, 2) == 65535
    assert field_in_window(parent, 1, 5, 3) == TRUNCATED
    assert field_in_window(parent, 6, 2, 0) == BAD_WINDOW
    assert field_in_window(parent, 0, 8, 0) == BAD_WINDOW
    assert field_in_window(parent, 7, 7, 0) == TRUNCATED
    assert field_at(parent, MAX_U64) == TRUNCATED
    assert field_in_window(b"", 0, 0, 0) == TRUNCATED
    assert len(parent[7:7]) == 0 and len(parent[0:7]) == 7
    assert field_at(parent, 1) + parent[1] == 259
    assert field_at(parent[1:3], 0) + field_at(parent[2:4], 0) == 1025
    assert parent == before


def all_two_byte_fields():
    for hi in range(256):
        for lo in range(256):
            result = field_at(bytes((hi, lo)), 0)
            assert result == 256 * hi + lo
            assert result not in (TRUNCATED, BAD_WINDOW)
    return 256 * 256


def dynamic_windows():
    count = 0
    # Include every active logical length up to the profile cap, every
    # extent pair around that length, and boundary offsets. An irrelevant
    # guard prefix/suffix simulates a parent that was itself interior.
    for length in range(CAP + 1):
        backing = b"\xff" + bytes((31 * i + 17) & 255 for i in range(length)) + b"\x00"
        active = backing[1:1+length]
        for lo in range(length + 2):
            for hi in range(length + 2):
                extent = max(0, hi - lo)
                offsets = {0, 1, max(0, extent - 2), max(0, extent - 1),
                           extent, extent + 1, MAX_U64}
                for offset in offsets:
                    if lo > hi or hi > length:
                        expected = BAD_WINDOW
                    elif offset + 2 > hi - lo:
                        expected = TRUNCATED
                    else:
                        absolute = 1 + lo + offset
                        expected = 256 * backing[absolute] + backing[absolute + 1]
                    assert field_in_window(active, lo, hi, offset) == expected
                    count += 1
        assert active == backing[1:1+length]
        for lo, hi in ((MAX_U64, MAX_U64), (0, MAX_U64), (MAX_U64, 0)):
            assert field_in_window(active, lo, hi, 0) == BAD_WINDOW
            count += 1
    return count


if __name__ == "__main__":
    check_main()
    print(f"Pure specification only: {all_two_byte_fields()} exact two-octet values, "
          f"{dynamic_windows()} window/offset cases passed; main expectation checked.")
