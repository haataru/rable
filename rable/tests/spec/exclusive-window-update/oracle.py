"""Independent finite byte-sequence checks; not Rable ownership admission."""
TRUNCATED = 65536
BAD_WINDOW = 65537
MAX_U64 = (1 << 64) - 1
CAP = 64


def valid_window(parent, lo, hi):
    return 0 <= lo <= hi <= len(parent) <= CAP


def replace_child(parent, lo, hi, child_after):
    if not valid_window(parent, lo, hi):
        raise ValueError("outside active parent")
    if len(child_after) != hi - lo:
        raise ValueError("changed child extent")
    return parent[:lo] + child_after + parent[hi:]


def replace_at(parent, offset, high, low):
    if offset + 2 > len(parent):
        raise ValueError("short field")
    previous = int.from_bytes(parent[offset:offset+2], "big")
    updated = replace_child(parent, offset, offset + 2, bytes((high, low)))
    return previous, updated


def replace_window(parent, lo, hi, offset, high, low):
    if not valid_window(parent, lo, hi):
        return BAD_WINDOW, parent
    if offset > hi - lo or hi - lo - offset < 2:
        return TRUNCATED, parent
    previous, child_after = replace_at(parent[lo:hi], offset, high, low)
    return previous, replace_child(parent, lo, hi, child_after)


def copy_marker(parent, position):
    if not 0 <= position < len(parent):
        raise ValueError("outside active parent")
    value = parent[0]
    return replace_child(parent, position, position + 1, bytes([value]))


def check_main():
    backing = bytes([99, 10, 1, 2, 3, 4, 5, 6, 7, 88])
    parent = backing[1:9]
    previous, after = replace_window(parent, 2, 6, 1, 255, 255)
    assert previous == 772 and len(after) == 8
    after_empty = replace_child(after, 8, 8, b"")
    assert after_empty == after
    after = copy_marker(after_empty, 6)
    for lo, hi, offset, code in (
        (6, 2, 0, BAD_WINDOW), (0, 9, 0, BAD_WINDOW), (8, 8, 0, TRUNCATED),
        (2, 4, 1, TRUNCATED), (2, 6, MAX_U64, TRUNCATED),
    ):
        result, again = replace_window(after, lo, hi, offset, 0, 0)
        assert result == code and again == after
    assert backing[:1] + after + backing[9:] == bytes(
        [99, 10, 1, 2, 255, 255, 5, 10, 7, 88]
    )


def dynamic_frames():
    count = 0
    for length in range(CAP + 1):
        # Nonzero backing start, inactive sentinels, varying active data.
        backing = b"\xff" + bytes((31 * i + 17) & 255 for i in range(length)) + b"\x00"
        active = backing[1:1+length]
        for lo in range(length + 2):
            for hi in range(length + 2):
                extent = max(0, hi - lo)
                offsets = {0, 1, max(0, extent - 2), max(0, extent - 1),
                           extent, extent + 1, MAX_U64}
                for offset in offsets:
                    high, low = (lo + hi) & 255, (31 * lo + hi) & 255
                    result, parent_after = replace_window(active, lo, hi, offset, high, low)
                    direct = bytearray(backing)
                    if lo > hi or hi > length:
                        expected = BAD_WINDOW
                    elif offset + 2 > hi - lo:
                        expected = TRUNCATED
                    else:
                        absolute = 1 + lo + offset
                        expected = 256 * backing[absolute] + backing[absolute + 1]
                        direct[absolute] = high
                        direct[absolute + 1] = low
                    assert result == expected
                    assert len(parent_after) == length
                    # Independent absolute updates establish every cell's
                    # exact expected frame, not just the changed fields.
                    assert backing[:1] + parent_after + backing[1+length:] == bytes(direct)
                    count += 1
        for lo, hi in ((MAX_U64, MAX_U64), (0, MAX_U64), (MAX_U64, 0)):
            assert replace_window(active, lo, hi, 0, 255, 255) == (BAD_WINDOW, active)
            count += 1
    return count


def empty_and_marker():
    empty_cases = marker_cases = 0
    for length in range(CAP + 1):
        parent = bytes((7 * i + 127) & 255 for i in range(length))
        for end in range(length + 1):
            # Empty child at any valid endpoint, including end; exact
            # parent extent and every prior byte restored.
            assert replace_child(parent, end, end, b"") == parent
            empty_cases += 1
        for position in range(length):
            before = bytes(parent)
            result = copy_marker(parent, position)
            expected = bytearray(before)
            expected[position] = before[0]
            assert result == bytes(expected)
            assert parent == before
            marker_cases += 1
    return empty_cases, marker_cases


def bad_splices():
    count = 0
    for parent, lo, hi, replacement in (
        (b"abc", 2, 1, b""), (b"abc", 0, 4, b"1234"),
        (b"abc", 4, 4, b""), (b"abc", 0, MAX_U64, b""),
        (b"abc", 1, 2, b""), (b"abc", 1, 2, b"xy"),
        (b"", 0, 0, b"x"), (b"x" * (CAP + 1), 0, 1, b"z"),
    ):
        try:
            replace_child(parent, lo, hi, replacement)
        except ValueError:
            count += 1
        else:
            raise AssertionError((parent, lo, hi, replacement))
    return count


def modular_negative_witnesses():
    # False frame: replace_at updates both bytes. The mutated contract
    # incorrectly requires every cell to remain unchanged.
    parent = b"\x01\x02"
    previous, after = replace_at(parent, 0, 255, 255)
    assert previous == 258 and after == b"\xff\xff" and after != parent
    # False extent result: empty_window must return the restored parent
    # length, not zero for its empty child.
    parent = b"x"
    after = replace_child(parent, 1, 1, b"")
    assert after == parent and len(after) == 1 and len(after) != 0


if __name__ == "__main__":
    check_main()
    modular_negative_witnesses()
    empty, marker = empty_and_marker()
    print(f"Pure sequence specification only: {dynamic_frames()} dynamic update/frame cases, "
          f"{empty} empty endpoints, {marker} marker-copy cases, "
          f"{bad_splices()} invalid data splices refused; main expectation and two modular negative witnesses checked.")
