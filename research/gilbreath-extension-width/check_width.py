"""Exhaustively check the near-minimum width theorem using literal difference triangles.

Run with Python 3.10 or later. The default checks every prefix through length 8.
The optional --max-length 9 check takes longer. No third-party packages are used.
"""

import argparse
from collections import Counter
from itertools import pairwise


# Muney, arXiv:2606.23721v2, Table 1. These independent counts check coverage.
PUBLISHED_COUNTS = {2: 1, 3: 1, 4: 2, 5: 6, 6: 27, 7: 180, 8: 1786, 9: 26094}
SMALL_WORDS = {(): 3, (1,): 5, (1, 1): 7, (1, 2): 9, (1, 1, 1): 9}
EXAMPLES = {
    (2, 3, 5): (5, (1,)),
    (2, 3, 5, 9, 11): (7, (1, 1)),
    (2, 3, 5, 9): (9, (1, 2)),
    (2, 3, 5, 7, 11, 13): (9, (1, 1, 1)),
    (2, 3, 5, 9, 15): (10, (1, 3)),
}


def admissible_right_edge(sequence):
    """Return the right edge, omitting the top entry, or None if a left entry fails."""
    row = sequence
    edge = []
    while len(row) > 1:
        row = [abs(a - b) for a, b in pairwise(row)]
        if row[0] != 1:
            return None
        edge.append(row[-1])
    return edge


def literal_extensions(prefix, edge):
    # Let d=|x-last|. As the new edge descends, each absolute difference
    # decreases the running value by at most its old-edge entry. Its final
    # value must be 1, so d <= 1 + sum(edge). Check both directions, every
    # parity, and d=0 by rebuilding *the entire triangle* for each candidate.
    radius = 1 + sum(edge)
    center = prefix[-1]
    return [
        x for x in range(center - radius, center + radius + 1)
        if admissible_right_edge((*prefix, x)) is not None
    ]


def check(max_length):
    prefixes = [(2, 3)]
    examples_seen = set()
    total = 0
    print("length prefixes width3 width5 width7 width9 width>=10")
    for length in range(2, max_length + 1):
        assert len(prefixes) == PUBLISHED_COUNTS[length]
        assert len(set(prefixes)) == len(prefixes)
        counts = Counter()
        children = []
        for prefix in prefixes:
            edge = admissible_right_edge(prefix)
            assert edge is not None and edge[-1] == 1
            assert all(value % 2 == 0 for value in edge[:-1])
            word = tuple(value // 2 for value in reversed(edge[:-1]) if value)
            extensions = literal_extensions(prefix, edge)
            width = len(extensions)
            capped_width = min(width, 10)
            assert capped_width == min(3 + 2 * sum(word), 10), (prefix, width, word)
            assert capped_width == SMALL_WORDS.get(word, 10), (prefix, width, word)
            if prefix in EXAMPLES:
                assert (width, word) == EXAMPLES[prefix]
                examples_seen.add(prefix)
            counts[capped_width] += 1
            if length < max_length:
                children.extend((*prefix, x) for x in extensions if x > prefix[-1])
        print(length, len(prefixes), *(counts[w] for w in (3, 5, 7, 9, 10)), flush=True)
        total += len(prefixes)
        prefixes = children
    assert examples_seen == {p for p in EXAMPLES if len(p) <= max_length}
    print(f"Checked {total} prefixes through length {max_length}.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-length", type=int, choices=range(2, 10), default=8)
    args = parser.parse_args()
    check(args.max_length)
