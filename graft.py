"""Check small degrees by grafting one leaf at a time.

Every nonempty forest can lose a leaf. Every nonsingleton tree can lose
a nonroot leaf. The inverse adds a singleton component, or attaches a new
leaf at a vertex using any colour. Here all m colours, including unused
ones, are tried. Sorting children, colours and components implements the
local equivalence. No counting recurrence is used to generate objects.
"""
from functools import cache


def replace(seq, index, value):
    return tuple(sorted(seq[:index] + (value,) + seq[index+1:]))


def enumerate_objects(m, n_max):
    # Each distinct tuple of colour groups receives one identifier.
    index, nodes = {}, []

    def intern(groups):
        key = tuple(sorted(groups))
        if key not in index:
            index[key] = len(nodes)
            nodes.append(key)
        return index[key]

    leaf = intern([()] * m)

    @cache
    def extensions(tree):
        groups = nodes[tree]
        result = set()
        for i, children in enumerate(groups):
            # Use colour i at this vertex.
            new = tuple(sorted(children + (leaf,)))
            result.add(intern(replace(groups, i, new)))
            # Or attach the leaf further down in one of the children.
            for j, child in enumerate(children):
                for bigger in extensions(child):
                    new = replace(children, j, bigger)
                    result.add(intern(replace(groups, i, new)))
        return result

    forests = {()}
    sizes = [1]
    tree_counts = [1]
    for n in range(1, n_max):
        next_forests = set()
        for forest in forests:
            next_forests.add(tuple(sorted(forest + (leaf,))))
            for j, tree in enumerate(forest):
                for bigger in extensions(tree):
                    next_forests.add(replace(forest, j, bigger))
        forests = next_forests
        sizes.append(len(forests))
        trees = {forest[0] for forest in forests if len(forest) == 1}
        if len(trees) != tree_counts[-1]:
            raise ArithmeticError(("single component mismatch", m, n))
        tree_counts.append(len(set().union(*(extensions(t) for t in trees))))
    extensions.cache_clear()
    return sizes, tree_counts


if __name__ == "__main__":
    from finite import counts

    for m in (3, 4):
        f, t = enumerate_objects(m, 12)
        print("m =", m, flush=True)
        print(" n   forests(n-1)   trees(n)   difference")
        for n, (a, b) in enumerate(zip(f, t), start=1):
            print(f"{n:2d} {a:14d} {b:10d} {b-2*a:12d}")
        if (f, t) != counts(m, 11):
            raise ArithmeticError(("direct enumeration mismatch", m))
        print("PASS direct leaf grafting matches the counts through n = 12", flush=True)
