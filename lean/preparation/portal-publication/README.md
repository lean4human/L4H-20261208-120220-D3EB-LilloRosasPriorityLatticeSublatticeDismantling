# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Lillo–Rosas question on sublattice dismantling of the priority lattice

## Original statement

    Is the priority lattice $\Pi(n)$ sublattice dismantlable for every integer $n\ge 1$?

## Source or original work

    Adrián Lillo and Mercedes Rosas, The Priority Lattice, arXiv:2603.28905v1, §6, item 4, p. 25. The authors report SageMath checks for $n=1,\ldots,5$ and ask whether the property always holds.

## Definitions and assumptions

    The elements of $\Pi(n)$ are the priority forests on $\{0,1,\ldots,n\}$, together with an extra greatest element. In each rooted component tree, the labels increase along paths away from the root, and the labels of the component form an interval of integers. The components are ordered by their roots. Forests are ordered by edge inclusion. A sublattice is a nonempty subset closed under binary meets and joins in the ambient lattice. A dismantling repeatedly partitions a current part into two disjoint nonempty sublattices whose union is that part, until every part is a singleton.
