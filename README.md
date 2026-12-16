# The rhombic dodecahedron has no edge zipper

## Original statement

The eight points $(\pm1,\pm1,\pm1)$ and the six signed coordinate vectors $\pm 2e_i$ are exactly the vertices of a three-dimensional rhombic dodecahedron. Its graph has no Hamiltonian path, so it has no zipper unfolding along edges.

## Source or original work

In the extended CCCG 2010 paper, Erik D. Demaine, Martin L. Demaine, Anna Lubiw, Arlo Shallit and Jonah L. Shallit give this example in Section 2 and refer to Coxeter, Regular Polytopes, Dover, 1973. TOPP 77 names it after the obstruction attributed to Shephard.

## Definitions and assumptions

Use the convex hull of these fourteen points as the standard coordinate model. The signs of the three corner coordinates are independent. The cut must follow edges and visit every vertex.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Zipper Unfoldings of Convex Polyhedra

https://raw.githubusercontent.com/edemaine/topp/f351b28cdf824f3863ab526ae230303789cee27f/Problems/P.000077

File SHA-256: 6508d70a8e0ff4fe75d11bdb6252f2202c7b0a15d2dc3b54553ed5a843fbaa50

Problem 77, Partial and Related Results, rhombic dodecahedron

With the restriction that the cuts follow edges,
any $P$ without a Hamiltonian path in its 1-skeleton
has no zipper edge-unfolding, e.g., a rhombic dodecahedron.
