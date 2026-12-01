# Finite checks for the extremal metric dimensions of leafless graphs

Run with Python 3.10 or newer and NetworkX. The recorded run used NetworkX 3.7. The script uses the atlas distributed with NetworkX and makes no network requests.

```sh
python graph_atlas_check.py
```

The three tests are independent of the general proof.

1. The graph atlas gives one representative of each isomorphism class of finite simple graphs on at most seven vertices. For every connected graph of minimum degree at least two, the script computes the ordinary vertex and edge metric dimensions by enumerating every subset of vertices. Distances come from breadth-first search. The distance from a landmark to an edge is the minimum of its distances to the edge's two endpoints. The script compares the equality cases at (2c-1) with direct isomorphism tests against the daisies and theta graphs in the two classifications. It also checks the upper bound for every eligible noncycle and the stronger (2c-2) bound for every eligible 2-connected graph of cyclomatic number at least three.
2. For each connected atlas graph on two through five vertices, each ordered choice of distinct endpoints, and every ear length from two through seven at least the old endpoint distance, the script adds the ear. It tests every old resolving subset containing the first endpoint. For vertex resolution and edge resolution separately, adjoining the landmark at the floor of half the ear length resolves the larger graph. These base graphs include ones with leaves and cut vertices as well as 2-connected graphs.
3. For every ordered pair of petal lengths from three through twelve, the script tries each noncentral prescribed landmark on the first petal. For each choice of shortest arc to the prescribed landmark it chooses the center neighbor in the opposite direction, then tries both center neighbors in the second petal. It checks that the resulting triple resolves all vertices and all edges separately. Counts include individual choices in this parameterization, even when related by a graph symmetry.

The complete output is in [graph_atlas_check.txt](graph_atlas_check.txt). The atlas is described by R. C. Read and R. J. Wilson, *An Atlas of Graphs*, Oxford University Press, 1998. [NetworkX atlas documentation](https://networkx.org/documentation/stable/reference/generated/networkx.generators.atlas.graph_atlas_g.html)
