"""Independent verification on the connected part of the graph atlas."""
import itertools
import networkx as nx


def minimum(G):
    # Exhaust all subsets of 2 and 3 labels. Vertices with no fixed
    # label can see only those fixed vertices as defenders.
    best = 2 * len(G)
    vertices = sorted(G)
    for labels in itertools.product((0, 2, 3), repeat=len(vertices)):
        w = sum(labels)
        if w >= best:
            continue
        f = dict(zip(vertices, labels))
        free = [u for u in vertices if f[u] == 0]
        if any(all(f[v] == 0 for v in G[u]) for u in free):
            continue
        eligible = [u for u in free if any(f[v] == 3 for v in G[u])
                    or sum(f[v] == 2 for v in G[u]) >= 2]
        # Give every free vertex 1, except an independent subset of
        # the eligible vertices which may receive 0 instead.
        for j in range(len(eligible), -1, -1):
            if w + len(free) - j >= best:
                break
            if any(all(not G.has_edge(x,y) for x,y in itertools.combinations(s,2))
                   for s in itertools.combinations(eligible,j)):
                best = w + len(free) - j
                break
    return best


def main():
    total, tight, exceptions, cacti = 0, 0, [], 0
    for G in nx.graph_atlas_g():
        if not len(G) or not nx.is_connected(G):
            continue
        n, m = len(G), G.number_of_edges()
        t = minimum(G)
        rhs = 5*n + 2*(m-n+1)
        total += 1
        tight += (4*t == rhs)
        if 4*t > rhs:
            exceptions.append((n,t))
        assert (4*t <= rhs) == (n >= 3)
        if all(len(e) in (1,len({v for edge in e for v in edge}))
               for e in map(list,nx.biconnected_component_edges(G))):
            cacti += 1
    print("connected",total,"cacti",cacti,"sharp on excess",tight,"exceptions",exceptions)
    for k in (1,2):
        T = nx.Graph()
        for i in range(k):
            nx.add_cycle(T, [6*i+j for j in range(3)])
            T.add_edges_from((6*i+j,6*i+j+3) for j in range(3))
            if i:
                T.add_edge(0,6*i)
        assert minimum(T) == 8*k
        print("family", k, "triangles", len(T), "vertices", 8*k, "weight")


if __name__ == "__main__":
    main()
