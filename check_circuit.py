"""Exact checks for the triangular graphs in Circuit.md. Needs python-flint."""
from math import comb
from flint import fmpq as Q, fmpq_poly as Poly

z = Poly([0,1])


def triangle(d):
    # X shifted by z^d to make a polynomial.
    terms = {i:Q(1,i*i) for i in range(1,d+1,2)}
    norm = 4*sum(terms.values())
    x = Q(1,2)*z**d + sum(b*(z**(d-j)+z**(d+j))/norm
                          for j,b in terms.items())
    assert sum(x.coeffs()) == 1 and min(x.coeffs()) >= 0
    b = 2*z**(d*d+1)
    for j in range(1,d+1):
        weight = Q(comb(2*j,j), (2*j-1)*4**j)
        b -= 2*weight*z**(d*(d-j)+1)*x**j
    assert b[0] == 0 and sum(map(abs,b.coeffs())) <= 4
    return b


class Graph:
    """Vertex labels need not initially be in topological order."""

    def __init__(self):
        self.edges = []
        self.start, self.end = self.vertex(), self.vertex()

    def vertex(self):
        self.edges.append({})
        return len(self.edges)-1

    def connect(self, i, j, w=1):
        assert i != j
        self.edges[i][j] = self.edges[i].get(j, Q(0)) + w

    def ladder(self, i, j, b):
        for level in range(1,b.degree()+1):
            self.connect(i,j,b[level])
            if level < b.degree():
                new = self.vertex()
                self.connect(new,j)
                j = new

    def hadamard(self, i, j, level, sign=1):
        if level == 0:
            self.connect(i,j)
            return
        u, v = self.vertex(), self.vertex()
        self.connect(i,u,Q(1,2) if level%2 == 0 else 1)
        self.connect(v,j)
        self.hadamard(u,v,level-1)
        for k in range(3**(level-1)):
            nxt = self.vertex()
            self.connect(u,nxt,sign if k == 0 else 1)
            u = nxt
        self.hadamard(u,v,level-1,-1)

    def outer(self, i, j, n, inner):
        u, v = self.vertex(), self.vertex()
        self.connect(i,u)
        self.connect(v,j)
        inner(u,v)
        if n:
            mid = self.vertex()
            self.outer(u,mid,n-1,inner)
            self.outer(mid,v,n-1,inner)

    def verify(self, norm, alphabet=None):
        incoming = [0]*len(self.edges)
        total = [Q(0)]*len(self.edges)
        for row in self.edges:
            assert sum(map(abs,row.values())) <= norm
            for j,w in row.items():
                incoming[j] += 1
                total[j] += abs(w)
                if alphabet is not None:
                    assert w in alphabet
        assert max(total) <= norm
        assert [i for i,t in enumerate(incoming) if t == 0] == [self.start]
        ready = [self.start]
        path = [Poly() for _ in self.edges]
        path[self.start] = Poly([1])
        order = []
        while ready:
            i = ready.pop()
            order.append(i)
            for j,w in self.edges[i].items():
                path[j] += w*z*path[i]
                incoming[j] -= 1
                if not incoming[j]:
                    ready.append(j)
        assert len(order) == len(self.edges) and order[-1] == self.end
        # Check the entire path polynomial a second way with a rational
        # diagonal weight on each edge depending on the topological distance.
        weight = Q(3,4)
        rank = {j:i for i,j in enumerate(order)}
        adj = [Q(0) for _ in self.edges]
        adj[self.end] = Q(1)
        for i in reversed(order[:-1]):
            adj[i] = sum(w*adj[j]*weight**(rank[j]-rank[i])
                         for j,w in self.edges[i].items())
        assert adj[self.start] == path[self.end](1)*weight**(len(order)-1)
        return path[self.end]


def critical(n, b):
    c = b*z**4
    p = c
    for _ in range(n):
        p = p*p+c
    return p


def check_ladder(n, d):
    g, b = Graph(), triangle(d)
    g.outer(g.start, g.end, n, lambda i,j:g.ladder(i,j,b))
    assert z**2*g.verify(8) == critical(n,b)


def check_ternary(n, depth):
    g = Graph()
    g.outer(g.start, g.end, n, lambda i,j:g.hadamard(i,j,depth))
    e = 3**depth + 2**(depth+1) - 2
    assert sum(map(len,g.edges)) == (2**(n+1)-1)*(e+2)
    pair = z, z
    for j in range(depth):
        u, v = pair
        scale = z**2*(Q(1,2) if j%2 else Q(1))
        pair = scale*(u + z**(3**j)*v), scale*(u - z**(3**j)*v)
    u, v = pair
    assert sum(x*x for p in pair for x in p.coeffs()) == (4 if depth%2 else 2)
    assert z**2*g.verify(2,(-1,1,Q(1,2))) == critical(n,u)


if __name__ == "__main__":
    for i in range(5):
        for j in range(1,4):
            check_ladder(i,j)
        for j in (1,3,5):
            check_ternary(i,j)
    print("All 15 rational ladders and 15 ternary graphs passed.")
