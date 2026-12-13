"""Exact arithmetic certificate for the eight-vortex bounds in README.md."""
import json
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import factorial, gcd, isqrt, prod

P = 773

def require(test):
    if not test:
        raise ValueError("broken certificate")

def dot(x, y):
    return sum(a*b for a,b in zip(x,y)) % P

def correction(u, v, groups):
    # Solve (D F_intra + block-averaging projection) h = v - blockavg(v).
    h = [0]*8
    for group in groups:
        n = len(group)
        c = pow(n, -1, P)
        avg = c * sum(v[i] for i in group)
        rows = []
        for i in group:
            w = [0 if i==j else pow(u[i]-u[j], -2, P) for j in group]
            w[group.index(i)] = -sum(w)
            rows.append([t+c for t in w] + [v[i]-avg])
        for k in range(n):
            r = next(r for r in range(k,n) if rows[r][k] % P)
            rows[k], rows[r] = rows[r], rows[k]
            f = pow(rows[k][k], -1, P)
            rows[k] = [f*t % P for t in rows[k]]
            for s in range(n):
                if s != k:
                    m = rows[s][k]
                    rows[s] = [(x-m*y)%P for x,y in zip(rows[s], rows[k])]
        for i, row in zip(group, rows):
            h[i] = row[n]
    return h

def exterior(u, a):
    return sum((u[i]-u[j])**2 * pow(a[i]-a[j], -2, P)
               for i,j in combinations(range(8), 2) if a[i]!=a[j]) % P

def boundary_check():
    require(all(P%q for q in range(2, isqrt(P)+1)))
    half = pow(2,-1,P)
    a = [1]*6 + [-3]*2
    b = [1]*3 + [-1]*3 + [1,-1]
    rows = [(0,1,2,3,4,5),(6,7)]
    cols = [(0,1,2,6),(3,4,5,7)]
    Xs = [382,648]
    triples = [[82,147,544],[72,207,494]]
    ys = [41,92,640]
    require(len(Xs)==len(triples)==len(set(Xs))==2 and len(ys)==len(set(ys))==3)
    require(all((y**3-3*y-1)%P==0 for y in ys))
    first = second = 0
    for X, xs in zip(Xs, triples):
        require((4*X**2-255*X+2250)%P==0)
        require(len(xs)==len(set(xs))==3 and all((2*x**3-X*x-25+2*X)%P==0 for x in xs))
        t = [5*half+x for x in xs]
        u = t + [-i for i in t] + [half,-half]
        for y in product(permutations(ys), repeat=2):
            v = [half+i for col in y for i in col] + [-3*half]*2
            if dot(u,v):
                first += 1
                continue
            du = correction(u,v,rows)
            dv = correction(v,u,cols)
            obstruction = (dot(du,v)+dot(u,dv)+exterior(u,a)+exterior(v,b)) % P
            require(obstruction)
            second += 1
    require((first, second) == (60, 12))

def bidegree_bound(degrees):
    # Middle coefficient of product (kx+1)(x+k).
    a = [1]
    for k in degrees:
        b = [0]*(len(a)+2)
        for i,c in enumerate(a):
            b[i] += c*k
            b[i+1] += c*(1+k*k)
            b[i+2] += c*k
        a = b
    return a[len(a)//2]

def upper_bound():
    boundary_check()
    n = factorial(8)
    total = bidegree_bound(range(2,8))
    require(total == 118761180)
    for m in range(2,9):
        l, r = divmod(8,m)
        if r > 1:
            continue
        count = n // (m**l * factorial(l))
        phi = sum(gcd(j,m)==1 for j in range(m))
        total += count * phi * bidegree_bound(range(1+m,8,m))
    involutions = sum(n // (2**i * factorial(i) * factorial(8-2*i)) for i in range(5))
    total += involutions * prod(range(3,9))
    return total // (2*n)


# Coordinates x0,...,x7,y1,...,y7. We fix y0 = 0.
CENTERS = """
2.6415665921356082 -2.1127224821465829 -1.4815832749467979 0.3502124220593429 1.5779551175641229 -1.2243739645013647 -0.3445926709642546 0.5935382607999262 -1.5856474305845265 1.3906400738004787 2.0015793951020799 -0.0627604156315239 -0.9973914065542457 -0.5296525201977844 -0.2167676959344780
2.3122194002595862 -0.7913460876445507 -1.6289936234262961 -0.3747925303218244 -1.8213222515232506 1.1369376096616266 1.0777185170092030 0.0895789659855064 -2.1725859993350007 0.9922278294339799 1.8702050288355452 -0.5466080331112225 1.5242598064281399 -0.4878861206638750 -1.1796125115875669
2.4873472805032395 -1.4383232087842819 0.8065017968292097 -1.9498149574372263 -0.8877492649645008 -0.6362777596189605 1.3269350867670433 0.2913810267054778 2.0293158553806618 -1.8182761790269455 -0.3934400122758722 -1.7173330027050457 1.1754578787015222 0.1606047555141049 0.5636707044115739
2.4429898014396301 -2.3399132694068543 0.3120093130774457 -1.1961911871052195 0.6726375818827085 -1.1727174362656718 1.2437587232102996 0.0374264731676627 -0.7021431916580599 -2.1253646255927294 1.6460130819204883 1.9203622328614369 -0.4193343884403742 -0.0645891096739820 -0.2549439994167803
2.1645995862957861 0.7990182441853517 -2.1645995862957856 -0.7990182441853525 1.1221283758615825 -1.1221283758615828 0.6604368891490646 -0.6604368891490635 2.0117309001083732 -0.0000000000000008 -2.0117309001083723 -1.6530837512179570 1.6530837512179561 0.4483106032794124 -0.4483106032794114
2.2257844853176825 -2.2257844853176825 -0.9497585177567667 0.9497585177567620 -0.9497585177567612 0.9497585177567652 0.7514636567391805 -0.7514636567391800 -0.0000000000000045 1.8271703961886290 1.8271703961886314 -1.8271703961886310 -1.8271703961886285 0.0000000000000034 0.0000000000000000
2.1961046549589338 -0.0000000000000006 0.0000000000000009 -2.1961046549589334 -1.0433418290444674 1.0433418290444667 -1.0433418290444656 1.0433418290444658 -2.1961046549589334 2.1961046549589338 0.0000000000000012 -1.0433418290444667 -1.0433418290444672 1.0433418290444667 1.0433418290444649
2.2456085625137883 0.2248629351142489 0.2248629351142492 -1.5084489353980441 -1.5084489353980437 -1.3874298820810327 0.8544966600674171 0.8544966600674169 2.1467754458400927 -2.1467754458400923 1.4549946532829594 -1.4549946532829596 -0.0000000000000000 0.8569363598510094 -0.8569363598510090
2.0000000000000004 -1.8019377358048383 -1.8019377358048387 -0.4450418679126287 1.2469796037174674 -0.4450418679126290 1.2469796037174667 0.0000000000000001 0.8677674782351164 -0.8677674782351160 1.9498558243636475 1.5636629649360598 -1.9498558243636475 -1.5636629649360598 0.0000000000000001
2.7869053042342671 -2.6434144717347769 -0.3370921682744998 -1.6904550099096627 1.7897922905730872 0.8965253654139395 -0.8292088002429251 0.0269474899405710 0.8827236857546313 -2.0737160418896075 0.5884156043914689 0.0226852512703173 0.0667952185370105 0.3473213175860262 0.1657749643501530
2.2257570989529789 0.1140825539297122 0.0363542262474176 -2.1538254238745118 -1.2305840001102695 -0.9669913172586527 1.0028581165306272 0.9723487455826985 2.2228314903357953 -2.1585260200473959 0.1469430245349538 -1.1690462906629076 1.0538070120904746 -1.0197338007996597 0.9237245845487395
2.3633670103271549 -0.3144925243002168 -1.4817929641600311 0.8469756330762805 -1.9926598278607877 1.0934017709113986 0.0282652264649869 -0.5430643244587855 2.3423488377400137 -1.6940403382649867 -1.8968220802629174 0.5870336767407169 0.1753230689461509 1.1070079891806390 -0.6208511540796156
2.5192472344781556 -1.1210097762613853 -1.9895103205788183 0.5241762233096808 1.3855439188478631 -0.5751393246358562 -1.0032538647522553 0.2599459095926157 2.2536784402476426 -1.3281690532722477 -1.9944122563927489 0.0766445372511346 1.2532826170567803 -0.5820499044095312 0.3210256195189709
2.4181312815079377 -0.2306209839495394 -0.2306209839495391 -1.7716770459415188 -1.7716770459415183 1.1570998445120602 0.2146824668810590 0.2146824668810590 2.3054192142588845 -2.3054192142588841 -0.8553618169003239 0.8553618169003236 -0.0000000000000001 -1.0593227937632339 1.0593227937632337
2.6191579263361739 -2.6191579263361739 0.0000000000000001 0.0000000000000000 -1.5449037925535609 1.5449037925535609 -0.5228183421017979 0.5228183421017979 -0.0000000000000001 2.1165880586042110 -2.1165880586042101 -0.0000000000000001 0.0000000000000001 -0.0000000000000000 0.0000000000000000
1.8708286933869713 -0.0000000000000001 -1.3228756555322960 -0.0000000000000001 1.3228756555322951 -1.3228756555322951 -1.8708286933869700 1.3228756555322945 -1.8708286933869713 1.3228756555322958 1.8708286933869702 1.3228756555322951 -1.3228756555322951 -0.0000000000000001 -1.3228756555322945
2.6653028689518417 -1.9653697093016615 -0.8926245488719653 1.6186740428130300 -1.1779448907345182 -0.4716007807290851 0.6217343311617783 -0.3981713132894195 -1.8003225513786192 2.2959508105767332 -0.0231697571103419 -1.1104451039622234 1.2130208564753151 -0.0892566045626787 -0.4857776500381847
2.3903126076138799 -0.0000000000000002 -2.3903126076138799 0.0000000000000000 1.1341982357075568 -1.1341982357075568 0.0000000000000004 0.0000000000000000 2.3903126076138799 -0.0000000000000005 -2.3903126076138799 0.0000000000000001 -0.0000000000000001 -1.1341982357075566 1.1341982357075566
2.9306374202572441 -2.9306374202572441 1.9816567566958427 -1.9816567566958427 -1.1571937124467802 1.1571937124467802 -0.3811869902073222 0.3811869902073219 0.0000000000000000 -0.0000000000000000 0.0000000000000000 -0.0000000000000000 -0.0000000000000000 -0.0000000000000000 -0.0000000000000000
"""



def inverse_norm(matrix):
    """Infinity norm of an exact inverse by Gauss-Jordan, checking each pivot."""
    n = len(matrix)
    rows = [row + [Q(i == j) for j in range(n)] for i, row in enumerate(matrix)]
    for j in range(n):
        p = max(range(j, n), key=lambda i: abs(rows[i][j]))
        rows[p], rows[j] = rows[j], rows[p]
        pivot = rows[j][j]
        require(pivot != 0)
        rows[j] = [v / pivot for v in rows[j]]
        for i in range(n):
            if i != j:
                a = rows[i][j]
                rows[i] = [x - a*y for x, y in zip(rows[i], rows[j])]
    return max(sum(map(abs, row[n:])) for row in rows)


def certify(center):
    """Check an isolated root and enclose its largest squared radius."""
    require(len(center) == 15)
    r = Q(1, 10**8)
    x = center[:8]
    y = [Q(0)] + center[8:]
    require(x[0] > r)
    # F_i = z_i - sum_{j != i} (z_i-z_j)/|z_i-z_j|^2.
    f = x + y
    jac = [[Q(i == j) for j in range(16)] for i in range(16)]
    for i in range(8):
        for j in range(i):
            u, v = x[i] - x[j], y[i] - y[j]
            s = u*u + v*v
            # Distances throughout the box are at least 1/2.
            require(s >= (Q(1, 2) + 3*r)**2)
            for a, w in enumerate((u, v)):
                f[i+8*a] -= w/s
                f[j+8*a] += w/s
                for b, t in enumerate((u, v)):
                    val = Q(a == b)/s - 2*w*t/s**2
                    for k, h in ((i, j), (j, i)):
                        jac[k+8*a][k+8*b] -= val
                        jac[k+8*a][h+8*b] += val
    # Remove F_y0 and the fixed y0. Round the center Jacobian to a
    # rational matrix B to keep the exact inversion inexpensive.
    keep = [i for i in range(16) if i != 8]
    D = 10**12
    B = [[Q(round(D*jac[i][j]), D) for j in keep] for i in keep]
    M = inverse_norm(B)
    err = max(abs(f[i]) for i in keep)
    # ||J(z)-B||_inf <= 896*r + 15/(2*D) throughout the box.
    q = M * (896*r + Q(15, 2*D))
    require(q < 1 and M*err + q*r < r)
    lower = max(sum(max(abs(c)-r, 0)**2 for c in pair) for pair in zip(x, y))
    upper = max(sum((abs(c)+r)**2 for c in pair) for pair in zip(x, y))
    require(M*err < (1-q)*r/1000)
    return (lower, upper), B, x, y, r


def inertia(matrix):
    """Use symmetric elimination to count negative squares of a rational form."""
    result = 0
    while matrix:
        pivot, *side = matrix[0]
        require(pivot != 0)
        result += int(pivot < 0)
        matrix = [[value - row[0]*a/pivot for value, a in zip(row[1:], side)]
                  for row in matrix[1:]]
    return result


def stabilizer(x, y, r):
    """Exact stabilizer size for each reflection parity in S8 times reflection, modulo rotations."""
    def interval(i, j):
        vals = (x[i]-x[j], y[i]-y[j])
        return (sum(max(0, abs(c)-2*r)**2 for c in vals),
                sum((abs(c)+2*r)**2 for c in vals))

    squared = [[interval(i, j) for j in range(8)] for i in range(8)]

    def possible(i, j, k, m):
        lo, hi = squared[i][j]
        left, right = squared[k][m]
        return lo <= right and left <= hi

    def permutations(images):
        i = len(images)
        if i == 8:
            yield images
            return
        for k in range(8):
            if k not in images and all(possible(i, j, k, m) for j, m in enumerate(images)):
                yield from permutations(images + [k])

    def realized(p, sign):
        # Test real and imaginary parts of conjugate(c[p[0]]) * c[p[i]]
        # against c[0] * c[i], with optional complex conjugation.
        k = p[0]
        for i, j in enumerate(p):
            a = x[k]*x[j] + y[k]*y[j]
            b = sign*(x[k]*y[j] - y[k]*x[j])
            if max(abs(a - x[0]*x[i]), abs(b - x[0]*y[i])) >= r/10:
                return False
        require(x[k]**2 + y[k]**2 > (1+2*r)**2)
        return True

    require(x[0] > 1+r)
    require(all(a*a + b*b < (5-2*r)**2 for a, b in zip(x, y)))
    candidates = list(permutations([]))
    return tuple(sum(realized(p, sign) for p in candidates) for sign in (1, -1))


def lower_bound():
    counts = {}
    intervals = []
    for s in CENTERS.splitlines():
        if not s:
            continue
        bounds, B, x, y, r = certify(list(map(Q, s.split())))
        intervals.append(bounds)
        rotations, reflections = stabilizer(x, y, r)
        size = rotations + reflections
        require(rotations > 0 and reflections in (0, rotations))
        require((2*factorial(8)) % size == 0)
        index = inertia(B)
        multiplicity = 2*factorial(8)//size
        counts[index] = counts.get(index, 0) + multiplicity
        if len(intervals) == 13:
            require((rotations, reflections) == (1, 0))
    intervals.sort()
    for a, b in zip(intervals, intervals[1:]):
        require(a[1] < b[0])
    require(len(intervals) == 19)
    require(counts == dict(enumerate([5760,40320,120960,176400,151200,80640,20160])))
    return len(intervals)



if __name__ == "__main__":
    print(json.dumps({"interval": [str(lower_bound()), str(upper_bound())]}))
