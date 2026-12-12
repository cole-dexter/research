"""Check all gamma-equation roots for both examples in MathOverflow 388583.

Each pair (x,y) specifies the disk centered at (x+i*y)/10**17 with
radius 10**(-15). Multiplying by a common denominator converts every
coefficient comparison into arithmetic with Gaussian integers. Run with
Python 3.8 or later. No third-party packages are required.
"""

# Parameters are (m, common denominator D, D*d/2, D*e, D*f).
EXAMPLES = {
    (10, 117065, (-76350, -12475), (68703, 23852), (-7797, 22852)): [
        (-30440353647256519, -21312945806270440),
        (46148396600920976, 7510226773092091),
        (46694225413061500, -2413813214642087),
        (44972626303113978, 16823855079226258),
        (46535495334999543, -13166641398454465),
        (43412884678616792, 25773305467450871),
        (45799284831825926, -25258898982185124),
        (41709361061130840, 34968105227428993),
        (44478564303416339, -40083604842446091),
        (39589448901671568, 45234572860839699),
        (36505202065674768, 57215853932417102),
        (41683928489253592, -60113390917428756),
        (31861850373942500, 71811332954064613),
        (24619545990800106, 90796982522915599),
        (35303641112058794, -89831800921393168),
        (12376096576152281, 118001353132156955),
        (19695753404350161, -140751084372267640),
        (-11829216064547358, 163447632105008339),
        (230440353588531397, 21312945824182064),
        (-31162346058808605, -258595968561356874),
        (-79381340969594064, 267097578814388012),
        (330440251649392540, 21312788186752153),
        (430441135074010638, 21302577917611273),
        (530513219476278061, 21181907002357200),
        (631333064373219196, 20503008660581916),
        (736897043464670954, 17060048624270376),
        (798602061216940085, 115956182667786589),
        (851553004290732466, -4909716198584147),
        (892380123580834971, -84292171172093388),
        (10618826694584606572, -396580221365407925),
    ],
    (15, 125, (-30, -85), (33, -69), (3, -29)): [
        (-16608265408790463, -44330132454109493),
        (-7476032693722885, -47298112504452640),
        (-27007205099420378, -41103732346066536),
        (784628236520980, -50096723353014836),
        (8454054592551089, -52793856715874298),
        (-39260244232337857, -37487913318760731),
        (15743955649468844, -55449014666158876),
        (22826988657039815, -58120952115695450),
        (-54292768447408224, -33276035297469437),
        (29856812985948685, -60873169368227112),
        (36983227593021010, -63779730320947212),
        (-73677745675740794, -28122773386471654),
        (44365867330527422, -66933413306479483),
        (52189420557488310, -70458596162810471),
        (60683443464700631, -74533059311506276),
        (-100376983860086145, -21399970104308120),
        (70150189676593882, -79427259619840205),
        (81001721753772557, -85580455445751292),
        (93788156437087541, -93763082598916798),
        (-140825299662348922, -11800544924561943),
        (52000000000111467, -136000000000028937),
        (109077996762039943, -105455871345637781),
        (126240440670483089, -123460263261369901),
        (148000001280061754, 136000001667780039),
        (141119143228988794, -146238007089247033),
        (-212523641823015376, 4056612740812719),
        (166109637665572172, -172915718258596408),
        (248003339058929796, 135996155453551336),
        (201701397754996988, -224328876445481567),
        (348675869722039972, 136176580453494105),
        (-389537269641441982, 39579139854282789),
        (248770686042246388, -323503838338165382),
        (440099376723788456, 146314914979351277),
        (516144617903074398, 111718574563930920),
        (637043883619579180, 73592922053725019),
        (308288773341480317, -571005352824131274),
        (588916497227507672, 419175479070293251),
        (763130867369454279, 51185193711801115),
        (887273254410658491, 35768380992281353),
        (1009804092657669915, 23625661633503235),
        (1132215903300504393, 12809426012796874),
        (1256749738773432483, 1680692686651911),
        (1388416554798595417, -12801587405538139),
        (1555423141245143830, -48319483792505795),
        (24271551776053233066, 1612977790207869138),
    ],

}

SCALE = 10**17
RADIUS = 100
ZERO = (0, 0)


def add(z, w):
    return z[0] + w[0], z[1] + w[1]


def sub(z, w):
    return z[0] - w[0], z[1] - w[1]


def scale(n, z):
    return n * z[0], n * z[1]


def mul(z, w):
    a, b = z
    c, d = w
    return a * c - b * d, a * d + b * c


def linfty(z):
    return max(abs(z[0]), abs(z[1]))


def l1(z):
    return abs(z[0]) + abs(z[1])


def expand(center, D, roots):
    # Scaled product after z = (center + RADIUS * X) / SCALE.
    coeff = [(1, 0)]
    for root in roots:
        b = sub(scale(D, center), scale(SCALE, root))
        coeff = [add(mul(b, x), scale(D * RADIUS, y))
                 for x, y in zip(coeff + [ZERO], [ZERO] + coeff)]
    return coeff


def require(condition):
    if not condition:
        raise ValueError("Disk verification failed")


def check(params, centers):
    m, D, half, e, f = params
    require(len(centers) == 3 * m and half != ZERO)

    def factors(h):
        return ([add((D * j, 0), scale(2, h)) for j in range(1, m + 1)]
                + [sub(f, h)] + [sub(e, h)] * (2 * m))

    # Original a and c in hundredths. Verify the normalization.
    a, b, c = {
        10: ((153, -2), (98, -300), (-30, 200)),
        15: ((150, 200), (-500, 300), (-300, -200)),
    }[m]
    # b alone is expressed in thousandths.
    require(mul(a, scale(2, half)) == scale(D, (-c[1], c[0])))
    require(scale(10, mul(a, f)) == scale(-D, b))
    require(mul(a, sub(e, f)) == (100 * D, 0))
    left = factors(half)
    right = factors(scale(-1, half))
    for i, u in enumerate(centers):
        for v in centers[:i]:
            require(linfty(sub(u, v)) > 2 * RADIUS)
        for q in (sub(e, half), sub(f, half)):
            require(linfty(sub(scale(D, u), scale(SCALE, q))) > D * RADIUS)
        # Exclude all points in both infinite progressions of gamma poles.
        for sign in (-1, 1):
            x, y = sub(scale(D, u), scale(2 * sign * SCALE, half))
            if abs(y) <= D * RADIUS:
                j = max(1, (x + (SCALE * D) // 2) // (SCALE * D))
                require(abs(x - j * SCALE * D) > D * RADIUS)
        a, b = expand(u, D, left), expand(u, D, right)
        sizes = [l1(sub(x, y)) for x, y in zip(a, b)]
        # Rouché on the unit circle gives exactly one simple zero.
        require(sizes[1] > 2 * (sum(sizes) - sizes[1]))
    # Each rounded disk in the paper contains just one certified disk
    # and is disjoint from the remaining certified disks.
    printed = {
        10: [(46148397,7510227), (44478564,-40083605), (36505202,57215854),
             (530513219,21181907), (10618826695,-396580221)],
        15: [(-16608265,-44330132), (784628,-50096723), (81001722,-85580455),
             (516144618,111718575), (24271551776,1612977790)],
    }
    for rounded in printed[m]:
        distances = [sub(u, scale(10**9, rounded)) for u in centers]
        require(sum(l1(d) + RADIUS < 10**11 for d in distances) == 1)
        require(sum(linfty(d) <= 10**11 + RADIUS for d in distances) == 1)
    print(f"N={2*m} verified all {3*m} distinct admissible roots.")


if __name__ == "__main__":
    for parameters, disks in EXAMPLES.items():
        check(parameters, disks)
