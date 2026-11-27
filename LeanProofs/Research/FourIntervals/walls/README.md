# Regenerate the wall subdivisions

Run these commands in this directory with a C++17 compiler.

```sh
c++ -std=c++17 -O2 -fsanitize=signed-integer-overflow -fno-sanitize-recover=all generate.cpp -o /tmp/four-walls
/tmp/four-walls gaps > /tmp/gaps.tree
/tmp/four-walls widths > /tmp/widths.tree
cmp gaps.tree /tmp/gaps.tree
cmp widths.tree /tmp/widths.tree
```

The generator reports 1,802 leaves for `a = c` and 6,477 for `x = y`. Both trees start with the six coordinate rays of the nonnegative orthant. Their coordinates follow `(w,a,x,b,y,c,z)` with the repeated parameter omitted.

A dot marks a leaf. A line `i j p q` introduces two subtrees in preorder. Both children use the ray `p*r[i] + q*r[j]`. The first child replaces column `i` and the second replaces column `j`. Indices start at zero.

The generator tests a leaf by computing an upper bound on the excess throughout the cone. It sorts the ten starts and ten ends of each family with comparisons on integer coefficient vectors, then bounds the gaps between them. A leaf passes when all six coefficients of the upper bound are nonpositive. Floating-point scores select which split to try. Both the split and the acceptance test use integer data.
