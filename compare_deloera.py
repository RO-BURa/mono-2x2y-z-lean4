"""Our colouring vs the exact optima computed by integer programming in De Loera-Ventura-Wang-Wesley
(arXiv:2410.21651, Table 7, equation 2x+2y=z): M(n) = 1, 2, 4, 7 for n = 34, 50, 75, 100.
These values are the unordered minima {x<=y}; the ordered minima are 1, 2, 6, 11 (ilp_small.py)."""
from count_upper import colour
table = {34: 1, 50: 2, 75: 4, 100: 7}
ordered_min = {34: 1, 50: 2, 75: 6, 100: 11}
for n, opt in table.items():
    col = colour(n)
    uno = sum(1 for x in range(1, n + 1) for y in range(x, n + 1)
              if 2 * x + 2 * y <= n and col[x] == col[y] == col[2 * x + 2 * y])
    ordc = sum(1 for x in range(1, n + 1) for y in range(1, n + 1)
               if 2 * x + 2 * y <= n and col[x] == col[y] == col[2 * x + 2 * y])
    print(f"n={n:4d}: unordered: ours {uno}, De Loera et al. optimum {opt} ({'equal' if uno == opt else 'DIFFERENT'})   "
          f"ordered: ours {ordc}, ILP optimum {ordered_min[n]} ({'equal' if ordc == ordered_min[n] else 'DIFFERENT'})")
