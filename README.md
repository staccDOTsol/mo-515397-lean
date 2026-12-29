> Support independent formalization work (one-time or monthly): https://github.com/sponsors/staccDOTsol

# mo-515397-lean

Standalone zero-import Lean `4.37.1` companion formalization of unconditional structural obstructions, divisibility, exponential lower bounds, and family exclusions for MathOverflow 515397 (`google-deepmind/formal-conjectures#12791`: `f^[f(b)](a) + f^[f(a)](b) = (2^(a*b) - 1) * f^[f(a*b)](a + b)`).

Author: `@staccoverflow` (https://x.com/staccoverflow)

## Verified Theorems (`namespace Mathoverflow515397`)

- `eq_one_one`: `2 * f^[f(1)](1) = f^[f(1)](2)` (std-3).
- `diag_eq`: `2 * f^[f(a)](a) = (2^(a*a) - 1) * f^[f(a*a)](2*a)` for all `a >= 1` (std-3).
- `diag_even`: `2 | f^[f(a*a)](2*a)` for all `a >= 1` (std-3).
- `diag_dvd`: `(2^(a*a) - 1) | f^[f(a)](a)` for all `a >= 1` (std-3).
- `diag_exp_lower_bound`: `2^(a*a) - 1 <= f^[f(a)](a)` for all `a >= 1` (std-3).
- `sum_exp_lower_bound`: `2^(a*b) - 1 <= f^[f(b)](a) + f^[f(a)](b)` for all `a, b >= 1` (std-3).
- `unbounded`: every solution is unbounded (`forall M, exists x >= 1, M < f x`, std-3).
- `not_eventually_constant`: no solution is eventually constant (std-3).
- `no_linear_solution`: no linear map `f(n) = c * n` (`c >= 1`) satisfies the equation (std-3).
- `no_id_solution`: `f(n) = n` is not a solution (std-3).

## Contents

- `MO515397.lean` (`248` lines, `9,646` bytes, zero Mathlib, zero Std, zero `sorry`, zero `native_decide`, `-DautoImplicit=false`)
- `LICENSE` (MIT)
- `CHANGELOG.md`
- `.github/FUNDING.yml`
- `SHA256SUMS.txt`

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false MO515397.lean
shasum -a 256 -c SHA256SUMS.txt
```

All `16/16` public theorems depend only on subsets of `[propext, Classical.choice, Quot.sound]` (`iter_pos` uses `0` axioms, `iter_linear` uses `[propext]`).
General existence/nonexistence for MathOverflow 515397 remains open.
