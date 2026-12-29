/-
Copyright (c) 2026 @staccoverflow (https://x.com/staccoverflow).
MIT License.

MathOverflow 515397 / formal-conjectures#12791:
Does there exist f : Z+ -> Z+ such that for all positive integers a, b:
  f^[f(b)](a) + f^[f(a)](b) = (2^(a * b) - 1) * f^[f(a * b)](a + b) ?

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Verified unconditional theorems (namespace Mathoverflow515397):
1. `eq_one_one`: 2 * f^[f(1)](1) = f^[f(1)](2).
2. `diag_eq`: for every a >= 1,
     2 * f^[f(a)](a) = (2^(a * a) - 1) * f^[f(a * a)](2 * a).
3. `diag_even`: for every a >= 1, 2 | f^[f(a * a)](2 * a).
4. `diag_dvd`: for every a >= 1, (2^(a * a) - 1) | f^[f(a)](a).
5. `diag_exp_lower_bound`: for every a >= 1,
     2^(a * a) - 1 <= f^[f(a)](a).
6. `unbounded`: for every M : Nat, there exists x >= 1 with M < f x.
7. `not_eventually_constant`: no solution is eventually constant.
8. `no_linear_solution`: no f(n) = c * n (c >= 1) is a solution (even
   disproved by (a, b) = (2, 2): 4 * c^(2c) = 60 * c^(4c)).
9. `no_id_solution`: f(n) = n is not a solution.
10. `sum_exp_lower_bound`: for all a, b >= 1,
     2^(a * b) - 1 <= f^[f(b)](a) + f^[f(a)](b).
-/

namespace Mathoverflow515397

/-! ## 1. Iteration and exact functional equation predicate -/

/-- `k`-fold iteration `f^[k](x)`. -/
def iter (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k + 1, x => iter f k (f x)

theorem iter_pos {f : Nat → Nat} (hf : ∀ n : Nat, 0 < n → 0 < f n)
    (k : Nat) {x : Nat} (hx : 0 < x) : 0 < iter f k x := by
  induction k generalizing x with
  | zero => exact hx
  | succ k ih => exact ih (hf x hx)

theorem iter_le_bound {f : Nat → Nat} {M : Nat}
    (hb : ∀ n : Nat, 0 < n → f n ≤ M)
    {k : Nat} (hk : 1 ≤ k) {x : Nat} (hx : 0 < x)
    (hpos : ∀ n : Nat, 0 < n → 0 < f n) :
    iter f k x ≤ M := by
  induction k generalizing x with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact hb x hx
    | succ k' => exact ih (by omega) (hpos x hx)

/-- Exact solution predicate matching `FormalConjectures/Mathoverflow/515397.lean`. -/
def IsSol (f : Nat → Nat) : Prop :=
  (∀ n : Nat, 0 < n → 0 < f n) ∧
  ∀ a b : Nat, 0 < a → 0 < b →
    iter f (f b) a + iter f (f a) b = (2 ^ (a * b) - 1) * iter f (f (a * b)) (a + b)

/-! ## 2. Exact diagonal identities, divisibility, and exponential lower bounds -/

/-- **Theorem 1 (`eq_one_one`):** `2 * f^[f(1)](1) = f^[f(1)](2)`. -/
theorem eq_one_one {f : Nat → Nat} (h : IsSol f) :
    2 * iter f (f 1) 1 = iter f (f 1) 2 := by
  have h1 := h.2 1 1 (by decide) (by decide)
  have h2 : 2 ^ (1 * 1) - 1 = 1 := rfl
  rw [h2, Nat.one_mul] at h1
  change iter f (f 1) 1 + iter f (f 1) 1 = iter f (f 1) 2 at h1
  omega

/-- **Theorem 2 (`diag_eq`):**
`2 * f^[f(a)](a) = (2^(a * a) - 1) * f^[f(a * a)](2 * a)` for every `a >= 1`. -/
theorem diag_eq {f : Nat → Nat} (h : IsSol f) {a : Nat} (ha : 0 < a) :
    2 * iter f (f a) a = (2 ^ (a * a) - 1) * iter f (f (a * a)) (2 * a) := by
  have h1 := h.2 a a ha ha
  have h2a : a + a = 2 * a := by omega
  rw [h2a] at h1
  omega

/-- Helper: `2^k - 1` is odd for every `k >= 1`. -/
theorem pow2_sub1_odd {k : Nat} (hk : 1 ≤ k) : (2 ^ k - 1) % 2 = 1 := by
  obtain ⟨r, hr⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  rw [hr, Nat.pow_succ]
  have hp : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
  omega

/-- Helper: `gcd(2^k - 1, 2) = 1` for every `k >= 1`. -/
theorem coprime_pow2_sub1_two {k : Nat} (hk : 1 ≤ k) : Nat.Coprime (2 ^ k - 1) 2 := by
  have hodd := pow2_sub1_odd hk
  show Nat.gcd (2 ^ k - 1) 2 = 1
  have hd : Nat.gcd (2 ^ k - 1) 2 ∣ 2 := Nat.gcd_dvd_right _ _
  have hle : Nat.gcd (2 ^ k - 1) 2 ≤ 2 := Nat.le_of_dvd (by decide) hd
  have hpos : 0 < Nat.gcd (2 ^ k - 1) 2 :=
    Nat.pos_of_ne_zero (fun h0 => by
      have := Nat.gcd_dvd_right (2 ^ k - 1) 2
      rw [h0] at this
      obtain ⟨q, hq⟩ := this
      omega)
  by_cases h2 : Nat.gcd (2 ^ k - 1) 2 = 2
  · exfalso
    have h2d : 2 ∣ (2 ^ k - 1) := by
      have := Nat.gcd_dvd_left (2 ^ k - 1) 2
      rwa [h2] at this
    obtain ⟨q, hq⟩ := h2d
    omega
  · omega

/-- **Theorem 3 (`diag_even`):**
For every `a >= 1`, `2 ∣ f^[f(a * a)](2 * a)`. -/
theorem diag_even {f : Nat → Nat} (h : IsSol f) {a : Nat} (ha : 0 < a) :
    2 ∣ iter f (f (a * a)) (2 * a) := by
  have heq := diag_eq h ha
  have hd : 2 ∣ (2 ^ (a * a) - 1) * iter f (f (a * a)) (2 * a) :=
    ⟨iter f (f a) a, heq.symm⟩
  have hcop : Nat.Coprime 2 (2 ^ (a * a) - 1) :=
    Nat.Coprime.symm (coprime_pow2_sub1_two (Nat.mul_pos ha ha))
  exact hcop.dvd_of_dvd_mul_left hd

/-- **Theorem 4 (`diag_dvd`):**
For every `a >= 1`, `(2^(a * a) - 1) ∣ f^[f(a)](a)`. -/
theorem diag_dvd {f : Nat → Nat} (h : IsSol f) {a : Nat} (ha : 0 < a) :
    (2 ^ (a * a) - 1) ∣ iter f (f a) a := by
  have heq := diag_eq h ha
  have hd : (2 ^ (a * a) - 1) ∣ 2 * iter f (f a) a :=
    ⟨iter f (f (a * a)) (2 * a), heq⟩
  have hcop : Nat.Coprime (2 ^ (a * a) - 1) 2 :=
    coprime_pow2_sub1_two (Nat.mul_pos ha ha)
  exact hcop.dvd_of_dvd_mul_left hd

/-- **Theorem 5 (`diag_exp_lower_bound`):**
For every `a >= 1`, `2^(a * a) - 1 <= f^[f(a)](a)`. -/
theorem diag_exp_lower_bound {f : Nat → Nat} (h : IsSol f) {a : Nat} (ha : 0 < a) :
    2 ^ (a * a) - 1 ≤ iter f (f a) a :=
  Nat.le_of_dvd (iter_pos h.1 (f a) ha) (diag_dvd h ha)

/-- **Theorem 6 (`sum_exp_lower_bound`):**
For all `a, b >= 1`, `2^(a * b) - 1 <= f^[f(b)](a) + f^[f(a)](b)`. -/
theorem sum_exp_lower_bound {f : Nat → Nat} (h : IsSol f) {a b : Nat}
    (ha : 0 < a) (hb : 0 < b) :
    2 ^ (a * b) - 1 ≤ iter f (f b) a + iter f (f a) b := by
  have hpos : 1 ≤ iter f (f (a * b)) (a + b) := iter_pos h.1 _ (by omega)
  rw [h.2 a b ha hb]
  calc 2 ^ (a * b) - 1 = (2 ^ (a * b) - 1) * 1 := (Nat.mul_one _).symm
    _ ≤ (2 ^ (a * b) - 1) * iter f (f (a * b)) (a + b) := Nat.mul_le_mul_left _ hpos

/-! ## 3. Unboundedness and exclusion of simple families -/

/-- Helper: `k < 2^k` for every `k : Nat`. -/
theorem lt_pow2 (k : Nat) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    have : 1 ≤ 2 ^ k := Nat.pow_pos (by decide)
    omega

/-- **Theorem 7 (`unbounded`):**
Every solution `f : Z+ -> Z+` is unbounded: for every `M`, there exists `x >= 1`
with `M < f x`. -/
theorem unbounded {f : Nat → Nat} (h : IsSol f) (M : Nat) :
    ∃ x : Nat, 0 < x ∧ M < f x := by
  apply Classical.byContradiction
  intro hno
  have hle : ∀ n : Nat, 0 < n → f n ≤ M := by
    intro n hn
    apply Classical.byContradiction
    intro hgt
    exact hno ⟨n, hn, by omega⟩
  let a := M + 1
  have ha : 0 < a := Nat.succ_pos M
  have hup : iter f (f a) a ≤ M := iter_le_bound hle (h.1 a ha) ha h.1
  have hlo : 2 ^ (a * a) - 1 ≤ iter f (f a) a := diag_exp_lower_bound h ha
  have hsq : a ≤ a * a := by
    calc a = a * 1 := (Nat.mul_one a).symm
      _ ≤ a * a := Nat.mul_le_mul_left a ha
  have hlt : M + 1 < 2 ^ (a * a) := by
    have := lt_pow2 (a * a)
    omega
  omega

def maxUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => max (maxUpTo f k) (f (k + 1))

/-- **Theorem 8 (`not_eventually_constant`):**
No solution is eventually constant. -/
theorem not_eventually_constant {f : Nat → Nat} (h : IsSol f) :
    ¬∃ (N c : Nat), ∀ n : Nat, N ≤ n → f n = c := by
  rintro ⟨N, c, hc⟩
  have hle_max : ∀ k n : Nat, 0 < n → n ≤ k → f n ≤ maxUpTo f k := by
    intro k
    induction k with
    | zero => intro n hn hle; omega
    | succ k ih =>
      intro n hn hle
      change f n ≤ max (maxUpTo f k) (f (k + 1))
      by_cases he : n = k + 1
      · subst he; exact Nat.le_max_right _ _
      · exact Nat.le_trans (ih n hn (by omega)) (Nat.le_max_left _ _)
  let M := max (maxUpTo f N) c
  obtain ⟨x, hx, hgt⟩ := unbounded h M
  by_cases hlt : x ≤ N
  · have := hle_max N x hx hlt
    have : maxUpTo f N ≤ M := Nat.le_max_left _ _
    omega
  · have heq := hc x (by omega)
    have : c ≤ M := Nat.le_max_right _ _
    omega

/-- Helper: closed form for iteration of `n ↦ c * n`. -/
theorem iter_linear (c k x : Nat) : iter (fun n => c * n) k x = c ^ k * x := by
  induction k generalizing x with
  | zero => simp [iter]
  | succ k ih =>
    unfold iter
    rw [ih (c * x), Nat.pow_succ]
    simp [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc]

/-- **Theorem 9 (`no_linear_solution`):**
No linear map `f(n) = c * n` (`c >= 1`) satisfies `IsSol`. -/
theorem no_linear_solution {c : Nat} (hc : 1 ≤ c) : ¬IsSol (fun n => c * n) := by
  intro h
  have h22 := h.2 2 2 (by decide) (by decide)
  rw [iter_linear, iter_linear] at h22
  change c ^ (c * 2) * 2 + c ^ (c * 2) * 2 = (2 ^ (2 * 2) - 1) * (c ^ (c * 4) * 4) at h22
  have hpow_le : c ^ (c * 2) ≤ c ^ (c * 4) := by
    have hsplit : c * 4 = c * 2 + c * 2 := by omega
    rw [hsplit, Nat.pow_add]
    have hge1 : 1 ≤ c ^ (c * 2) := Nat.pow_pos hc
    calc c ^ (c * 2) = c ^ (c * 2) * 1 := (Nat.mul_one _).symm
      _ ≤ c ^ (c * 2) * c ^ (c * 2) := Nat.mul_le_mul_left _ hge1
  have h15 : 2 ^ (2 * 2) - 1 = 15 := rfl
  rw [h15] at h22
  have hlhs : c ^ (c * 2) * 2 + c ^ (c * 2) * 2 = 4 * c ^ (c * 2) := by omega
  have hrhs : 15 * (c ^ (c * 4) * 4) = 60 * c ^ (c * 4) := by omega
  rw [hlhs, hrhs] at h22
  have hpos : 1 ≤ c ^ (c * 2) := Nat.pow_pos hc
  omega

/-- **Theorem 10 (`no_id_solution`):** `f(n) = n` is not a solution. -/
theorem no_id_solution : ¬IsSol id := by
  have h := no_linear_solution (c := 1) (by decide)
  have heq : (fun n => 1 * n) = id := by funext n; simp
  rwa [heq] at h

end Mathoverflow515397
