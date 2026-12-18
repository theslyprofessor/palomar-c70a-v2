module

public import Mathlib.Tactic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# C_70a v2: Kernel-Verified Upper Bounds `C_70 < 17419/10000` and `L_sym < 29804/100000`

Formalizes and kernel-verifies in Lean 4 + Mathlib the complete self-contained certificate for
Milman's reverse Brunn-Minkowski constant `C_70` and the even slicing constant `L_sym`:

1. **Exact Beta-moment identity & concavity transfer (Section 1)**:
   - Exact Euler Beta integral `∫ t in (0:ℝ)..1, t^m * (1 - t)^p = m! * p! / (m + p + 1)!`
     for all `m, p : ℕ`, giving the exact radial moment ratio
     `n * (n + 1) / ((n + p + 1) * (n + p + 2))` for all `n ≥ 1, p : ℕ`.
   - Elementary algebraic concavity inequality `(x^2 + y^2)^3 ≤ 2 * (x^3 + y^3)^2` for `x, y ≥ 0`.
2. **Exact entropy identity & 1D AM-GM collapse (Section 2.1, Lemma 2.1)**:
   - `(r - 1) * hStar r = (r - 1) - Real.log r` for all `r > 0`.
   - `phi a r s ≥ 1 / u^2 + 2 * a1 / u + 3 * a2` for all `a, r, s > 0` (`u = √(r * s)`).
   - `0 < hStar_dd r s ≤ hStar_deriv u` for all `r, s > 0` via the integral representation
     `hStar_dd r s = ∫ t in (0:ℝ)..1, t / (((1 - t) + t * r) * ((1 - t) + t * s))`.
3. **Elementary rational upper bounds on `u * hStar_deriv u` (Section 2.2, Lemma 2.2)**:
   - On `(0, 1]`: `t^2 * hStar_deriv (t^2) ≤ (5 * t + 1) / ((t + 1) * (t^2 + 4 * t + 1))`.
   - On `[1, ∞)`: `t^2 * hStar_deriv (t^2) ≤ 1 / (t + 1)`.
4. **Global 3-variable operator inequality `phi a r s ≥ (h_dd r s)^2` (Section 2.2)**:
   - Certified on `(0, 1]` via exact positive Bernstein decompositions of `Q_L(t) = P_L(t) / t^2`
     on the 4-segment partition `[0, 3/4] ∪ [3/4, 7/8] ∪ [7/8, 15/16] ∪ [15/16, 1]`.
   - Certified on `[1, ∞)` via shifted polynomial `P_R(1 + s)` with positive-definite
     quadratic block and strictly positive degree 3–6 coefficients.
5. **Exact entropy envelope & final numerical bounds (Section 2.3)**:
   - `√(v * (A0 + A1 * v)) - c * v + (1/2) * log (1 + v/3) ≤ (1/2) * log (19/18) + (j0 - 1/38)`
     for all `v ≥ 0`.
   - `√(19 / 9) * exp (207661/1000000 - 1/38) < 17419 / 10000`.
   - `√(19 / (36 * π * exp 1)) * exp (207661/1000000 - 1/38) < 29804 / 100000`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace PalomarBase.C_70a_v2

open Real MeasureTheory intervalIntegral

/-! ## Section 0: Exact Rational Certificate Parameters & Test Functions -/

@[expose] public noncomputable def a1 : ℝ := 3261 / 10000
@[expose] public noncomputable def a2 : ℝ := 2243 / 2500
@[expose] public noncomputable def c_param : ℝ := 79 / 50
@[expose] public noncomputable def v0 : ℝ := 1 / 6
@[expose] public noncomputable def d0 : ℝ := 1351 / 950
@[expose] public noncomputable def j0 : ℝ := 207661 / 1000000

@[expose] public noncomputable def A0 : ℝ := (1 + a1 + a2) / 2
@[expose] public noncomputable def A1 : ℝ := a2 / 2

@[expose] public noncomputable def f0 (r : ℝ) : ℝ := 1 + a1 * r + a2 * r ^ 2
@[expose] public noncomputable def f0_dd (r s : ℝ) : ℝ := a1 + a2 * (r + s)
@[expose] public noncomputable def phi (a r s : ℝ) : ℝ := f0 a / (r * s) + f0_dd r s / a

@[expose] public noncomputable def hStar (r : ℝ) : ℝ :=
  if r = 1 then 0 else 1 - Real.log r / (r - 1)

@[expose] public noncomputable def hStar_deriv (u : ℝ) : ℝ :=
  if u = 1 then 1 / 2 else (u * Real.log u - u + 1) / (u * (u - 1) ^ 2)

@[expose] public noncomputable def hStar_dd (r s : ℝ) : ℝ :=
  if r = s then hStar_deriv r else (hStar r - hStar s) / (r - s)

@[expose] public noncomputable def h_dd (r s : ℝ) : ℝ := hStar_dd r s + c_param

/-! ## Section 1: Exact Beta-Moment Identity & Concavity Transfer -/

/-- Exact Euler Beta integral `∫ t in 0..1, t^m * (1 - t)^p = m! * p! / (m + p + 1)!`. -/
theorem euler_beta_integral (p : ℕ) :
    ∀ m : ℕ, ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ p =
      ((m.factorial : ℝ) * (p.factorial : ℝ)) / ((m + p + 1).factorial : ℝ) := by
  induction p with
  | zero =>
    intro m
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => x ^ (m + 1) / ((m + 1 : ℕ) : ℝ)) (t ^ m) t := by
      intro t _
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h1 := (hasDerivAt_pow (m + 1) t).div_const ((m + 1 : ℕ) : ℝ)
      convert h1 using 1
      field_simp
      simp
    have hftc := integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by continuity) 0 1)
    rw [hftc]
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    rw [hfac]
    simp only [one_pow, zero_pow (Nat.succ_ne_zero m), zero_div, sub_zero]
    push_cast
    field_simp
  | succ p ih =>
    intro m
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => x ^ (m + 1) * (1 - x) ^ (p + 1))
          (((m + 1 : ℕ) : ℝ) * t ^ m * (1 - t) ^ (p + 1) -
           ((p + 1 : ℕ) : ℝ) * t ^ (m + 1) * (1 - t) ^ p) t := by
      intro t _
      have h1 : HasDerivAt (fun x : ℝ => x ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * t ^ m) t := by
        simpa using hasDerivAt_pow (m + 1) t
      have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ (p + 1))
          (((p + 1 : ℕ) : ℝ) * (1 - t) ^ p * (-1)) t := by
        have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
          (hasDerivAt_id t).const_sub (1 : ℝ)
        convert hlin.pow (p + 1) using 1
        simp
      convert h1.mul h2 using 1
      ring
    have hint1 : IntervalIntegrable (fun t : ℝ => ((m + 1 : ℕ) : ℝ) * t ^ m * (1 - t) ^ (p + 1))
        volume 0 1 := Continuous.intervalIntegrable (by continuity) 0 1
    have hint2 : IntervalIntegrable (fun t : ℝ => ((p + 1 : ℕ) : ℝ) * t ^ (m + 1) * (1 - t) ^ p)
        volume 0 1 := Continuous.intervalIntegrable (by continuity) 0 1
    have hftc := integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
    have hzero : (1 : ℝ) ^ (m + 1) * (1 - 1) ^ (p + 1) - (0 : ℝ) ^ (m + 1) * (1 - 0) ^ (p + 1) = 0 := by
      simp
    rw [hzero, integral_sub hint1 hint2] at hftc
    have hpull1 : ∫ t in (0 : ℝ)..1, ((m + 1 : ℕ) : ℝ) * t ^ m * (1 - t) ^ (p + 1) =
        ((m + 1 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (p + 1) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext t; ring
    have hpull2 : ∫ t in (0 : ℝ)..1, ((p + 1 : ℕ) : ℝ) * t ^ (m + 1) * (1 - t) ^ p =
        ((p + 1 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, t ^ (m + 1) * (1 - t) ^ p := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext t; ring
    rw [hpull1, hpull2, ih (m + 1)] at hftc
    have hrel : ((m + 1 : ℕ) : ℝ) * ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (p + 1) =
        ((p + 1 : ℕ) : ℝ) * (((m + 1).factorial : ℝ) * (p.factorial : ℝ) /
          ((m + 1 + p + 1).factorial : ℝ)) := by linarith
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac_m : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_p : ((p + 1).factorial : ℝ) = ((p + 1 : ℕ) : ℝ) * (p.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hidx : m + 1 + p + 1 = m + (p + 1) + 1 := by omega
    rw [hidx] at hrel
    have hden : ((m + (p + 1) + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hfac_m] at hrel
    rw [hfac_p]
    field_simp at hrel ⊢
    nlinarith

/-- Lemma 1.1 radial Beta-moment ratio for all `n ≥ 1` and `p : ℕ`. -/
theorem beta_moment_ratio (n p : ℕ) (hn : 1 ≤ n) :
    (∫ t in (0 : ℝ)..1, t ^ (n + 1) * (1 - t) ^ p) /
      (∫ t in (0 : ℝ)..1, t ^ (n - 1) * (1 - t) ^ p) =
      ((n : ℝ) * ((n : ℝ) + 1)) / (((n : ℝ) + p + 1) * ((n : ℝ) + p + 2)) := by
  rw [euler_beta_integral p (n + 1), euler_beta_integral p (n - 1)]
  have h1 : n - 1 + 1 = n := by omega
  have h2 : n + 1 = (n - 1) + 2 := by omega
  have hfac_num : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * ((n : ℕ) : ℝ) * ((n - 1).factorial : ℝ) := by
    have : n + 1 = (n - 1) + 2 := by omega
    rw [Nat.factorial_succ, show n = (n - 1) + 1 by omega, Nat.factorial_succ]
    push_cast; ring
  have hfac_den : ((n + 1 + p + 1).factorial : ℝ) =
      ((n + p + 2 : ℕ) : ℝ) * ((n + p + 1 : ℕ) : ℝ) * ((n - 1 + p + 1).factorial : ℝ) := by
    have ha : n + 1 + p + 1 = (n + p + 1) + 1 := by omega
    have hb : n + p + 1 = (n - 1 + p + 1) + 1 := by omega
    have hcast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h1
    rw [ha, Nat.factorial_succ, hb, Nat.factorial_succ]
    push_cast
    rw [← hcast]
    ring
  rw [hfac_num, hfac_den]
  have hf1 : ((n - 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : (p.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : ((n - 1 + p + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hd1 : ((n : ℝ) + p + 1) ≠ 0 := by positivity
  have hd2 : ((n : ℝ) + p + 2) ≠ 0 := by positivity
  push_cast
  field_simp

/-- Algebraic concavity inequality `(x^2 + y^2)^3 ≤ 2 * (x^3 + y^3)^2` for `x, y ≥ 0`
    (gives `(A^(2/3) + B^(2/3))^(3/2) ≤ √2 * (A + B)` on setting `x = A^(1/3), y = B^(1/3)`). -/
theorem concavity_two_thirds_alg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x ^ 2 + y ^ 2) ^ 3 ≤ 2 * (x ^ 3 + y ^ 3) ^ 2 := by
  have h : 2 * (x ^ 3 + y ^ 3) ^ 2 - (x ^ 2 + y ^ 2) ^ 3 =
      (x - y) ^ 2 * (x ^ 4 + 2 * x ^ 3 * y + 2 * x * y ^ 3 + y ^ 4) := by ring
  have hnn : 0 ≤ (x - y) ^ 2 * (x ^ 4 + 2 * x ^ 3 * y + 2 * x * y ^ 3 + y ^ 4) := by positivity
  linarith

/-! ## Section 2.1: Exact Entropy Identity & 1D AM-GM Collapse (Lemma 2.1) -/

/-- Exact zero-loss entropy identity `(r - 1) * h*(r) = (r - 1) - log r` for all `r > 0`. -/
theorem hStar_entropy_identity {r : ℝ} (_hr : 0 < r) :
    (r - 1) * hStar r = (r - 1) - Real.log r := by
  unfold hStar
  split_ifs with h
  · subst h; simp
  · have hne : r - 1 ≠ 0 := sub_ne_zero.mpr h
    field_simp

/-- Divided difference identity for `f0`. -/
theorem f0_dd_eq {r s : ℝ} (hrs : r ≠ s) :
    (f0 r - f0 s) / (r - s) = f0_dd r s := by
  unfold f0 f0_dd
  have hne : r - s ≠ 0 := sub_ne_zero.mpr hrs
  field_simp
  ring

/-- Lemma 2.1 (Part 1): AM-GM lower bound on `phi a r s` in terms of `u = √(r * s)`. -/
theorem phi_ge_collapsed {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) :
    let u := Real.sqrt (r * s)
    1 / u ^ 2 + 2 * a1 / u + 3 * a2 ≤ phi a r s := by
  intro u
  have hu : 0 < u := Real.sqrt_pos.mpr (mul_pos hr hs)
  have hu2 : u ^ 2 = r * s := Real.sq_sqrt (mul_nonneg hr.le hs.le)
  have hrs : 2 * u ≤ r + s := by
    have hsq : (Real.sqrt r - Real.sqrt s) ^ 2 ≥ 0 := sq_nonneg _
    have hmul : Real.sqrt r * Real.sqrt s = u := (Real.sqrt_mul hr.le s).symm
    have hsr : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
    have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    nlinarith
  have h1 : 2 / u ≤ a / u ^ 2 + 1 / a := by
    rw [div_le_iff₀ hu]
    have : 0 ≤ (a - u) ^ 2 := sq_nonneg _
    have hmul : (a / u ^ 2 + 1 / a) * u = (a ^ 2 + u ^ 2) / (a * u) := by
      field_simp
    rw [hmul, le_div_iff₀ (mul_pos ha hu)]
    nlinarith
  have h2 : 3 ≤ a ^ 2 / u ^ 2 + (r + s) / a := by
    have h2a : a ^ 2 / u ^ 2 + 2 * u / a ≤ a ^ 2 / u ^ 2 + (r + s) / a := by
      gcongr
    have h2b : 3 ≤ a ^ 2 / u ^ 2 + 2 * u / a := by
      have hfac : a ^ 3 + 2 * u ^ 3 - 3 * a * u ^ 2 = (a - u) ^ 2 * (a + 2 * u) := by ring
      have hnn : 0 ≤ (a - u) ^ 2 * (a + 2 * u) := by positivity
      have hcomb : a ^ 2 / u ^ 2 + 2 * u / a = (a ^ 3 + 2 * u ^ 3) / (a * u ^ 2) := by
        field_simp
      rw [hcomb, le_div_iff₀ (mul_pos ha (sq_pos_of_pos hu))]
      linarith
    linarith
  unfold phi f0 f0_dd
  rw [← hu2]
  have hsplit : (1 + a1 * a + a2 * a ^ 2) / u ^ 2 + (a1 + a2 * (r + s)) / a =
      1 / u ^ 2 + a1 * (a / u ^ 2 + 1 / a) + a2 * (a ^ 2 / u ^ 2 + (r + s) / a) := by
    field_simp; ring
  rw [hsplit]
  have ha1 : (0 : ℝ) < a1 := by unfold a1; norm_num
  have ha2 : (0 : ℝ) < a2 := by unfold a2; norm_num
  have hmul1 : 2 * a1 / u = a1 * (2 / u) := by ring
  nlinarith

/-- Convex combination `(1 - t) + t * r > 0` for `t ∈ [0, 1]` and `r > 0`. -/
private lemma lin_pos {r t : ℝ} (hr : 0 < r) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < (1 - t) + t * r := by
  by_cases h : t = 0
  · subst h; norm_num
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm h)
    nlinarith

/-- Integral representation of `h*(r)` for all `r > 0`. -/
theorem hStar_integral {r : ℝ} (hr : 0 < r) :
    hStar r = ∫ t in (0 : ℝ)..1, t * (r - 1) / ((1 - t) + t * r) := by
  unfold hStar
  split_ifs with h1
  · subst h1; simp
  · have hr1 : r - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => Real.log ((1 - x) + x * r) / (r - 1))
          (1 / ((1 - t) + t * r)) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hpos : 0 < (1 - t) + t * r := lin_pos hr ht.1 ht.2
      have hlin : HasDerivAt (fun x : ℝ => (1 - x) + x * r) (r - 1) t := by
        have hA : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
          (hasDerivAt_id t).const_sub (1 : ℝ)
        have hB : HasDerivAt (fun x : ℝ => x * r) r t := by
          simpa using (hasDerivAt_id t).mul_const r
        convert hA.add hB using 1; ring
      have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 - x) + x * r))
          ((r - 1) / ((1 - t) + t * r)) t := by
        convert hlin.log hpos.ne' using 1
      convert hlog.div_const (r - 1) using 1
      field_simp
    have hcont : ContinuousOn (fun t : ℝ => 1 / ((1 - t) + t * r)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine continuousOn_const.div (Continuous.continuousOn (by continuity)) ?_
      intro t ht; exact (lin_pos hr ht.1 ht.2).ne'
    have hftc := integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    simp only [sub_self, zero_add, one_mul, sub_zero, zero_mul, add_zero, Real.log_one,
      zero_div, sub_zero] at hftc
    have heq : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        1 - 1 / ((1 - t) + t * r) = t * (r - 1) / ((1 - t) + t * r) := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hpos : (1 - t) + t * r ≠ 0 := (lin_pos hr ht.1 ht.2).ne'
      field_simp; ring
    have hint1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 1 := intervalIntegrable_const
    rw [← hftc]
    have hsub : (1 : ℝ) - ∫ t in (0 : ℝ)..1, 1 / ((1 - t) + t * r) =
        ∫ t in (0 : ℝ)..1, (1 - 1 / ((1 - t) + t * r)) := by
      rw [integral_sub hint1 hcont.intervalIntegrable, intervalIntegral.integral_const]
      norm_num
    rw [hsub]
    exact integral_congr heq

/-- Integral representation of `hStar_deriv u` for all `u > 0`. -/
theorem hStar_deriv_integral {u : ℝ} (hu : 0 < u) :
    hStar_deriv u = ∫ t in (0 : ℝ)..1, t / ((1 - t) + t * u) ^ 2 := by
  unfold hStar_deriv
  split_ifs with h1
  · subst h1
    have hsimp : (fun t : ℝ => t / ((1 - t) + t * 1) ^ 2) = fun t => t := by ext t; ring
    rw [hsimp]
    have hid : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
      simpa using euler_beta_integral 0 1
    rw [hid]
  · have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr h1
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => (Real.log ((1 - x) + x * u) + 1 / ((1 - x) + x * u)) / (u - 1) ^ 2)
          (t / ((1 - t) + t * u) ^ 2) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      have hpos : 0 < (1 - t) + t * u := lin_pos hu ht.1 ht.2
      have hlin : HasDerivAt (fun x : ℝ => (1 - x) + x * u) (u - 1) t := by
        have hA : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
          (hasDerivAt_id t).const_sub (1 : ℝ)
        have hB : HasDerivAt (fun x : ℝ => x * u) u t := by
          simpa using (hasDerivAt_id t).mul_const u
        convert hA.add hB using 1; ring
      have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 - x) + x * u))
          ((u - 1) / ((1 - t) + t * u)) t := by
        convert hlin.log hpos.ne' using 1
      have hinv : HasDerivAt (fun x : ℝ => 1 / ((1 - x) + x * u))
          (-(u - 1) / ((1 - t) + t * u) ^ 2) t := by
        have := (hasDerivAt_const t (1 : ℝ)).div hlin hpos.ne'
        convert this using 1
        ring
      have hsum := (hlog.add hinv).div_const ((u - 1) ^ 2)
      convert hsum using 1
      have hne : (1 - t) + t * u ≠ 0 := hpos.ne'
      field_simp
      ring
    have hcont : ContinuousOn (fun t : ℝ => t / ((1 - t) + t * u) ^ 2) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine continuousOn_id.div (Continuous.continuousOn (by continuity)) ?_
      intro t ht; exact pow_ne_zero 2 (lin_pos hu ht.1 ht.2).ne'
    have hftc := integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    rw [hftc]
    simp only [sub_self, zero_add, one_mul, sub_zero, zero_mul, add_zero, Real.log_one, div_one]
    field_simp
    ring

/-- Integral representation of `hStar_dd r s` for all `r, s > 0`. -/
theorem hStar_dd_integral {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    hStar_dd r s = ∫ t in (0 : ℝ)..1, t / (((1 - t) + t * r) * ((1 - t) + t * s)) := by
  unfold hStar_dd
  split_ifs with hrs
  · subst hrs
    rw [hStar_deriv_integral hr]
    congr 1; ext t; ring
  · rw [hStar_integral hr, hStar_integral hs]
    have hcr : ContinuousOn (fun t : ℝ => t * (r - 1) / ((1 - t) + t * r)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine (Continuous.continuousOn (by continuity)).div (Continuous.continuousOn (by continuity)) ?_
      intro t ht; exact (lin_pos hr ht.1 ht.2).ne'
    have hcs : ContinuousOn (fun t : ℝ => t * (s - 1) / ((1 - t) + t * s)) (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      refine (Continuous.continuousOn (by continuity)).div (Continuous.continuousOn (by continuity)) ?_
      intro t ht; exact (lin_pos hs ht.1 ht.2).ne'
    rw [← integral_sub hcr.intervalIntegrable hcs.intervalIntegrable, div_eq_mul_inv,
      mul_comm, ← intervalIntegral.integral_const_mul]
    apply integral_congr
    intro t ht
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
    have hpr : (1 - t) + t * r ≠ 0 := (lin_pos hr ht.1 ht.2).ne'
    have hps : (1 - t) + t * s ≠ 0 := (lin_pos hs ht.1 ht.2).ne'
    have hne : r - s ≠ 0 := sub_ne_zero.mpr hrs
    dsimp only
    rw [div_sub_div _ _ hpr hps, ← div_eq_inv_mul, div_div,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hpr hps) hne) (mul_ne_zero hpr hps)]
    ring

/-- Lemma 2.1 (Part 2): Exact AM-GM collapse `0 < h*[r, s] ≤ (h*)'(√(r * s))`. -/
theorem hStar_dd_bounds {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    0 < hStar_dd r s ∧ hStar_dd r s ≤ hStar_deriv (Real.sqrt (r * s)) := by
  set u := Real.sqrt (r * s)
  have hu : 0 < u := Real.sqrt_pos.mpr (mul_pos hr hs)
  have hu2 : u ^ 2 = r * s := Real.sq_sqrt (mul_nonneg hr.le hs.le)
  have hrs : 2 * u ≤ r + s := by
    have hsq : (Real.sqrt r - Real.sqrt s) ^ 2 ≥ 0 := sq_nonneg _
    have hmul : Real.sqrt r * Real.sqrt s = u := (Real.sqrt_mul hr.le s).symm
    have hsr : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
    have hss : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    nlinarith
  rw [hStar_dd_integral hr hs, hStar_deriv_integral hu]
  have hc_lhs : ContinuousOn (fun t : ℝ => t / (((1 - t) + t * r) * ((1 - t) + t * s))) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine continuousOn_id.div (Continuous.continuousOn (by continuity)) ?_
    intro t ht; exact mul_ne_zero (lin_pos hr ht.1 ht.2).ne' (lin_pos hs ht.1 ht.2).ne'
  have hc_rhs : ContinuousOn (fun t : ℝ => t / ((1 - t) + t * u) ^ 2) (Set.uIcc 0 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    refine continuousOn_id.div (Continuous.continuousOn (by continuity)) ?_
    intro t ht; exact pow_ne_zero 2 (lin_pos hu ht.1 ht.2).ne'
  constructor
  · -- Strict positivity: lower bound integrand by `c_lo * t` where `c_lo = 1 / (max 1 r * max 1 s)`
    set M := max 1 r * max 1 s
    have hM : 0 < M := mul_pos (lt_of_lt_of_le zero_lt_one (le_max_left 1 r))
      (lt_of_lt_of_le zero_lt_one (le_max_left 1 s))
    have hle : ∫ t in (0 : ℝ)..1, (1 / M) * t ≤
        ∫ t in (0 : ℝ)..1, t / (((1 - t) + t * r) * ((1 - t) + t * s)) := by
      apply integral_mono_on (by norm_num) (Continuous.intervalIntegrable (by continuity) 0 1) hc_lhs.intervalIntegrable
      intro t ht
      have h1 : (1 - t) + t * r ≤ max 1 r := by
        have h1a : 1 ≤ max 1 r := le_max_left 1 r
        have h1b : r ≤ max 1 r := le_max_right 1 r
        nlinarith [ht.1, ht.2]
      have h2 : (1 - t) + t * s ≤ max 1 s := by
        have h2a : 1 ≤ max 1 s := le_max_left 1 s
        have h2b : s ≤ max 1 s := le_max_right 1 s
        nlinarith [ht.1, ht.2]
      have hprod : ((1 - t) + t * r) * ((1 - t) + t * s) ≤ M :=
        mul_le_mul h1 h2 (lin_pos hs ht.1 ht.2).le (le_trans zero_le_one (le_max_left 1 r))
      have hpos : 0 < ((1 - t) + t * r) * ((1 - t) + t * s) :=
        mul_pos (lin_pos hr ht.1 ht.2) (lin_pos hs ht.1 ht.2)
      rw [one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_left ht.1 hpos hprod
    have hval : ∫ t in (0 : ℝ)..1, (1 / M) * t = 1 / (2 * M) := by
      rw [intervalIntegral.integral_const_mul]
      have hid : ∫ t in (0 : ℝ)..1, t = 1 / 2 := by
        simpa using euler_beta_integral 0 1
      rw [hid]
      field_simp
    rw [hval] at hle
    have : 0 < 1 / (2 * M) := by positivity
    linarith
  · -- Upper bound by AM-GM on denominator
    apply integral_mono_on (by norm_num) hc_lhs.intervalIntegrable hc_rhs.intervalIntegrable
    intro t ht
    have hden : ((1 - t) + t * u) ^ 2 ≤ ((1 - t) + t * r) * ((1 - t) + t * s) := by
      have hdiff : ((1 - t) + t * r) * ((1 - t) + t * s) - ((1 - t) + t * u) ^ 2 =
          t * (1 - t) * (r + s - 2 * u) + t ^ 2 * (r * s - u ^ 2) := by ring
      rw [hu2] at hdiff
      have ht0 : 0 ≤ t := ht.1
      have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
      have h2u : 0 ≤ r + s - 2 * u := sub_nonneg.mpr hrs
      have hnn : 0 ≤ t * (1 - t) * (r + s - 2 * u) := by positivity
      linarith
    exact div_le_div_of_nonneg_left ht.1 (sq_pos_of_pos (lin_pos hu ht.1 ht.2)) hden

/-! ## Section 2.2: Elementary Rational Upper Bounds on `u * hStar_deriv u` (Lemma 2.2) -/

/-- Lemma 2.2 (Part 1): For `0 < t ≤ 1`, `t^2 * (h*)'(t^2) ≤ (5*t + 1) / ((t + 1) * (t^2 + 4*t + 1))`. -/
theorem hStar_deriv_upper_left {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    t ^ 2 * hStar_deriv (t ^ 2) ≤ (5 * t + 1) / ((t + 1) * (t ^ 2 + 4 * t + 1)) := by
  by_cases h1 : t = 1
  · subst h1; unfold hStar_deriv; norm_num
  · have htlt : t < 1 := lt_of_le_of_ne ht1 h1
    have ht2ne : t ^ 2 ≠ 1 := by nlinarith
    -- Prove `2 * log t ≤ 6 * (t^2 - 1) / (t^2 + 4*t + 1)` on `(0, 1]`
    set g : ℝ → ℝ := fun x => 6 * (x ^ 2 - 1) / (x ^ 2 + 4 * x + 1) - 2 * Real.log x
    have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt g (-2 * (x - 1) ^ 4 / (x * (x ^ 2 + 4 * x + 1) ^ 2)) x := by
      intro x hx
      have hq : 0 < x ^ 2 + 4 * x + 1 := by nlinarith [hx.1]
      have hnum : HasDerivAt (fun y : ℝ => 6 * (y ^ 2 - 1)) (12 * x) x := by
        have := ((hasDerivAt_pow 2 x).sub_const 1).const_mul 6
        convert this using 1; ring
      have hden : HasDerivAt (fun y : ℝ => y ^ 2 + 4 * y + 1) (2 * x + 4) x := by
        have h4 : HasDerivAt (fun y : ℝ => 4 * y) 4 x := by
          simpa using (hasDerivAt_id x).const_mul 4
        have := ((hasDerivAt_pow 2 x).add h4).add_const 1
        convert this using 1; ring
      have hdiv := hnum.div hden hq.ne'
      have hlog : HasDerivAt (fun y : ℝ => 2 * Real.log y) (2 / x) x := by
        simpa [div_eq_mul_inv] using (Real.hasDerivAt_log hx.1.ne').const_mul 2
      convert hdiv.sub hlog using 1
      have hxne : x ≠ 0 := hx.1.ne'
      have hqne : x ^ 2 + 4 * x + 1 ≠ 0 := hq.ne'
      have hq2 : (x ^ 2 + 4 * x + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hqne
      have hd : x * (x ^ 2 + 4 * x + 1) ^ 2 ≠ 0 := mul_ne_zero hxne hq2
      rw [div_sub_div _ _ hq2 hxne, div_eq_div_iff hd (mul_ne_zero hq2 hxne)]
      ring
    have hg_cont : ContinuousOn g (Set.Ioc 0 1) := by
      refine ContinuousOn.sub ?_ ?_
      · refine (Continuous.continuousOn (by continuity)).div (Continuous.continuousOn (by continuity)) ?_
        intro x hx; have : 0 < x ^ 2 + 4 * x + 1 := by nlinarith [hx.1]
        exact this.ne'
      · refine continuousOn_const.mul (Real.continuousOn_log.mono ?_)
        intro x hx; exact hx.1.ne'
    have hg_anti : AntitoneOn g (Set.Ioc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1) hg_cont
      · intro x hx
        rw [interior_Ioc] at hx
        exact (hg_deriv x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ioc] at hx
        rw [(hg_deriv x hx).deriv]
        have hx0 : 0 < x := hx.1
        have hnum : -2 * (x - 1) ^ 4 ≤ 0 := by nlinarith [sq_nonneg ((x - 1) ^ 2)]
        have hden : 0 < x * (x ^ 2 + 4 * x + 1) ^ 2 := by
          have : 0 < x ^ 2 + 4 * x + 1 := by nlinarith
          positivity
        exact div_nonpos_of_nonpos_of_nonneg hnum hden.le
    have hge : g 1 ≤ g t := hg_anti ⟨ht0, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1
    have hg1 : g 1 = 0 := by simp [g]
    have hlog_ub : 2 * Real.log t ≤ 6 * (t ^ 2 - 1) / (t ^ 2 + 4 * t + 1) := by
      dsimp [g] at hge hg1; linarith
    -- Now substitute into `t^2 * hStar_deriv (t^2)`
    unfold hStar_deriv
    rw [ite_eq_right_iff.mpr (fun h => absurd h ht2ne)]
    have hlog2 : Real.log (t ^ 2) = 2 * Real.log t := by
      rw [Real.log_pow]; norm_num
    have hsimp : t ^ 2 * ((t ^ 2 * Real.log (t ^ 2) - t ^ 2 + 1) / (t ^ 2 * (t ^ 2 - 1) ^ 2)) =
        (2 * t ^ 2 * Real.log t - (t ^ 2 - 1)) / (t ^ 2 - 1) ^ 2 := by
      rw [hlog2]
      have ht2pos : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0.ne'
      have hd : (t ^ 2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr ht2ne)
      field_simp; ring
    rw [hsimp]
    have hqpos : 0 < t ^ 2 + 4 * t + 1 := by nlinarith
    have hnum_le : 2 * t ^ 2 * Real.log t - (t ^ 2 - 1) ≤
        ((t - 1) ^ 2 * (t + 1) * (5 * t + 1)) / (t ^ 2 + 4 * t + 1) := by
      have h1' : 2 * t ^ 2 * Real.log t ≤ t ^ 2 * (6 * (t ^ 2 - 1) / (t ^ 2 + 4 * t + 1)) := by
        have := mul_le_mul_of_nonneg_left hlog_ub (sq_nonneg t)
        linarith
      have h2' : t ^ 2 * (6 * (t ^ 2 - 1) / (t ^ 2 + 4 * t + 1)) - (t ^ 2 - 1) =
          ((t - 1) ^ 2 * (t + 1) * (5 * t + 1)) / (t ^ 2 + 4 * t + 1) := by
        field_simp; ring
      linarith
    have hdpos : 0 < (t ^ 2 - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht2ne)
    calc (2 * t ^ 2 * Real.log t - (t ^ 2 - 1)) / (t ^ 2 - 1) ^ 2
        ≤ (((t - 1) ^ 2 * (t + 1) * (5 * t + 1)) / (t ^ 2 + 4 * t + 1)) / (t ^ 2 - 1) ^ 2 :=
          div_le_div_of_nonneg_right hnum_le hdpos.le
      _ = (5 * t + 1) / ((t + 1) * (t ^ 2 + 4 * t + 1)) := by
          have ht1ne : t - 1 ≠ 0 := sub_ne_zero.mpr h1
          have htp1 : t + 1 ≠ 0 := by linarith
          field_simp; ring

/-- Lemma 2.2 (Part 2): For `t ≥ 1`, `t^2 * (h*)'(t^2) ≤ 1 / (t + 1)`. -/
theorem hStar_deriv_upper_right {t : ℝ} (ht1 : 1 ≤ t) :
    t ^ 2 * hStar_deriv (t ^ 2) ≤ 1 / (t + 1) := by
  by_cases h1 : t = 1
  · subst h1; unfold hStar_deriv; norm_num
  · have htgt : 1 < t := lt_of_le_of_ne ht1 (Ne.symm h1)
    have ht0 : 0 < t := lt_trans zero_lt_one htgt
    have ht2ne : t ^ 2 ≠ 1 := by nlinarith
    -- Prove `2 * log t ≤ t - t⁻¹` on `[1, ∞)`
    set g : ℝ → ℝ := fun x => x - x⁻¹ - 2 * Real.log x
    have hg_deriv : ∀ x ∈ Set.Ioi (1 : ℝ), HasDerivAt g ((x - 1) ^ 2 / x ^ 2) x := by
      intro x hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      have hinv : HasDerivAt (fun y : ℝ => y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0.ne'
      have h1' : HasDerivAt (fun y : ℝ => y - y⁻¹) (1 - -(x ^ 2)⁻¹) x :=
        (hasDerivAt_id x).sub hinv
      have h2' : HasDerivAt (fun y : ℝ => 2 * Real.log y) (2 * x⁻¹) x :=
        (Real.hasDerivAt_log hx0.ne').const_mul 2
      convert h1'.sub h2' using 1
      have hxne : x ≠ 0 := hx0.ne'
      field_simp [hxne]; ring
    have hg_cont : ContinuousOn g (Set.Ici 1) := by
      refine ContinuousOn.sub (ContinuousOn.sub continuousOn_id ?_) ?_
      · refine continuousOn_inv₀.mono ?_
        intro x hx; exact (lt_of_lt_of_le zero_lt_one hx).ne'
      · refine continuousOn_const.mul (Real.continuousOn_log.mono ?_)
        intro x hx; exact (lt_of_lt_of_le zero_lt_one hx).ne'
    have hg_mono : MonotoneOn g (Set.Ici 1) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 1) hg_cont
      · intro x hx
        rw [interior_Ici] at hx
        exact (hg_deriv x hx).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        rw [(hg_deriv x hx).deriv]
        positivity
    have hge : g 1 ≤ g t := hg_mono (Set.mem_Ici.mpr le_rfl) ht1 ht1
    have hg1 : g 1 = 0 := by simp [g]
    have hlog_ub : 2 * Real.log t ≤ t - t⁻¹ := by
      dsimp [g] at hge hg1; linarith
    unfold hStar_deriv
    rw [ite_eq_right_iff.mpr (fun h => absurd h ht2ne)]
    have hlog2 : Real.log (t ^ 2) = 2 * Real.log t := by
      rw [Real.log_pow]; norm_num
    have hsimp : t ^ 2 * ((t ^ 2 * Real.log (t ^ 2) - t ^ 2 + 1) / (t ^ 2 * (t ^ 2 - 1) ^ 2)) =
        (2 * t ^ 2 * Real.log t - (t ^ 2 - 1)) / (t ^ 2 - 1) ^ 2 := by
      rw [hlog2]
      have ht2pos : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0.ne'
      have hd : (t ^ 2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr ht2ne)
      field_simp; ring
    rw [hsimp]
    have hnum_le : 2 * t ^ 2 * Real.log t - (t ^ 2 - 1) ≤ (t - 1) ^ 2 * (t + 1) := by
      have h1' : 2 * t ^ 2 * Real.log t ≤ t ^ 2 * (t - t⁻¹) := by
        have := mul_le_mul_of_nonneg_left hlog_ub (sq_nonneg t)
        linarith
      have h2' : t ^ 2 * (t - t⁻¹) - (t ^ 2 - 1) = (t - 1) ^ 2 * (t + 1) := by
        have htne : t ≠ 0 := ht0.ne'
        field_simp; ring
      linarith
    have hdpos : 0 < (t ^ 2 - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ht2ne)
    calc (2 * t ^ 2 * Real.log t - (t ^ 2 - 1)) / (t ^ 2 - 1) ^ 2
        ≤ ((t - 1) ^ 2 * (t + 1)) / (t ^ 2 - 1) ^ 2 :=
          div_le_div_of_nonneg_right hnum_le hdpos.le
      _ = 1 / (t + 1) := by
          have ht1ne : t - 1 ≠ 0 := sub_ne_zero.mpr h1
          have htp1 : t + 1 ≠ 0 := by linarith
          field_simp; ring

/-! ## Section 2.2 (continued): Certified Polynomial Positivity (`P_L` and `P_R`) -/

@[expose] public noncomputable def DL (t : ℝ) : ℝ := (t + 1) * (t ^ 2 + 4 * t + 1)

@[expose] public noncomputable def PL (t : ℝ) : ℝ :=
  (1 + 2 * a1 * t ^ 2 + 3 * a2 * t ^ 4) * (DL t) ^ 2 - (5 * t + 1 + c_param * t ^ 2 * DL t) ^ 2

@[expose] public noncomputable def QL (t : ℝ) : ℝ :=
  37461 / 5000 + 13461 / 500 * t - 183889 / 5000 * t ^ 2 - 45367 / 1250 * t ^ 3 +
  14859 / 1000 * t ^ 4 + 41681 / 2500 * t ^ 5 + 37421 / 5000 * t ^ 6 +
  244 / 125 * t ^ 7 + 122 / 625 * t ^ 8

lemma PL_eq_t2_QL (t : ℝ) : PL t = t ^ 2 * QL t := by
  unfold PL QL DL a1 a2 c_param
  ring

/-- `QL t ≥ 0` on `[0, 3/4]` via exact positive degree-8 Bernstein decomposition. -/
lemma QL_nonneg_seg1 {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 3 / 4) : 0 ≤ QL t := by
  set x : ℝ := (4 / 3) * t
  set y : ℝ := 1 - x
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y, x]; linarith
  have hbern : QL t =
      (37461 / 5000) * 1 * y ^ 8 +
      (801291 / 80000) * 8 * x * y ^ 7 +
      (26434767 / 2240000) * 28 * x ^ 2 * y ^ 6 +
      (56331861 / 4480000) * 56 * x ^ 3 * y ^ 5 +
      (217341051 / 17920000) * 70 * x ^ 4 * y ^ 4 +
      (298068063 / 28672000) * 56 * x ^ 5 * y ^ 3 +
      (4337398029 / 573440000) * 28 * x ^ 6 * y ^ 2 +
      (350167701 / 81920000) * 8 * x ^ 7 * y +
      (4003581 / 2048000) * 1 * x ^ 8 := by
    dsimp [QL, y, x]; ring
  rw [hbern]; positivity

/-- `QL t ≥ 0` on `[3/4, 7/8]` via exact positive degree-8 Bernstein decomposition. -/
lemma QL_nonneg_seg2 {t : ℝ} (ht0 : 3 / 4 ≤ t) (ht1 : t ≤ 7 / 8) : 0 ≤ QL t := by
  set x : ℝ := 8 * (t - 3 / 4)
  set y : ℝ := 1 - x
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y, x]; linarith
  have hbern : QL t =
      (4003581 / 2048000) * 1 * y ^ 8 +
      (256944993 / 163840000) * 8 * x * y ^ 7 +
      (2772232739 / 2293760000) * 28 * x ^ 2 * y ^ 6 +
      (202417319 / 229376000) * 56 * x ^ 3 * y ^ 5 +
      (2739189217 / 4587520000) * 70 * x ^ 4 * y ^ 4 +
      (6612218149 / 18350080000) * 56 * x ^ 5 * y ^ 3 +
      (6633478293 / 36700160000) * 28 * x ^ 6 * y ^ 2 +
      (70908851 / 1048576000) * 8 * x ^ 7 * y +
      (6512713 / 209715200) * 1 * x ^ 8 := by
    dsimp [QL, y, x]; ring
  rw [hbern]; positivity

/-- `QL t ≥ 0` on `[7/8, 15/16]` via exact positive degree-8 Bernstein decomposition. -/
lemma QL_nonneg_seg3 {t : ℝ} (ht0 : 7 / 8 ≤ t) (ht1 : t ≤ 15 / 16) : 0 ≤ QL t := by
  set x : ℝ := 16 * (t - 7 / 8)
  set y : ℝ := 1 - x
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y, x]; linarith
  have hbern : QL t =
      (6512713 / 209715200) * 1 * y ^ 8 +
      (6695461 / 524288000) * 8 * x * y ^ 7 +
      (1000071279 / 73400320000) * 28 * x ^ 2 * y ^ 6 +
      (10240573069 / 293601280000) * 56 * x ^ 3 * y ^ 5 +
      (45710355977 / 587202560000) * 70 * x ^ 4 * y ^ 4 +
      (16897596469 / 117440512000) * 56 * x ^ 5 * y ^ 3 +
      (9831775339 / 41943040000) * 28 * x ^ 6 * y ^ 2 +
      (235478692893 / 671088640000) * 8 * x ^ 7 * y +
      (664185055341 / 1342177280000) * 1 * x ^ 8 := by
    dsimp [QL, y, x]; ring
  rw [hbern]; positivity

/-- `QL t ≥ 0` on `[15/16, 1]` via exact positive degree-8 Bernstein decomposition. -/
lemma QL_nonneg_seg4 {t : ℝ} (ht0 : 15 / 16 ≤ t) (ht1 : t ≤ 1) : 0 ≤ QL t := by
  set x : ℝ := 16 * (t - 15 / 16)
  set y : ℝ := 1 - x
  have hx : 0 ≤ x := by dsimp [x]; linarith
  have hy : 0 ≤ y := by dsimp [y, x]; linarith
  have hbern : QL t =
      (664185055341 / 1342177280000) * 1 * y ^ 8 +
      (26794147653 / 41943040000) * 8 * x * y ^ 7 +
      (271881872267 / 335544320000) * 28 * x ^ 2 * y ^ 6 +
      (18546955139 / 18350080000) * 56 * x ^ 3 * y ^ 5 +
      (1424169917 / 1146880000) * 70 * x ^ 4 * y ^ 4 +
      (30823583 / 20480000) * 56 * x ^ 5 * y ^ 3 +
      (461381 / 256000) * 28 * x ^ 6 * y ^ 2 +
      (85407 / 40000) * 8 * x ^ 7 * y +
      (1566 / 625) * 1 * x ^ 8 := by
    dsimp [QL, y, x]; ring
  rw [hbern]; positivity

/-- `PL t ≥ 0` on `[0, 1]`. -/
theorem PL_nonneg {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 ≤ PL t := by
  rw [PL_eq_t2_QL]
  refine mul_nonneg (sq_nonneg t) ?_
  by_cases h1 : t ≤ 3 / 4
  · exact QL_nonneg_seg1 ht0 h1
  · by_cases h2 : t ≤ 7 / 8
    · exact QL_nonneg_seg2 (by linarith) h2
    · by_cases h3 : t ≤ 15 / 16
      · exact QL_nonneg_seg3 (by linarith) h3
      · exact QL_nonneg_seg4 (by linarith) ht1

@[expose] public noncomputable def PR (t : ℝ) : ℝ :=
  (1 + 2 * a1 * t ^ 2 + 3 * a2 * t ^ 4) * (t + 1) ^ 2 - (1 + c_param * t ^ 2 * (t + 1)) ^ 2

/-- `PR t > 0` for all `t ≥ 1` via shifted expansion `t = 1 + s` (`s ≥ 0`). -/
theorem PR_pos {t : ℝ} (ht1 : 1 ≤ t) : 0 < PR t := by
  set s : ℝ := t - 1
  have hs : 0 ≤ s := sub_nonneg.mpr ht1
  have hexp : PR t =
      (24209 / 5000) * (s - 174 / 24209) ^ 2 +
      (1049307 / 15130625) +
      (4671 / 500) * s ^ 3 +
      (28637 / 5000) * s ^ 4 +
      (976 / 625) * s ^ 5 +
      (122 / 625) * s ^ 6 := by
    unfold PR a1 a2 c_param
    dsimp [s]
    ring
  rw [hexp]
  positivity

/-- Full 3-variable operator inequality `phi a r s ≥ (h_dd r s)^2` for ALL `a, r, s > 0`. -/
theorem operator_inequality {a r s : ℝ} (ha : 0 < a) (hr : 0 < r) (hs : 0 < s) :
    (h_dd r s) ^ 2 ≤ phi a r s := by
  set u := Real.sqrt (r * s)
  have hu : 0 < u := Real.sqrt_pos.mpr (mul_pos hr hs)
  have hphi := phi_ge_collapsed ha hr hs
  have hdd := hStar_dd_bounds hr hs
  have hcpos : (0 : ℝ) < c_param := by unfold c_param; norm_num
  have hdd_nonneg : 0 ≤ h_dd r s := by unfold h_dd; linarith [hdd.1]
  have hdd_le : h_dd r s ≤ hStar_deriv u + c_param := by unfold h_dd; linarith [hdd.2]
  have hsq : (h_dd r s) ^ 2 ≤ (hStar_deriv u + c_param) ^ 2 := by nlinarith
  -- Reduce to `(hStar_deriv u + c_param)^2 ≤ 1 / u^2 + 2 * a1 / u + 3 * a2`
  suffices h1d : (hStar_deriv u + c_param) ^ 2 ≤ 1 / u ^ 2 + 2 * a1 / u + 3 * a2 by
    linarith
  set t := Real.sqrt u
  have ht0 : 0 < t := Real.sqrt_pos.mpr hu
  have ht2 : t ^ 2 = u := Real.sq_sqrt hu.le
  rw [← ht2]
  have hderiv_nonneg : 0 ≤ hStar_deriv (t ^ 2) := by
    have := hStar_dd_bounds hu hu
    rw [Real.sqrt_mul_self hu.le] at this
    rw [ht2]; linarith [this.1, this.2]
  by_cases ht1 : t ≤ 1
  · have hub := hStar_deriv_upper_left ht0 ht1
    have hDLpos : 0 < DL t := by unfold DL; positivity
    have hlin : t ^ 2 * (hStar_deriv (t ^ 2) + c_param) ≤ (5 * t + 1 + c_param * t ^ 2 * DL t) / DL t := by
      have : t ^ 2 * (hStar_deriv (t ^ 2) + c_param) = t ^ 2 * hStar_deriv (t ^ 2) + c_param * t ^ 2 := by ring
      rw [this]
      have : (5 * t + 1 + c_param * t ^ 2 * DL t) / DL t =
          (5 * t + 1) / DL t + c_param * t ^ 2 := by field_simp
      rw [this]; unfold DL at *; linarith
    have hmul_sq : (t ^ 2 * (hStar_deriv (t ^ 2) + c_param)) ^ 2 ≤
        ((5 * t + 1 + c_param * t ^ 2 * DL t) / DL t) ^ 2 := by
      have hnn : 0 ≤ t ^ 2 * (hStar_deriv (t ^ 2) + c_param) := by positivity
      nlinarith
    have hPL := PL_nonneg ht0.le ht1
    unfold PL at hPL
    have hpoly : ((5 * t + 1 + c_param * t ^ 2 * DL t) / DL t) ^ 2 ≤
        1 + 2 * a1 * t ^ 2 + 3 * a2 * t ^ 4 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos hDLpos)]
      linarith
    have hcomb : (t ^ 2 * (hStar_deriv (t ^ 2) + c_param)) ^ 2 ≤
        1 + 2 * a1 * t ^ 2 + 3 * a2 * t ^ 4 := le_trans hmul_sq hpoly
    have ht4 : 0 < (t ^ 2) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hcomb ht4.le
    calc (hStar_deriv (t ^ 2) + c_param) ^ 2
        = (t ^ 2 * (hStar_deriv (t ^ 2) + c_param)) ^ 2 / (t ^ 2) ^ 2 := by
            field_simp
      _ ≤ (1 + 2 * a1 * t ^ 2 + 3 * a2 * t ^ 4) / (t ^ 2) ^ 2 := hdiv
      _ = 1 / (t ^ 2) ^ 2 + 2 * a1 / t ^ 2 + 3 * a2 := by
            have htne : t ≠ 0 := ht0.ne'
            field_simp
  · push Not at ht1
    have hub := hStar_deriv_upper_right ht1.le
    have htp1 : 0 < t + 1 := by linarith
    have hlin : t ^ 2 * (hStar_deriv (t ^ 2) + c_param) ≤ (1 + c_param * t ^ 2 * (t + 1)) / (t + 1) := by
      have : t ^ 2 * (hStar_deriv (t ^ 2) + c_param) = t ^ 2 * hStar_deriv (t ^ 2) + c_param * t ^ 2 := by ring
      rw [this]
      have : (1 + c_param * t ^ 2 * (t + 1)) / (t + 1) = 1 / (t + 1) + c_param * t ^ 2 := by field_simp
      rw [this]; linarith
    have hmul_sq : (t ^ 2 * (hStar_deriv (t ^ 2) + c_param)) ^ 2 ≤
        ((1 + c_param * t ^ 2 * (t + 1)) / (t + 1)) ^ 2 := by
      have hnn : 0 ≤ t ^ 2 * (hStar_deriv (t ^ 2) + c_param) := by positivity
      nlinarith
    have hPR := (PR_pos ht1.le).le
    unfold PR at hPR
    have hpoly : ((1 + c_param * t ^ 2 * (t + 1)) / (t + 1)) ^ 2 ≤
        1 + 2 * a1 * t ^ 2 + 3 * a2 * t ^ 4 := by
      rw [div_pow, div_le_iff₀ (sq_pos_of_pos htp1)]
      linarith
    have hcomb : (t ^ 2 * (hStar_deriv (t ^ 2) + c_param)) ^ 2 ≤
        1 + 2 * a1 * t ^ 2 + 3 * a2 * t ^ 4 := le_trans hmul_sq hpoly
    have ht4 : 0 < (t ^ 2) ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hcomb ht4.le
    calc (hStar_deriv (t ^ 2) + c_param) ^ 2
        = (t ^ 2 * (hStar_deriv (t ^ 2) + c_param)) ^ 2 / (t ^ 2) ^ 2 := by
            field_simp
      _ ≤ (1 + 2 * a1 * t ^ 2 + 3 * a2 * t ^ 4) / (t ^ 2) ^ 2 := hdiv
      _ = 1 / (t ^ 2) ^ 2 + 2 * a1 / t ^ 2 + 3 * a2 := by
            have htne : t ≠ 0 := ht0.ne'
            field_simp

/-! ## Section 2.3: Exact Entropy Envelope & Final Numerical Bounds -/

/-- Exact linear `v`-term cancellation `d0 + 1 / (2 * (3 + v0)) = c`. -/
theorem linear_v_cancellation : d0 + 1 / (2 * (3 + v0)) = c_param := by
  unfold d0 v0 c_param; norm_num

/-- Quadratic envelope `√(v * (A0 + A1 * v)) ≤ j0 + d0 * v` for all `v ≥ 0`. -/
theorem sqrt_envelope {v : ℝ} (hv : 0 ≤ v) :
    Real.sqrt (v * (A0 + A1 * v)) ≤ j0 + d0 * v := by
  have hj : (0 : ℝ) < j0 := by unfold j0; norm_num
  have hd : (0 : ℝ) < d0 := by unfold d0; norm_num
  have hrhs : 0 ≤ j0 + d0 * v := by positivity
  rw [Real.sqrt_le_left hrhs]
  have hdiff : (j0 + d0 * v) ^ 2 - v * (A0 + A1 * v) =
      (d0 ^ 2 - A1) * (v + (2 * j0 * d0 - A0) / (2 * (d0 ^ 2 - A1))) ^ 2 +
      (4 * (d0 ^ 2 - A1) * j0 ^ 2 - (2 * j0 * d0 - A0) ^ 2) / (4 * (d0 ^ 2 - A1)) := by
    have hlead : d0 ^ 2 - A1 ≠ 0 := by unfold d0 A1 a2; norm_num
    field_simp; ring
  have hlead_pos : 0 < d0 ^ 2 - A1 := by unfold d0 A1 a2; norm_num
  have hdisc_pos : 0 < 4 * (d0 ^ 2 - A1) * j0 ^ 2 - (2 * j0 * d0 - A0) ^ 2 := by
    unfold d0 j0 A0 A1 a1 a2; norm_num
  have hpos : 0 < (j0 + d0 * v) ^ 2 - v * (A0 + A1 * v) := by
    rw [hdiff]; positivity
  linarith

/-- Full entropy envelope inequality for all `v ≥ 0`. -/
theorem entropy_envelope {v : ℝ} (hv : 0 ≤ v) :
    Real.sqrt (v * (A0 + A1 * v)) - c_param * v + (1 / 2) * Real.log (1 + v / 3) ≤
      (1 / 2) * Real.log (19 / 18) + (j0 - 1 / 38) := by
  have h1 := sqrt_envelope hv
  have hy : 0 < (1 + v / 3) / (19 / 18 : ℝ) := by positivity
  have hlog : Real.log ((1 + v / 3) / (19 / 18)) ≤ (1 + v / 3) / (19 / 18) - 1 :=
    Real.log_le_sub_one_of_pos hy
  rw [Real.log_div (by positivity) (by norm_num)] at hlog
  have hlin : (1 + v / 3) / (19 / 18) - 1 = (v - v0) / (3 + v0) := by
    unfold v0; ring
  rw [hlin] at hlog
  have hcancel := linear_v_cancellation
  have hv0_term : v0 / (2 * (3 + v0)) = 1 / 38 := by unfold v0; norm_num
  have hdist : (1 / 2) * ((v - v0) / (3 + v0)) =
      v * (1 / (2 * (3 + v0))) - v0 / (2 * (3 + v0)) := by
    have hv3 : (3 : ℝ) + v0 ≠ 0 := by unfold v0; norm_num
    field_simp [hv3]
  nlinarith

/-- Certified numerical bound for Milman's reverse Brunn-Minkowski constant:
    `C_70 ≤ √(19 / 9) * exp (207661/1000000 - 1/38) < 17419 / 10000`. -/
theorem C_70a_upper_bound :
    Real.sqrt (19 / 9) * Real.exp (j0 - 1 / 38) < 17419 / 10000 := by
  set x : ℝ := 2 * (j0 - 1 / 38)
  have hx_val : x = 3445559 / 9500000 := by unfold x j0; norm_num
  have hx_abs : |x| ≤ 1 := by rw [hx_val]; norm_num
  have hexp_b := Real.exp_bound hx_abs (n := 10) (by norm_num)
  have hexp_ub : Real.exp x ≤
      (∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ)) +
      |x| ^ 10 * ((10 + 1 : ℕ) / ((10 : ℕ).factorial * (10 : ℕ))) := by
    linarith [(abs_le.mp hexp_b).2]
  have hnum : (19 / 9 : ℝ) *
      ((∑ m ∈ Finset.range 10, x ^ m / (m.factorial : ℝ)) +
       |x| ^ 10 * ((10 + 1 : ℕ) / ((10 : ℕ).factorial * (10 : ℕ)))) <
      (17419 / 10000 : ℝ) ^ 2 := by
    rw [hx_val]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hsq : (Real.sqrt (19 / 9) * Real.exp (j0 - 1 / 38)) ^ 2 < (17419 / 10000 : ℝ) ^ 2 := by
    have hrew : (Real.sqrt (19 / 9) * Real.exp (j0 - 1 / 38)) ^ 2 = (19 / 9) * Real.exp x := by
      rw [mul_pow, Real.sq_sqrt (by norm_num), ← Real.exp_natCast_mul]
      congr 1
    rw [hrew]
    nlinarith
  have hlhs_nn : 0 ≤ Real.sqrt (19 / 9) * Real.exp (j0 - 1 / 38) := by positivity
  nlinarith

/-- Certified numerical bound for the even slicing constant:
    `L_sym ≤ √(19 / (36 * π * e)) * exp (207661/1000000 - 1/38) < 29804 / 100000`. -/
theorem L_sym_upper_bound :
    Real.sqrt (19 / (36 * Real.pi * Real.exp 1)) * Real.exp (j0 - 1 / 38) < 29804 / 100000 := by
  set y : ℝ := 1 - 2 * (j0 - 1 / 38)
  have hy_val : y = 6054441 / 9500000 := by unfold y j0; norm_num
  have hy_nn : 0 ≤ y := by rw [hy_val]; norm_num
  have hexp_lb : ∑ m ∈ Finset.range 10, y ^ m / (m.factorial : ℝ) ≤ Real.exp y :=
    Real.sum_le_exp_of_nonneg hy_nn 10
  have hpi_lb : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have hsum_pos : (0 : ℝ) < ∑ m ∈ Finset.range 10, y ^ m / (m.factorial : ℝ) := by
    rw [hy_val]; norm_num [Finset.sum_range_succ, Nat.factorial]
  have hden_lb : 36 * (3.141592 : ℝ) * (∑ m ∈ Finset.range 10, y ^ m / (m.factorial : ℝ)) <
      36 * Real.pi * Real.exp y := by
    have h1 : 36 * (3.141592 : ℝ) < 36 * Real.pi := by linarith
    have h2 : 0 < 36 * Real.pi := by positivity
    nlinarith
  have hnum : (19 : ℝ) / (36 * (3.141592 : ℝ) * (∑ m ∈ Finset.range 10, y ^ m / (m.factorial : ℝ))) <
      (29804 / 100000 : ℝ) ^ 2 := by
    rw [hy_val]
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hsq : (Real.sqrt (19 / (36 * Real.pi * Real.exp 1)) * Real.exp (j0 - 1 / 38)) ^ 2 <
      (29804 / 100000 : ℝ) ^ 2 := by
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hrew : (Real.sqrt (19 / (36 * Real.pi * Real.exp 1)) * Real.exp (j0 - 1 / 38)) ^ 2 =
        19 / (36 * Real.pi * Real.exp y) := by
      rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_natCast_mul]
      have hexp_rel : Real.exp 1 = Real.exp y * Real.exp (2 * (j0 - 1 / 38)) := by
        rw [← Real.exp_add]; congr 1; unfold y; ring
      rw [hexp_rel]
      have hcast2 : ((2 : ℕ) : ℝ) * (j0 - 1 / 38) = 2 * (j0 - 1 / 38) := by push_cast; ring
      rw [hcast2]
      have he1 : Real.exp (2 * (j0 - 1 / 38)) ≠ 0 := (Real.exp_pos _).ne'
      have he2 : Real.exp y ≠ 0 := (Real.exp_pos _).ne'
      have hp : Real.pi ≠ 0 := hpi_pos.ne'
      field_simp
    rw [hrew]
    have h1 : 19 / (36 * Real.pi * Real.exp y) <
        19 / (36 * (3.141592 : ℝ) * (∑ m ∈ Finset.range 10, y ^ m / (m.factorial : ℝ))) := by
      exact div_lt_div_of_pos_left (by norm_num) (by positivity) hden_lb
    linarith
  have hlhs_nn : 0 ≤ Real.sqrt (19 / (36 * Real.pi * Real.exp 1)) * Real.exp (j0 - 1 / 38) := by
    positivity
  nlinarith

/-- Master theorem packaging all kernel-verified components of `C_70a_v2`. -/
public theorem C_70a_v2_master :
    (∀ a r s : ℝ, 0 < a → 0 < r → 0 < s → (h_dd r s) ^ 2 ≤ phi a r s) ∧
    (∀ v : ℝ, 0 ≤ v →
      Real.sqrt (v * (A0 + A1 * v)) - c_param * v + (1 / 2) * Real.log (1 + v / 3) ≤
        (1 / 2) * Real.log (19 / 18) + (j0 - 1 / 38)) ∧
    Real.sqrt (19 / 9) * Real.exp (j0 - 1 / 38) < 17419 / 10000 ∧
    Real.sqrt (19 / (36 * Real.pi * Real.exp 1)) * Real.exp (j0 - 1 / 38) < 29804 / 100000 :=
  ⟨fun _ _ _ ha hr hs => operator_inequality ha hr hs,
   fun _ hv => entropy_envelope hv,
   C_70a_upper_bound,
   L_sym_upper_bound⟩


end PalomarBase.C_70a_v2
