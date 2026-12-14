module

public import SigmaCounts
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Actual rational hypergeometric coefficient valuations, not just digit scores.
    Holomorphic modular realization and the Sym^7 transport are separate paper arguments. -/

@[expose] public section

namespace CdtDeficiency

open scoped BigOperators

def numerator (j : ℕ) : ℕ := (42 * j + 6) * (42 * j + 20)
def denominator (j : ℕ) : ℕ := 42 * ((42 * j + 47) * (j + 1))

def coefficientRatio (j : ℕ) : ℚ := (numerator j : ℚ) / (denominator j : ℚ)

/-- The normalized coefficients of ₂F₁(6/42,20/42;47/42;z), via the coefficient recurrence. -/
def coefficient : ℕ → ℚ
  | 0 => 1
  | n + 1 => coefficient n * coefficientRatio n

theorem numerator_ne (j : ℕ) : numerator j ≠ 0 := by
  unfold numerator
  exact mul_ne_zero (by omega) (by omega)

theorem denominator_ne (j : ℕ) : denominator j ≠ 0 := by
  unfold denominator
  exact mul_ne_zero (by decide) (mul_ne_zero (by omega) (by omega))

theorem ratio_ne (j : ℕ) : coefficientRatio j ≠ 0 := by
  unfold coefficientRatio
  exact div_ne_zero (by exact_mod_cast numerator_ne j) (by exact_mod_cast denominator_ne j)

theorem coefficient_ne (n : ℕ) : coefficient n ≠ 0 := by
  induction n with
  | zero => exact one_ne_zero
  | succ n ih => exact mul_ne_zero ih (ratio_ne n)

def valuationSum (p c A n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n, (padicValNat p (c * j + A) : ℤ)

theorem ratio_valuation (p : ℕ) [Fact p.Prime] (h42 : ¬ p ∣ 42) (j : ℕ) :
    padicValRat p (coefficientRatio j) =
      (padicValNat p (42 * j + 6) : ℤ) + (padicValNat p (42 * j + 20) : ℤ) -
        (padicValNat p (42 * j + 47) : ℤ) - (padicValNat p (j + 1) : ℤ) := by
  have hnum : (numerator j : ℚ) ≠ 0 := by exact_mod_cast numerator_ne j
  have hden : (denominator j : ℚ) ≠ 0 := by exact_mod_cast denominator_ne j
  have hA : 42 * j + 6 ≠ 0 := by omega
  have hB : 42 * j + 20 ≠ 0 := by omega
  have hC : 42 * j + 47 ≠ 0 := by omega
  have hD : j + 1 ≠ 0 := by omega
  unfold coefficientRatio
  rw [padicValRat.div hnum hden]
  simp only [padicValRat.of_nat]
  unfold numerator denominator
  rw [padicValNat.mul hA hB, padicValNat.mul (by decide : (42 : ℕ) ≠ 0) (mul_ne_zero hC hD),
    padicValNat.mul hC hD, padicValNat.eq_zero_of_not_dvd h42]
  simp only [zero_add, Nat.cast_add]
  omega

theorem coefficient_valuation_sum (p : ℕ) [Fact p.Prime] (h42 : ¬ p ∣ 42) (n : ℕ) :
    padicValRat p (coefficient n) =
      valuationSum p 42 6 n + valuationSum p 42 20 n -
        valuationSum p 42 47 n - valuationSum p 1 1 n := by
  induction n with
  | zero => simp [coefficient, valuationSum]
  | succ n ih =>
    change padicValRat p (coefficient n * coefficientRatio n) = _
    rw [padicValRat.mul (coefficient_ne n) (ratio_ne n), ih, ratio_valuation p h42]
    simp only [valuationSum, Finset.sum_range_succ, one_mul]
    omega

theorem valuation_as_power_hits (p : ℕ) [Fact p.Prime] {A : ℕ}
    (hA : A ≠ 0) {K : ℕ} (hK : padicValNat p A ≤ K) :
    (padicValNat p A : ℤ) = ∑ i ∈ Finset.range K,
      if p ^ (i + 1) ∣ A then 1 else 0 := by
  have hs : (Finset.range K).filter (fun i => i + 1 ≤ padicValNat p A) =
      Finset.range (padicValNat p A) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc
    (padicValNat p A : ℤ) = ∑ _i ∈ Finset.range (padicValNat p A), (1 : ℤ) := by simp
    _ = ∑ _i ∈ (Finset.range K).filter (fun i => i + 1 ≤ padicValNat p A), (1 : ℤ) := by
      rw [hs]
    _ = ∑ i ∈ Finset.range K, (if i + 1 ≤ padicValNat p A then (1 : ℤ) else 0) :=
      Finset.sum_filter (fun i => i + 1 ≤ padicValNat p A) (fun _ => (1 : ℤ))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      have h := padicValNat_dvd_iff_le (p := p) (n := i + 1) hA
      by_cases hD : p ^ (i + 1) ∣ A
      · rw [if_pos (h.mp hD), if_pos hD]
      · rw [if_neg (fun e => hD (h.mpr e)), if_neg hD]

theorem valuationSum_as_counts (p : ℕ) [Fact p.Prime] (c A n K : ℕ)
    (hA : 0 < A) (bounds : ∀ j < n, padicValNat p (c * j + A) ≤ K) :
    valuationSum p c A n =
      ∑ i ∈ Finset.range K, (linearHits (p ^ (i + 1)) c A n : ℤ) := by
  calc
    valuationSum p c A n =
        ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range K,
          if p ^ (i + 1) ∣ c * j + A then (1 : ℤ) else 0 := by
      unfold valuationSum
      apply Finset.sum_congr rfl
      intro j hj
      exact valuation_as_power_hits p (by omega) (bounds j (Finset.mem_range.mp hj))
    _ = ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range n,
          if p ^ (i + 1) ∣ c * j + A then (1 : ℤ) else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      unfold linearHits
      rw [Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : p ^ (i + 1) ∣ c * j + A
      · simp only [if_pos h, Nat.cast_one]
      · simp only [if_neg h, Nat.cast_zero]

/-- Actual valuation of the designated rational coefficient at every witness index.
    The output tends to -∞ as the length L increases. -/
theorem coefficient_witness_valuation (m : ℕ) (hm : 0 < m)
    [hp : Fact (radix m).Prime] (L : ℕ) :
    padicValRat (radix m) (coefficient (witness m L)) = -(L : ℤ) := by
  let p := radix m
  let n := witness m L
  let K := 42 * n + 47 + L
  have hp42 : 42 < p := by
    unfold p radix
    omega
  have h42 : ¬ p ∣ 42 := by
    intro h
    have hh := Nat.le_of_dvd (by decide : 0 < (42 : ℕ)) h
    omega
  have hLK : L ≤ K := by unfold K; omega
  have bound {c A j : ℕ} (hc : c ≤ 42) (hA : A ≤ 47) (hj : j < n) :
      padicValNat p (c * j + A) ≤ K := by
    have h := (padicValNat_le_nat_log (p := p) (c * j + A)).trans
      (Nat.log_le_self p (c * j + A))
    have hmul : c * j ≤ 42 * n := Nat.mul_le_mul hc hj.le
    unfold K
    omega
  have hA : ∀ j < n, padicValNat p (42 * j + 6) ≤ K :=
    fun _ hj => bound (by decide) (by decide) hj
  have hB : ∀ j < n, padicValNat p (42 * j + 20) ≤ K :=
    fun _ hj => bound (by decide) (by decide) hj
  have hC : ∀ j < n, padicValNat p (42 * j + 47) ≤ K :=
    fun _ hj => bound (by decide) (by decide) hj
  have hD : ∀ j < n, padicValNat p (1 * j + 1) ≤ K :=
    fun _ hj => bound (by decide) (by decide) hj
  change padicValRat p (coefficient n) = _
  rw [coefficient_valuation_sum p h42,
    valuationSum_as_counts p 42 6 n K (by decide) hA,
    valuationSum_as_counts p 42 20 n K (by decide) hB,
    valuationSum_as_counts p 42 47 n K (by decide) hC,
    valuationSum_as_counts p 1 1 n K (by decide) hD]
  have hsum := sum_divBalance m hm L K
  rw [Nat.min_eq_right hLK] at hsum
  unfold divBalance at hsum
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  exact hsum

end CdtDeficiency
