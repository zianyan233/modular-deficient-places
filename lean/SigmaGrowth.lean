module

public import SigmaArithmetic

/-! All-index logarithmic lower bound on the rational hypergeometric valuations.
    The strict integer-power input keeps the analytic radius argument separate. -/

@[expose] public section

namespace CdtDeficiency

open scoped BigOperators

theorem hit_bounds (n P r : ℕ) : 0 ≤ hit n P r ∧ hit n P r ≤ 1 := by
  unfold hit
  split
  · omega
  · omega

theorem divBalance_eq_hits (m : ℕ) (hm : 0 < m) (n l : ℕ) (hl : 0 < l) :
    divBalance (radix m ^ l) n =
      hit n (radix m ^ l) (rootA m l) + hit n (radix m ^ l) (rootB m l) -
        hit n (radix m ^ l) (rootC m l) := by
  let P := radix m ^ l
  have hP : 0 < P := by
    dsimp [P]
    rw [power_eq]
    omega
  have h := root_equations m hm hl
  have hc := root_caps m (l := l)
  have hg := radix_gcd m l
  have hA : P ∣ 42 * rootA m l + 6 := ⟨6, h.1⟩
  have hB : P ∣ 42 * rootB m l + 20 := ⟨20, h.2.1⟩
  have hC : P ∣ 42 * rootC m l + 47 := ⟨5, h.2.2⟩
  unfold divBalance
  rw [linearHits_closed n hP hc.1 hg hA, linearHits_closed n hP hc.2.1 hg hB,
    linearHits_closed n hP hc.2.2 hg hC, factorialHits P n hP]
  simp only [Nat.cast_add, castHit]
  dsimp only [P]
  omega

theorem divBalance_ge_neg_one (m : ℕ) (hm : 0 < m) (n l : ℕ) (hl : 0 < l) :
    -1 ≤ divBalance (radix m ^ l) n := by
  rw [divBalance_eq_hits m hm n l hl]
  have ha := (hit_bounds n (radix m ^ l) (rootA m l)).1
  have hb := (hit_bounds n (radix m ^ l) (rootB m l)).1
  have hc := (hit_bounds n (radix m ^ l) (rootC m l)).2
  omega

theorem sum_divBalance_ge (m : ℕ) (hm : 0 < m) (n K : ℕ) :
    -(K : ℤ) ≤ ∑ i ∈ Finset.range K, divBalance (radix m ^ (i + 1)) n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ]
    have hk := divBalance_ge_neg_one m hm n (K + 1) (Nat.succ_pos K)
    omega

/-- If the next prime power exceeds every factor in the recurrence, the valuation
    of the arbitrary coefficient is bounded below by minus the retained levels. -/
theorem coefficient_valuation_ge_of_pow (m : ℕ) (hm : 0 < m)
    [Fact (radix m).Prime] (n K : ℕ) (hlarge : 42 * n + 47 < radix m ^ (K + 1)) :
    -(K : ℤ) ≤ padicValRat (radix m) (coefficient n) := by
  let p := radix m
  have hp42 : 42 < p := by
    unfold p radix
    omega
  have h42 : ¬ p ∣ 42 := by
    intro h
    have hh := Nat.le_of_dvd (by decide : 0 < (42 : ℕ)) h
    omega
  change 42 * n + 47 < p ^ (K + 1) at hlarge
  have bound {c A j : ℕ} (hc : c ≤ 42) (hA : A ≤ 47) (hApos : 0 < A)
      (hj : j < n) : padicValNat p (c * j + A) ≤ K := by
    have hpos : 0 < c * j + A := by omega
    have hmul : c * j ≤ 42 * n := Nat.mul_le_mul hc hj.le
    by_contra hnot
    have hk : K + 1 ≤ padicValNat p (c * j + A) := by omega
    have hdvd := (padicValNat_dvd_iff_le (p := p) (n := K + 1) hpos.ne').2 hk
    have hle := Nat.le_of_dvd hpos hdvd
    omega
  have hA : ∀ j < n, padicValNat p (42 * j + 6) ≤ K :=
    fun _ hj => bound (by decide) (by decide) (by decide) hj
  have hB : ∀ j < n, padicValNat p (42 * j + 20) ≤ K :=
    fun _ hj => bound (by decide) (by decide) (by decide) hj
  have hC : ∀ j < n, padicValNat p (42 * j + 47) ≤ K :=
    fun _ hj => bound (by decide) (by decide) (by decide) hj
  have hD : ∀ j < n, padicValNat p (1 * j + 1) ≤ K :=
    fun _ hj => bound (by decide) (by decide) (by decide) hj
  change -(K : ℤ) ≤ padicValRat p (coefficient n)
  rw [coefficient_valuation_sum p h42,
    valuationSum_as_counts p 42 6 n K (by decide) hA,
    valuationSum_as_counts p 42 20 n K (by decide) hB,
    valuationSum_as_counts p 42 47 n K (by decide) hC,
    valuationSum_as_counts p 1 1 n K (by decide) hD]
  have hs := sum_divBalance_ge m hm n K
  unfold divBalance at hs
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hs
  exact hs

end CdtDeficiency
