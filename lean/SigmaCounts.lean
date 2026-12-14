module

public import SigmaDigits
public import Mathlib.Data.Nat.ModEq

/-! Exact counts of solvable residues for the three affine rising-factorial factors. -/

@[expose] public section

namespace CdtDeficiency

open scoped BigOperators

def hitMass (P r n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if j % P = r then 1 else 0

theorem hitMass_closed (P r n : ℕ) (hP : 0 < P) (hr : r < P) :
    hitMass P r n = n / P + if r < n % P then 1 else 0 := by
  induction n with
  | zero => simp [hitMass]
  | succ n ih =>
    have ht : n % P < P := Nat.mod_lt n hP
    have he : n + 1 = ((n % P) + 1) + P * (n / P) := by
      have he := Nat.mod_add_div n P
      omega
    have hmod : (n + 1) % P = (n % P + 1) % P := by
      rw [he, Nat.add_mul_mod_self_left]
    change hitMass P r (n + 1) = (n + 1) / P +
      if r < (n + 1) % P then 1 else 0
    have hrec : hitMass P r (n + 1) = hitMass P r n +
        (if n % P = r then 1 else 0) :=
      Finset.sum_range_succ (fun j : ℕ => if j % P = r then (1 : ℕ) else 0) n
    rw [hrec, ih]
    by_cases hw : n % P + 1 = P
    · have hm0 : (n + 1) % P = 0 := by rw [hmod, hw, Nat.mod_self]
      have hd := Nat.succ_div_of_mod_eq_zero hm0
      rw [hd, hm0, if_neg (Nat.not_lt_zero _)]
      by_cases hh : n % P = r
      · have hn : ¬ r < n % P := by omega
        rw [if_pos hh, if_neg hn]
      · have hh' : r < n % P := by omega
        rw [if_neg hh, if_pos hh']
    · have hm1 : (n + 1) % P = n % P + 1 := by
        rw [hmod, Nat.mod_eq_of_lt (by omega)]
      have hnz : (n + 1) % P ≠ 0 := by omega
      have hd := Nat.succ_div_of_mod_ne_zero hnz
      rw [hd, hm1]
      by_cases hh : r < n % P
      · have hn : ¬ n % P = r := by omega
        have hn' : r < n % P + 1 := by omega
        rw [if_neg hn, if_pos hh, if_pos hn']
      · by_cases heq : n % P = r
        · have hn' : r < n % P + 1 := by omega
          rw [if_pos heq, if_neg hh, if_pos hn']
        · have hn' : ¬ r < n % P + 1 := by omega
          rw [if_neg heq, if_neg hh, if_neg hn']

theorem affine_residue {P c A r j : ℕ} (hcop : Nat.gcd P c = 1)
    (hroot : P ∣ c * r + A) : P ∣ c * j + A ↔ j ≡ r [MOD P] := by
  have hz := hroot.modEq_zero_nat
  constructor
  · intro h
    have he := h.modEq_zero_nat.trans hz.symm
    exact Nat.ModEq.cancel_left_of_coprime hcop (he.add_right_cancel' A)
  · intro h
    exact Nat.modEq_zero_iff_dvd.mp (((h.mul_left c).add_right A).trans hz)

def linearHits (P c A n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, if P ∣ c * j + A then 1 else 0

theorem linearHits_closed {P c A r : ℕ} (n : ℕ) (hP : 0 < P) (hr : r < P)
    (hcop : Nat.gcd P c = 1) (hroot : P ∣ c * r + A) :
    linearHits P c A n = n / P + if r < n % P then 1 else 0 := by
  calc
    linearHits P c A n = hitMass P r n := by
      unfold linearHits hitMass
      apply Finset.sum_congr rfl
      intro j _
      have h := affine_residue (j := j) hcop hroot
      change (P ∣ c * j + A) ↔ j % P = r % P at h
      rw [Nat.mod_eq_of_lt hr] at h
      by_cases hD : P ∣ c * j + A
      · rw [if_pos hD, if_pos (h.mp hD)]
      · rw [if_neg hD, if_neg (fun e => hD (h.mpr e))]
    _ = _ := hitMass_closed P r n hP hr

theorem radix_gcd (m l : ℕ) : Nat.gcd (radix m ^ l) 42 = 1 := by
  change Nat.Coprime (radix m ^ l) 42
  rw [power_eq, Nat.add_comm (42 * mass m l) 1]
  exact (Nat.coprime_add_mul_left_left 1 42 (mass m l)).mpr (by decide)

theorem factorialHits (P n : ℕ) (hP : 0 < P) : linearHits P 1 1 n = n / P := by
  have hr : P - 1 < P := by omega
  have hroot : P ∣ 1 * (P - 1) + 1 := by
    rw [one_mul, Nat.sub_add_cancel (by omega : 1 ≤ P)]
  have hn : ¬ P - 1 < n % P := by
    have h := Nat.mod_lt n hP
    omega
  rw [linearHits_closed n hP hr (by simp) hroot, if_neg hn, add_zero]

def divBalance (P n : ℕ) : ℤ :=
  (linearHits P 42 6 n : ℤ) + (linearHits P 42 20 n : ℤ) -
    (linearHits P 42 47 n : ℤ) - (linearHits P 1 1 n : ℤ)

theorem castHit (n P r : ℕ) :
    ((if r < n % P then (1 : ℕ) else 0 : ℕ) : ℤ) = hit n P r := by
  unfold hit
  by_cases h : r < n % P
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

theorem divBalance_eq (m : ℕ) (hm : 0 < m) (L l : ℕ) (hl : 0 < l) :
    divBalance (radix m ^ l) (witness m L) = level m L l := by
  let P := radix m ^ l
  have hP : 0 < P := by dsimp [P]; rw [power_eq]; omega
  have h := root_equations m hm hl
  have hc := root_caps m (l := l)
  have hg := radix_gcd m l
  have hA : P ∣ 42 * rootA m l + 6 := ⟨6, h.1⟩
  have hB : P ∣ 42 * rootB m l + 20 := ⟨20, h.2.1⟩
  have hC : P ∣ 42 * rootC m l + 47 := ⟨5, h.2.2⟩
  unfold divBalance
  rw [linearHits_closed _ hP hc.1 hg hA, linearHits_closed _ hP hc.2.1 hg hB,
    linearHits_closed _ hP hc.2.2 hg hC, factorialHits _ _ hP]
  simp only [Int.natCast_add, castHit]
  dsimp only [P]
  unfold level
  omega

theorem sum_divBalance (m : ℕ) (hm : 0 < m) (L K : ℕ) :
    (∑ i ∈ Finset.range K, divBalance (radix m ^ (i + 1)) (witness m L)) =
      -(↑(min K L) : ℤ) := by
  calc
    _ = ∑ i ∈ Finset.range K, level m L (i + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      exact divBalance_eq m hm L (i + 1) (Nat.succ_pos i)
    _ = _ := sum_levels m hm L K

end CdtDeficiency
