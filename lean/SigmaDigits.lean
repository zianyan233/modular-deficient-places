module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Order.Monotone.Basic

/-! A repeated base-p digit witnessing a strict denominator-only hit at each level. -/

@[expose] public section

namespace CdtDeficiency

open scoped BigOperators

def radix (m : ℕ) : ℕ := 42 * m + 1

def mass (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => m + radix m * mass m n

def witness (m n : ℕ) : ℕ := 5 * mass m n

def rootA (m l : ℕ) : ℕ := 6 * mass m l
def rootB (m l : ℕ) : ℕ := 20 * mass m l
def rootC (m l : ℕ) : ℕ := 5 * mass m l - 1

theorem power_eq (m l : ℕ) : radix m ^ l = 42 * mass m l + 1 := by
  induction l with
  | zero => simp [mass]
  | succ l ih =>
    change radix m ^ (l + 1) = 42 * (m + radix m * mass m l) + 1
    rw [pow_succ', ih, Nat.mul_add (radix m) (42 * mass m l) 1, Nat.mul_one,
      Nat.mul_add 42 m (radix m * mass m l)]
    have he : radix m * (42 * mass m l) = 42 * (radix m * mass m l) := by ac_rfl
    rw [he]
    change 42 * (radix m * mass m l) + (42 * m + 1) =
      42 * m + 42 * (radix m * mass m l) + 1
    omega

theorem mass_add (m s t : ℕ) :
    mass m (s + t) = mass m s + radix m ^ s * mass m t := by
  induction s with
  | zero => simp [mass]
  | succ s ih =>
    have hs : s.succ + t = (s + t).succ := Nat.succ_add s t
    rw [hs]
    change m + radix m * mass m (s + t) =
      (m + radix m * mass m s) + radix m ^ (s + 1) * mass m t
    rw [ih, pow_succ', Nat.mul_add]
    ac_rfl

theorem mass_strict (m : ℕ) (hm : 0 < m) : StrictMono (mass m) := by
  apply strictMono_nat_of_lt_succ
  intro l
  have hp : 1 ≤ radix m := by unfold radix; omega
  have hb := Nat.mul_le_mul_right (mass m l) hp
  rw [one_mul] at hb
  change mass m l < m + radix m * mass m l
  omega

theorem mass_pos (m : ℕ) (hm : 0 < m) {l : ℕ} (hl : 0 < l) : 0 < mass m l := by
  have h := mass_strict m hm hl
  change 0 < mass m l at h
  exact h

theorem witness_lt (m l : ℕ) : witness m l < radix m ^ l := by
  rw [power_eq]
  unfold witness
  omega

theorem witness_mod_le (m L l : ℕ) (hl : l ≤ L) :
    witness m L % radix m ^ l = witness m l := by
  have hs := mass_add m l (L - l)
  rw [Nat.add_sub_of_le hl] at hs
  have he : witness m L = witness m l + radix m ^ l * witness m (L - l) := by
    unfold witness
    rw [hs, Nat.mul_add]
    ac_rfl
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (witness_lt m l)]

theorem witness_mod_gt (m : ℕ) (hm : 0 < m) {L l : ℕ} (hl : L < l) :
    witness m L % radix m ^ l = witness m L := by
  apply Nat.mod_eq_of_lt
  rw [power_eq]
  have hs := mass_strict m hm hl
  unfold witness
  omega

theorem root_equations (m : ℕ) (hm : 0 < m) {l : ℕ} (hl : 0 < l) :
    42 * rootA m l + 6 = radix m ^ l * 6 ∧
    42 * rootB m l + 20 = radix m ^ l * 20 ∧
    42 * rootC m l + 47 = radix m ^ l * 5 := by
  have hs := mass_pos m hm hl
  rw [power_eq]
  unfold rootA rootB rootC
  omega

theorem root_caps (m : ℕ) {l : ℕ} :
    rootA m l < radix m ^ l ∧ rootB m l < radix m ^ l ∧ rootC m l < radix m ^ l := by
  rw [power_eq]
  unfold rootA rootB rootC
  omega

/-- For j from 0 through n-1, the excess over n / modulus of hits of the given residue. -/
def hit (n modulus residue : ℕ) : ℤ := if residue < n % modulus then 1 else 0

def level (m L l : ℕ) : ℤ :=
  hit (witness m L) (radix m ^ l) (rootA m l) +
  hit (witness m L) (radix m ^ l) (rootB m l) -
  hit (witness m L) (radix m ^ l) (rootC m l)

theorem level_eq (m : ℕ) (hm : 0 < m) (L l : ℕ) (hl : 0 < l) :
    level m L l = if l ≤ L then -1 else 0 := by
  have hs := mass_pos m hm hl
  unfold level hit rootA rootB rootC
  by_cases h : l ≤ L
  · rw [if_pos h, witness_mod_le m L l h]
    unfold witness
    have ha : ¬ 6 * mass m l < 5 * mass m l := by omega
    have hb : ¬ 20 * mass m l < 5 * mass m l := by omega
    have hc : 5 * mass m l - 1 < 5 * mass m l := by omega
    simp only [if_neg ha, if_neg hb, if_pos hc, add_zero, zero_sub]
  · have h' : L < l := by omega
    have ht := mass_strict m hm h'
    rw [if_neg h, witness_mod_gt m hm h']
    unfold witness
    have ha : ¬ 6 * mass m l < 5 * mass m L := by omega
    have hb : ¬ 20 * mass m l < 5 * mass m L := by omega
    have hc : ¬ 5 * mass m l - 1 < 5 * mass m L := by omega
    simp only [if_neg ha, if_neg hb, if_neg hc, add_zero, sub_zero]

theorem sum_levels (m : ℕ) (hm : 0 < m) (L K : ℕ) :
    (∑ i ∈ Finset.range K, level m L (i + 1)) = -(↑(min K L) : ℤ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ih, level_eq m hm L (K + 1) (by omega)]
    by_cases h : K + 1 ≤ L
    · rw [if_pos h, Nat.min_eq_left h, Nat.min_eq_left (show K ≤ L from by omega)]
      omega
    · have h' : L ≤ K := by omega
      simp only [if_neg h, Nat.min_eq_right h',
        Nat.min_eq_right (show L ≤ K + 1 from by omega), add_zero]

end CdtDeficiency
