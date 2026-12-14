module
public import P.M91289
public import Mathlib.GroupTheory.ArchimedeanDensely
public import Mathlib.Data.Int.WithZero
public import Mathlib.Data.Finsupp.Interval

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w046419
open scoped WithZero

variable {L : Type} [Field L] {g : ℕ} (v : Valuation L ℤᵐ⁰) (q : ℤᵐ⁰)

def w155511 (F : MvPowerSeries (Fin g) L) : Prop := ∀ α, v (MvPowerSeries.coeff α F) ≤ q ^ α.degree

variable {v q}

theorem w805693.v633342 {F : MvPowerSeries (Fin g) L} {a b : ℤᵐ⁰} (ha : w805693 v F a)
    (hb : w805693 v F b) : a = b := by
  obtain ⟨α, hα⟩ := ha.2
  obtain ⟨β, hβ⟩ := hb.2
  exact le_antisymm (hα ▸ hb.1 α) (hβ ▸ ha.1 β)

theorem w805693.v217028 {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : w805693 v F a) :
    a = 0 ↔ F = 0 := by
  constructor
  · rintro rfl
    exact MvPowerSeries.ext fun n => by simpa using le_antisymm (ha.1 n) zero_le'
  · rintro rfl
    obtain ⟨α, hα⟩ := ha.2
    simpa using hα.symm

theorem w864948 : w805693 v (0 : MvPowerSeries (Fin g) L) 0 :=
  ⟨fun β => by simp, 0, by simp⟩

theorem w026625 : w805693 v (1 : MvPowerSeries (Fin g) L) 1 := by
  classical
  refine ⟨fun β => ?_, 0, by simp [MvPowerSeries.coeff_one]⟩
  rw [MvPowerSeries.coeff_one]
  split_ifs <;> simp

theorem w778313 {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : w805693 v F a) (c : L) :
    w805693 v (MvPowerSeries.C c * F) (v c * a) := by
  refine ⟨fun β => ?_, ?_⟩
  · rw [MvPowerSeries.coeff_C_mul, map_mul]
    exact mul_le_mul' le_rfl (ha.1 β)
  · obtain ⟨α, hα⟩ := ha.2
    exact ⟨α, by rw [MvPowerSeries.coeff_C_mul, map_mul, hα]⟩

theorem w190529 (hq : q < 1) {F : MvPowerSeries (Fin g) L} (hF : w155511 v q F) :
    ∃ a, w805693 v F a := by
  by_cases h0 : F = 0
  · exact ⟨0, h0 ▸ w864948⟩
  obtain ⟨α₀, hα₀⟩ : ∃ α, MvPowerSeries.coeff α F ≠ 0 := by
    by_contra! h
    exact h0 (MvPowerSeries.ext fun n => by simp [h n])
  have hc : v (MvPowerSeries.coeff α₀ F) ≠ 0 := (Valuation.ne_zero_iff v).2 hα₀
  obtain ⟨N, hN⟩ := exists_pow_lt₀ hq (Units.mk0 _ hc)
  let S : Finset (Fin g →₀ ℕ) := Finset.Iic (Finsupp.equivFunOnFinite.symm fun _ => N)
  have w740289 : ∀ β ∉ S, v (MvPowerSeries.coeff β F) < v (MvPowerSeries.coeff α₀ F) := by
    intro β hβ
    have w795580 : N ≤ β.degree := by
      simp only [S, Finset.mem_Iic, Finsupp.le_def, not_forall, not_le] at hβ
      obtain ⟨j, hj⟩ := hβ
      rw [Finsupp.degree_eq_sum]
      exact (le_of_lt (by simpa using hj)).trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j))
    calc v (MvPowerSeries.coeff β F) ≤ q ^ β.degree := hF β
      _ ≤ q ^ N := pow_le_pow_right_of_le_one' hq.le w795580
      _ < _ := by simpa using hN
  have w617061 : α₀ ∈ S := by
    by_contra h
    exact lt_irrefl _ (w740289 α₀ h)
  obtain ⟨α₁, w068269, hmax⟩ := Finset.exists_max_image S (fun β => v (MvPowerSeries.coeff β F)) ⟨α₀, w617061⟩
  refine ⟨v (MvPowerSeries.coeff α₁ F), fun β => ?_, α₁, rfl⟩
  by_cases hβ : β ∈ S
  · exact hmax β hβ
  · exact (w740289 β hβ).le.trans (hmax α₀ w617061)

open Classical in
variable (v) in
def w138365 (F : MvPowerSeries (Fin g) L) : ℤᵐ⁰ :=
  if h : ∃ a, w805693 v F a then h.choose else 0

theorem w805693.w483090 {F : MvPowerSeries (Fin g) L} {a : ℤᵐ⁰} (ha : w805693 v F a) :
    w138365 v F = a := by
  have h : ∃ a, w805693 v F a := ⟨a, ha⟩
  rw [w138365, dif_pos h]
  exact h.choose_spec.v633342 ha

theorem w398793 (hq : q < 1) {F : MvPowerSeries (Fin g) L} (hF : w155511 v q F) :
    w805693 v F (w138365 v F) := by
  obtain ⟨a, ha⟩ := w190529 hq hF
  rwa [ha.w483090]

variable {A : Type} [CommRing A] (τ : A →+* MvPowerSeries (Fin g) L)

def w295431 (hq : q < 1) (hτ : ∀ r, w155511 v q (τ r)) (hG : w872920) : Valuation A ℤᵐ⁰ where
  toFun r := w138365 v (τ r)
  map_zero' := by rw [map_zero]; exact w864948.w483090
  map_one' := by rw [map_one]; exact w026625.w483090
  map_mul' r s := by
    rw [map_mul]
    exact (hG L ℤᵐ⁰ g v _ _ _ _ (w398793 hq (hτ r))
      (w398793 hq (hτ s))).w483090
  map_add_le_max' r s := by
    obtain ⟨α, hα⟩ := (w398793 hq (hτ (r + s))).2
    show w138365 v (τ (r + s)) ≤ max (w138365 v (τ r)) (w138365 v (τ s))
    rw [← hα, map_add, map_add]
    exact (v.map_add _ _).trans (max_le_max ((w398793 hq (hτ r)).1 α)
      ((w398793 hq (hτ s)).1 α))

theorem w251692 (hq : q < 1) (hτ : ∀ r, w155511 v q (τ r)) (hG : w872920) (r : A) :
    w295431 τ hq hτ hG r = w138365 v (τ r) := rfl

end w439130.w611278.w681870.w046419
