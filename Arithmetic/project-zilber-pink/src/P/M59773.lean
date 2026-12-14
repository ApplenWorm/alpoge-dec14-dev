import Mathlib
import P.M45041
import P.M49594

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392.w556726.w649762

open Finset w733392.w556726.Z

noncomputable section

variable {B : Type} [CommRing B] [Algebra ℂ B]

def w702583 (D : Derivation ℂ B B) (k : ℕ) (b : B) : B :=
  ((k.factorial : ℂ)⁻¹) • (D.toLinearMap ^ k) b

theorem w392875 (D : Derivation ℂ B B) (k : ℕ) : (⇑D)^[k] = ⇑(D.toLinearMap ^ k) := by
  rw [Module.End.coe_pow]
  rfl

theorem w686976 (D : Derivation ℂ B B) (k : ℕ) (a b : B) : w702583 D k (a + b) = w702583 D k a + w702583 D k b := by
  simp [w702583, map_add, smul_add]

theorem w138535 {ι : Type} (D : Derivation ℂ B B) (k : ℕ) (s : Finset ι) (f : ι → B) :
    w702583 D k (∑ i ∈ s, f i) = ∑ i ∈ s, w702583 D k (f i) := by
  simp [w702583, map_sum, smul_sum]

theorem w982260 (D : Derivation ℂ B B) (k : ℕ) (c : ℂ) (b : B) : w702583 D k (c • b) = c • w702583 D k b := by
  simp [w702583, map_smul, smul_comm c]

theorem w875284 (i j : ℕ) :
    (((i + j).factorial : ℂ)⁻¹) * ((i + j).choose i : ℂ) =
      ((i.factorial : ℂ)⁻¹) * ((j.factorial : ℂ)⁻¹) := by
  have h := w733392.G.w295766.w977224 (O := ℂ) i j
  have hi : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hj : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hc : ((i + j).choose i : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right i j)).ne'
  rw [← h]
  field_simp

theorem w809479 (D : Derivation ℂ B B) (k : ℕ) (a b : B) :
    w702583 D k (a * b) = ∑ w842588 ∈ antidiagonal k, w702583 D w842588.1 a * w702583 D w842588.2 b := by
  unfold w702583
  rw [← w392875, show (⇑D)^[k] (a * b) = (⇑(D.restrictScalars ℤ))^[k] (a * b) from rfl,
    w733392.G.w295766.w995308, smul_sum]
  refine sum_congr rfl fun w842588 hij => ?_
  obtain ⟨i, j⟩ := w842588
  have hk : i + j = k := HasAntidiagonal.mem_antidiagonal.1 hij
  subst hk
  rw [← w392875, ← w392875, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    w875284]
  rfl

def w793548 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (b : B) : B :=
  ((∏ j, ((μ j).factorial : ℂ))⁻¹) • w416677 δ μ b

theorem w344662 (δ : Fin 0 → Derivation ℂ B B) (μ : Fin 0 →₀ ℕ) (b : B) : w416677 δ μ b = b := rfl

theorem w585299 {n : ℕ} (δ : Fin (n + 1) → Derivation ℂ B B) (μ : Fin (n + 1) →₀ ℕ) (b : B) :
    w416677 δ μ b = (⇑(δ 0))^[μ 0] (w416677 (fun j => δ j.succ) μ.tail b) := by
  unfold w416677
  rw [List.finRange_succ, List.foldr_cons, List.foldr_map]
  rfl

theorem w655782 {n : ℕ} (δ : Fin (n + 1) → Derivation ℂ B B) (μ : Fin (n + 1) →₀ ℕ) (b : B) :
    w793548 δ μ b = w702583 (δ 0) (μ 0) (w793548 (fun j => δ j.succ) μ.tail b) := by
  unfold w793548 w702583
  rw [w585299, w392875, map_smul, smul_smul, Fin.prod_univ_succ, mul_inv]
  simp only [Finsupp.tail_apply]

theorem w207362 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (a b : B) :
    w793548 δ μ (a + b) = w793548 δ μ a + w793548 δ μ b := by
  induction n with
  | zero => simp [w793548, w344662, smul_add]
  | succ n ih => rw [w655782, w655782, w655782, ih, w686976]

theorem w985894 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (c : ℂ) (b : B) :
    w793548 δ μ (c • b) = c • w793548 δ μ b := by
  induction n with
  | zero => simp [w793548, w344662]
  | succ n ih => rw [w655782, w655782, ih, w982260]

theorem w265355 {ι : Type} {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ)
    (s : Finset ι) (f : ι → B) : w793548 δ μ (∑ i ∈ s, f i) = ∑ i ∈ s, w793548 δ μ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := w207362 δ μ 0 0
    simp only [add_zero] at h
    simpa using h
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, w207362, ih]

theorem w552489 (D : Derivation ℂ B B) (k : ℕ) : w702583 D k (0 : B) = 0 := by
  simp [w702583]

theorem w291884 (D : Derivation ℂ B B) (k : ℕ) : w702583 D k (1 : B) = if k = 0 then 1 else 0 := by
  rcases k with _ | k
  · simp [w702583]
  · simp only [w702583, ← w392875, Function.iterate_succ_apply, Derivation.map_one_eq_zero]
    rw [w392875, map_zero, smul_zero]
    simp

theorem w180185 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) :
    w793548 δ μ 1 = if μ = 0 then 1 else 0 := by
  induction n with
  | zero =>
    have : μ = 0 := Subsingleton.elim _ _
    simp [w793548, w344662, this]
  | succ n ih =>
    rw [w655782, ih]
    by_cases ht : μ.tail = 0
    · rw [if_pos ht, w291884]
      by_cases h0 : μ 0 = 0
      · have : μ = 0 := by rw [← Finsupp.cons_tail μ, ht, h0, Finsupp.cons_zero_zero]
        simp [this]
      · have : μ ≠ 0 := fun h => h0 (by rw [h]; rfl)
        simp [h0, this]
    · have : μ ≠ 0 := fun h => ht (by rw [h]; ext i; rfl)
      rw [if_neg ht, w552489, if_neg this]

theorem w417803 {n : ℕ} (i j : ℕ) (s t : Fin n →₀ ℕ) :
    Finsupp.cons i s + Finsupp.cons j t = Finsupp.cons (i + j) (s + t) := by
  ext k
  refine Fin.cases ?_ (fun k => ?_) k
  · simp [Finsupp.cons_zero]
  · simp [Finsupp.cons_succ]

theorem w781545 {n : ℕ} (s t : Fin (n + 1) →₀ ℕ) : (s + t).tail = s.tail + t.tail := by
  ext k
  simp [Finsupp.tail_apply]

theorem w779323 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (μ : Fin n →₀ ℕ) (a b : B) :
    w793548 δ μ (a * b) = ∑ p ∈ antidiagonal μ, w793548 δ p.1 a * w793548 δ p.2 b := by
  induction n generalizing a b with
  | zero =>
    have : μ = 0 := Subsingleton.elim _ _
    subst this
    simp [w793548, w344662]
  | succ n ih =>
    rw [w655782, ih, w138535]
    simp only [w809479]
    rw [← sum_product']
    symm
    refine sum_nbij' (fun p => ((p.1.tail, p.2.tail), (p.1 0, p.2 0)))
      (fun q => (Finsupp.cons q.2.1 q.1.1, Finsupp.cons q.2.2 q.1.2)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 + p.2 = μ := HasAntidiagonal.mem_antidiagonal.1 hp
      simp only [mem_product, HasAntidiagonal.mem_antidiagonal]
      refine ⟨?_, ?_⟩
      · rw [← w781545, hp']
      · rw [← hp']; rfl
    · intro q hq
      simp only [mem_product, HasAntidiagonal.mem_antidiagonal] at hq
      rw [HasAntidiagonal.mem_antidiagonal, w417803, hq.1, hq.2, Finsupp.cons_tail]
    · intro p _
      simp [Finsupp.cons_tail]
    · intro q _
      simp [Finsupp.tail_cons, Finsupp.cons_zero]
    · intro p _
      rw [w655782, w655782]

theorem w759182 (α : B →+* ℂ) (N : ℕ) (hN : N ≠ 0) (x : B) :
    α (((N : ℂ)⁻¹) • x) = (N : ℂ)⁻¹ * α x := by
  have hN' : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  rw [Algebra.smul_def, map_mul]
  congr 1
  have h1 : α (algebraMap ℂ B (N : ℂ)⁻¹) * (N : ℂ) = 1 := by
    have : α (algebraMap ℂ B (N : ℂ)) = (N : ℂ) := by rw [map_natCast, map_natCast]
    calc α (algebraMap ℂ B (N : ℂ)⁻¹) * (N : ℂ)
        = α (algebraMap ℂ B (N : ℂ)⁻¹) * α (algebraMap ℂ B (N : ℂ)) := by rw [this]
      _ = 1 := by rw [← map_mul, ← map_mul, inv_mul_cancel₀ hN', map_one, map_one]
  exact eq_inv_of_mul_eq_one_left h1

theorem w250852 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) (μ : Fin n →₀ ℕ) :
    w283498 δ α b μ = α (w793548 δ μ b) := by
  unfold w283498 w793548
  have hP : (∏ j, (μ j).factorial) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => Nat.factorial_ne_zero _
  have := w759182 α _ hP (w416677 δ μ b)
  push_cast at this
  rw [this]

theorem w720475 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) (μ : Fin n →₀ ℕ) :
    MvPowerSeries.coeff μ (w283498 δ α b) = α (w793548 δ μ b) :=
  w250852 δ α b μ

def w832008 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) : B →+* MvPowerSeries (Fin n) ℂ where
  toFun := w283498 δ α
  map_one' := by
    ext μ
    rw [w720475, w180185, MvPowerSeries.coeff_one]
    split_ifs <;> simp
  map_mul' := by
    intro a b
    ext μ
    rw [w720475, w779323, map_sum, MvPowerSeries.coeff_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [map_mul, w720475, w720475]
  map_zero' := by
    ext μ
    have h := w207362 δ μ 0 0
    simp only [add_zero, left_eq_add] at h
    rw [w720475, h, map_zero, map_zero]
  map_add' := by
    intro a b
    ext μ
    rw [map_add, w720475, w720475, w720475, w207362, map_add]

end

end w733392.w556726.w649762

namespace w733392.w556726.Z

theorem w079449 : w749787 := by
  intro B _ _ n δ _ α
  exact ⟨w649762.w832008 δ α, fun _ => rfl⟩

end w733392.w556726.Z
