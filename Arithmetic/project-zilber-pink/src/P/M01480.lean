module

public import Mathlib

@[expose] public section


open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w080701
open Matrix
section
variable {A : Type} [CommRing A]
def w059592 (α : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, 0; α, 1], by simp [det_fin_two]⟩
def w427728 (β : A) : SpecialLinearGroup (Fin 2) A := ⟨!![1, β; 0, 1], by simp [det_fin_two]⟩
def w812066 (t : Aˣ) : SpecialLinearGroup (Fin 2) A :=
  ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩
private theorem w883545 (g : SpecialLinearGroup (Fin 2) A) :
    g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  rw [← det_fin_two]; exact g.2
private theorem w511444 {g k : SpecialLinearGroup (Fin 2) A} (w783849 : g 0 0 = k 0 0)
    (w254759 : g 0 1 = k 0 1) (w754179 : g 1 0 = k 1 0) (w206190 : g 1 1 = k 1 1) : g = k :=
  Subtype.ext (Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> assumption)
private theorem w151112 (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  simp [Matrix.mul_apply, Fin.sum_univ_two]
@[simp] private theorem w099992 (α : A) : w059592 α 0 0 = 1 := rfl
@[simp] private theorem w048953 (α : A) : w059592 α 0 1 = 0 := rfl
@[simp] private theorem w962320 (α : A) : w059592 α 1 0 = α := rfl
@[simp] private theorem w230947 (α : A) : w059592 α 1 1 = 1 := rfl
@[simp] private theorem w858377 (β : A) : w427728 β 0 0 = 1 := rfl
@[simp] private theorem w980406 (β : A) : w427728 β 0 1 = β := rfl
@[simp] private theorem w201245 (β : A) : w427728 β 1 0 = 0 := rfl
@[simp] private theorem w216923 (β : A) : w427728 β 1 1 = 1 := rfl
@[simp] private theorem w644407 (t : Aˣ) : w812066 t 0 0 = (t⁻¹ : Aˣ) := rfl
@[simp] private theorem w761294 (t : Aˣ) : w812066 t 0 1 = 0 := rfl
@[simp] private theorem w119438 (t : Aˣ) : w812066 t 1 0 = 0 := rfl
@[simp] private theorem w006282 (t : Aˣ) : w812066 t 1 1 = t := rfl
private theorem w442162 (g : SpecialLinearGroup (Fin 2) A) (c' : A)
    (hc : g 1 0 * c' = 1) :
    g = w427728 ((g 0 0 - 1) * c') * w059592 (g 1 0) * w427728 ((g 1 1 - 1) * c') := by
  have hd := w883545 g
  apply w511444 <;> simp [w151112]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-g 0 1 + c' * (g 0 0 + g 1 1 - g 0 0 * g 1 1 - 1)) * hc - c' * hd
  · linear_combination (1 - g 1 1) * hc
theorem w271858 [IsLocalRing A] :
    Subgroup.closure (Set.range (w059592 (A := A)) ∪ Set.range w427728) = ⊤ := by
  set S := Set.range (w059592 (A := A)) ∪ Set.range w427728
  have hL (a : A) : w059592 a ∈ Subgroup.closure S := Subgroup.subset_closure (.inl ⟨a, rfl⟩)
  have hU (b : A) : w427728 b ∈ Subgroup.closure S := Subgroup.subset_closure (.inr ⟨b, rfl⟩)
  have key (k : SpecialLinearGroup (Fin 2) A) (hk : IsUnit (k 1 0)) : k ∈ Subgroup.closure S := by
    obtain ⟨c, hc⟩ := hk
    rw [w442162 k ↑c⁻¹ (by rw [← hc, Units.mul_inv])]
    exact mul_mem (mul_mem (hU _) (hL _)) (hU _)
  refine eq_top_iff.2 fun g _ => ?_
  by_cases hc : IsUnit (g 1 0)
  · exact key g hc
  rw [show g = w059592 (-1) * (w059592 1 * g) by apply w511444 <;> simp [w151112]]
  refine mul_mem (hL _) (key _ ?_)
  have m (x : A) : x ∈ IsLocalRing.maximalIdeal A ↔ ¬IsUnit x := IsLocalRing.mem_maximalIdeal x
  simp only [w151112, w962320, w230947, one_mul]
  by_contra h
  have h0 : g 0 0 ∈ IsLocalRing.maximalIdeal A := by
    simpa using Ideal.sub_mem _ ((m _).2 h) ((m _).2 hc)
  refine (m 1).1 ?_ isUnit_one
  rw [← w883545 g]
  exact Ideal.sub_mem _ (Ideal.mul_mem_right _ _ h0) (Ideal.mul_mem_left _ _ ((m _).2 hc))
theorem w680326 (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = w812066 t * w427728 β := by
  have hd : g 1 1 * g 0 0 = 1 := by simpa [h, mul_comm] using w883545 g
  have hi : (↑(Units.mkOfMulEqOne _ _ hd)⁻¹ : A) = g 0 0 := rfl
  refine ⟨Units.mkOfMulEqOne _ _ hd, g 1 1 * g 0 1, w511444 ?_ ?_ ?_ ?_⟩ <;>
    simp [w151112, h, hi]
  all_goals first | rfl | linear_combination -g 0 1 * hd

end
def w345583 {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]
private theorem w255501 {t : F} (ht : t ≠ 0) :
    w345583 (w059592 (A := F)) w427728 t 0 0 = 0 ∧ w345583 (w059592 (A := F)) w427728 t 0 1 = -t⁻¹ ∧
      w345583 (w059592 (A := F)) w427728 t 1 0 = t ∧ w345583 (w059592 (A := F)) w427728 t 1 1 = 0 := by
  simp [w345583, w151112, ht]
theorem w826973 (t : Fˣ) :
    w345583 (w059592 (A := F)) w427728 t * (w345583 (w059592 (A := F)) w427728 1)⁻¹ = w812066 t := by
  obtain ⟨a0, a1, a2, a3⟩ := w255501 t.ne_zero
  obtain ⟨w277002, w747348, w583709, w462446⟩ := w255501 (F := F) one_ne_zero
  rw [mul_inv_eq_iff_eq_mul]
  apply w511444 <;> simp [w151112, *]
private theorem w247053 (a : F) :
    w345583 (w059592 (A := F)) w427728 1 * w427728 (-a) = w059592 a * w345583 (w059592 (A := F)) w427728 1 := by
  obtain ⟨w277002, w747348, w583709, w462446⟩ := w255501 (F := F) one_ne_zero
  apply w511444 <;> simp [w151112, *]

end

private structure v281166 {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  w405770 : ∀ a b, u (a + b) = u a * u b
  w315343 : ∀ a b, v (a + b) = v a * v b
  w079744 : ∀ t ≠ 0, ∀ a, w345583 u v t * u a = v (-a / t ^ 2) * w345583 u v t
  w365731 : ∀ t ≠ 0, ∀ b, w345583 u v t * v b = u (-(t ^ 2 * b)) * w345583 u v t
  w234738 : ∀ s ≠ 0, ∀ t ≠ 0, w345583 u v s * (w345583 u v 1)⁻¹ * (w345583 u v t * (w345583 u v 1)⁻¹) =
    w345583 u v (s * t) * (w345583 u v 1)⁻¹
private def w208618 {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G :=
  w345583 u v t * (w345583 u v 1)⁻¹
private def w247924 {F G : Type} [Field F] [Group G] (u v : F → G)
    (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then w208618 u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * w345583 u v (g 1 0) * v (g 1 1 / g 1 0)

namespace v281166
variable {F G : Type} [Field F] [Group G] {u v : F → G}
private theorem w886436 (R : v281166 u v) : u 0 = 1 := by simpa using R.w405770 0 0
private theorem w440933 (R : v281166 u v) : v 0 = 1 := by simpa using R.w315343 0 0
private theorem v361529 (R : v281166 u v) (a : F) : u (-a) = (u a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← R.w405770, neg_add_cancel, R.w886436])
private theorem w337762 (R : v281166 u v) (a : F) : v (-a) = (v a)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← R.w315343, neg_add_cancel, R.w440933])
private theorem w983307 (R : v281166 u v) (t : F) : w345583 u v (-t) = (w345583 u v t)⁻¹ := by
  simp only [w345583, inv_neg, neg_neg, R.v361529, R.w337762]
  group
private theorem w997208 (R : v281166 u v) {t : F} (ht : t ≠ 0) :
    w345583 u v t = v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.w079744 t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp] at h
  rw [eq_mul_inv_of_mul_eq h, w345583]
  group
private theorem v102015 (R : v281166 u v) {t : F} (ht : t ≠ 0) :
    u t = v t⁻¹ * w345583 u v t * v t⁻¹ := by
  rw [R.w997208 ht, R.w337762]
  group
private theorem w794364 (R : v281166 u v) (a : F) :
    w345583 u v 1 * u a = v (-a) * w345583 u v 1 := by
  simpa using R.w079744 1 one_ne_zero a
private theorem w040024 (R : v281166 u v) (b : F) :
    w345583 u v 1 * v b = u (-b) * w345583 u v 1 := by
  simpa using R.w365731 1 one_ne_zero b
private theorem w656904 (R : v281166 u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * w208618 u v t = w208618 u v t * v (β * t ^ 2) := by
  have h1 := R.w794364 (-(β * t ^ 2))
  have h2 := R.w079744 t ht (-(β * t ^ 2))
  rw [neg_neg] at h1 h2
  rw [show β * t ^ 2 / t ^ 2 = β by field_simp] at h2
  rw [w208618, eq_mul_inv_of_mul_eq h1.symm, eq_mul_inv_of_mul_eq h2.symm]
  group
private theorem w653751 (R : v281166 u v) {t : F} (ht : t ≠ 0) :
    w345583 u v 1 * w208618 u v t = w345583 u v t⁻¹ := by
  have w144888 (a : F) : w345583 u v 1 * u a * (w345583 u v 1)⁻¹ = v (-a) := by
    rw [R.w794364, mul_inv_cancel_right]
  have w321856 (b : F) : w345583 u v 1 * v (-b) * (w345583 u v 1)⁻¹ = u b := by
    rw [R.w040024, neg_neg, mul_inv_cancel_right]
  have hn : w345583 u v t = u t * v (-t⁻¹) * u t := rfl
  rw [R.w997208 (inv_ne_zero ht), inv_inv, ← w321856 t⁻¹, ← w144888 t, w208618, hn]
  group
private theorem w167853 (R : v281166 u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    w345583 u v s * w208618 u v t = w345583 u v (s * t⁻¹) := by
  have e := R.w234738 s hs t⁻¹ (inv_ne_zero ht)
  rw [← mul_assoc] at e
  calc w345583 u v s * w208618 u v t
      = w345583 u v s * (w345583 u v 1)⁻¹ * (w345583 u v 1 * w208618 u v t) := by group
    _ = _ := by rw [R.w653751 ht]; exact mul_right_cancel e
private theorem w475915 (R : v281166 u v) {t : F} (ht : t ≠ 0) :
    w345583 u v 1 * w345583 u v t = w208618 u v (-t⁻¹) := by
  have h4 := R.w234738 (-1) (by simp) (-1) (by simp)
  simp only [mul_neg, mul_one, neg_neg, R.w983307, mul_inv_cancel] at h4
  have e := R.w167853 (inv_ne_zero ht) (neg_ne_zero.2 (one_ne_zero (α := F)))
  simp only [w208618, R.w983307, inv_neg, inv_one, mul_neg, mul_one] at e
  have o := R.w653751 ht
  simp only [w208618] at o
  rw [w208618, R.w983307, ← e, ← o, ← mul_one (w345583 u v 1 * w345583 u v t), ← h4]
  group

private theorem w044522 {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    w247924 u v g = w208618 u v (g 1 1) * v (g 0 1 * g 1 1) := by
  simp [w247924, h]
private theorem w743250 {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    w247924 u v g = v (g 0 0 / g 1 0) * w345583 u v (g 1 0) * v (g 1 1 / g 1 0) := by
  simp [w247924, h]
private theorem w115853 (b : F) : w247924 u v (w427728 b) = v b := by
  rw [w044522 rfl]; simp [w208618]
private theorem w422695 (R : v281166 u v) : w247924 u v 1 = 1 := by
  rw [w044522 (by simp)]; simp [w208618, R.w440933]
private theorem w891411 (R : v281166 u v) :
    w247924 u v (w345583 w059592 w427728 1) = w345583 u v 1 := by
  obtain ⟨h0, -, h1, h2⟩ := w255501 (F := F) one_ne_zero
  rw [w743250 (by rw [h1]; exact one_ne_zero), h0, h1, h2]
  simp [R.w440933]
private theorem w172217 (R : v281166 u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    w247924 u v (w427728 β * g) = v β * w247924 u v g := by
  rcases eq_or_ne (g 1 0) 0 with h | h
  · have hd := w883545 g
    rw [h, mul_zero, sub_zero] at hd
    rw [w044522 (by simp [w151112, h]), w044522 h, ← mul_assoc,
      R.w656904 (right_ne_zero_of_mul_eq_one hd), mul_assoc, ← R.w315343]
    congr 2 <;> simp [w151112]; ring
  · rw [w743250 (by simpa [w151112] using h), w743250 h, ← mul_assoc, ← mul_assoc,
      ← R.w315343]
    congr 3
    all_goals simp [w151112]
    field_simp
    ring
private theorem w358854 (R : v281166 u v) (g : SpecialLinearGroup (Fin 2) F) :
    w247924 u v (w345583 w059592 w427728 1 * g) = w345583 u v 1 * w247924 u v g := by
  obtain ⟨w579066, w247127, w187560, w850106⟩ := w255501 (F := F) one_ne_zero
  have e0 (j) : (w345583 (w059592 (A := F)) w427728 1 * g) 0 j = -g 1 j := by simp [w151112, w579066, w247127]
  have e1 (j) : (w345583 (w059592 (A := F)) w427728 1 * g) 1 j = g 0 j := by simp [w151112, w187560, w850106]
  have w557112 := w883545 g
  rcases eq_or_ne (g 1 0) 0 with hc | hc
  · rw [hc, mul_zero, sub_zero] at w557112
    have hd := right_ne_zero_of_mul_eq_one w557112
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left w557112
    rw [w743250 (by rw [e1, ha]; exact inv_ne_zero hd), w044522 hc, ← mul_assoc,
      R.w653751 hd, e0, e1, e1, ha, hc]
    simp [R.w440933]
  rcases eq_or_ne (g 0 0) 0 with ha | ha
  · have hb : g 0 1 = -(g 1 0)⁻¹ := by
      rw [ha, zero_mul, zero_sub] at w557112
      field_simp
      linear_combination -w557112
    rw [w044522 (by rw [e1, ha]), w743250 hc, ha, zero_div, R.w440933, one_mul,
      ← mul_assoc, R.w475915 hc, e0, e1, hb]
    simp [div_eq_mul_inv]
  have hx : -(g 0 0 / g 1 0) ≠ 0 := by simp [ha, hc]
  have hc' : -(g 1 0)⁻¹ ≠ 0 := by simp [hc]
  rw [w743250 (by rwa [e1]), w743250 hc, ← mul_assoc, ← mul_assoc, R.w040024,
    R.v102015 hx, mul_assoc _ (w345583 u v 1), R.w475915 hc, mul_assoc (_ * _) (v _),
    R.w656904 hc', ← mul_assoc, mul_assoc (v _) (w345583 u v (-(g 0 0 / g 1 0))),
    R.w167853 hx hc', mul_assoc _ (v _), ← R.w315343, e0, e1, e1]
  congr 3 <;> field_simp
  all_goals linear_combination -w557112
private def w036980 (R : v281166 u v) : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {x | ∀ g, w247924 u v (x * g) = w247924 u v x * w247924 u v g}
  one_mem' g := by rw [one_mul, R.w422695, one_mul]
  mul_mem' {x y} hx hy g := by rw [mul_assoc, hx, hy, hx, mul_assoc]
  inv_mem' {x} hx g := by
    have h₁ := hx (x⁻¹ * g)
    have h₂ := hx x⁻¹
    rw [mul_inv_cancel_left] at h₁
    rw [mul_inv_cancel, R.w422695] at h₂
    rw [h₁, ← mul_assoc, eq_inv_of_mul_eq_one_right h₂.symm, inv_mul_cancel, one_mul]
private theorem w671615 (R : v281166 u v) (x g : SpecialLinearGroup (Fin 2) F) :
    w247924 u v (x * g) = w247924 u v x * w247924 u v g := by
  have hU (b : F) : w427728 b ∈ R.w036980 := fun g => by
    rw [R.w172217, w115853]
  have hW : w345583 w059592 w427728 1 ∈ R.w036980 := fun g => by
    rw [R.w358854, R.w891411]
  have : ⊤ ≤ R.w036980 := by
    rw [← w271858 (A := F), Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · rw [eq_mul_inv_of_mul_eq (w247053 a).symm]
      exact mul_mem (mul_mem hW (hU _)) (inv_mem hW)
    · exact hU b
  exact this (Subgroup.mem_top x) g
private theorem w995535 (R : v281166 u v) (a : F) : w247924 u v (w059592 a) = u a := by
  have h := R.w671615 (w059592 a) (w345583 w059592 w427728 1)
  rw [← w247053, R.w671615, R.w891411, w115853, R.w040024,
    neg_neg] at h
  exact (mul_right_cancel h).symm

end v281166
theorem w685308 {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (w573381 : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, w345583 u v t * u a = v (-a / t ^ 2) * w345583 u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, w345583 u v t * v b = u (-(t ^ 2 * b)) * w345583 u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, w345583 u v s * (w345583 u v 1)⁻¹ * (w345583 u v t * (w345583 u v 1)⁻¹) =
      w345583 u v (s * t) * (w345583 u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G,
      (∀ a, ρ (w059592 a) = u a) ∧ ∀ b, ρ (w427728 b) = v b := by
  have R : v281166 u v := ⟨hu, w573381, h₁, h₂, h₃⟩
  exact ⟨⟨⟨w247924 u v, R.w422695⟩, R.w671615⟩, R.w995535,
    fun b => v281166.w115853 b⟩

end w357961.w080701
