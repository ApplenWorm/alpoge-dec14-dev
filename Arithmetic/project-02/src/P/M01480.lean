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
def w812066 (t : Aˣ) : SpecialLinearGroup (Fin 2) A := ⟨!![(t⁻¹ : Aˣ), 0; 0, t], by simp [det_fin_two]⟩

private theorem w883545 (g : SpecialLinearGroup (Fin 2) A) : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
  have h := g.det_coe
  rwa [det_fin_two] at h

private theorem w511444 {g k : SpecialLinearGroup (Fin 2) A} (w783849 : g 0 0 = k 0 0) (w254759 : g 0 1 = k 0 1)
    (w754179 : g 1 0 = k 1 0) (w206190 : g 1 1 = k 1 1) : g = k := by
  ext i j
  fin_cases i <;> fin_cases j <;> assumption

private theorem w151112 (g k : SpecialLinearGroup (Fin 2) A) (i j : Fin 2) :
    (g * k) i j = g i 0 * k 0 j + g i 1 * k 1 j := by
  change (g.1 * k.1) i j = _
  rw [Matrix.mul_apply, Fin.sum_univ_two]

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

private theorem w442162 (g : SpecialLinearGroup (Fin 2) A) (c' : A) (hc : g 1 0 * c' = 1) :
    g = w427728 ((g 0 0 - 1) * c') * w059592 (g 1 0) * w427728 ((g 1 1 - 1) * c') := by
  have hd := w883545 g
  apply w511444 <;> simp only [w151112, w099992, w048953, w962320, w230947, w858377, w980406,
    w201245, w216923]
  · linear_combination (1 - g 0 0) * hc
  · linear_combination (-c') * hd - (g 0 1 + (g 0 0 - 1) * (g 1 1 - 1) * c') * hc
  · ring
  · linear_combination (1 - g 1 1) * hc

theorem w271858 [IsLocalRing A] :
    Subgroup.closure (Set.range (w059592 (A := A)) ∪ Set.range w427728) = ⊤ := by
  set H := Subgroup.closure (Set.range (w059592 (A := A)) ∪ Set.range w427728)
  have hl : ∀ α : A, w059592 α ∈ H := fun α => Subgroup.subset_closure (Or.inl ⟨α, rfl⟩)
  have hu : ∀ β : A, w427728 β ∈ H := fun β => Subgroup.subset_closure (Or.inr ⟨β, rfl⟩)
  have hunit : ∀ g : SpecialLinearGroup (Fin 2) A, IsUnit (g 1 0) → g ∈ H := by
    intro g hg
    obtain ⟨c', hc⟩ := hg.exists_right_inv
    rw [w442162 g c' hc]
    exact H.mul_mem (H.mul_mem (hu _) (hl _)) (hu _)
  rw [eq_top_iff]
  intro g _
  have hsum : IsUnit (g 0 0 * g 1 1 + g 1 0 * -g 0 1) := by
    rw [show g 0 0 * g 1 1 + g 1 0 * -g 0 1 = 1 by linear_combination w883545 g]
    exact isUnit_one
  rcases IsLocalRing.isUnit_or_isUnit_of_isUnit_add hsum with ha | hc
  · obtain ⟨a', ha'⟩ := (isUnit_of_mul_isUnit_left ha).exists_right_inv
    have hmem : w059592 ((1 - g 1 0) * a') * g ∈ H := by
      apply hunit
      rw [show (w059592 ((1 - g 1 0) * a') * g) 1 0 = 1 by
        rw [w151112, w962320, w230947]
        linear_combination (1 - g 1 0) * ha']
      exact isUnit_one
    exact (H.mul_mem_cancel_left (hl _)).1 hmem
  · exact hunit g (isUnit_of_mul_isUnit_left hc)

theorem w680326 (g : SpecialLinearGroup (Fin 2) A) (h : g 1 0 = 0) :
    ∃ (t : Aˣ) (β : A), g = w812066 t * w427728 β := by
  have hd : g 0 0 * g 1 1 = 1 := by linear_combination w883545 g + g 0 1 * h
  refine ⟨⟨g 1 1, g 0 0, by rw [mul_comm, hd], hd⟩, g 0 1 * g 1 1, ?_⟩
  apply w511444 <;> simp only [w151112, w644407, w761294, w119438, w006282, w858377, w980406,
    w201245, w216923, Units.inv_mk]
  · ring
  · linear_combination (-g 0 1) * hd
  · rw [h]; ring
  · ring
end
def w345583 {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := u t * v (-t⁻¹) * u t

section
variable {F : Type} [Field F]

private theorem w255501 {t : F} (ht : t ≠ 0) :
    w345583 (w059592 (A := F)) w427728 t 0 0 = 0 ∧ w345583 (w059592 (A := F)) w427728 t 0 1 = -t⁻¹ ∧
      w345583 (w059592 (A := F)) w427728 t 1 0 = t ∧ w345583 (w059592 (A := F)) w427728 t 1 1 = 0 := by
  simp only [w345583, w151112, w099992, w048953, w962320, w230947, w858377, w980406,
    w201245, w216923]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

theorem w826973 (t : Fˣ) :
    w345583 (w059592 (A := F)) w427728 t * (w345583 (w059592 (A := F)) w427728 1)⁻¹ = w812066 t := by
  obtain ⟨w295849, w520238, t10, t11⟩ := w255501 t.ne_zero
  obtain ⟨w659096, w111874, w903798, w577983⟩ := w255501 (one_ne_zero (α := F))
  rw [mul_inv_eq_iff_eq_mul]
  apply w511444 <;> simp [w151112, w295849, w520238, t10, t11, w659096, w111874, w903798, w577983]

private theorem w247053 (a : F) :
    w345583 (w059592 (A := F)) w427728 1 * w427728 (-a) = w059592 a * w345583 (w059592 (A := F)) w427728 1 := by
  obtain ⟨w659096, w111874, w903798, w577983⟩ := w255501 (one_ne_zero (α := F))
  apply w511444 <;> simp [w151112, w659096, w111874, w903798, w577983]
end

private structure v281166 {F G : Type} [Field F] [Group G] (u v : F → G) : Prop where
  w405770 : ∀ a b, u (a + b) = u a * u b
  w315343 : ∀ a b, v (a + b) = v a * v b
  w079744 : ∀ t ≠ 0, ∀ a, w345583 u v t * u a = v (-a / t ^ 2) * w345583 u v t
  w365731 : ∀ t ≠ 0, ∀ b, w345583 u v t * v b = u (-(t ^ 2 * b)) * w345583 u v t
  w234738 : ∀ s ≠ 0, ∀ t ≠ 0, w345583 u v s * (w345583 u v 1)⁻¹ * (w345583 u v t * (w345583 u v 1)⁻¹) =
    w345583 u v (s * t) * (w345583 u v 1)⁻¹

private def w208618 {F G : Type} [Field F] [Group G] (u v : F → G) (t : F) : G := w345583 u v t * (w345583 u v 1)⁻¹

private def w247924 {F G : Type} [Field F] [Group G] (u v : F → G) (g : SpecialLinearGroup (Fin 2) F) : G :=
  open Classical in
  if g 1 0 = 0 then w208618 u v (g 1 1) * v (g 0 1 * g 1 1)
  else v (g 0 0 / g 1 0) * w345583 u v (g 1 0) * v (g 1 1 / g 1 0)

namespace v281166
variable {F G : Type} [Field F] [Group G] {u v : F → G}

private theorem w886436 (R : v281166 u v) : u 0 = 1 := by
  have h := R.w405770 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem w440933 (R : v281166 u v) : v 0 = 1 := by
  have h := R.w315343 0 0
  rwa [add_zero, left_eq_mul] at h

private theorem v361529 (R : v281166 u v) (a : F) : u (-a) = (u a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.w405770, neg_add_cancel, R.w886436]

private theorem w337762 (R : v281166 u v) (a : F) : v (-a) = (v a)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← R.w315343, neg_add_cancel, R.w440933]

private theorem w983307 (R : v281166 u v) (t : F) : w345583 u v (-t) = (w345583 u v t)⁻¹ := by
  simp only [w345583, inv_neg, R.v361529, R.w337762, _root_.mul_inv_rev, mul_assoc]

private theorem w997208 (R : v281166 u v) {t : F} (ht : t ≠ 0) : w345583 u v t = v (-t⁻¹) * u t * v (-t⁻¹) := by
  have h := R.w079744 t ht t
  rw [show -t / t ^ 2 = -t⁻¹ by field_simp, mul_inv_eq_iff_eq_mul.symm] at h
  calc w345583 u v t = w345583 u v t * u t * (u t)⁻¹ := by group
    _ = v (-t⁻¹) * w345583 u v t * (u t)⁻¹ := by rw [← h];  group
    _ = v (-t⁻¹) * u t * v (-t⁻¹) := by rw [w345583]; group

private theorem v102015 (R : v281166 u v) {t : F} (ht : t ≠ 0) : u t = v t⁻¹ * w345583 u v t * v t⁻¹ := by
  rw [R.w997208 ht, R.w337762]
  group

private theorem w794364 (R : v281166 u v) (a : F) : w345583 u v 1 * u a = v (-a) * w345583 u v 1 := by
  simpa using R.w079744 1 one_ne_zero a

private theorem w040024 (R : v281166 u v) (b : F) : w345583 u v 1 * v b = u (-b) * w345583 u v 1 := by
  simpa using R.w365731 1 one_ne_zero b

private theorem w656904 (R : v281166 u v) {t : F} (ht : t ≠ 0) (β : F) :
    v β * w208618 u v t = w208618 u v t * v (β * t ^ 2) := by
  have h₁ := R.w079744 t ht (-(β * t ^ 2))
  have h₂ := R.w794364 (-(β * t ^ 2))
  rw [show - -(β * t ^ 2) / t ^ 2 = β by field_simp] at h₁
  rw [neg_neg] at h₂
  calc v β * w208618 u v t = w345583 u v t * u (-(β * t ^ 2)) * (w345583 u v 1)⁻¹ := by rw [h₁, w208618, mul_assoc]
    _ = w208618 u v t * (w345583 u v 1 * u (-(β * t ^ 2))) * (w345583 u v 1)⁻¹ := by rw [w208618]; group
    _ = w208618 u v t * v (β * t ^ 2) := by rw [h₂]; group

private theorem w653751 (R : v281166 u v) {t : F} (ht : t ≠ 0) :
    w345583 u v 1 * w208618 u v t = w345583 u v t⁻¹ := by
  have hu := R.w794364 t
  have w573381 := R.w040024 (-t⁻¹)
  rw [neg_neg] at w573381
  rw [R.w997208 (inv_ne_zero ht), inv_inv, w208618, ← mul_assoc, mul_inv_eq_iff_eq_mul]
  calc w345583 u v 1 * w345583 u v t = w345583 u v 1 * u t * v (-t⁻¹) * u t := by simp only [w345583, mul_assoc]
    _ = v (-t) * (w345583 u v 1 * v (-t⁻¹)) * u t := by rw [hu]; group
    _ = v (-t) * u t⁻¹ * (w345583 u v 1 * u t) := by rw [w573381]; group
    _ = v (-t) * u t⁻¹ * v (-t) * w345583 u v 1 := by rw [hu]; group

private theorem w167853 (R : v281166 u v) {s t : F} (hs : s ≠ 0) (ht : t ≠ 0) :
    w345583 u v s * w208618 u v t = w345583 u v (s * t⁻¹) := by
  have h := R.w234738 s hs t⁻¹ (inv_ne_zero ht)
  calc w345583 u v s * w208618 u v t = w345583 u v s * (w345583 u v 1)⁻¹ * (w345583 u v 1 * w208618 u v t) := by group
    _ = w345583 u v s * (w345583 u v 1)⁻¹ * (w345583 u v t⁻¹ * (w345583 u v 1)⁻¹) * w345583 u v 1 := by
      rw [R.w653751 ht]; group
    _ = w345583 u v (s * t⁻¹) := by rw [h]; group

private theorem w475915 (R : v281166 u v) {t : F} (ht : t ≠ 0) :
    w345583 u v 1 * w345583 u v t = w208618 u v (-t⁻¹) := by
  have hneg : (-1 : F) ≠ 0 := neg_ne_zero.2 one_ne_zero
  have w298152 : w345583 u v (-1) = (w345583 u v 1)⁻¹ := R.w983307 1
  have w098009 := R.w234738 (-1) hneg (-1) hneg
  rw [w298152, neg_mul_neg, one_mul, mul_inv_cancel] at w098009
  have w728137 := R.w234738 t⁻¹ (inv_ne_zero ht) (-1) hneg
  rw [w298152, mul_neg_one] at w728137
  calc w345583 u v 1 * w345583 u v t = w345583 u v 1 * w208618 u v t * w345583 u v 1 * 1 := by rw [w208618]; group
    _ = w345583 u v t⁻¹ * w345583 u v 1 *
        ((w345583 u v 1)⁻¹ * (w345583 u v 1)⁻¹ * ((w345583 u v 1)⁻¹ * (w345583 u v 1)⁻¹)) := by
      rw [R.w653751 ht, w098009]
    _ = w208618 u v (-t⁻¹) := by rw [w208618, ← w728137]; group

private theorem w044522 {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 = 0) :
    w247924 u v g = w208618 u v (g 1 1) * v (g 0 1 * g 1 1) := ite_eq_left h

private theorem w743250 {g : SpecialLinearGroup (Fin 2) F} (h : g 1 0 ≠ 0) :
    w247924 u v g = v (g 0 0 / g 1 0) * w345583 u v (g 1 0) * v (g 1 1 / g 1 0) := ite_eq_right h

private theorem w115853 (b : F) : w247924 u v (w427728 b) = v b := by
  rw [w044522 (w201245 b)]
  simp [w208618]

private theorem w422695 (R : v281166 u v) : w247924 u v 1 = 1 := by
  have h : (1 : SpecialLinearGroup (Fin 2) F) = w427728 0 := by apply w511444 <;> simp
  rw [h, w115853, R.w440933]

private theorem w891411 (R : v281166 u v) : w247924 u v (w345583 w059592 w427728 1) = w345583 u v 1 := by
  obtain ⟨w659096, -, w903798, w577983⟩ := w255501 (one_ne_zero (α := F))
  rw [w743250 (by rw [w903798]; exact one_ne_zero), w659096, w903798, w577983]
  simp [R.w440933]

private theorem w172217 (R : v281166 u v) (β : F) (g : SpecialLinearGroup (Fin 2) F) :
    w247924 u v (w427728 β * g) = v β * w247924 u v g := by
  have w614099 : (w427728 β * g) 0 0 = g 0 0 + β * g 1 0 := by simp [w151112]
  have w704676 : (w427728 β * g) 0 1 = g 0 1 + β * g 1 1 := by simp [w151112]
  have w931234 : (w427728 β * g) 1 0 = g 1 0 := by simp [w151112]
  have w341140 : (w427728 β * g) 1 1 = g 1 1 := by simp [w151112]
  by_cases hc : g 1 0 = 0
  · have hd : g 1 1 ≠ 0 := by
      intro hd
      simpa [hc, hd] using w883545 g
    rw [w044522 hc, w044522 (w931234.trans hc), w704676, w341140, ← mul_assoc, R.w656904 hd, mul_assoc,
      ← R.w315343]
    congr 2
    ring
  · rw [w743250 hc, w743250 (w931234 ▸ hc), w614099, w931234, w341140, ← mul_assoc, ← mul_assoc, ← R.w315343]
    congr 3
    field_simp
    ring

private theorem w358854 (R : v281166 u v) (g : SpecialLinearGroup (Fin 2) F) :
    w247924 u v (w345583 w059592 w427728 1 * g) = w345583 u v 1 * w247924 u v g := by
  obtain ⟨w659096, w111874, w903798, w577983⟩ := w255501 (one_ne_zero (α := F))
  set W : SpecialLinearGroup (Fin 2) F := w345583 w059592 w427728 1
  have w614099 : (W * g) 0 0 = -g 1 0 := by simp [w151112, w659096, w111874]
  have w704676 : (W * g) 0 1 = -g 1 1 := by simp [w151112, w659096, w111874]
  have w931234 : (W * g) 1 0 = g 0 0 := by simp [w151112, w903798, w577983]
  have w341140 : (W * g) 1 1 = g 0 1 := by simp [w151112, w903798, w577983]
  have w557112 := w883545 g
  by_cases hc : g 1 0 = 0
  ·
    have w437290 : g 0 0 * g 1 1 = 1 := by linear_combination w557112 + g 0 1 * hc
    have hd : g 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one w437290
    have ha : g 0 0 = (g 1 1)⁻¹ := eq_inv_of_mul_eq_one_left w437290
    rw [w044522 hc, w743250 (w931234 ▸ left_ne_zero_of_mul_eq_one w437290), w614099, w931234, w341140, hc, neg_zero,
      zero_div, R.w440933, one_mul, ← mul_assoc, R.w653751 hd, ha, div_inv_eq_mul]
  by_cases ha : g 0 0 = 0
  ·
    have hb : g 0 1 = -(g 1 0)⁻¹ := by
      field_simp
      linear_combination -w557112 + g 1 1 * ha
    rw [w743250 hc, w044522 (w931234.trans ha), w704676, w341140, ha, zero_div, R.w440933, one_mul, ← mul_assoc,
      R.w475915 hc, hb, neg_mul_neg, div_eq_mul_inv]
  ·
    have hs : -(g 0 0 / g 1 0) ≠ 0 := neg_ne_zero.2 (div_ne_zero ha hc)
    have ht : -(g 1 0)⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hc)
    have hleft : (-(g 0 0 / g 1 0))⁻¹ = -g 1 0 / g 0 0 := by field_simp
    have hmid : -(g 0 0 / g 1 0) * (-(g 1 0)⁻¹)⁻¹ = g 0 0 := by field_simp
    have hright : -g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2 + g 1 1 / g 1 0 = g 0 1 / g 0 0 := by
      field_simp
      linear_combination w557112
    rw [w743250 hc, w743250 (w931234 ▸ ha), w614099, w931234, w341140]
    symm
    calc w345583 u v 1 * (v (g 0 0 / g 1 0) * w345583 u v (g 1 0) * v (g 1 1 / g 1 0))
        = w345583 u v 1 * v (g 0 0 / g 1 0) * w345583 u v (g 1 0) * v (g 1 1 / g 1 0) := by group
      _ = u (-(g 0 0 / g 1 0)) * (w345583 u v 1 * w345583 u v (g 1 0)) * v (g 1 1 / g 1 0) := by
        rw [R.w040024]; group
      _ = v (-g 1 0 / g 0 0) * w345583 u v (-(g 0 0 / g 1 0)) * (v (-g 1 0 / g 0 0) * w208618 u v (-(g 1 0)⁻¹)) *
          v (g 1 1 / g 1 0) := by
        rw [R.v102015 hs, R.w475915 hc, hleft]; group
      _ = v (-g 1 0 / g 0 0) * (w345583 u v (-(g 0 0 / g 1 0)) * w208618 u v (-(g 1 0)⁻¹)) *
          (v (-g 1 0 / g 0 0 * (-(g 1 0)⁻¹) ^ 2) * v (g 1 1 / g 1 0)) := by
        rw [R.w656904 ht]; group
      _ = v (-g 1 0 / g 0 0) * w345583 u v (g 0 0) * v (g 0 1 / g 0 0) := by
        rw [R.w167853 hs ht, hmid, ← R.w315343, hright]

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
  have w305320 : ∀ β : F, w427728 β ∈ R.w036980 := fun β g => by
    rw [R.w172217, w115853]
  have w695095 : w345583 w059592 w427728 (1 : F) ∈ R.w036980 := fun g => by
    rw [R.w358854, R.w891411]
  have w807491 : ∀ a : F, w059592 a ∈ R.w036980 := fun a => by
    rw [← R.w036980.mul_mem_cancel_right w695095, ← w247053]
    exact R.w036980.mul_mem w695095 (w305320 _)
  have htop : ⊤ ≤ R.w036980 := by
    rw [← w271858, Subgroup.closure_le]
    rintro _ (⟨a, rfl⟩ | ⟨b, rfl⟩)
    exacts [w807491 a, w305320 b]
  exact htop (Subgroup.mem_top x) g

private theorem w995535 (R : v281166 u v) (a : F) : w247924 u v (w059592 a) = u a := by
  have h := congrArg (w247924 u v) (w247053 a)
  rw [R.w671615, R.w671615, R.w891411, w115853, R.w040024, neg_neg] at h
  exact (mul_right_cancel h).symm
end v281166

theorem w685308 {F G : Type} [Field F] [Group G] (u v : F → G) (hu : ∀ a b, u (a + b) = u a * u b)
    (w573381 : ∀ a b, v (a + b) = v a * v b)
    (h₁ : ∀ t ≠ 0, ∀ a, w345583 u v t * u a = v (-a / t ^ 2) * w345583 u v t)
    (h₂ : ∀ t ≠ 0, ∀ b, w345583 u v t * v b = u (-(t ^ 2 * b)) * w345583 u v t)
    (h₃ : ∀ s ≠ 0, ∀ t ≠ 0, w345583 u v s * (w345583 u v 1)⁻¹ * (w345583 u v t * (w345583 u v 1)⁻¹) =
      w345583 u v (s * t) * (w345583 u v 1)⁻¹) :
    ∃ ρ : SpecialLinearGroup (Fin 2) F →* G, (∀ a, ρ (w059592 a) = u a) ∧ ∀ b, ρ (w427728 b) = v b :=
  have R : v281166 u v := ⟨hu, w573381, h₁, h₂, h₃⟩
  ⟨MonoidHom.mk' (w247924 u v) R.w671615, R.w995535, v281166.w115853⟩
end w357961.w080701
