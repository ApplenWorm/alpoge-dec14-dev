module
public import P.M06901
import Mathlib.Tactic.Module

public section

noncomputable section

namespace w439130.w611278.w141474

open w439130.v587466

variable {B K ι : Type} [CommRing B] [Field K] [Algebra B K]

private theorem w195422 {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [Module B M] [Algebra B A] (D : Derivation B A M) (s u v : A) :
    (s ^ 3 * u) • D v = (s * (s * u)) • D (s * v) - (s * u * (s * v)) • D s := by
  rw [D.leibniz]
  module

private def w109905 (y : ι → K) (c : ι) (s : K) : Prop :=
  s ∈ w667821 B y c ∧ s ≠ 0 ∧ s⁻¹ ∈ w208618 B y

private theorem w109905.mul {y : ι → K} {c : ι} {s t : K} (hs : w109905 (B := B) y c s)
    (ht : w109905 (B := B) y c t) : w109905 (B := B) y c (s * t) :=
  ⟨mul_mem hs.1 ht.1, mul_ne_zero hs.2.1 ht.2.1, mul_inv s t ▸ mul_mem hs.2.2 ht.2.2⟩

private theorem w511528 (y : ι → K) (c : ι) : w109905 (B := B) y c 1 :=
  ⟨one_mem _, one_ne_zero, by rw [inv_one]; exact one_mem _⟩

private theorem w254420 {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι) {t : K}
    (ht : t ∈ w208618 B y) : ∃ s, w109905 (B := B) y c s ∧ s * t ∈ w667821 B y c := by
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨a, b⟩, rfl⟩ := hx
    refine ⟨y b / y c, ⟨w834210 y b c, div_ne_zero (hy b) (hy c), ?_⟩, ?_⟩
    · rw [inv_div]
      exact w106943 B y c b
    · rw [mul_comm, div_mul_div_cancel₀ (hy b)]
      exact w834210 y a c
  | algebraMap r =>
    exact ⟨1, w511528 y c, by rw [one_mul]; exact Subalgebra.algebraMap_mem _ r⟩
  | add t t' _ _ ht ht' =>
    obtain ⟨s, hs, hst⟩ := ht
    obtain ⟨s', hs', hst'⟩ := ht'
    refine ⟨s * s', hs.mul hs', ?_⟩
    rw [show s * s' * (t + t') = s' * (s * t) + s * (s' * t') by ring]
    exact add_mem (mul_mem hs'.1 hst) (mul_mem hs.1 hst')
  | mul t t' _ _ ht ht' =>
    obtain ⟨s, hs, hst⟩ := ht
    obtain ⟨s', hs', hst'⟩ := ht'
    refine ⟨s * s', hs.mul hs', ?_⟩
    rw [mul_mul_mul_comm]
    exact mul_mem hst hst'

private theorem w442089 {y : ι → K} (hy : ∀ a, y a ≠ 0) (c : ι)
    (F : Finset K) (hF : ∀ t ∈ F, t ∈ w208618 B y) :
    ∃ s, w109905 (B := B) y c s ∧ ∀ t ∈ F, s * t ∈ w667821 B y c := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, w511528 y c, by simp⟩
  | insert t F _ ih =>
    obtain ⟨s, hs, hst⟩ := w254420 hy c (hF t (Finset.mem_insert_self t F))
    obtain ⟨s', hs', w903689⟩ := ih fun t' ht' => hF t' (Finset.mem_insert_of_mem ht')
    refine ⟨s * s', hs.mul hs', fun t' ht' => ?_⟩
    rcases Finset.mem_insert.1 ht' with rfl | ht'
    · rw [mul_right_comm]
      exact mul_mem hst hs'.1
    · rw [mul_assoc]
      exact mul_mem hs.1 (w903689 t' ht')

private theorem w280567 {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    [Module B M] [Algebra B A] (D : Derivation B A M) (s : A) {m : ℕ} (u v : Fin m → A) :
    s ^ 3 • ∑ i, u i • D (v i) =
      ∑ i, (s * (s * u i)) • D (s * v i) - (∑ i, s * u i * (s * v i)) • D s := by
  simp_rw [Finset.smul_sum, Finset.sum_smul, ← Finset.sum_sub_distrib, smul_smul,
    w195422]

theorem w097885 : w749713 := by
  intro B K ι ν _ _ _ g y P c hy hP m u v h
  classical
  obtain ⟨s, ⟨hsC, hs0, w941848⟩, hsF⟩ := w442089 (B := B) hy c
    (Finset.univ.image (fun i => (u i : K)) ∪ Finset.univ.image fun i => (v i : K)) (by
      intro t ht
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at ht
      rcases ht with ⟨i, rfl⟩ | ⟨i, rfl⟩
      exacts [(u i).2, (v i).2])
  let w782478 : w667821 B y c := ⟨s, hsC⟩
  let r i : w667821 B y c := ⟨s * u i, hsF _ (by simp)⟩
  let x i : w667821 B y c := ⟨s * v i, hsF _ (by simp)⟩
  have hC := hP (m + 1) (Fin.cons (-∑ i, r i * x i) fun i => w782478 * r i) (Fin.cons w782478 x) fun j => by
    have hK := w280567 (P.deriv j) s (fun i => (u i : K)) fun i => (v i : K)
    simp only [smul_eq_mul] at hK
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, r, x, w782478, Subalgebra.coe_mul,
      Subalgebra.coe_neg, AddSubmonoidClass.coe_finsetSum]
    linear_combination s ^ 3 * h j - hK
  let _ : Algebra (w667821 B y c) (w208618 B y) := (w950279 B y c).toAlgebra
  have : IsScalarTower B (w667821 B y c) (w208618 B y) := .of_algebraMap_eq fun _ => rfl
  let w605006 : w208618 B y := ⟨s, w550644 B y c hsC⟩
  have hunit : IsUnit w605006 := isUnit_iff_exists_inv.2 ⟨⟨s⁻¹, w941848⟩, Subtype.ext (mul_inv_cancel₀ hs0)⟩
  have w239453 (a : w667821 B y c) (ω : Ω[w208618 B y⁄B]) :
      a • ω = algebraMap (w667821 B y c) (w208618 B y) a • ω :=
    (algebraMap_smul _ a ω).symm
  have hs : algebraMap (w667821 B y c) (w208618 B y) w782478 = w605006 := rfl
  have hr i : algebraMap (w667821 B y c) (w208618 B y) (r i) = w605006 * u i := rfl
  have hx i : algebraMap (w667821 B y c) (w208618 B y) (x i) = w605006 * v i := rfl
  have hT := congrArg (KaehlerDifferential.map B B (w667821 B y c) (w208618 B y)) hC
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_add, map_sum, map_zero,
    LinearMap.map_smul, KaehlerDifferential.map_D, w239453, map_neg, map_mul, hs, hr, hx] at hT
  rw [← (hunit.pow 3).smul_eq_zero, w280567, ← hT, neg_smul]
  abel

end w439130.w611278.w141474
