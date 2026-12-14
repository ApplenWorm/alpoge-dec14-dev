module
public import P.M71284
public import P.M81457

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466 v767560 w904492

variable {K : Type} [Field K] [Infinite K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable {w700772 : Type}

open Classical in
def w207014 {ι : Type} (cls : w700772 → OnePoint K) (w501155 : w700772 → w559729 M) (y : ι → w700772) (v : OnePoint K) : w559729 M :=
  if h : ∃ i, cls (y i) = v then w501155 (y h.choose) else 0

open Classical in
def w585096 {ι : Type} [Fintype ι] (cls : w700772 → OnePoint K) (w501155 : w700772 → w559729 M) (y : ι → w700772) : w250134 p M :=
  v090231 p (Finset.univ.image (cls ∘ y)) (w207014 cls w501155 y)

variable {p}

theorem w374098 {ι : Type} {cls : w700772 → OnePoint K} (w501155 : w700772 → w559729 M) {y : ι → w700772}
    (hy : Function.Injective (cls ∘ y)) (i : ι) : w207014 cls w501155 y (cls (y i)) = w501155 (y i) := by
  classical
  have h : ∃ i', cls (y i') = cls (y i) := ⟨i, rfl⟩
  unfold w207014
  rw [dif_pos h]
  have hi : h.choose = i := hy h.choose_spec
  rw [hi]

open Classical in
theorem w192950 {ι : Type} [Fintype ι] {cls : w700772 → OnePoint K} (w501155 : w700772 → w559729 M) {y : ι → w700772}
    (hy : Function.Injective (cls ∘ y)) (f : OnePoint K → w559729 M → ℝ) :
    ∑ v ∈ Finset.univ.image (cls ∘ y), f v (w207014 cls w501155 y v) = ∑ i, f (cls (y i)) (w501155 (y i)) := by
  classical
  rw [Finset.sum_image (fun a _ b _ h => hy h)]
  exact Finset.sum_congr rfl fun i _ => by simp only [Function.comp, w374098 w501155 hy i]

open Classical in
theorem w790926 {ι : Type} [Fintype ι] [DecidableEq ι] {cls : w700772 → OnePoint K} (w501155 : w700772 → w559729 M) {y : ι → w700772}
    (hy : Function.Injective (cls ∘ y)) (i₀ : ι) :
    dist (w585096 p cls w501155 y) (w585096 p cls w501155 fun i : {i // i ≠ i₀} => y i) ≤ w225675 (w501155 (y i₀)) := by
  classical
  set y' : {i // i ≠ i₀} → w700772 := fun i => y i with hy'
  have w376249 : Function.Injective (cls ∘ y') := fun a b h => Subtype.ext (hy h)
  set N := Finset.univ.image (cls ∘ y) with hN
  set N' := Finset.univ.image (cls ∘ y') with hN'
  set z' : OnePoint K → w559729 M := fun v => if v = cls (y i₀) then 0 else w207014 cls w501155 y v with hz'
  have hnot : cls (y i₀) ∉ N' := by
    simp only [N', Finset.mem_image, Finset.mem_univ, true_and, Function.comp, not_exists]
    intro i hi
    exact i.2 (hy hi)
  have w627888 : N = insert (cls (y i₀)) N' := by
    ext v
    simp only [N, N', Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Function.comp]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h : i = i₀
      · left; rw [h]
      · right; exact ⟨⟨i, h⟩, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨i₀, rfl⟩
      · exact ⟨i, rfl⟩
  have w763468 : ∀ v ∈ N', z' v = w207014 cls w501155 y' v := by
    intro v w573381
    simp only [N', Finset.mem_image, Finset.mem_univ, true_and, Function.comp] at w573381
    obtain ⟨i, rfl⟩ := w573381
    have w713276 : cls (y' i) ≠ cls (y i₀) := fun h => i.2 (hy h)
    simp only [z', if_neg w713276]
    rw [w374098 w501155 w376249 i]
    exact w374098 w501155 hy (i : ι)
  have h0 : z' (cls (y i₀)) = 0 := by simp [z']
  have w498103 : ∀ ξ : w250134 p M, w628217.w943908 N z' ξ = w628217.w943908 N' (w207014 cls w501155 y') ξ := by
    intro ξ
    unfold w628217.w943908
    rw [w627888, Finset.sum_insert hnot, h0, w628217.w831344, zero_add,
      Finset.sum_congr rfl fun v w573381 => by rw [w763468 v w573381]]
  have H := w518792 p N (w207014 cls w501155 y)
  have H' := w518792 p N' (w207014 cls w501155 y')
  have H'' : w628217.w421156 N z' (v090231 p N' (w207014 cls w501155 y')) :=
    ⟨H'.fin, fun ξ hξ => (w498103 ξ).le.trans (H'.le ξ hξ), (w498103 _).trans H'.eq⟩
  refine (H.v591684 H'').trans (le_of_eq ?_)
  rw [w627888, Finset.sum_insert hnot, h0]
  rw [Finset.sum_eq_zero (fun v w573381 => ?_), add_zero]
  · rw [w374098 w501155 hy i₀]
    rfl
  · have w713276 : v ≠ cls (y i₀) := fun h => hnot (h ▸ w573381)
    simp [z', if_neg w713276]

open Classical in
theorem w006789 {ι : Type} [Fintype ι] (cls : w700772 → OnePoint K) {w501155 : w700772 → w559729 M} (y : ι → w700772) {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (w833458 : ∀ θ, w225675 (w501155 θ) ≤ ℓ) : w225675 (w585096 p cls w501155 y) ≤ Fintype.card ι * ℓ := by
  classical
  unfold w585096
  rw [w722065 p _ _ OnePoint.infty]
  refine (w575052 p _ _ _).trans ?_
  have h1 : ∀ v ∈ Finset.univ.image (cls ∘ y), w225675 (w207014 cls w501155 y v) ≤ ℓ := by
    intro v _
    unfold w207014
    split_ifs
    · exact w833458 _
    · simpa using hℓ
  refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
  rw [nsmul_eq_mul]
  have hc : ((Finset.univ.image (cls ∘ y)).card : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  exact mul_le_mul_of_nonneg_right hc hℓ

theorem w694708 {Θ : Type} [Fintype Θ] [Nonempty Θ] {k : ℕ} (j : Fin k) (F : (Fin k → Θ) → ℝ) :
    (𝔼 x : Fin k → Θ, 𝔼 θ : Θ, F (Function.update x j θ)) = 𝔼 x : Fin k → Θ, F x := by
  classical
  let e : (Fin k → Θ) × Θ ≃ (Fin k → Θ) × Θ :=
    { toFun := fun q => (Function.update q.1 j q.2, q.1 j)
      invFun := fun q => (Function.update q.1 j q.2, q.1 j)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have h1 : (∑ q : (Fin k → Θ) × Θ, F (Function.update q.1 j q.2)) = ∑ q : (Fin k → Θ) × Θ, F q.1 :=
    Equiv.sum_comp e (fun q => F q.1)
  simp only [Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
  have hΘ : (Fintype.card Θ : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [Fintype.expect_eq_sum_div_card, ← Finset.sum_div, h1]
  rw [← Finset.mul_sum]
  field_simp

end w883580
