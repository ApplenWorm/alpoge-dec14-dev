module
public import P.M72203

@[expose] public section

noncomputable section
namespace w439130.One
open Matrix

namespace w635145

variable {q : ℕ} [Fact q.Prime]

theorem w310470 {r t : ℚ} (hr : 0 ≤ padicValRat q r) (ht : 0 ≤ padicValRat q t) :
    0 ≤ padicValRat q (r + t) := by
  by_cases h : r + t = 0
  · simp [h]
  · exact (le_min hr ht).trans (padicValRat.min_le_padicValRat_add h)

theorem w297001 {r t : ℚ} (hr : 0 ≤ padicValRat q r) (ht : 0 ≤ padicValRat q t) :
    0 ≤ padicValRat q (r * t) := by
  by_cases h₁ : r = 0
  · simp [h₁]
  by_cases h₂ : t = 0
  · simp [h₂]
  rw [padicValRat.mul h₁ h₂]
  exact add_nonneg hr ht

theorem w177701 {n : ℕ} (c : Fin (n + 1) → ℚ) :
    ∃ (a₀ : Fin (n + 1)) (m : Fin (n + 1) → ℚ), m a₀ = 0 ∧
      ∀ a ≠ a₀, c a = m a * c a₀ ∧ 0 ≤ padicValRat q (m a) := by
  by_cases h : ∃ a, c a ≠ 0
  · obtain ⟨a₀, ha₀, w159613⟩ := Finset.exists_min_image (Finset.univ.filter fun a => c a ≠ 0)
      (fun a => padicValRat q (c a)) (by obtain ⟨a, ha⟩ := h; exact ⟨a, by simpa using ha⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₀ w159613
    refine ⟨a₀, fun a => if a = a₀ then 0 else c a / c a₀, by simp, fun a ha => ?_⟩
    simp only [ha, ite_false]
    refine ⟨(div_mul_cancel₀ _ ha₀).symm, ?_⟩
    by_cases hc : c a = 0
    · simp [hc]
    · rw [padicValRat.div hc ha₀]
      exact sub_nonneg.mpr (w159613 a hc)
  · push Not at h
    exact ⟨0, 0, rfl, fun a _ => by simp [h a]⟩

theorem w276119 {n : ℕ} (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ) (a₀ : Fin (n + 1))
    (m : Fin (n + 1) → ℚ) (hm : m a₀ = 0) :
    (Matrix.of fun a j => C a j - m a * C a₀ j).det = C.det := by
  have hE : (Matrix.of fun a j => C a j - m a * C a₀ j) =
      (1 + replicateCol (Fin 1) (-m) * replicateRow (Fin 1) (Pi.single a₀ (1 : ℚ))) * C := by
    ext a j
    simp [Matrix.mul_apply, replicateCol, replicateRow, Pi.single_apply, sub_eq_add_neg, add_mul,
      Finset.sum_add_distrib, Matrix.one_apply, ite_mul]
  rw [hE, det_mul]
  erw [det_one_add_replicateCol_mul_replicateRow]
  simp [dotProduct, Pi.single_apply, hm]

theorem w862442 {n : ℕ} {ι : Type} (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ)
    (V : Matrix (Fin (n + 1)) ι ℚ) (a₀ : Fin (n + 1)) (m : Fin (n + 1) → ℚ) (a : Fin (n + 1)) (l : ι) :
    ((Matrix.of fun a j => C a j - m a * C a₀ j) * V) a l = (C * V) a l - m a * (C * V) a₀ l := by
  simp [Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]

end w635145

open w635145 in
theorem w465092 : w635145 := by
  intro ι s q x V C hq hrows
  have := Fact.mk hq
  choose c w173639 hc using hrows
  obtain ⟨a₀, m, hm₀, hm⟩ := w177701 (q := q) c
  refine ⟨Matrix.of fun a j => C a j - m a * C a₀ j, a₀, w276119 C a₀ m hm₀, ?_, ?_⟩
  · refine ⟨c a₀, w173639 a₀, fun l => ?_⟩
    rw [w862442, hm₀, zero_mul, sub_zero]
    exact hc a₀ l
  · intro a ha l
    obtain ⟨hca, w960052⟩ := hm a ha
    have key : ((Matrix.of fun a j => C a j - m a * C a₀ j) * V) a l / x l =
        ((C * V) a l / x l - c a * padicValRat q (x l)) +
          (-m a) * ((C * V) a₀ l / x l - c a₀ * padicValRat q (x l)) := by
      rw [w862442, hca]
      ring
    rw [key]
    refine w310470 (hc a l) (w297001 ?_ (hc a₀ l))
    rwa [padicValRat.neg]

end w439130.One
