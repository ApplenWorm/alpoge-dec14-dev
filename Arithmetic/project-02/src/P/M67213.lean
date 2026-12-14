import P.M64002
import P.M59038

noncomputable section

namespace w439130.v917244.w306963

open MvPolynomial w439130.V.w618655 NumberField Height Module w351061
open Fintype (card)

namespace v999155

variable {ι κ μ ν F : Type} [Field F] [NumberField F] (D : v999155 ι κ μ ν F)
  [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]

theorem w178394 (hom : ∀ c, (D.v952775 c).IsHomogeneous (D.v957260 c) ∧ (D.den c).IsHomogeneous (D.v957260 c)) (l : D.T) :
    aeval D.t (D.den l.1) * D.x l = aeval D.t (D.v952775 l.1) ∧ aeval D.t (D.den l.1) ≠ 0 := by
  obtain ⟨hN, hD⟩ := hom l.1
  have hx := D.w344097 l
  rw [D.w556276 hD, D.w556276 hN] at hx
  have hc : D.y D.b₀ ^ D.v957260 l.1 ≠ 0 := pow_ne_zero _ D.hb₀
  refine ⟨mul_left_cancel₀ hc (by linear_combination hx), fun h => l.2.2 ?_⟩
  rw [D.w556276 hD, h, mul_zero]

theorem w744376 (hom : ∀ c, (D.v952775 c).IsHomogeneous (D.v957260 c) ∧ (D.den c).IsHomogeneous (D.v957260 c))
    {G : ℕ → ℕ} {g : ℕ} (hQ : w332159 G) (hg1 : 1 ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ v992012 g (D.p j k))
    (hf : ∀ i, v992012 g (D.f i).1 ∧ v992012 g (D.f i).2) (hι : card ι ≤ g) (w795580 : finrank ℚ F ≤ g)
    (l : D.T) : logHeight₁ (D.x l) ≤ g * G g * (1 + logHeight D.y) := by
  obtain ⟨hxt, w378312⟩ := D.w178394 hom l
  have hb := D.w121678 hg1 hp hf l.1 (D.v930614 l)
  have hq := hQ g F ι D.t (D.x l) ⟨_, _, hb.1, hb.2, w378312, hxt⟩
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
  have w579870 : (finrank ℚ F : ℝ) ≠ 0 := hd.ne'
  have w630299 : ∀ a, ht (D.t a) ≤ logHeight D.y / finrank ℚ F := fun a => by
    have h := w838940 D.y a D.b₀
    rw [← D.w726164, w552735] at h
    rw [le_div_iff₀ hd]
    linarith
  have hsum : ∑ a, ht (D.t a) ≤ card ι * (logHeight D.y / finrank ℚ F) := by
    have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => w630299 a
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact h
  have hG : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  have hH : 0 ≤ logHeight D.y := logHeight_nonneg _
  have hι' : (card ι : ℝ) ≤ g := by exact_mod_cast hι
  have hd' : (finrank ℚ F : ℝ) ≤ g := by exact_mod_cast w795580
  have hc : (card ι : ℝ) * (logHeight D.y / finrank ℚ F) * finrank ℚ F = card ι * logHeight D.y := by
    rw [mul_assoc, div_mul_cancel₀ _ w579870]
  rw [w552735]
  calc (finrank ℚ F : ℝ) * ht (D.x l)
      ≤ finrank ℚ F * (G g * (1 + card ι * (logHeight D.y / finrank ℚ F))) := by
        refine mul_le_mul_of_nonneg_left (hq.trans ?_) hd.le
        exact mul_le_mul_of_nonneg_left (by linarith) hG
    _ = finrank ℚ F * G g + G g * card ι * logHeight D.y := by linear_combination (G g : ℝ) * hc
    _ ≤ g * G g + G g * g * logHeight D.y := by
        have h1 := mul_le_mul_of_nonneg_right hd' hG
        have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hι' hG) hH
        linarith
    _ = g * G g * (1 + logHeight D.y) := by ring

theorem w616846 (hom : ∀ c, (D.v952775 c).IsHomogeneous (D.v957260 c) ∧ (D.den c).IsHomogeneous (D.v957260 c))
    {G : ℕ → ℕ} {g : ℕ} (hQ : w332159 G) (hg1 : 1 ≤ g)
    (hp : ∀ j k, (D.p j k).IsHomogeneous (D.e j) ∧ v992012 g (D.p j k))
    (hf : ∀ i, v992012 g (D.f i).1 ∧ v992012 g (D.f i).2) (hι : card ι ≤ g) (w795580 : finrank ℚ F ≤ g) :
    ∑ l, logHeight₁ (D.x l) ≤ card D.T * (g * G g * (1 + logHeight D.y)) := by
  have h := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => D.w744376 hom hQ hg1 hp hf hι w795580 l
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  exact h

theorem w293364 {g : ℕ} (hcard : card ι + card κ + card μ + card ν ≤ g) : card D.T ≤ (g + 1) ^ 3 := by
  have hι : card ι ≤ g := by omega
  have hκ : card κ ≤ g := by omega
  have hμ : card μ ≤ g := by omega
  have hν : card ν ≤ g := by omega
  calc card D.T ≤ card (v209447 ι κ μ ν) := Fintype.card_le_of_injective (fun l : D.T => l.1) fun a b h => Subtype.ext h
    _ = card ι * card ι + (card κ * card μ * card ι + card ν) := by
        rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod]
    _ ≤ (g + 1) ^ 3 := by
        have h1 := Nat.mul_le_mul hι hι
        have h2 := Nat.mul_le_mul (Nat.mul_le_mul hκ hμ) hι
        nlinarith

end v999155

end w439130.v917244.w306963
