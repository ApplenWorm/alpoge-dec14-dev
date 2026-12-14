module

public import P.M41036

@[expose] public section

open Finset Filter Topology

namespace w357961.w209440

variable {P : Type} (G : w615083 P)

def w172597 : Prop :=
  ∀ (a b q : P) (r k : ℝ), r ∈ Set.Ioo (0 : ℝ) 1 → 0 < G.d a b → 0 < G.d q (G.w281695 a b r) →
    HasDerivAt (fun s => G.d q (G.w281695 a b s)) (-k * G.d a b) r → 1 ≤ |k|

variable {G}

private theorem w172597.w181764 (h : w172597 G) (a b q : P) {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : DifferentiableAt ℝ (fun s => G.d q (G.w281695 a b s)) r) :
    G.d q (G.w281695 a b r) ≤ max (G.d q a - r * G.d a b) (G.d q b - (1 - r) * G.d a b) := by
  by_cases h0 : G.d q (G.w281695 a b r) = 0
  · have := (G.w765257 a b r (Set.Ioo_subset_Icc_self hr)).1
    have := G.w707229 a q (G.w281695 a b r)
    exact le_max_of_le_left (by linarith [G.v866139 a q])
  obtain ⟨k, hk⟩ := w963491 G hab hd
  have h1 := h a b q r k hr hab (lt_of_le_of_ne (G.w147118 _ _) (Ne.symm h0)) hk
  obtain ⟨ha, hb⟩ := w891566 (G.w335284 a b q) hr hk
  simp only [w132621, w945087] at ha hb
  rcases le_abs.1 h1 with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hr.1.le hab.le)
    exact le_max_of_le_left (by linarith)
  · have := mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.2 hr.2.le) hab.le)
    exact le_max_of_le_right (by linarith)

theorem w172597.w456294 (h : w172597 G) (a b q : P) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.w281695 a b s) ≤ max (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b) := by
  rcases (G.w147118 a b).eq_or_lt with hab | hab
  · have := (G.w765257 a b s hs).1
    have : s * G.d a b = 0 := by rw [← hab, mul_zero]
    exact le_max_of_le_left (by linarith [G.w707229 q a (G.w281695 a b s)])
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, w458178, h4⟩ : ∃ η, 0 < η ∧ η * G.d a b = ε / 2 :=
    ⟨ε / (2 * G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.w973105 a b q (r₁ := min 1 (s + η))
    (le_max_left 0 (s - η))
    (max_lt (lt_min one_pos (by linarith [hs.1])) (lt_min (by linarith [hs.2]) (by linarith)))
    (min_le_left _ _)
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
  obtain ⟨⟨hr0, hsr⟩, hr1, hrs⟩ := hr
  have w721173 := h.w181764 a b q ⟨hr0, hr1⟩ hab hd
  have ht := G.w707229 q (G.w281695 a b r) (G.w281695 a b s)
  rw [G.w517370 a b ⟨hr0.le, hr1.le⟩ hs] at ht
  have h1 := mul_le_mul_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩ : |r - s| ≤ η) hab.le
  have h2 := mul_le_mul_of_nonneg_right (by linarith : s - r ≤ η) hab.le
  have h3 := mul_le_mul_of_nonneg_right (by linarith : r - s ≤ η) hab.le
  rw [← sub_le_iff_le_add, le_max_iff]
  rcases le_max_iff.1 w721173 with h5 | h5 <;> [left; right] <;> linarith

theorem w172597.w282220 (h : w172597 G) (a p b q : P) :
    G.d a b + G.d p q ≤ max (G.d a p + G.d b q) (G.d a q + G.d p b) := by
  have := G.v866139 p a
  have := G.v866139 q a
  have := G.v866139 q b
  have := G.v866139 b a
  rcases (G.w147118 a b).eq_or_lt with hab | hab
  · exact le_max_of_le_right (by linarith [G.w707229 p a q, G.w707229 p b a])
  obtain ⟨s, hs1⟩ : ∃ s, s * G.d a b = (G.d a b + G.d p a - G.d p b) / 2 :=
    ⟨(G.d a b + G.d p a - G.d p b) / (2 * G.d a b), by field_simp⟩
  have w939158 : s ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(mul_nonneg_iff_of_pos_right hab).1 (by linarith [G.w707229 p a b]),
      le_of_mul_le_mul_right (by linarith [G.w707229 p b a] : s * G.d a b ≤ 1 * G.d a b) hab⟩
  have hp := (h.w456294 a b p w939158).trans (max_le le_rfl (by linarith))
  have hq := h.w456294 a b q w939158
  have := G.w707229 p (G.w281695 a b s) q
  have := G.v866139 (G.w281695 a b s) q
  rcases le_max_iff.1 hq with h1 | h1
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

theorem w994660 (h : ¬w172597 G) {O : w724855} (hG : G.v974137 O) : w303269 O := by
  unfold w172597 at h
  push_neg at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := w386434 hk
  obtain ⟨F, -, hF, -⟩ := G.w773758 a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  exact ⟨F, hF O hG⟩

end w357961.w209440
