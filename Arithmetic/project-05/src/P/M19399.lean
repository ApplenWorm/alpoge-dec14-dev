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

private theorem w172597.w181764 (h : w172597 G) (a b q : P) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : DifferentiableAt ℝ (fun s => G.d q (G.w281695 a b s)) r) :
    G.d q (G.w281695 a b r) ≤ max (G.d q a - r * G.d a b) (G.d q b - (1 - r) * G.d a b) := by
  rcases (G.w147118 q (G.w281695 a b r)).eq_or_lt with h0 | h0
  · have h1 := G.w707229 a q (G.w281695 a b r)
    rw [(G.w765257 a b r (Set.Ioo_subset_Icc_self hr)).1, G.v866139 a q] at h1
    exact le_max_of_le_left (by linarith)
  obtain ⟨k, hk⟩ := w963491 G hab hd
  have ht := w891566 (G.w335284 a b q) hr hk
  simp only [w132621, w945087] at ht
  rcases le_abs.1 (h a b q r k hr hab h0 hk) with h1 | h1
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos hr.1 hab).le
    exact le_max_of_le_left (by linarith [ht.1])
  · have := mul_le_mul_of_nonneg_left h1 (mul_pos (sub_pos.2 hr.2) hab).le
    exact le_max_of_le_right (by linarith [ht.2])

theorem w172597.w456294 (h : w172597 G) (a b q : P) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.w281695 a b s) ≤ max (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b) := by
  rcases (G.w147118 a b).eq_or_lt with hab | hab
  · have h1 := G.w707229 q a (G.w281695 a b s)
    rw [(G.w765257 a b s hs).1] at h1
    rw [← hab] at h1 ⊢
    exact le_max_of_le_left (by linarith)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨η, hη, w527560⟩ : ∃ η > 0, 2 * (η * G.d a b) = ε := ⟨ε / (2 * G.d a b), by positivity, by field_simp⟩
  obtain ⟨r, hr, hd⟩ := G.w973105 a b q (r₀ := max 0 (s - η)) (r₁ := min 1 (s + η))
    (le_max_left ..) (by simp only [max_lt_iff, lt_min_iff]; refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hs.1, hs.2])
    (min_le_left ..)
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hr
  have w290580 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1.1, hr.2.1⟩
  have hrs : |r - s| ≤ η := abs_le.2 ⟨by linarith [hr.1.2], by linarith [hr.2.2]⟩
  have h1 := G.w707229 q (G.w281695 a b r) (G.w281695 a b s)
  rw [G.w517370 a b (Set.Ioo_subset_Icc_self w290580) hs] at h1
  have h2 := mul_le_mul_of_nonneg_right hrs hab.le
  have h3 := mul_le_mul_of_nonneg_right (le_abs_self (r - s)) hab.le
  have h4 := mul_le_mul_of_nonneg_right (neg_abs_le (r - s)) hab.le
  rcases le_max_iff.1 (h.w181764 a b q w290580 hab hd) with h5 | h5
  · linarith [le_max_left (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]
  · linarith [le_max_right (G.d q a - s * G.d a b) (G.d q b - (1 - s) * G.d a b)]

theorem w172597.w282220 (h : w172597 G) (a p b q : P) :
    G.d a b + G.d p q ≤ max (G.d a p + G.d b q) (G.d a q + G.d p b) := by
  have hap := G.w707229 p a b
  have w539633 := G.w707229 p b a
  rw [G.v866139 b a] at w539633
  obtain ⟨s, hs, w123988⟩ : ∃ s ∈ Set.Icc (0 : ℝ) 1, G.d p a - s * G.d a b = G.d p b - (1 - s) * G.d a b := by
    rcases (G.w147118 a b).eq_or_lt with hab | hab
    · exact ⟨0, Set.left_mem_Icc.2 zero_le_one, by linarith⟩
    · refine ⟨(G.d a b + G.d p a - G.d p b) / 2 / G.d a b,
        ⟨div_nonneg (by linarith) hab.le, (div_le_one hab).2 (by linarith)⟩, ?_⟩
      rw [sub_mul, div_mul_cancel₀ _ hab.ne']
      ring
  have hp := h.w456294 a b p hs
  rw [← w123988, max_self] at hp
  have hpq := G.w707229 p (G.w281695 a b s) q
  rw [G.v866139 (G.w281695 a b s) q] at hpq
  rw [G.v866139 a p, G.v866139 b q, G.v866139 a q]
  rcases le_max_iff.1 (h.w456294 a b q hs) with hq | hq
  · exact le_max_of_le_right (by linarith)
  · exact le_max_of_le_left (by linarith)

theorem w994660 (h : ¬w172597 G) {O : w724855} (hG : G.v974137 O) : w303269 O := by
  simp only [w172597, not_forall, not_le] at h
  obtain ⟨a, b, q, r, k, hr, hab, hq, hd, hk⟩ := h
  obtain ⟨θ, hθ, rfl⟩ := w386434 hk
  obtain ⟨F, -, hF, -⟩ := G.w773758 a b q r θ hr hθ hab hq hd _ _ _ !₂[0, 1] rfl rfl rfl (by simp)
  exact ⟨F, hF O hG⟩

end w357961.w209440
