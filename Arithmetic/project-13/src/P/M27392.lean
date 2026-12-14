module

public import P.M50719

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {F : v412880 P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private theorem w099121 (hG : F.g y ≤ G) (w736210 : 0 < G) {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ}
    (hw : ∑ j, Real.exp ((F.val (w156992 (t j) y) - m j) / G) ≤ Real.exp (r / G)) {B : ℝ} {s : Finset (Fin J)}
    (hs : ∀ j ∈ s, m j ≤ B) (h0 : ∑ j ∈ s, t j ≠ 0) : F.val (w156992 (∑ j ∈ s, t j) y) ≤ r + B := by
  rw [← div_le_div_iff_of_pos_right w736210, ← Real.exp_le_exp, add_div, Real.exp_add]
  refine (F.w530107 s (nonempty_of_sum_ne_zero h0) t y hG w736210).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((sum_le_univ_sum_of_nonneg (s := s) fun _ => (Real.exp_pos _).le).trans hw) (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [← Real.exp_add, ← add_div, Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (by linarith [hs j hj]) w736210.le

theorem w909609.v100854 (hG : F.g y ≤ G) (w736210 : 0 < G) (h : w909609 F ℓ G y S r) (hS : Integral S) (B : ℝ) :
    ∃ (b : ℕ) (U : (∀ v, X v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, S x - U x = ℓ ^ b * k) ∧ B ≤ b ∧
      (U ≠ 0 → F.val (w156992 U y) ≤ r + B) := by
  classical
  obtain ⟨J, t, m, hm, ht, hw⟩ := h
  rcases le_or_gt B 0 with hB | hB
  · exact ⟨0, 0, fun _ => ⟨0, rfl⟩, fun x => by simpa using hS x, by simpa using hB, fun h => absurd rfl h⟩
  set E := ∑ j with B ≤ m j, t j with w730890
  set R := ∑ j with ¬B ≤ m j, t j with w726349
  have hsplit : S = E + R := ht.trans (sum_filter_add_sum_filter_not _ _ _).symm
  have hE : w614980 ℓ ⌈B⌉₊ E := w614980.v078602 fun j hj => (hm j).mono <| by
    rw [Int.natCast_ceil_eq_ceil hB.le]
    exact Int.ceil_le.2 (mem_filter.1 hj).2
  have hR : w614980 ℓ 0 R := by
    rw [show R = S - E by rw [hsplit, add_sub_cancel_left]]
    exact (w614980.v847335 hS).v121055 (hE.mono (Int.natCast_nonneg _))
  obtain ⟨M, hM, w126389⟩ := hR.w078311 ⌈B⌉₊
  refine ⟨⌈B⌉₊, (M : ℚ) • R, hM, w614980.w545368 (S := S - (M : ℚ) • R) ?_ fun x => ?_, Nat.le_ceil B, fun hU => ?_⟩
  · rw [hsplit, add_sub_assoc]
    exact hE.add w126389
  · obtain ⟨a, ha⟩ := hS x
    obtain ⟨b, hb⟩ := hM x
    exact ⟨a - b, by rw [Pi.sub_apply, ha, hb, Int.cast_sub]⟩
  · rw [F.smul (left_ne_zero_of_smul hU)]
    exact w099121 hG w736210 hw (fun j hj => (not_le.1 (mem_filter.1 hj).2).le) (right_ne_zero_of_smul hU)

end w357961.v174784
