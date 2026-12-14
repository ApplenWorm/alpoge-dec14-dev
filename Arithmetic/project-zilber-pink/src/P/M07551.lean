import P.M28939

set_option autoImplicit false
noncomputable section
namespace w056784
open w810138 w228282 w299695
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w323743.mono {g r M R R' : ℕ} {𝔲 : Sub r} {D : v974137 g r M 𝔲} (h : w323743 D R) (l : R ≤ R') : w323743 D R' :=
  ⟨⟨h.1.1.trans l, h.1.2.trans l⟩, h.2.1.trans l, fun i => (h.2.2.1 i).trans l, h.2.2.2.trans (Submodule.span_mono
    fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩
theorem w622667 {g r N N' : ℕ} {𝔥 : Lie (g + r)} (h : w117227 𝔥 N) (l : N ≤ N') : w117227 𝔥 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨a, B, b, c⟩ => ⟨a, B, fun i j => (b i j).trans (Nat.cast_le.2 l), c⟩)⟩

def w865545 : Prop := ∀ g M, v080436 9 g M → w524132 M ∧ v080436 7 g M ∧ ∀ r 𝔲 (D : v974137 g r M 𝔲),
  F.Spec (w982834 g r) D.θ D.w060384 D.v657442 D.w632472 (w882505 M) ∧ ∀ R, w863139 g r M R → D.w632472 (w982834 g r) (E 9 R)

theorem w395300 (w187845 : w572068) (w573453 : w865545) (pt : w848255) (dg : w933264) (all : w866334) : w133879 := by
  intro g M lv r 𝔲 D R w785716
  obtain ⟨bM, w180261, s⟩ := w573453 g M lv
  have w595790 : w524132 R := (bM.E 95).mono w785716.1.1
  have w097175 : ∀ S N N', N ≤ N' → D.w632472 S N → D.w632472 S N' := fun S N N' l ⟨𝔥, T, a, b, c⟩ => ⟨𝔥, T, a, w622667 b l, c⟩
  have p := pt g M lv r 𝔲 D _ (w785716.mono (w633640 1 R))
  beta_reduce at p
  rw [w579519] at p
  have l : ∀ {k}, k ≤ 30 → E k R ≤ E (600 * ((g + r) ^ 2 + 2) + 1) R := fun h => w848451 (by omega) R
  have h := all _ _ _ _ _ _ _ _ _ R _ D.model (s r 𝔲 D).1 w595790 (by simpa using w785716.2.1) (w633640 _ R)
    (w097175 _ _ _ (l (by norm_num)) ((s r 𝔲 D).2 R w785716.1))
    (fun S ⟨𝔥, T, a, _, c⟩ => let ⟨N, b⟩ := (w187845 g r).1 𝔥; ⟨N, 𝔥, T, a, b, c⟩) w097175 (fun N => by
      have u := Nat.pow_le_pow_right (show 0 < N + 2 by omega) (l le_rfl)
      obtain ⟨a, b⟩ := dg g M w180261 r 𝔲 D R w785716 N
      refine ⟨a.trans u, fun S x y c => ?_⟩
      obtain ⟨P, p1, ⟨⟨k, w456038, w475049⟩, p2⟩, w042049⟩ := b S x y c
      exact ⟨P, p1, ⟨⟨k, w456038.trans u, w475049⟩, p2⟩, w042049⟩) p
  rw [w579519] at h
  intro μ hμ 𝒢 h𝒢 a d H ha
  obtain ⟨ω, a1, a2⟩ := h μ hμ 𝒢 h𝒢 a d H ha
  refine ⟨ω, a1.trans (pow_le_pow_right₀ ?_ (w848451 (by omega) R)), a2⟩
  obtain ⟨k, _, y, -, -, h⟩ := ha
  have : 0 ≤ w642562.ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) d]

end w056784
