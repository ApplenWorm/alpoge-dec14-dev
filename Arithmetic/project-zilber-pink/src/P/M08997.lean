module
public import P.M39298
public import P.M02695
public import P.M44989

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal Kronecker
namespace w883580.Field
open w357961

namespace w522079

section w406757
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)

theorem w305285 {κ ι : Type} (f : κ → ι) : v675756 b (w996693 L f) = w996693 ℚ (Prod.map f id) := by
  ext ⟨k, a⟩ ⟨i, c⟩
  by_cases hi : i = f k <;> by_cases hc : c = a <;>
    simp [v675756, w996693, hi, hc, Finsupp.single_apply]

theorem w067265 (R : Type) [CommRing R] {ι κ : Type} (e : ι ≃ κ) : w223589 R e = w996693 R e.symm := by
  ext k i
  unfold w223589 w996693
  by_cases hk : e i = k
  · rw [if_pos hk, if_pos (by rw [← hk, Equiv.symm_apply_apply])]
  · rw [if_neg hk, if_neg (fun h' => hk (by rw [h', Equiv.apply_symm_apply]))]

end w406757

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem v598649 : (0 : ℝ) < Fintype.card h.D := by
  haveI : Nonempty h.D := h.b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem w207173 (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.w530411 S') =
      v746865.v639631 (Equiv.sumProdDistrib κ κ' h.D).symm (v746865.w550236 (h.e κ S) (h.e κ' S')) := by
  have w082701 : w996693 ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D) * w996693 ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm = 1 := by
    rw [w970506, show (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ ⇑(Equiv.sumProdDistrib κ κ' h.D)) = id from
      funext (Equiv.sumProdDistrib κ κ' h.D).symm_apply_apply, w382120]
  have hst : w996693 ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm * w996693 ℚ ⇑(Equiv.sumProdDistrib κ κ' h.D) = 1 := by
    rw [w970506, show (⇑(Equiv.sumProdDistrib κ κ' h.D) ∘ ⇑(Equiv.sumProdDistrib κ κ' h.D).symm) = id from
      funext (Equiv.sumProdDistrib κ κ' h.D).apply_symm_apply, w382120]
  have h1 : (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ (Sum.inl : κ × h.D → κ × h.D ⊕ κ' × h.D)) =
      Prod.map Sum.inl id := by
    funext x; rfl
  have h2 : (⇑(Equiv.sumProdDistrib κ κ' h.D).symm ∘ (Sum.inr : κ' × h.D → κ × h.D ⊕ κ' × h.D)) =
      Prod.map Sum.inr id := by
    funext x; rfl
  show _ = v747052.Sub.map (w223589 ℚ (Equiv.sumProdDistrib κ κ' h.D).symm) (v747052.Sub.w530411 (h.e κ S) (h.e κ' S'))
  rw [v747052.Sub.w747032 S S', map_inf, h.w578560, h.w578560, w305285, w305285, v747052.Sub.w747032 (h.e κ S),
    w067265, Equiv.symm_symm, v747052.Sub.w922803 w082701 hst, v747052.Sub.v584414, v747052.Sub.v915491,
    v747052.Sub.v915491, w970506, w970506, h1, h2]

end w522079

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem w587097 (S : h.W.M.Sub κ) (hS : h.W.v968609 S) : h.w445346 S ≤ 0 := by
  unfold w445346
  exact div_nonpos_of_nonpos_of_nonneg (h.deg.nonpos _ (h.w918207 S hS)) (Nat.cast_nonneg _)

theorem w280171 (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') (hS : h.W.v968609 S) (hS' : h.W.v968609 S') :
    h.w445346 (S.w530411 S') = h.w445346 S + h.w445346 S' := by
  unfold w445346
  have hW := h.w918207 S hS
  have hW' := h.w918207 S' hS'
  rw [w522079.w207173, h.deg.reindex _ _ (v747052.v968609.w530411 hW hW'), h.deg.w530411 _ _ hW hW', add_div]

theorem w756016 (σ : κ ≃ κ') (S : h.W.M.Sub κ) (hS : h.W.v968609 S) :
    h.w445346 (S.map (w223589 L σ)) = h.w445346 S := by
  unfold w445346
  have hm : v675756 h.b (w223589 L σ) = w223589 ℚ (σ.prodCongr (Equiv.refl h.D)) := by
    rw [w522079.w067265, w522079.w067265, w522079.w305285]
    rfl
  rw [h.e_map, hm]
  congr 1
  exact h.deg.reindex _ _ (h.w918207 S hS)

theorem w792546 (g : w354531 v642603) (S : h.W.M.Sub κ) (hS : h.W.v968609 S) :
    h.w445346 ((h.W.act.hom g).app κ S) = h.w445346 S := by
  unfold w445346
  rw [h.w921794, h.deg.act g _ (h.w918207 S hS)]

end Ext

end w883580.Field
