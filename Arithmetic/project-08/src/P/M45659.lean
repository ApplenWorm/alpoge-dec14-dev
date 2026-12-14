module
public import P.M04836

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.Field.v155653
open w351061 NumberField Height MvPolynomial Module
open w439130.V w439130.V.w618655 w439130.V.w618655.Field

namespace w424374

theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  have w759487 : id ≤ G := fun n =>
    show n ≤ G n from (show n ≤ n + 2 by omega).trans ((Nat.le_self_pow (by omega) (n + 2)).trans (hG.2 n))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact hG.1.iterate i (Function.id_le_iterate_of_id_le w759487 k b)

theorem w616064 {G G' : ℕ → ℕ} (hL : Lift G G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  (w496146 hL.1 hi b).trans (hL.2 b)

theorem w586498 {τ : Type} {e e' : ℕ} {H : MvPolynomial τ ℤ} (h : v992012 e H) (he : e ≤ e') : v992012 e' H :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right two_pos he)⟩

theorem w211533 {τ F : Type} [CommRing F] {e e' : ℕ} {t : τ → F} (h : w536890 e t) (he : e ≤ e') :
    w536890 e' t := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, w586498 hb he, hz⟩

theorem w652693 {τ F : Type} [Field F] [NumberField F] {e e' : ℕ} {r : ℝ} {t : τ → F}
    (h : w739731 e r t) (he : e ≤ e') : w739731 e' r t := by
  obtain ⟨H, hH, hd, hc, hz⟩ := h
  exact ⟨H, hH, hd.trans he, hc, hz⟩

theorem w040736 {γ τ K F : Type} [CommRing K] [CommRing F] {c' : γ → K} {x' : τ → K} {c : γ → F}
    {x : τ → F} (h : w440010 (Sum.elim c' x') (Sum.elim c x)) : w440010 x' x := by
  intro f hf
  have := h (rename Sum.inr f) (by rwa [aeval_rename, Sum.elim_comp_inr])
  rwa [aeval_rename, Sum.elim_comp_inr] at this

theorem w392457 (F : Type) [Field F] [NumberField F] : 0 ≤ 1 + Real.log |(discr F : ℝ)| := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  linarith [Real.log_nonneg h]

theorem w552000 {F : Type} [Field F] [NumberField F] (y : F) : 0 ≤ ht y :=
  div_nonneg (zero_le_logHeight₁ y) (Nat.cast_nonneg _)

end w424374

open w424374 in
theorem w785453 : w665151 := by
  intro hTU w437969 w531083 w462405 w743664 w497603 w617340 w831082 w703352 G G' hL w080602 w082438 w252588 w755951 hSR g σ ν _ _ _ _ ρ S hcard hρ hS F _ _ g' r hg' hr x v c hT w552858 hV hdisc hc
  have hG := hL.1
  obtain ⟨X, c', x', w065508, w029736, w712974, hSp, w401770⟩ := w252588 g σ ν F ρ S x v c hcard hρ hS hT w552858
  by_cases hind : AlgebraicIndependent ℚ (x' ∘ .inl)
  swap
  · exact .inl (w211533 (w531083 G hG w080602 g σ ν F S X c' x' c x w712974 hSp hind)
      (w616064 hL (by norm_num) g))
  obtain ⟨v', hT', hv', w513829⟩ := w743664 G hG w080602 w082438 g σ ν ρ S X c' x' hcard hρ w712974 w401770
    (w437969 σ ν X.K F ρ x' x (w040736 hSp) hT.2.1)
  obtain ⟨K₀, _, _, ι, w107538, x₀, e, hFG, w169984, w083319⟩ := w617340 hTU w703352 σ ν X.K ρ x' v' hT' hind
  obtain ⟨𝒢, w614938, w956333, hrel⟩ :=
    w831082 G hG w080602 hSR g σ ν S X c' x' v' w065508 K₀ ι w107538 x₀ e hcard w029736 w712974 hv' w513829 hFG w169984 w083319
  rcases w462405 G hG w080602 w755951 g σ ν S X c' x' 𝒢 w712974 w614938 F c x hSp with hE | ⟨z, w893298, w100591, hzx⟩
  · exact .inr (.inl (w211533 hE (w616064 hL (by norm_num) g)))
  have w107972 := w497603 hTU σ ν X.K F ρ z x' v' x v hT' hT hzx fun s l => w893298 _ (w956333 s l)
  have hle : (G^[60] g' : ℝ) ≤ G' g' := by exact_mod_cast w616064 hL (by norm_num) g'
  refine .inr (.inr (w652693 (hrel F g' r hg' hr z x v c w893298 hzx w100591 w107972 hV ?_ ?_)
    (w616064 hL (by norm_num) g)))
  · exact (mul_le_mul_of_nonneg_right hle (w392457 F)).trans hdisc
  · exact fun j => (mul_le_mul_of_nonneg_right hle (w552000 _)).trans (hc j)

end w439130.v262029.w374723.Field.v155653
