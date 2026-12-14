module
public import P.M84531
public import P.M86186
public import P.M72409
public import P.M22722

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655 w651656 w473788

theorem w607723 : w651656 := by
  intro G G' w513829 hT w282145 S g θ hS K₀ _ _ _ _ Z w737203 ζ T₀ w512847 w336062 L _ _ _ _ δ o b T hδ
  classical
  have hG : w767388 G := w513829.1
  have hba : ∀ l, IsAlgebraic (IntermediateField.adjoin S.E (Set.range fun t : T => b t)) (b l) :=
    fun l => w592472 hδ.2.2.1 (hδ.2.2.2 l)
  obtain ⟨Ω, _, _, _, _, _, i₀, i₁, w972207, t, hxh, hxo, w141934, w858085, w979298, hcard, w731994, hva, hyi⟩ :=
    w885311 S Z w737203 ζ T₀ w512847.1 w512847.2.1 w512847.2.2.1 w512847.2.2.2 w336062 δ o b T hδ.1 hδ.2.1 hδ.2.2.1
  obtain ⟨C, _, _, _, _, _, _, _, κ, w484959, R, hκ, w770581, hRb, w428503, hR, hka, w223827⟩ :=
    w928166 S hG hT w282145 hS Z w737203 ζ T₀ w512847 δ o b T hδ i₀ i₁ w972207 t hxh hxo w141934 w858085 w979298 w731994 hva hyi
  have hxi : AlgebraicIndependent S.E fun s : T₀ => w972207 s := w731994.comp Sum.inl Sum.inl_injective
  have w439582 : (T₀ \ t).card + T.card ≤ T₀.card := by
    rw [Finset.card_sdiff_of_subset w979298]
    have := Finset.card_le_card w979298
    omega
  have hgen : ∀ (M : Type) [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M]
      (X : S.G.v294081 M), (S.G.map S.homogeneous (i₀.restrictScalars S.k) Z +
        S.G.map S.homogeneous (i₁.restrictScalars S.k) δ).w440010 S.E X := by
    intro M _ _ _ _ X
    have h1 := (v294081.w486827 (E := S.E) hxh w512847.2.1 hxo w512847.1.2.1).2 w858085
    exact h1.trans (w104839 S w336062 M X)
  have hle : G^[40] g ≤ G' g := (v383889.lift (i := 0) w513829).le le_rfl (by norm_num)
  refine ⟨R, C, inferInstance, inferInstance, inferInstance, κ,
    fun l => ⟨⟨(hRb l).1.trans hle, fun k => ((hRb l).2 k).mono hle⟩, w428503 l⟩, ?_⟩
  intro M _ _ _ _ X x hX w151711
  refine ⟨fun η y hκη w843660 hη hyo l => ?_, fun hM hlead => ?_⟩
  · have w217862 := w688286 S δ b T hδ.2.1 hba _ w737203 w972207 hxh hxo T₀ hxi κ w484959 hκ w770581 t hka w439582
      w223827 M X x hX w151711 η y hκη w843660 hη hyo
    obtain ⟨Q, hQ⟩ : ∃ Q, optionEquivLeft ℤ (Fin (S.r + 1)) Q = R l := ⟨_, AlgEquiv.apply_symm_apply _ _⟩
    let f : Option (Fin (S.r + 1)) → Fin (S.r + 1) ⊕ Fin (S.r + 1) := fun o => o.elim (Sum.inr l) Sum.inl
    have w000881 : ∀ {K : Type} [CommRing K] (v w : Fin (S.r + 1) → K),
        (R l).eval₂ (aeval v).toRingHom (w l) = aeval (Sum.elim v w) (rename f Q) := by
      intro K _ v w
      have e : (fun o : Option (Fin (S.r + 1)) => o.elim (w l) v) = Sum.elim v w ∘ f := by
        funext o
        cases o <;> rfl
      rw [← hQ, w468602, aeval_rename, e]
    have h0 := w217862 (MvPolynomial.map (algebraMap ℤ S.E) (rename f Q))
      (by rw [aeval_map_algebraMap, ← w000881]; exact hR l)
    rw [aeval_map_algebraMap, ← w000881] at h0
    exact h0
  · exact w359871 S δ _ w737203 w972207 hxh hxo w512847.1.1 hgen κ w484959 hκ w770581 R hR w223827 M X x hX w151711 hlead

end w387988.w430892
