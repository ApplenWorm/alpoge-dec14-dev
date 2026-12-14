import P.M20782

set_option autoImplicit false
open MvPolynomial
namespace w675311

theorem w870133 : w566127 → w198649 → w202802 → v732650 → w587113 → w984768 → w844654 → w709329 := by
  intro w537204 w733344 gg tg fl w590779 ga s N n d a b θ tor
  obtain ⟨⟨e, -, he⟩, tb⟩ := w537204.w553143 s N d
  have w685942 : ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A] (D : Derivation k A A) (F : w572068 s N A) β α,
      (w553143 d (w814801 D F) β).coeff α = D (F.coeff (e β α)) := fun k A _ _ _ D F β α =>
    (he A _ β α).trans (((w537204.w547636 s N A F).2.2.2.2.2.2.2.2.2 k D).1 _)
  refine ⟨⟨fun _ _ F => w371974 n d a b F, fun _ _ F h => ⟨h.w248965, h.nice.1, h.trans⟩,
    fun L _ _ F g h => (((w733344 s N n d a b L F).1 h).1 g).1, fun K L _ _ _ φ F => (w733344 s N n d a b K F).2 L φ,
    fun A E _ _ _ _ _ _ F h => (gg s N n d a b A E F h).imp fun u x => ⟨x.1, fun L _ φ y _ => x.2 L φ y⟩,
    fun p k E _ _ _ _ F₀ δ₀ w281695 hyp => ?_⟩, fun _ _ _ => Iff.rfl⟩
  haveI : CharZero k := (algebraMap k ℂ).charZero
  haveI : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨T₁, f₁, h₁⟩ := w537204.w822424 N d p E _ (w553143 d F₀) (fun i => w553143 d (w814801 (δ₀ i) F₀))
    (fun β => ⟨(tb E F₀ w281695.w248965).1 β, fun i =>
      (tb E _ (((w537204.w547636 s N E F₀).2.2.2.2.2.2.2.2.2 k (δ₀ i)).2.1 d w281695.w248965)).1 β⟩) (fun v w573381 => by
    have e1 : ∑ i, v i • w553143 d (w814801 (δ₀ i) F₀) = w553143 d (w814801 (∑ i, v i • δ₀ i) F₀) := funext fun β =>
      MvPolynomial.ext _ _ fun α => by
        rw [Finset.sum_apply, coeff_sum, w685942]
        refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_)
          (map_sum ((Pi.evalAddMonoidHom (fun _ : E => E) (F₀.coeff (e β α))).comp Derivation.coeFnAddMonoidHom) _ _).symm
        rw [Pi.smul_apply, coeff_smul, w685942]
        rfl
    obtain ⟨Y, hY⟩ := tg s N n d a b k E F₀ _ w281695 (e1 ▸ w573381)
    exact hyp v Y hY)
  obtain ⟨T₂, f₂, h₂⟩ := w537204.w780749 N n d a b E _ (w553143 d F₀) w281695.nice.1
  refine ⟨T₁ ∪ T₂, f₁.union f₂, fun A F δ fg hT hF hδ φ => ?_⟩
  subst hF
  have sub : ∀ x ∈ T₁ ∪ T₂, x ∈ Set.range (A.val : A →+* E) := fun x m => ⟨⟨x, hT m⟩, rfl⟩
  have c1 : w910061 (A.val : A →+* E) (w553143 d F) = w553143 d (map (A.val : A →+* E) F) := funext fun β =>
    MvPolynomial.ext _ _ fun α => by rw [w910061, coeff_map, he, he, coeff_map]
  have c2 : ∀ i, w910061 (A.val : A →+* E) (w553143 d (w814801 (δ i) F)) = w553143 d (w814801 (δ₀ i) (map (A.val : A →+* E) F)) := fun i =>
    funext fun β => MvPolynomial.ext _ _ fun α => by
      rw [w910061, coeff_map, w685942, w685942, coeff_map]
      exact hδ i _
  have w002935 := h₂ A _ (w553143 d F) Subtype.val_injective (fun x m => sub x (.inr m)) c1
  haveI : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 fg
  refine Fintype.linearIndependent_iff.2 fun v w573381 => congrFun (h₁ A _ (w553143 d F) (fun i => w553143 d (w814801 (δ i) F))
    Subtype.val_injective (fun x m => sub x (.inl m)) c1 c2 ℂ (φ : A →+* ℂ) v ?_)
  obtain ⟨r, Φ, w575353, rfl, hΦ⟩ := fl p k A δ φ v
  obtain ⟨w087246, w105579⟩ := w590779 s N n d a b 1 k A F _ Φ w002935 Metric.isOpen_ball fun x => (hΦ x).1
  replace w105579 := w105579 p δ v 0 (fun _ => 1) fun x => (hΦ x).2
  obtain ⟨Y, w223984, y2⟩ := tor 1 _ _ w087246 0 (Metric.mem_ball_self w575353) (fun _ => 1) (by
    rw [w456816, w105579, map_sum]
    simpa only [map_smul, w526106] using w573381)
  rw [w105579] at y2
  have w357546 := ((w537204.gen N A _ (w553143 d F)).2.2.2 ℂ (Φ 0 : A →+* ℂ)).2.2.2 n d a b w002935
  exact ga N _ d _ _ _ Y w357546.1 w357546.2.1 w223984 y2

end w675311
