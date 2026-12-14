import P.M96740

noncomputable section

open Set Filter Topology

namespace w439130.w705092.w823593

variable {B X Z : Type} [TopologicalSpace B] [TopologicalSpace X] [TopologicalSpace Z]

private theorem w871308 {p : Z → B} (hp : IsCoveringMap p) {y : X → B} (hy : Continuous y) :
    IsCoveringMap fun q : {q : X × Z // y q.1 = p q.2} => q.1.1 := by
  intro x
  obtain ⟨hd, U, hxU, hU, hpU, H, hH⟩ := hp (y x)
  have mem : ∀ q : {q : X × Z // y q.1 = p q.2}, y q.1.1 ∈ U → p q.1.2 ∈ U := fun q hq => q.2 ▸ hq
  have back : ∀ u : y ⁻¹' U, ∀ i, y u.1 = p (H.symm (⟨y u.1, u.2⟩, i)).1 := fun u i => by
    rw [← hH]; simp
  let H' : ((fun q : {q : X × Z // y q.1 = p q.2} => q.1.1) ⁻¹' (y ⁻¹' U)) ≃ₜ (y ⁻¹' U) × (p ⁻¹' {y x}) :=
  { toFun := fun q => (⟨q.1.1.1, q.2⟩, (H ⟨q.1.1.2, mem q.1 q.2⟩).2)
    invFun := fun w615437 => ⟨⟨(w615437.1.1, (H.symm (⟨y w615437.1.1, w615437.1.2⟩, w615437.2)).1), back w615437.1 w615437.2⟩, w615437.1.2⟩
    left_inv := fun q => by
      have e : ((⟨y q.1.1.1, q.2⟩ : U), (H ⟨q.1.1.2, mem q.1 q.2⟩).2) = H ⟨q.1.1.2, mem q.1 q.2⟩ :=
        Prod.ext (Subtype.ext (q.1.2.trans (hH ⟨q.1.1.2, mem q.1 q.2⟩).symm)) rfl
      apply Subtype.ext; apply Subtype.ext
      simp only [e, Homeomorph.symm_apply_apply]
    right_inv := fun w615437 => by simp
    continuous_toFun := by
      refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (continuous_snd.comp (H.continuous.comp ?_))
      · exact continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
      · exact Continuous.subtype_mk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) _
    continuous_invFun := by
      refine Continuous.subtype_mk (Continuous.subtype_mk (Continuous.prodMk
        (continuous_subtype_val.comp continuous_fst) (continuous_subtype_val.comp
          (H.symm.continuous.comp (Continuous.prodMk ?_ continuous_snd)))) _) _
      exact Continuous.subtype_mk (hy.comp (continuous_subtype_val.comp continuous_fst)) _ }
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := p ⁻¹' {y x})
    ⟨hd, y ⁻¹' U, hxU, hU.preimage hy, (hU.preimage hy).preimage (continuous_fst.comp continuous_subtype_val),
      H', fun _ => rfl⟩

@[instance_reducible]
private def w636178 (A : v298554 B) (y : X → B) : MulAction A.G {q : X × A.Z // y q.1 = A.π q.2} where
  smul g q := ⟨(q.1.1, g • q.1.2), q.2.trans (A.principal.inv g q.1.2).symm⟩
  one_smul _ := Subtype.ext (Prod.ext rfl (one_smul _ _))
  mul_smul _ _ _ := Subtype.ext (Prod.ext rfl (mul_smul _ _ _))

private def w296944 (A : v298554 B) (y : X → B) (hy : Continuous y) : v298554 X := by
  letI := w636178 A y
  exact
  { G := A.G
    Z := {q : X × A.Z // y q.1 = A.π q.2}
    π := fun q => q.1.1
    principal :=
      { covering := (w871308 (isCoveringMap_iff_isCoveringMapOn_univ.2 A.principal.covering)
          hy).isCoveringMapOn
        cont := fun g => Continuous.subtype_mk ((continuous_fst.comp continuous_subtype_val).prodMk
          ((A.principal.cont g).comp (continuous_snd.comp continuous_subtype_val))) _
        inv := fun _ _ => rfl
        surj := fun x _ => by
          obtain ⟨z, hz⟩ := A.principal.surj (y x) (mem_univ _)
          exact ⟨⟨(x, z), hz.symm⟩, rfl⟩
        trans := fun q q' _ hq => by
          obtain ⟨g, hg, hu⟩ := A.principal.trans q.1.2 q'.1.2 (mem_univ _)
            (q'.2.symm.trans ((congrArg y hq).trans q.2))
          exact ⟨g, Subtype.ext (Prod.ext hq.symm hg), fun g' hg' => hu g' (congrArg (fun r => r.1.2) hg')⟩ }
    N := A.N
    residual := A.residual
    anti := A.anti
    free := A.free
    T := A.T
    t₀ := A.t₀
    c := A.c
    w292255 := A.w292255
    w475532 := A.w475532 }

private theorem w422251 (A : v298554 B) (y : X → B) (hy : Continuous y) (σ : ℂ → X) (P : A.G → Prop)
    (h : A.v858877 (y ∘ σ) P) : (w296944 A y hy).v858877 σ P := by
  refine h.mono fun r hr γ hγ hlift g hg => hr (fun θ => (γ θ).1.2) ?_ ?_ g ?_
  · exact (continuous_snd.comp continuous_subtype_val).comp_continuousOn hγ
  · exact fun θ hθ => (γ θ).2.symm.trans (congrArg y (hlift θ hθ))
  · exact congrArg (fun q => q.1.2) hg

theorem w353370 : w014785 := fun _ _ _ _ A y hy =>
  ⟨w296944 A y hy, fun σ => ⟨fun _ h => w422251 A y hy σ _ h,
    fun _ h => w422251 A y hy σ _ h⟩⟩

end w439130.w705092.w823593
