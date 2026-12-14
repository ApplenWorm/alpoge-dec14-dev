import P.M74285

noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701

theorem w200545 : w544833 := by
  intro Γ Δ Θ T Z E h hE
  obtain ⟨I, hI⟩ := (h.1.v908891 h.2.1).v908891 hE
  have w277076 : DependsOn T (I : Set v642603) := fun _ _ e => congrArg (fun x => x.1.1) (hI e)
  have w517678 : DependsOn Z (I : Set v642603) := fun _ _ e => congrArg (fun x => x.1.2) (hI e)
  have w073611 : DependsOn (v908891 E T) (I : Set v642603) := fun _ _ e =>
    Prod.ext (congrArg Prod.snd (hI e)) (congrArg (fun x => x.1.1) (hI e))
  obtain ⟨σ, I', w215328, hσ⟩ := w070184 I ∅
  have w556512 : DependsOn (w205776 σ Z) (I' : Set v642603) := by
    simpa using hσ.v006956 (Finset.disjoint_empty_left _) (Z := Z) (by simpa using w517678)
  have w821279 : Disjoint I I' := (w215328.mono_right Finset.subset_union_left).symm
  have law : w294322 (v908891 T (w205776 σ Z)) (v908891 T Z) :=
    w063112.w083852 (w188743 w277076 w556512 w821279) h (fun _ => rfl)
      (w063112.w846984 h.2.1 σ)
  obtain ⟨g, hg⟩ := conj' (h.1.v908891 (h.2.1.w205776 σ)) (h.1.v908891 h.2.1) law
  have hT : w205776 g T = T := congrArg (fun W ω => (W ω).1) hg
  have w512847 : w205776 g (w205776 σ Z) = Z := congrArg (fun W ω => (W ω).2) hg
  refine ⟨g, hT, ?_⟩
  have key := (w188743 w073611 w556512 w821279).w205776 g
  rwa [show w205776 g (v908891 E T) = v908891 (w205776 g E) (w205776 g T) from rfl, hT, w512847] at key

end w439130.E.w999802
