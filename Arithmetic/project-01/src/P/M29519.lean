import P.M48317
import P.M31350
set_option autoImplicit false

open Matrix w249175.P.v463352 in
theorem w249175.P.v939934 (hk : w249175.w678707) (w457948 : w249175.v824674) (cn : w249175.w102575) (w779923 : w249175.w447751) (w419095 : w249175.w324977) (w621253 : w249175.w586541) (w408590 : w249175.w365217) : w249175.w007594 := by
  intro ι T D _ _ _ k R β x ξ τ m e g Λ u H ϑ W ρ J Γ s F w279451 cp w630743 w367541 w628036 de st w776711
  obtain ⟨L, G, eq, -⟩ := w457948 ι T D k R β x ξ τ m
  obtain ⟨g', Λ', u', H', w769879, F₀⟩ := cn ι T D k R β x ξ τ m (e.comp s.toRingHom)
  have F' : w890150 e Λ' u' H' w769879 fun a => s ∘ x a := ⟨F₀.base, F₀.w589363, F₀.ne, F₀.val, F₀.inj, fun z c η o => F₀.all z c (s.symm ∘ η)
    (o.trans (congrArg (c • ·) (funext fun i => congrArg e (s.apply_symm_apply (η i)).symm)))⟩
  obtain ⟨N, n1, w570428⟩ := w779923 g ι T e Λ u H ϑ x F L s g' Λ' u' H' w769879 Γ eq.w778835 F' de w776711
  obtain ⟨f, f1, f2⟩ := w419095.1 g ι T e Λ u H ϑ x F g' ι T e Λ' u' H' w769879 _ F' rfl N n1
  have w207706 : ∀ a ∈ Γ, f a = a := fun a o => (F.base.w069986 a).elim fun z p => w118672 F'.base (f1 z a p) (w570428 z a o p)
  have e1 : Nᴴ * H' * N = H := w621253 g ι T e Λ u H ϑ x F W ρ ι _ _ Γ w279451 f2 de st
    ((w408590 ι T D k R β x ξ τ m).subset fun a o => ⟨w628036 a o.1, o.2⟩)
    (w855216 Γ fun a o => ((hk ι ι (x (f a)) (x a)).2.2.1 s.toRingHom).trans (congrArg (fun b => ht (x b)) (w207706 a o)))
  have c1 := w344779 F₀.base F₀.w589363 F₀.ne F₀.val J w630743 w367541
  have d1 := w301269 N F₀.w589363.diff
  choose M hM using fun i => cp (fun z => w769879 (N *ᵥ z) i) (differentiable_pi.1 d1 i) fun l o z => by
    rw [← e1, w676138, w676138]
    exact (congrArg (fun w => w769879 w i) (mulVec_add N z l)).trans (congrFun (c1 _ (n1 l o) _) i)
  obtain ⟨P, hP⟩ := v957874 F.base F.w589363 F.ne F.val (y := fun a => s ∘ x (f a)) d1 (fun z => F₀.ne _) (fun z a p => F'.val _ _ (f1 z a p)) (Matrix.of M)
    fun z => funext fun i => hM i z
  refine ⟨P, fun a o => ?_⟩
  have := hP a
  rwa [w207706 a o] at this
