import P.M14858
import P.M54676

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

namespace w614281

def v037707 {L : Type} [Field L] {S : w753444 L} (I : S.v463352 S) : (∀ i, S.K i) →ₐ[L] (∀ i, S.K i) :=
  Pi.algHom L S.K fun i => (I.φ i).symm.toAlgHom.comp (Pi.evalAlgHom L S.K (I.π i))

theorem w718830 {L : Type} [Field L] {S : w753444 L} (I : S.v463352 S) : Function.Bijective (v037707 I) := by
  refine ⟨fun f g h => funext fun j => ?_, fun g => ⟨I.π.piCongrLeft S.K fun i => I.φ i (g i), funext fun i => ?_⟩⟩
  · obtain ⟨i, rfl⟩ := I.π.surjective j
    exact (I.φ i).symm.injective (congrFun h i)
  · exact (I.φ i).symm_apply_eq.2 (Equiv.piCongrLeft_apply_apply S.K I.π (fun i => I.φ i (g i)) i)

end w614281

theorem w433850 : w234341 := by
  intro _ hM L Ω F _ _ _ _ _ _ t hb hg C b S M hm _ hk γ hγ
  choose σ hσ using hk γ hγ
  have hinj : Function.Injective σ := fun i i' h =>
    hm.inj (Valuation.ext fun f => by rw [← hσ i, h, hσ i'])
  obtain ⟨I, w674330, w399631, w514551, w532452, w760360, w852352, -⟩ := hM.action L Ω F t hb C.X b S M hm.pre S M hm.pre (v939934 C γ)
    (fun x => γ.commutes ⟨_, C.N.1.algebraMap_mem (algebraMap L _ x)⟩) (fun c => (hγ c).symm)
    (.ofBijective σ hinj.bijective_of_finite) hσ
  have w573381 : ∀ i f, M.v (I.π i) (C.ρ γ f) = M.v i f := w674330 ▸ hσ
  let G : v298013 S := ⟨I, (AlgEquiv.ofBijective _ (w614281.w718830 I)).symm, .ofBijective _ w852352, fun f i => by
    have := congrFun ((AlgEquiv.ofBijective _ (w614281.w718830 I)).apply_symm_apply f) i
    exact (I.φ i).symm_apply_eq.1 this, fun _ => rfl, w514551⟩
  refine ⟨G, fun k => ?_, w760360⟩
  have hρ : ∀ (k : ℕ) f, (v939934 C (γ ^ (k + 1))).σ f = C.ρ γ ((v939934 C (γ ^ k)).σ f) := fun k f => by
    change C.ρ _ f = (C.ρ γ * C.ρ (γ ^ k)) f
    rw [← map_mul, pow_succ']
  have h0 : (v939934 C (γ ^ 0)).σ = 1 := by
    change C.ρ _ = 1
    rw [pow_zero, map_one]
  induction k with
  | zero =>
    refine ⟨fun i f => by rw [h0]; rfl, fun i i' f y hi _ hy => ?_, fun β x => ?_⟩
    · obtain rfl : i = i' := hi
      rw [h0]
      exact hy
    · have : x.v412612 (v939934 C (γ ^ 0)) = x := w877358.w876567 (by
        ext a
        change (v939934 C (γ ^ 0)).σ.symm a ∈ x.R ↔ _
        rw [h0]
        rfl)
      rw [this]
      rfl
  | succ k ih =>
    refine ⟨fun i f => ?_, fun i i' f y hi hf hy => ?_, fun β x => ?_⟩
    · rw [hρ, pow_succ', Equiv.Perm.mul_apply, ← ih.v i f]
      exact w573381 _ _
    · rw [pow_succ', Equiv.Perm.mul_apply] at hi
      subst hi
      rw [hρ, pow_succ', AlgEquiv.mul_apply]
      refine (G.map _ _).trans ?_
      rw [ih.red i _ f y rfl hf hy]
      exact (w399631 _ _ ((ih.v i f).trans_le hf)).symm
    · have : x.v412612 (v939934 C (γ ^ (k + 1))) = (x.v412612 (v939934 C (γ ^ k))).v412612 (v939934 C γ) :=
        w877358.w876567 (by
          ext a
          obtain ⟨a, rfl⟩ := (v939934 C (γ ^ (k + 1))).σ.surjective a
          change (v939934 C (γ ^ (k + 1))).σ.symm _ ∈ x.R ↔ (v939934 C (γ ^ k)).σ.symm ((C.ρ γ).symm _) ∈ x.R
          rw [RingEquiv.symm_apply_apply, hρ, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply])
      rw [this, pow_succ', Equiv.Perm.mul_apply, ← ih.cls β x]
      exact w532452 _ _

end w439130.w902588.w526801
