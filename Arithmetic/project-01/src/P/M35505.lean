import P.M48317
import P.M22059
set_option autoImplicit false

namespace w249175.P.w668725
open w249175.P.v261831

theorem move {g : ℕ} {I J G T : Type} [Fintype I] [Fintype J] [AddCommGroup G] [AddCommGroup T] {e : Q →+* ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
    {u : AddSubgroup ((Fin g → ℂ) × G)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ} {y : G → I → Q} (f : w890150 e Λ u H ϑ y)
    (θ : G ≃+ T) (σ : I ≃ J) (x : T → J → Q) (p : ∀ P, w478944 (y P) (x (θ P) ∘ σ)) :
    ∃ u', w890150 e Λ u' H (fun z => ϑ z ∘ σ.symm) x := by
  obtain ⟨u', m⟩ : ∃ u' : AddSubgroup ((Fin g → ℂ) × T), ∀ z a, (z, a) ∈ u' ↔ (z, θ.symm a) ∈ u :=
    ⟨u.comap ((AddMonoidHom.id _).prodMap θ.symm.toAddMonoidHom), fun _ _ => Iff.rfl⟩
  have k : ∀ z, (∃ a, (z, a) ∈ u) → ∃ a, (z, a) ∈ u' := fun z ⟨a, h⟩ => ⟨θ a, (m _ _).2 (by rwa [θ.symm_apply_apply])⟩
  refine ⟨u', ⟨f.base.w502884, f.base.w314679, fun a => (f.base.w069986 _).imp fun z h => (m z a).2 h, ⟨fun z => ?_, fun a h => ?_⟩,
      fun z n n0 h => k z (f.base.tor z n n0 h)⟩,
    ⟨f.w589363.w735293, differentiable_pi.2 fun j => differentiable_pi.1 f.w589363.diff (σ.symm j),
      fun l hl => (f.w589363.w443008 l hl).imp fun χ h => ⟨h.1, fun z => funext fun j => congrFun (h.2 z) (σ.symm j)⟩⟩,
    fun z h => f.ne z (v037707 σ h), fun z a h => ?_, fun z w c h => f.inj z w c (v037707 σ h), fun z c η h => k z (f.all z c _ (all e σ h))⟩
  · rw [m, map_zero]
    exact f.base.ker.1 z
  · exact θ.symm.map_eq_zero_iff.1 (f.base.ker.2 _ ((m _ _).1 h))
  · obtain ⟨κ, hκ⟩ := f.val z _ ((m _ _).1 h)
    obtain ⟨c, -, hc⟩ := p (θ.symm a)
    rw [θ.apply_symm_apply] at hc
    exact ⟨_, val e σ hκ hc⟩

theorem v910903 (mod : v824674) (w670872 : w994896) (vr : w361501) (w090126 : w255795) {ι T D : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup D] {k : w036667} [NumberField k]
    {R β : ℕ} {x : T → ι → Q} {ξ : D → ι → Q} {τ : D →+ T} (M : w794653 k R β x ξ τ) (e : Q →+* ℂ) :
    ∃ (A : w439130.w611278.w864268 k) (_ : v106995 A (Fintype.card ι)) (θ : w207321 A ≃+ T), (∀ a, w878349 k (x a) → ∃ P, θ (up A P) = a) ∧
      ∃ (Λ : AddSubgroup (Fin A.dim → ℂ)) (u H ϑ : _), w890150 e Λ u H ϑ x := by
  obtain ⟨L, G, q, -⟩ := mod ι T D k R β x ξ τ M
  obtain ⟨A, c, θ, σ, h1, h2, -⟩ := vr k ι T x L q.w778835 q.w824653 M.inj (fun y w253539 h => M.cut y w253539 fun p hp => by
    obtain ⟨P, hP⟩ := v489398 p
    have := hP 1 y
    rw [one_smul, one_pow, one_mul] at this
    exact this.symm.trans (h P fun a c => (hP c _).trans (mul_eq_zero_of_right _ (hp a)))) M.w455305.w403806 fun γ a =>
      (w670872 ι T D k R β x ξ τ M γ.toRingEquiv fun z m => γ.commutes ⟨z, m⟩).elim fun ρ h => ⟨ρ a, h a⟩
  obtain ⟨y, Ω, j, Λ, u, E⟩ := w090126 k A _ c e
  obtain ⟨H, ϑ, t1, -, t2, w823203, w748634, w874698⟩ := E.w456816
  obtain ⟨u', f⟩ := move ⟨E.base, t1, t2, w823203, w748634, w874698⟩ θ σ x (h1 y E.w074208)
  exact ⟨A, c, θ, h2, Λ, u', H, _, f⟩

end w249175.P.w668725

theorem w249175.P.w358394 (mod : w249175.v824674) (w670872 : w249175.w994896) (vr : w249175.w361501) (w090126 : w249175.w255795) : w249175.w102575 := by
  intro ι T D _ _ _ k R β x ξ τ M e
  have : NumberField k := @NumberField.mk k _ _ M.fd
  obtain ⟨A, -, -, -, h⟩ := w249175.P.w668725.v910903 mod w670872 vr w090126 M e
  exact ⟨_, h⟩
