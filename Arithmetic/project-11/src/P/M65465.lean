import P.M46214
import P.M81211

noncomputable section
namespace w403962.w233010.w854193
open MvPolynomial w357961.w560388.w846893
open w357961.w560388.w846893.w270500 (w405203 w195429 w023259 w682818)

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (r m : ℕ)

omit [Fact p.Prime] in
private theorem w154664 :
    w392405 p K r m = rename (w405203 (Sum.inl : Fin 2 → w937576 r)
      (w103486 := w158898 2 (m + 1)) (dep := fun _ : w937576 r => m + 1) fun _ => rfl) :=
  w195429 (p := p) _

private theorem w542921 (i : Fin 2) :
    WittVector.map (w392405 p K r m).toRingHom (w317477 p (w158898 2 (m + 1)) K i) =
      w317477 p (fun _ : w937576 r => m + 1) K (.inl i) := by
  rw [w154664]
  exact w023259 _ i

private theorem w562632 (f : MvPolynomial (Fin 2) K) :
    w392405 p K r m (w199037 p _ K f) = w199037 p _ K (rename Sum.inl f) := by
  have key : (w392405 p K r m).comp (w199037 p (w158898 2 (m + 1)) K) =
      (w199037 p (fun _ : w937576 r => m + 1) K).comp (rename Sum.inl) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, rename_X, w199037, w199037, aeval_X, aeval_X, map_pow,
      ← w542921 p K r m i, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key f

omit [Fact p.Prime] in
private theorem w899353 (τ : w937576 r → ℝ) (γ : ℝ) (P : v129527 K (w158898 2 (m + 1)))
    (hP : P ∈ w271546 p _ K (fun i => τ (.inl i)) γ) : w392405 p K r m P ∈ w271546 p _ K τ γ := by
  rw [w154664]
  exact w682818 (ω := τ) _ hP

end

theorem w439643 : w909268 := fun p _ K _ r m =>
  ⟨w899353 p K r m, w562632 p K r m⟩

end w403962.w233010.w854193
