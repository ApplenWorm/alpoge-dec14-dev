import P.M06449
import P.M28581
import P.M79974

set_option autoImplicit false
noncomputable section
namespace w399838.K.w891315
open MvPolynomial w399838.w060607

theorem w022064 (K : Type) [Field K] : w662836 K fun α β _ _ R => ∀ (a : α) (b : β), w436018 K R a → w816339 K R a b → w436018 K (A 1 R) b := by
  intro α β _ _ R g n _ a b h r j
  obtain ⟨P, s, e, t, e'⟩ := r j
  have l : R + 2 ≤ w857491 R := (Nat.le_mul_self _).trans (v032406 R)
  have q := w012922 (σ := Unit) (τ := v405338.ι K α ⊕ Unit) (R := w857491 R) (f := Sum.elim (fun i => C (v405338.e (K := K) a i)) X) (T := P)
    (by simp; omega) (by unfold v811181 at n; simp; omega) (by omega)
    (Sum.forall.2 ⟨fun i => w907492 (w758391 (h i) (w962675 R)), w913296 (by omega)⟩) (w172116 s (w962675 R))
  obtain ⟨p, p1, p2, w042049⟩ := w317477 (bind₁ (Sum.elim (fun i => C (v405338.e (K := K) a i)) X) (P : MvPolynomial (v405338.ι K α ⊕ Unit) K))
  have v : ∀ u : K, p.eval u = ev (a, u) P := fun u => (w042049 u).trans ((eval₂Hom_bind₁ _ _ _ _).trans
    (congrArg (eval₂Hom _ · P) (funext (Sum.forall.2 ⟨fun i => eval₂Hom_C _ _ _, fun i => eval₂Hom_X' _ _ _⟩))))
  have := w084747 ((show 2 ≤ w857491 R by omega).trans (w180749 28 _)) (fun z => e' (by rw [← v, z, Polynomial.eval_zero])) (p1.trans q.1)
    (fun i => p2 i ▸ q.2 _) ((v _).trans e)
  rw [← Function.iterate_add_apply, ← Function.iterate_succ_apply] at this
  exact w758391 this (w461592 g)
theorem v382633 {R : ℕ} {z : ℂ} (l : 2 ≤ R) (h : w123946 R z) : w123946 (w857491^[4] (w857491^[4] R)) z.re :=
  w661304 Complex.ofRealHom ((w580222 z).symm.subst (motive := w123946 _) (w722621 (w467931 h (w174985 _ h) l)
    (w758391 (w128281 (w511838 (by simpa using Int.ofNat_le.2 l) (by omega))) (w180749 4 R)) (l.trans (w180749 4 R))))
theorem w761550 : w210990 := ⟨w022064 ℂ, w022064 ℝ, fun R z g => by
  have l : 2 ≤ R := by unfold w524132 at g; omega
  have i : w123946 R Complex.I := v303878 l
  refine ⟨fun h => Fin.forall_fin_two.2 ⟨?_, ?_⟩, fun h => ?_⟩
  · have := v382633 l h
    rw [← Function.iterate_add_apply] at this
    exact w758391 this (w461592 g)
  · have := v382633 (l.trans (w180749 4 R)) (w722621 h (w174985 (starRingEnd ℂ) i) l)
    rw [← w705565, ← Function.iterate_add_apply, ← Function.iterate_add_apply] at this
    exact w758391 this (w461592 g)
  · have := w467931 (w758391 (w174985 Complex.ofRealHom (h (0 : Fin 2))) (w180749 4 R))
      (w722621 (w174985 Complex.ofRealHom (h (1 : Fin 2))) i l) (l.trans (w180749 4 R))
    rw [← Function.iterate_add_apply] at this
    exact w758391 ((Complex.re_add_im z).subst (motive := w123946 _) this) (w461592 g)⟩

end w399838.K.w891315
