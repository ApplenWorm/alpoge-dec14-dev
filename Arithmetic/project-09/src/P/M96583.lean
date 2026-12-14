module
public import P.M93498

@[expose] public section

open scoped BigOperators
noncomputable section
namespace w439130
open w357961 w357961.w560388.w846893 MvPolynomial
namespace w007158

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w480998 {ι S : Type} [CommRing S] [Algebra K S] (n : ℕ) (z z' : w300491 p ι S)
    (h : ∀ l, ∀ j < n, (z l).coeff j = (z' l).coeff j) :
    ev K (fun _ : ι => n) z = ev K (fun _ : ι => n) z' := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, aeval_X]
  exact h v.1.1 v.1.2 v.2

theorem w608961 {ι S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (n : ℕ)
    (ψ : S →ₐ[K] S') (z : w300491 p ι S) :
    ψ.comp (ev K (fun _ : ι => n) z) = ev K (fun _ : ι => n) (fun l => WittVector.map ψ.toRingHom (z l)) := by
  apply MvPolynomial.algHom_ext
  intro v
  simp only [ev, AlgHom.comp_apply, aeval_X, WittVector.map_coeff]
  rfl

theorem w770624 (w498103 : w185250) (κ : Type) (d n k : ℕ) (e : Fin d → Fin d → WittVector p K)
    {P : v129527 K (fun _ : κ × Fin d => n)}
    (hP : P ∈ w360719 p (fun _ : κ × Fin d => n) K 1 1 ⊓ w271546 p (fun _ : κ × Fin d => n) K 1 k) :
    w921185 p K κ d n e P ∈ w360719 p (fun _ : κ × Fin d => n) K 1 1 ⊓ w271546 p (fun _ : κ × Fin d => n) K 1 k := by
  rw [Submodule.mem_inf] at hP
  obtain ⟨h1, h2⟩ := hP
  rw [w360719, mem_restrictSupport_iff] at h1
  rw [w271546, mem_restrictSupport_iff] at h2
  rw [← P.support_sum_monomial_coeff, map_sum]
  refine Submodule.sum_mem _ (fun a ha => ?_)
  have hm : monomial a (P.coeff a) = P.coeff a • monomial a (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hd : w921185 p K κ d n e (monomial a 1) ∈
      w548977 p (fun _ : κ × Fin d => n) K 1 (v957260 p (1 : κ × Fin d → ℝ) a) :=
    w498103 p K κ d n e (fun _ => 1) a
  rw [w548977, mem_restrictSupport_iff] at hd
  have w350689 : 1 ≤ v957260 p (1 : κ × Fin d → ℝ) a := h1 ha
  have w158765 : v957260 p (1 : κ × Fin d → ℝ) a ≤ k := h2 ha
  rw [Submodule.mem_inf, w360719, w271546, mem_restrictSupport_iff, mem_restrictSupport_iff]
  refine ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have hb' : v957260 p (1 : κ × Fin d → ℝ) b = v957260 p (1 : κ × Fin d → ℝ) a := hd hb
    show 1 ≤ v957260 p (1 : κ × Fin d → ℝ) b
    rw [hb']
    exact w350689
  · have hb' : v957260 p (1 : κ × Fin d → ℝ) b = v957260 p (1 : κ × Fin d → ℝ) a := hd hb
    show v957260 p (1 : κ × Fin d → ℝ) b ≤ k
    rw [hb']
    exact w158765

end w007158

open w007158 in
theorem w081411 (w498103 : w185250) (w960514 : w430231) : w478317 := by
  intro p _ K _ ν κ d n k ψ e r r' h
  rintro _ ⟨_, ⟨P, hP, rfl⟩, rfl⟩
  refine ⟨w921185 p K κ d n e P, w007158.w770624 w498103 κ d n k e hP, ?_⟩
  have h1 := w960514 p K κ d n e (v129527 K (fun _ : ν => n)) r'
  have h2 := w007158.w608961 (K := K) n ψ r
  simp only [AlgHom.toLinearMap_apply]
  calc ev K (fun _ : κ × Fin d => n) r' (w921185 p K κ d n e P)
      = ((ev K (fun _ : κ × Fin d => n) r').comp (w921185 p K κ d n e)) P := rfl
    _ = ev K (fun _ : κ × Fin d => n) (fun l => WittVector.map ψ.toRingHom (r l)) P := by
        rw [h1]
        congr 1
        apply w007158.w480998
        intro l j hj
        rw [MvPolynomial.algebraMap_eq]
        exact (h l.1 l.2 j hj).symm
    _ = (ψ.comp (ev K (fun _ : κ × Fin d => n) r)) P := by rw [h2]
    _ = ψ (ev K (fun _ : κ × Fin d => n) r P) := rfl

end w439130
