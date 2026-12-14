import P.M21033

namespace w277889

open MvPolynomial

private noncomputable def w192970 {κ : Type} [Fintype κ] [DecidableEq κ] (l : (κ → ℂ) →ₗ[ℂ] ℂ) :
    MvPolynomial κ ℂ :=
  ∑ k, C (l (Pi.single k 1)) * X k

private theorem w768650 {κ : Type} [Fintype κ] [DecidableEq κ] (l : (κ → ℂ) →ₗ[ℂ] ℂ) :
    (w192970 l).IsHomogeneous 1 :=
  IsHomogeneous.sum _ _ _ fun k _ => isHomogeneous_C_mul_X _ k

private theorem w784291 {κ : Type} [Fintype κ] [DecidableEq κ] (l : (κ → ℂ) →ₗ[ℂ] ℂ) (q : κ → ℂ) :
    eval q (w192970 l) = l q := by
  conv_rhs => rw [← Finset.univ_sum_single q, map_sum]
  simp only [w192970, map_sum, map_mul, eval_C, eval_X]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, ← smul_eq_mul, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]

theorem w014385 {κ τ : Type} [Fintype κ] [Fintype τ] {T : Set (κ → ℂ)} {r : ℕ}
    {w : (κ → ℂ) →ₗ[ℂ] (τ → ℂ)} (h : ∀ l : (κ → ℂ) →ₗ[ℂ] ℂ,
      ∃ (G : MvPolynomial (Option τ) ℂ) (n : ℕ), n ≤ r ∧ G.IsHomogeneous n ∧ G.coeff (Finsupp.single none n) ≠ 0 ∧
        ∀ z, eval z G = 0 ↔ ∃ q ∈ closure T, z = fun o => o.elim (l q) (w q))
    {p : κ → ℂ} (h₀ : p ≠ 0)
    (hp : ∀ G : MvPolynomial κ ℂ, G.IsHomogeneous r → (∀ q ∈ T, eval q G = 0) → eval p G = 0) : p ∈ closure T := by
  classical
  by_contra hpT
  have hfin : {q | q ∈ closure T ∧ w q = w p}.Finite := by
    choose G n _ hG hn hz using h
    refine (Set.Finite.pi' fun i => w986784 (hG (LinearMap.proj i)) (hn _) (w p)).subset fun q hq i => ?_
    exact (hz _ _).2 ⟨q, hq.1, by rw [hq.2]; rfl⟩
  have := hfin.to_subtype
  obtain ⟨l, hl⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists
    (fun q : {q | q ∈ closure T ∧ w q = w p} => Module.Dual.eval ℂ (κ → ℂ) (p - q)) fun q => by
      have hq : p - q ≠ 0 := sub_ne_zero.2 fun e => hpT (e ▸ q.2.1)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hq
      exact ⟨LinearMap.proj i, hi⟩
  obtain ⟨G, n, hnr, hG, -, hz⟩ := h l
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h₀
  set a : Option τ → MvPolynomial κ ℂ := fun o => w192970 (o.elim l fun t => (LinearMap.proj t).comp w)
  have he : ∀ q, eval q (aeval a G) = eval (fun o => o.elim (l q) (w q)) G := fun q => by
    rw [← coe_aeval_eq_eval, ← coe_aeval_eq_eval]
    change aeval q (aeval a G) = aeval _ G
    rw [← AlgHom.comp_apply, comp_aeval]
    congr 2
    funext o
    cases o <;> exact w784291 _ q
  have hhom : (aeval a G * X i ^ (r - n)).IsHomogeneous r := by
    have := (hG.aeval a fun o => w768650 _).mul (isHomogeneous_X_pow (R := ℂ) i (r - n))
    rwa [one_mul, Nat.add_sub_cancel' hnr] at this
  have w573381 := hp _ hhom fun q hq => by rw [map_mul, he, (hz _).2 ⟨q, subset_closure hq, rfl⟩, zero_mul]
  rw [map_mul, he, map_pow, eval_X, mul_eq_zero] at w573381
  obtain ⟨q, hq, e⟩ := (hz _).1 (w573381.resolve_right (pow_ne_zero _ hi))
  refine hl ⟨q, hq, funext fun t => (congrFun e (some t)).symm⟩ ?_
  have e0 : l p = l q := congrFun e none
  simp [e0]

end w277889
