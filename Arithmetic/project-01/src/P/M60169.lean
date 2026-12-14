import P.M50096
import P.M96908

namespace w123946

open MvPolynomial w242173.K
variable {σ κ I R : Type} [CommRing R]

theorem w505579 {q : MvPolynomial σ ℂ} {x : σ → ℂ} (h : ∀ c : ℂ, eval (c • x) q = 0) (n : ℕ) :
    eval x (homogeneousComponent n q) = 0 := by
  by_cases hn : q.totalDegree < n
  · rw [homogeneousComponent_eq_zero _ _ hn, map_zero]
  have e : ∑ i ∈ Finset.range (q.totalDegree + 1),
      Polynomial.monomial i (eval x (homogeneousComponent i q)) = 0 := Polynomial.funext fun c => by
    rw [Polynomial.eval_zero, ← h c, Polynomial.eval_finsetSum]
    conv_rhs => rw [← sum_homogeneousComponent q, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_monomial, w421579.v565175 (homogeneousComponent_isHomogeneous i q), mul_comm]
  have := congrArg (Polynomial.coeff · n) e
  simpa [Polynomial.coeff_monomial, Nat.lt_succ_iff, not_lt.1 hn] using this

theorem w468580 {S : Type} [CommRing S] (e : R →+* S) (n : ℕ) (q : MvPolynomial σ R) :
    map e (homogeneousComponent n q) = homogeneousComponent n (map e q) := by
  ext d
  simp only [coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

theorem w474513 [Finite σ] {A : Ideal (MvPolynomial σ ℂ)} {q : MvPolynomial σ ℂ}
    (h : ∀ z : σ → ℂ, (∀ j ∈ A, eval z j = 0) → eval z q = 0) : q ∈ A.radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  exact h

theorem w054313 [Finite κ] {Ω : Type} [Field Ω] [Algebra R Ω] (ev : R →+* ℂ)
    (w000881 : Function.Surjective ev) (φ : MvPolynomial κ R →ₐ[R] Ω) {k₀ : κ} (h₀ : φ (X k₀) = 1)
    (A : Ideal (MvPolynomial κ R)) (hA : ∀ j ∈ A, ∀ n, φ (homogeneousComponent n j) = 0)
    (hz : ∀ y : κ → ℂ, (∀ j ∈ A, eval₂ ev y j = 0) → y k₀ = 0 → y = 0) :
    ∃ a, ev a ≠ 0 ∧ ∀ k, IsIntegral R (a • φ (X k)) := by
  classical
  have sj := map_surjective (σ := κ) ev w000881
  obtain ⟨M, hM⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := idealOfVars κ ℂ)
    (J := A.map (map ev) ⊔ Ideal.span {X k₀}) (Ideal.span_le.2 (by
      rintro _ ⟨k, rfl⟩
      refine w474513 fun y hy => ?_
      rw [hz y (fun j hj => (eval₂_eq_eval_map _ _ _).trans
        (hy _ (Ideal.mem_sup_left (Ideal.mem_map_of_mem _ hj))))
        (by simpa using hy _ (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _))), eval_X,
        Pi.zero_apply])) (idealOfVars_fg _ _)
  let N : ℕ → Submodule R Ω := fun n => (homogeneousSubmodule κ R n).map φ.toLinearMap
  have fg : ∀ n, (N n).FG := fun n => (homogeneousSubmodule_fg κ R n).map _
  have le : N (M + 1) ≤ N M ⊔ RingHom.ker ev • N (M + 1) := by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨_, h1, _, h2, e⟩ := Submodule.mem_sup.1 (hM (Ideal.pow_le_pow_right M.le_succ
      ((mem_pow_idealOfVars_iff' _ (map ev p)).2 fun d hd =>
        (IsHomogeneous.map hp ev).coeff_eq_zero hd.ne)))
    obtain ⟨j, hj, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ sj).1 h1
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton'.1 h2
    obtain ⟨q, rfl⟩ := sj q
    have e1 : map ev (homogeneousComponent (M + 1) (p - j - q * X k₀)) = 0 := by
      rw [w468580, map_sub (map ev), map_sub (map ev), ← e, map_mul, map_X]
      simp
    have e2 : φ p = φ (homogeneousComponent (M + 1) (q * X k₀)) +
        φ (homogeneousComponent (M + 1) (p - j - q * X k₀)) := by
      simp only [map_sub, hA j hj, homogeneousComponent_eq_self hp]
      ring
    change φ p ∈ _
    rw [e2]
    refine add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
    · rw [← sum_homogeneousComponent q, Finset.sum_mul, map_sum, map_sum]
      refine sum_mem fun n _ => ?_
      rw [homogeneousComponent_of_mem
        ((homogeneousComponent_isHomogeneous n q).mul (isHomogeneous_X R k₀))]
      split_ifs with a
      · rw [map_mul, h₀, mul_one, ← Nat.succ_injective a]
        exact ⟨_, homogeneousComponent_mem _ _, rfl⟩
      · simp
    · have hh := homogeneousComponent_isHomogeneous (M + 1) (p - j - q * X k₀)
      generalize homogeneousComponent (M + 1) (p - j - q * X k₀) = r at e1 hh
      rw [r.as_sum, map_sum]
      refine sum_mem fun d hd => ?_
      rw [← mul_one (r.coeff d), ← smul_eq_mul, ← smul_monomial, map_smul]
      refine Submodule.smul_mem_smul ?_ ⟨_, isHomogeneous_monomial 1 (by_contra fun a =>
        mem_support_iff.1 hd (hh.coeff_eq_zero a)), rfl⟩
      simpa [coeff_map] using congrArg (·.coeff d) e1
  obtain ⟨a, a1, a2⟩ := Submodule.exists_sub_one_mem_and_smul_le_of_fg_of_le_sup (fg _) le_rfl le
  refine ⟨a, fun e => by simp [RingHom.mem_ker, e] at a1, fun k =>
    isIntegral_of_smul_mem_submodule (N M) (fun e => ?_) (fg M) _ ?_⟩
  · have : (1 : Ω) ∈ N M := ⟨_, isHomogeneous_X_pow k₀ M, by simp [h₀]⟩
    simp [e] at this
  · rintro _ ⟨p, hp, rfl⟩
    rw [smul_assoc]
    refine a2 (Submodule.smul_mem_pointwise_smul _ _ _ ⟨p * X k, hp.mul (isHomogeneous_X R k), ?_⟩)
    simp [mul_comm]

theorem w359701 [Finite κ] [Finite I] {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharZero Ω]
    (φ : MvPolynomial κ (MvPolynomial I ℂ) →+* Ω) {i₀ : I} (h₀ : φ (C (X i₀)) ≠ 0)
    (h : ∀ (x : I → ℂ) (y y' : κ → ℂ), x ≠ 0 → (∀ j, φ j = 0 → eval₂ (eval x) y j = 0) →
      (∀ j, φ j = 0 → eval₂ (eval x) y' j = 0) → y = y') (k : κ) :
    ∃ a b, φ (C b) ≠ 0 ∧ φ (C b) * φ (X k) = φ (C a) := by
  obtain ⟨n, hn⟩ := w985020 1 (Subfield.closure (φ.comp C).range) (x := φ (X k)) fun s hs => by
    have hs' : ∀ r, s (φ (C r)) = φ (C r) := fun r => hs _ (Subfield.subset_closure ⟨r, rfl⟩)
    let ψ : MvPolynomial (I ⊕ κ ⊕ κ) ℂ →+* Ω := eval₂Hom ((φ.comp C).comp C)
      (Sum.elim (fun i => φ (C (X i))) (Sum.elim (fun l => φ (X l)) fun l => s (φ (X l))))
    let θ : (κ → κ ⊕ κ) → MvPolynomial κ (MvPolynomial I ℂ) →+* MvPolynomial (I ⊕ κ ⊕ κ) ℂ :=
      fun u => eval₂Hom (rename Sum.inl).toRingHom fun l => X (.inr (u l))
    have e1 : ψ.comp (θ .inl) = φ := ringHom_ext' (ringHom_ext (fun _ => by simp [ψ, θ])
      fun _ => by simp [ψ, θ]) fun _ => by simp [ψ, θ]
    have e2 : ψ.comp (θ .inr) = s.toRingHom.comp φ := ringHom_ext' (ringHom_ext
      (fun _ => by simp [ψ, θ, hs']) fun _ => by simp [ψ, θ, hs']) fun _ => by simp [ψ, θ]
    have w694113 : ∀ (z : I ⊕ κ ⊕ κ → ℂ) u, (eval z).comp (θ u) =
        eval₂Hom (eval fun i => z (.inl i)) fun l => z (.inr (u l)) := fun z u =>
      ringHom_ext' (ringHom_ext (fun _ => by simp [θ]) fun _ => by simp [θ]) fun _ => by simp [θ]
    have := w474513 (A := RingHom.ker ψ)
      (q := X (.inl i₀) * (X (.inr (.inr k)) - X (.inr (.inl k)))) fun z hz => by
        by_cases a : z (.inl i₀) = 0
        · simp [a]
        have := h (fun i => z (.inl i)) (fun l => z (.inr (.inl l))) (fun l => z (.inr (.inr l)))
          (fun e => a (congrFun e i₀))
          (fun j hj => (RingHom.congr_fun (w694113 z .inl) j).symm.trans
            (hz _ ((RingHom.congr_fun e1 j).trans hj)))
          fun j hj => (RingHom.congr_fun (w694113 z .inr) j).symm.trans
            (hz _ ((RingHom.congr_fun e2 j).trans (by simp [hj])))
        simp [congrFun this k]
    rw [(RingHom.ker_isPrime ψ).radical, RingHom.mem_ker] at this
    simpa [ψ, h₀, sub_eq_zero] using this
  rw [one_pow, pow_one, Subfield.mem_closure_iff, Subring.closure_eq] at hn
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, e⟩ := hn
  by_cases hb : φ (C b) = 0
  · exact ⟨0, 1, by simp, by simp [← e, hb]⟩
  · exact ⟨a, b, hb, by rw [← e]; exact mul_div_cancel₀ _ hb⟩

end w123946
