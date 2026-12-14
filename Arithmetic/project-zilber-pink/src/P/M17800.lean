import P.M19784

set_option autoImplicit false
noncomputable section
namespace w399838.B.w265724
open MvPolynomial w581521
variable {σ τ : Type}

theorem w473680 (ℓ : τ → MvPolynomial σ ℂ) (z : σ → ℂ) :
    (eval z).comp (aeval ℓ : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom = eval fun i => eval z (ℓ i) :=
  ringHom_ext (fun _ => by simp) fun r => by simp

theorem w122193 (ℓ : τ → MvPolynomial σ ℂ) (z : σ → ℂ) (Q : Polynomial (MvPolynomial τ ℂ)) (j : σ) :
    eval z (Q.eval₂ (aeval ℓ : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom (X j)) = Q.eval₂ (eval fun i => eval z (ℓ i)) (z j) := by
  rw [Polynomial.hom_eval₂, w473680, eval_X]

theorem w243104 {R B : Type} [CommRing R] [CommRing B] (φ : R →+* B) (hi : φ.IsIntegral) (e : R →+* ℂ)
    (s : Function.Surjective e) (k : RingHom.ker φ ≤ RingHom.ker e) : ∃ ψ : B →+* ℂ, ψ.comp φ = e := by
  let _ := φ.toAlgebra
  have : Algebra.IsIntegral R B := ⟨hi⟩
  have := RingHom.ker_isMaximal_of_surjective e s
  obtain ⟨𝔮, w087246, w105579⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := B) (RingHom.ker e) k
  let E := RingHom.quotientKerEquivOfSurjective s
  let ι : ℂ →+* B ⧸ 𝔮 := (Ideal.quotientMap 𝔮 φ w105579.ge).comp E.symm.toRingHom
  have hι : ∀ r, ι (e r) = Ideal.Quotient.mk 𝔮 (φ r) := fun r => by
    have : E.symm (e r) = Ideal.Quotient.mk _ r := E.symm_apply_eq.2 rfl
    show Ideal.quotientMap 𝔮 φ w105579.ge (E.symm (e r)) = _
    rw [this, Ideal.quotientMap_mk]
  have i : ι.IsIntegral := RingHom.IsIntegral.tower_top e ι (by
    rw [show ι.comp e = (Ideal.Quotient.mk 𝔮).comp φ from RingHom.ext hι]
    exact hi.trans _ _ (RingHom.isIntegral_of_surjective _ Ideal.Quotient.mk_surjective))
  let J := RingEquiv.ofBijective ι (IsAlgClosed.ringHom_bijective_of_isIntegral ι i)
  exact ⟨J.symm.toRingHom.comp (Ideal.Quotient.mk 𝔮), RingHom.ext fun r => J.symm_apply_eq.2 (hι r).symm⟩

theorem w025910 {d : ℕ} {B : Type} [CommRing B] [IsDomain B] (φ : MvPolynomial (Fin d) ℂ →+* B) (inj : Function.Injective φ)
    (hi : φ.IsIntegral) (u : B) {h : B} (h0 : h ≠ 0) : ∃ Q : Polynomial (MvPolynomial (Fin d) ℂ), Q.Monic ∧ Q.eval₂ φ u = 0 ∧
      ∃ (w : Fin d → ℂ) (T : Finset ℂ), T.card = Q.natDegree ∧ ∀ t ∈ T, ∃ ψ : B →+* ℂ, ψ.comp φ = eval w ∧ ψ u = t ∧ ψ h ≠ 0 := by
  classical
  let _ := φ.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin d) ℂ) B := ⟨hi⟩
  have : FaithfulSMul (MvPolynomial (Fin d) ℂ) B := (faithfulSMul_iff_algebraMap_injective _ _).2 inj
  have w542239 : IsIntegral (MvPolynomial (Fin d) ℂ) u := hi u
  have w097175 := minpoly.monic w542239
  have w269440 : ∀ p : Polynomial (MvPolynomial (Fin d) ℂ), p.eval₂ φ u = 0 → minpoly _ u ∣ p := fun p z =>
    minpoly.isIntegrallyClosed_dvd w542239 z
  have n0 := (minpoly.natDegree_pos w542239).ne'
  have z0 : (minpoly (MvPolynomial (Fin d) ℂ) u).eval₂ φ u = 0 := minpoly.aeval _ u
  generalize minpoly (MvPolynomial (Fin d) ℂ) u = Q at w097175 w269440 n0 z0
  have d0 : Q.derivative.eval₂ φ u ≠ 0 := fun z => (Polynomial.natDegree_derivative_lt n0).not_ge
    (Polynomial.natDegree_le_of_dvd (w269440 _ z) fun e => n0 (Polynomial.derivative_eq_zero.1 e))
  obtain ⟨N, w314287, b, hb⟩ := (Algebra.IsIntegral.isIntegral (R := MvPolynomial (Fin d) ℂ)
    (h * Q.derivative.eval₂ φ u)).isAlgebraic.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero (mul_ne_zero h0 d0))
  obtain ⟨w, hw⟩ := closure_nonempty_iff.1 ⟨0, w964983.v715206.w308310 w314287 0⟩
  have key : ∀ t, Q.eval₂ (eval w) t = 0 → ∃ ψ : B →+* ℂ, ψ.comp φ = eval w ∧ ψ u = t ∧ ψ h ≠ 0 ∧
      Q.derivative.eval₂ (eval w) t ≠ 0 := fun t r => by
    have c : ∀ {S : Type} [CommRing S] (f : MvPolynomial (Fin d) ℂ →+* S) (x : S),
        (Polynomial.eval₂RingHom f x).comp Polynomial.C = f := fun f x => RingHom.ext fun p => by simp
    obtain ⟨ψ, e⟩ := w243104 (Polynomial.eval₂RingHom φ u) (RingHom.IsIntegral.tower_top Polynomial.C _ ((c φ u).symm ▸ hi))
      (Polynomial.eval₂RingHom (eval w) t) (fun a => ⟨Polynomial.C (C a), by simp⟩) fun p m => by
        obtain ⟨q, rfl⟩ := w269440 p m
        rw [RingHom.mem_ker, map_mul, Polynomial.coe_eval₂RingHom, r, zero_mul]
    have e1 : ψ.comp φ = eval w := by rw [← c φ u, ← RingHom.comp_assoc, e, c]
    have e2 : ψ h * Q.derivative.eval₂ (eval w) t * ψ b ≠ 0 := by
      rw [show Q.derivative.eval₂ (eval w) t = ψ (Q.derivative.eval₂ φ u) from (RingHom.congr_fun e _).symm, ← map_mul, ← map_mul,
        ← hb]
      exact (RingHom.congr_fun e1 N).trans_ne hw
    exact ⟨ψ, e1, by simpa using RingHom.congr_fun e Polynomial.X, left_ne_zero_of_mul (left_ne_zero_of_mul e2),
      right_ne_zero_of_mul (left_ne_zero_of_mul e2)⟩
  have m0 := (w097175.map (eval w)).ne_zero
  refine ⟨Q, w097175, z0, w, (Q.map (eval w)).roots.toFinset, ?_, fun t m => ?_⟩
  · rw [Multiset.toFinset_card_of_nodup, IsAlgClosed.card_roots_eq_natDegree, w097175.natDegree_map]
    refine Multiset.nodup_iff_count_le_one.2 fun t => not_lt.1 fun l => ?_
    rw [Polynomial.count_roots, Polynomial.one_lt_rootMultiplicity_iff_isRoot m0, Polynomial.derivative_map,
      Polynomial.IsRoot.def, Polynomial.IsRoot.def, Polynomial.eval_map, Polynomial.eval_map] at l
    obtain ⟨-, -, -, -, n⟩ := key t l.1
    exact n l.2
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots m0, Polynomial.IsRoot.def, Polynomial.eval_map] at m
    exact (key t m).imp fun ψ k => ⟨k.1, k.2.1, k.2.2.1⟩

theorem gen {d : ℕ} {P : Ideal (MvPolynomial σ ℂ)} (pr : P.IsPrime) (ℓ : Fin d → MvPolynomial σ ℂ)
    (inj : ∀ p : MvPolynomial (Fin d) ℂ, aeval ℓ p ∈ P → p = 0) (int : ∀ j, ∃ Q : Polynomial (MvPolynomial (Fin d) ℂ), Q.Monic ∧
      Q.eval₂ (aeval ℓ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] _).toRingHom (X j) ∈ P) {h} (hn : h ∉ P) (j : σ) :
    ∃ Q : Polynomial (MvPolynomial (Fin d) ℂ), Q.Monic ∧ Q.eval₂ (aeval ℓ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] _).toRingHom (X j) ∈ P ∧
      ∃ (w : Fin d → ℂ) (T : Finset ℂ), T.card = Q.natDegree ∧
        ∀ t ∈ T, ∃ z ∈ zeroLocus ℂ P, eval z h ≠ 0 ∧ (∀ i, eval z (ℓ i) = w i) ∧ z j = t := by
  let φ := (Ideal.Quotient.mk P).comp (aeval ℓ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] _).toRingHom
  have c : ∀ a, φ (C a) = Ideal.Quotient.mk P (C a) := fun a => by simp [φ]
  obtain ⟨Q, w097175, q, w, T, t, k⟩ := w025910 φ ((injective_iff_map_eq_zero _).2 fun p z => inj p (Ideal.Quotient.eq_zero_iff_mem.1 z))
    (fun b => by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective b
      induction p using MvPolynomial.induction_on with
      | C a => exact c a ▸ φ.isIntegralElem_map
      | add p q a b => exact map_add (Ideal.Quotient.mk P) p q ▸ a.add φ b
      | mul_X p j a =>
        obtain ⟨Q, m, q⟩ := int j
        exact map_mul (Ideal.Quotient.mk P) p _ ▸ a.mul φ
          ⟨Q, m, (Polynomial.hom_eval₂ Q _ _ _).symm.trans (Ideal.Quotient.eq_zero_iff_mem.2 q)⟩)
    (Ideal.Quotient.mk P (X j)) (mt Ideal.Quotient.eq_zero_iff_mem.1 hn)
  refine ⟨Q, w097175, Ideal.Quotient.eq_zero_iff_mem.1 ((Polynomial.hom_eval₂ Q _ _ _).trans q), w, T, t, fun s m => ?_⟩
  obtain ⟨ψ, w456038, w475049, w303567⟩ := k s m
  have e : ∀ p, eval (fun j => ψ (Ideal.Quotient.mk P (X j))) p = ψ (Ideal.Quotient.mk P p) :=
    RingHom.congr_fun (g := ψ.comp (Ideal.Quotient.mk P)) (ringHom_ext
      (fun a => by rw [eval_C, RingHom.comp_apply, ← c, ← RingHom.comp_apply ψ φ, w456038, eval_C]) fun _ => eval_X _)
  refine ⟨_, fun p m => (e p).trans (by rw [Ideal.Quotient.eq_zero_iff_mem.2 m, map_zero]), (e h).trans_ne w303567, fun i => ?_, w475049⟩
  rw [e, ← eval_X (f := w) i, ← w456038]
  simp [φ]

end w399838.B.w265724
