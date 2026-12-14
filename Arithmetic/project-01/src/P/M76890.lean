import Mathlib
set_option autoImplicit false

namespace w341306.w588463
open Polynomial
section
variable {G B κ : Type} [Group G] [CommRing B] [CommRing κ] [IsDomain κ] (ρ : G → B →+* B) (o : ∀ b, ρ 1 b = b) (m : ∀ g h b, ρ (g * h) b = ρ g (ρ h b))
  {φ ψ : B →+* κ} (e : ∀ b, (∀ g, ρ g b = b) → φ b = ψ b)
include o m e
theorem v122109 {β : B} (f : (Set.range (ρ · β)).Finite) : ∃ g, ψ (ρ g β) = φ β := by
  have i : ∀ g, (∏ c ∈ f.toFinset, (X - C c)).map (ρ g) = ∏ c ∈ f.toFinset, (X - C c) := fun g => by
    have s : ∀ g, ∀ c ∈ f.toFinset, ρ g c ∈ f.toFinset := fun g c h => f.mem_toFinset.2 ((f.mem_toFinset.1 h).elim fun k q => ⟨g * k, (m g k β).trans (congrArg _ q)⟩)
    rw [Polynomial.map_prod]
    exact Finset.prod_nbij' (ρ g) (ρ g⁻¹) (s g) (s g⁻¹) (fun c _ => by rw [← m, inv_mul_cancel, o]) (fun c _ => by rw [← m, mul_inv_cancel, o]) fun c _ => by simp
  have a : (∏ c ∈ f.toFinset, (X - C c)).map ψ = (∏ c ∈ f.toFinset, (X - C c)).map φ := Polynomial.ext fun n => by
    rw [coeff_map, coeff_map, e _ fun g => (coeff_map _ n).symm.trans (congrArg (coeff · n) (i g))]
  have b := congrArg (eval (φ β)) a
  simp only [Polynomial.map_prod, eval_prod, Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at b
  obtain ⟨c, h, z⟩ := Finset.prod_eq_zero_iff.1 (b.trans (Finset.prod_eq_zero (f.mem_toFinset.2 ⟨1, o β⟩) (sub_self _)))
  obtain ⟨g, rfl⟩ := f.mem_toFinset.1 h
  exact ⟨g, (sub_eq_zero.1 z).symm⟩
theorem v896483 (f : ∀ b, (Set.range (ρ · b)).Finite) (s : Finset B) : ∃ g, ∀ b ∈ s, ψ (ρ g b) = φ b := by
  classical
  obtain ⟨g, h⟩ := v122109 (fun g => MvPolynomial.map (σ := s) (ρ g)) (fun p => by rw [show ρ 1 = RingHom.id B from RingHom.ext o, MvPolynomial.map_id])
    (fun g h p => by rw [MvPolynomial.map_map, show ρ (g * h) = (ρ g).comp (ρ h) from RingHom.ext (m g h)]) (φ := MvPolynomial.map φ) (ψ := MvPolynomial.map ψ)
    (fun p q => MvPolynomial.ext _ _ fun n => by
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, e _ fun g => (MvPolynomial.coeff_map _ _ n).symm.trans (congrArg (·.coeff n) (q g))])
    (β := ∑ b : s, MvPolynomial.C b.1 * MvPolynomial.X b)
    (((Set.Finite.pi fun b : s => f b).image fun c => ∑ b : s, MvPolynomial.C (c b) * MvPolynomial.X b).subset (by
      rintro _ ⟨g, rfl⟩
      exact ⟨fun b => ρ g b, fun b _ => ⟨g, rfl⟩, by simp⟩))
  refine ⟨g, fun b q => ?_⟩
  simpa [Pi.single_apply] using congrArg (MvPolynomial.eval (Pi.single ⟨b, q⟩ 1)) h
end
variable {E Ω : Type} [Field E] [Field Ω] [Algebra E Ω]
theorem w884758 [Algebra.IsIntegral E Ω] (x : Ω) {Z : Set (Ω ≃ₐ[E] Ω)} (h : ∀ g ∈ Z, ∀ k : Ω ≃ₐ[E] Ω, k x = g x → k ∈ Z) : IsClosed Z :=
  isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun g n => ⟨_, fun k q z => n (h k z g ((congrArg g q).symm.trans (g.apply_symm_apply _))),
    (stabilizer_isOpen_of_isIntegral x).preimage (continuous_const_mul g⁻¹), g.symm_apply_apply x⟩)
theorem up (w848696 : ValuationSubring E) : ∃ O : ValuationSubring Ω, O.comap (algebraMap E Ω) = w848696 := by
  obtain ⟨O, h, l⟩ := IsLocalRing.exists_factor_valuationRing ((algebraMap E Ω).comp w848696.subtype)
  refine ⟨O, le_antisymm (fun x m => (w848696.mem_or_inv_mem x).elim id fun i => ?_) fun x m => h ⟨x, m⟩⟩
  rcases eq_or_ne x 0 with rfl | n
  · exact zero_mem _
  have u := (w848696.valuation_eq_one_iff _).1 (l.1 ⟨_, i⟩ (IsUnit.of_mul_eq_one ⟨_, m⟩ (Subtype.ext ((map_mul (algebraMap E Ω) _ _).symm.trans (by
    rw [show w848696.subtype ⟨x⁻¹, i⟩ = x⁻¹ from rfl, inv_mul_cancel₀ n, map_one]; rfl)))))
  rw [map_inv₀, inv_eq_one] at u
  exact (w848696.valuation_le_one_iff x).1 u.le
theorem v269580 (O : ValuationSubring Ω) {a : E} (h : (O.comap (algebraMap E Ω)).valuation a < 1) : O.valuation (algebraMap E Ω a) < 1 :=
  O.mem_nonunits_iff.1 (O.mem_nonunits_iff_or.2 (((O.comap _).mem_nonunits_iff_or.1 ((O.comap _).mem_nonunits_iff.2 h)).imp (fun z => by rw [z, map_zero]) fun n i =>
    n (ValuationSubring.mem_comap.2 (by rwa [map_inv₀]))))
theorem v807956 (w848696 : ValuationSubring E) {O : ValuationSubring Ω} (l : w848696 ≤ O.comap (algebraMap E Ω)) {x : Ω} (a : IsAlgebraic E x) (m : x ∈ O) :
    ∃ s, O.valuation s = 1 ∧ ∀ O' : ValuationSubring Ω, w848696 ≤ O'.comap (algebraMap E Ω) → s ∈ O' ∧ s * x ∈ O' := by
  obtain ⟨p, i, p1, p2, z⟩ : ∃ (p : E[X]) (i : ℕ), p.coeff i = 1 ∧ (∀ j, p.coeff j ∈ w848696) ∧ aeval x p = 0 := by
    obtain ⟨q, q0, z⟩ := a
    obtain ⟨i, h, w⟩ := q.support.exists_max_image (fun j => w848696.valuation (q.coeff j)) (support_nonempty.2 q0)
    have n := mem_support_iff.1 h
    refine ⟨q * C (q.coeff i)⁻¹, i, by rw [coeff_mul_C, mul_inv_cancel₀ n], fun j => (w848696.valuation_le_one_iff _).1 ?_, by rw [map_mul, z, zero_mul]⟩
    rw [coeff_mul_C, map_mul, map_inv₀]
    refine mul_inv_le_one_of_le₀ ?_ zero_le'
    by_cases c : j ∈ q.support
    · exact w j c
    · simp [notMem_support_iff.1 c]
  have co : ∀ j n, (divX^[j] p).coeff n = p.coeff (n + j) := fun j => by
    induction j with
    | zero => exact fun _ => rfl
    | succ j ih => exact fun n => by rw [Function.iterate_succ_apply', coeff_divX, ih, add_assoc, add_comm 1]
  have st : ∀ j, aeval x (divX^[j + 1] p) * x = aeval x (divX^[j] p) - algebraMap E Ω (p.coeff j) := fun j => by
    have := congrArg (aeval x) (divX_mul_X_add (divX^[j] p))
    rw [map_add, map_mul, aeval_X, aeval_C, co, zero_add] at this
    rw [Function.iterate_succ_apply', ← this, add_sub_cancel_right]
  have al : ∀ j (O' : ValuationSubring Ω), w848696 ≤ O'.comap (algebraMap E Ω) → aeval x (divX^[j] p) ∈ O' ∧ aeval x (divX^[j] p) * x ∈ O' := fun j O' l => by
    by_cases c : x ∈ O'
    · have : aeval x (divX^[j] p) ∈ O' := by
        rw [aeval_eq_sum_range]
        exact sum_mem fun n _ => by rw [Algebra.smul_def, co]; exact mul_mem (l (p2 _)) (pow_mem c n)
      exact ⟨this, mul_mem this c⟩
    induction j with
    | zero => rw [Function.iterate_zero_apply, z, zero_mul]; exact ⟨zero_mem _, zero_mem _⟩
    | succ j ih =>
      have u : aeval x (divX^[j + 1] p) * x ∈ O' := (st j).symm ▸ sub_mem ih.1 (l (p2 j))
      have v := mul_mem u ((O'.mem_or_inv_mem x).resolve_left c)
      rw [mul_inv_cancel_right₀ fun o : x = 0 => c (o ▸ zero_mem O')] at v
      exact ⟨v, u⟩
  by_contra n
  have w : ∀ j, O.valuation (aeval x (divX^[j] p)) < 1 := fun j => lt_of_le_of_ne ((O.valuation_le_one_iff _).2 (al j O l).1) fun u => n ⟨_, u, al j⟩
  have := O.valuation.map_sub_lt (w i) (((map_mul _ _ x).trans_le (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 m))).trans_lt (w (i + 1)))
  rw [st, sub_sub_cancel, p1, map_one, map_one] at this
  exact this.false
theorem v044035 [IsGalois E Ω] (O : ValuationSubring Ω) (σ : Ω →+* Ω) (h : ∀ a, algebraMap E Ω a ∈ O → O.valuation (σ (algebraMap E Ω a) - algebraMap E Ω a) < 1) :
    ∃ g : Ω ≃ₐ[E] Ω, ∀ x ∈ O, O.valuation (σ (g x) - x) < 1 := by
  let B : Subring Ω := ⨅ O' : {O' : ValuationSubring Ω // O.comap (algebraMap E Ω) ≤ O'.comap (algebraMap E Ω)}, O'.1.toSubring
  have w734432 : ∀ x, x ∈ B ↔ ∀ O' : ValuationSubring Ω, O.comap (algebraMap E Ω) ≤ O'.comap (algebraMap E Ω) → x ∈ O' := fun x => Subring.mem_iInf.trans Subtype.forall
  let ρ : (Ω ≃ₐ[E] Ω) → B →+* B := fun g => (g : Ω →+* Ω).restrict B B fun x m => (w734432 _).2 fun O' l =>
    (w734432 x).1 m (O'.comap (g : Ω →+* Ω)) fun a q => (congrArg (· ∈ O') (g.commutes a)).mpr (l q)
  let φ : B →+* O := B.subtype.codRestrict O fun x => (w734432 _).1 x.2 O le_rfl
  let ψ : B →+* O := (σ.comp B.subtype).codRestrict O fun x => (w734432 _).1 x.2 (O.comap σ) fun a q => by
    have := add_mem ((O.valuation_le_one_iff _).1 (h a q).le) q
    rwa [sub_add_cancel] at this
  have r : ∀ x y : O, IsLocalRing.residue O x = IsLocalRing.residue O y ↔ O.valuation (x.1 - y.1) < 1 := fun x y => Ideal.Quotient.eq.trans (O.valuation_lt_one_iff _)
  obtain ⟨g, -, q⟩ := isCompact_univ.inter_iInter_nonempty (fun b : B => {g : Ω ≃ₐ[E] Ω | O.valuation (σ (g b) - b) < 1})
    (fun b => w884758 b.1 fun g m k e => by rwa [Set.mem_setOf_eq, e]) fun s => by
      obtain ⟨g, q⟩ := v896483 ρ (fun _ => rfl) (fun _ _ _ => rfl) (φ := (IsLocalRing.residue O).comp φ) (ψ := (IsLocalRing.residue O).comp ψ) (fun b i => by
        obtain ⟨a, e⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed b.1).2 fun g => congrArg Subtype.val (i g)
        refine ((r (ψ b) (φ b)).2 ?_).symm
        have := h a (e ▸ (φ b).2)
        rwa [e] at this) (fun b => .of_finite_image (f := Subtype.val) (((minpoly E b.1).rootSet_finite Ω).subset (by
          rintro _ ⟨_, ⟨g, rfl⟩, rfl⟩
          exact mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral _), minpoly.aeval_algHom E (g : Ω →ₐ[E] Ω) b.1⟩)) Subtype.val_injective.injOn) s
      exact ⟨g, trivial, Set.mem_iInter₂.2 fun b m => (r _ _).1 (q b m)⟩
  refine ⟨g, fun x m => ?_⟩
  obtain ⟨s, u, w⟩ := v807956 _ le_rfl (Algebra.IsAlgebraic.isAlgebraic (R := E) x) m
  have a : O.valuation (σ (g s) - s) < 1 := Set.mem_iInter.1 q ⟨s, (w734432 _).2 fun O' l => (w O' l).1⟩
  have b : O.valuation (σ (g (s * x)) - s * x) < 1 := Set.mem_iInter.1 q ⟨s * x, (w734432 _).2 fun O' l => (w O' l).2⟩
  have c := O.valuation.map_sub_lt b (((map_mul _ _ x).trans_le (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 m))).trans_lt a)
  rwa [map_mul g, map_mul σ, show σ (g s) * σ (g x) - s * x - (σ (g s) - s) * x = σ (g s) * (σ (g x) - x) by ring, map_mul,
    O.valuation.map_eq_of_sub_lt (u.symm ▸ a), u, one_mul] at c
theorem lift (K : Type) [Field K] [CharZero E] [Algebra K E] [Algebra K Ω] [IsScalarTower K E Ω] [IsAlgClosure E Ω] (w848696 : ValuationSubring E) (σ₀ : E ≃ₐ[K] E)
    (h : ∀ x ∈ w848696, w848696.valuation (σ₀ x - x) < 1) : ∃ (O : ValuationSubring Ω) (σ : Ω ≃ₐ[K] Ω), O.comap (algebraMap E Ω) = w848696 ∧ (∀ x ∈ O, O.valuation (σ x - x) < 1) ∧
      ∀ x, σ (algebraMap E Ω x) = algebraMap E Ω (σ₀ x) := by
  obtain ⟨O, rfl⟩ := up (Ω := Ω) w848696
  obtain ⟨τ, t⟩ : ∃ τ : Ω ≃+* Ω, ∀ x, τ (algebraMap E Ω x) = algebraMap E Ω (σ₀ x) := ⟨_, IsAlgClosure.equivOfEquiv_algebraMap Ω Ω σ₀.toRingEquiv⟩
  obtain ⟨g, q⟩ := v044035 (E := E) O (τ : Ω →+* Ω) fun a m => by
    rw [RingHom.coe_coe, t, ← map_sub]
    exact v269580 O (h a m)
  have e : ∀ x, τ (g (algebraMap E Ω x)) = algebraMap E Ω (σ₀ x) := fun x => by rw [g.commutes, t]
  exact ⟨O, .ofRingEquiv (f := g.toRingEquiv.trans τ) fun c => by
    rw [IsScalarTower.algebraMap_apply K E Ω]
    exact (e _).trans (congrArg _ (σ₀.commutes c)), rfl, q, e⟩
end w341306.w588463
