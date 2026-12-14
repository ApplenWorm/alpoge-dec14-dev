module
public import P.M22181
public import P.M43694

@[expose] public section

noncomputable section
open w439130.w611278.Dual NumberField Module
namespace w439130.w611278.v274497
open w365617
open scoped nonZeroDivisors

theorem w326537 (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] :
    ∃ (n : ℕ) (θ θ' : Fin n → L), (∀ j, IsIntegral ℤ (θ j) ∧
      IsIntegral ℤ ((Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) : L) * θ' j)) ∧
        ∀ x, ∑ j, Algebra.trace K L (θ' j * x) • θ j = x := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' (𝓞 K) (𝓞 L)
  have := Module.finitePresentation_of_finite (𝓞 K) (𝓞 L)
  have := Module.Flat.projective_of_finitePresentation (R := 𝓞 K) (M := 𝓞 L)
  obtain ⟨s, hs⟩ := Module.projective_lifting_property f .id hf
  have := IsIntegralClosure.isLocalization (𝓞 K) K L (𝓞 L)
  have change := IsLocalizedModule.isBaseChange (𝓞 K)⁰ K (IsScalarTower.toAlgHom (𝓞 K) (𝓞 L) L).toLinearMap
  choose θ' w425588 using fun j => ((Algebra.traceForm K L).toDual (traceForm_nondegenerate K L)).surjective
    (change.lift (Algebra.linearMap (𝓞 K) K ∘ₗ .proj j ∘ₗ s))
  have value (j) (y : 𝓞 L) : Algebra.trace K L (θ' j * y) = s y j :=
    (LinearMap.congr_fun (w425588 j) _).trans (change.lift_eq _ y)
  refine ⟨n, fun j => f (Pi.single j 1), θ', fun j => ⟨RingOfIntegers.isIntegral_coe _, ?_⟩, fun x => ?_⟩
  · have mem : (Ideal.absNorm (differentIdeal (𝓞 K) (𝓞 L)) : L) ∈ 1 / Submodule.traceDual (𝓞 K) K (1 : Submodule (𝓞 L) L) := by
      rw [← coeSubmodule_differentIdeal (𝓞 K) K (𝓞 L)]
      exact ⟨_, Ideal.absNorm_mem _, by simp⟩
    obtain ⟨y, hy⟩ := Submodule.mem_one.1 (Submodule.mem_div_iff_forall_mul_mem.1 mem (θ' j)
      (Submodule.mem_traceDual.2 fun a ha => (Submodule.mem_one.1 ha).elim fun y e => e ▸ ⟨_, (value j y).symm⟩))
    exact hy ▸ RingOfIntegers.isIntegral_coe y
  · induction x using change.inductionOn with
    | tmul y =>
      have e := congrArg (algebraMap (𝓞 L) L) ((LinearMap.pi_apply_eq_sum_univ f (s y)).symm.trans
        (LinearMap.congr_fun hs y))
      rw [map_sum] at e
      refine (Finset.sum_congr rfl fun j _ => (congrArg (· • _) (value j y)).trans ?_).trans e
      rw [show (fun i => if j = i then 1 else 0) = (Pi.single j 1 : Fin n → 𝓞 K) from funext fun i => by
        simp [Pi.single_apply, eq_comm], Algebra.smul_def, Algebra.smul_def, map_mul]
      rfl
    | smul c x h => simp only [mul_smul_comm, map_smul, smul_assoc, ← Finset.smul_sum, h]
    | add x y h h' => simp only [mul_add, map_add, add_smul, Finset.sum_add_distrib, h, h']

open Classical in
theorem v017624 {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] {n : ℕ} {θ θ' : Fin n → L}
    (dual : ∀ x, ∑ j, Algebra.trace K L (θ' j * x) • θ j = x) (φ ψ : L →+* ℂ)
    (h : ∀ c, φ (algebraMap K L c) = ψ (algebraMap K L c)) : ∑ j, φ (θ j) * ψ (θ' j) = if φ = ψ then 1 else 0 := by
  let := (ψ.comp (algebraMap K L)).toAlgebra
  let φ' : L →ₐ[K] ℂ := ⟨φ, h⟩
  refine (sub_eq_zero.1 (Fintype.linearIndependent_iff.1 (linearIndependent_algHom_toLinearMap K L ℂ)
    (fun χ => ∑ j, φ' (θ j) * χ (θ' j) - if φ' = χ then 1 else 0) (LinearMap.ext fun x => ?_) ⟨ψ, fun _ => rfl⟩)).trans
      (if_congr (AlgHom.ext_iff.trans RingHom.ext_iff.symm) rfl rfl)
  have e := congrArg φ' (dual x)
  simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes, trace_eq_sum_embeddings ℂ, Finset.sum_mul] at e
  rw [Finset.sum_comm] at e
  simpa [sub_smul, Finset.sum_mul, Finset.mul_sum, sub_eq_zero, mul_comm, mul_left_comm] using e

variable [Algebra w687479 ℂ] {K : w186652}

variable (K) in
structure w083526 (L : w186652) (m : ℕ) {J : Type} [Fintype J] (θ θ' : J → w687479) : Prop where
  w012600 : ∀ j, θ j ∈ L ∧ IsIntegral ℤ (θ j) ∧ IsIntegral ℤ (m * θ' j)
  one : ∑ j, θ j * θ' j = 1
  zero : ∀ σ : ℂ ≃+* ℂ, w847327 σ K → ¬w847327 σ L → ∑ j, σ (algebraMap w687479 ℂ (θ j)) * algebraMap w687479 ℂ (θ' j) = 0

theorem w683868 {L : w186652} [NumberField K] [NumberField L] (le : K ≤ L) :
    ∃ (m n : ℕ) (θ θ' : Fin n → w687479), m ≠ 0 ∧ w083526 K L m θ θ' ∧ Real.log m =
      finrank ℚ L * (Real.log |(discr L : ℝ)| / finrank ℚ L - Real.log |(discr K : ℝ)| / finrank ℚ K) := by
  classical
  let := (IntermediateField.inclusion le).toRingHom.toAlgebra
  obtain ⟨n, θ, θ', w012600, dual⟩ := w326537 K L
  have w719260 := natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
  have m₀ := left_ne_zero_of_mul (w719260 ▸ Int.natAbs_ne_zero.2 (discr_ne_zero L))
  refine ⟨_, n, fun j => θ j, fun j => θ' j, m₀, ⟨fun j => ⟨(θ j).2, (w012600 j).1.algebraMap (B := w687479),
    by simpa using (w012600 j).2.algebraMap (B := w687479)⟩, (algebraMap w687479 ℂ).injective ?_, fun σ hK hL =>
      (v017624 dual ((σ : ℂ →+* ℂ).comp (v929462 L)) (v929462 L) hK).trans (if_neg fun e => hL fun c => RingHom.congr_fun e c)⟩, ?_⟩
  · simpa using v017624 dual (v929462 L) (v929462 L) fun _ => rfl
  have e := congrArg (fun x : ℕ => Real.log x) w719260
  have K₀ : (finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  have L₀ : (finrank K L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 finrank_pos.ne'
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs] at e
  rw [e, Real.log_mul (Nat.cast_ne_zero.2 m₀) (by simp [discr_ne_zero]), Real.log_pow, ← finrank_mul_finrank ℚ K L]
  push_cast
  field_simp
  ring

section
open Polynomial

theorem w083526.v873494 {L : w186652} {m m' : ℕ} {J : Type} [Fintype J] {θ θ' : J → w687479}
    (h : w083526 K L m θ θ') (hm : m ∣ m') : w083526 K L m' θ θ' := by
  obtain ⟨c, rfl⟩ := hm
  refine ⟨fun j => ⟨(h.w012600 j).1, (h.w012600 j).2.1, ?_⟩, h.one, h.zero⟩
  have := ((h.w012600 j).2.2).mul (isIntegral_algebraMap (R := ℤ) (A := w687479) (x := (c : ℤ)))
  convert this using 1
  push_cast
  ring

theorem w083526.v760076 {L L' : w186652} {m n : ℕ} {J : Type} [Fintype J] {θ θ' : J → w687479} (hd : w083526 K L m θ θ')
    {R : Type} [Fintype R] [DecidableEq R] (f : R → w687479[X]) (α s : R → w687479) (hm : ∀ x, (f x).Monic)
    (hf : ∀ x k, (f x).coeff k ∈ L ∧ IsIntegral ℤ ((f x).coeff k)) (hα : ∀ x, (f x).IsRoot (α x))
    (hs : ∀ x, (f x).derivative.eval (α x) * s x = 1) (hns : ∀ x, IsIntegral ℤ (n * s x)) (w734074 : L ≤ L')
    (w188528 : ∀ x, α x ∈ L')
    (hfix : ∀ σ, w847327 σ L → (∀ x, σ (algebraMap w687479 ℂ (α x)) = algebraMap w687479 ℂ (α x)) → w847327 σ L') :
    ∃ (J' : Type) (_ : Fintype J') (ϑ w769879 : J' → w687479), w083526 K L' (m * n ^ Fintype.card R) ϑ w769879 := by
  have w372585 : ∀ x, IsIntegral ℤ (α x) := fun x => w802934 (hm x) (fun k => (hf x k).2) (hα x)
  set A : ∀ x, Fin (f x).natDegree → w687479 := fun x k => α x ^ (k : ℕ)
  set B : ∀ x, Fin (f x).natDegree → w687479 := fun x k => (f x /ₘ (X - C (α x))).coeff k * s x
  refine ⟨J × ((x : R) → Fin (f x).natDegree), inferInstance, fun p => θ p.1 * ∏ x, A x (p.2 x),
    fun p => θ' p.1 * ∏ x, B x (p.2 x), ⟨fun p => ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact L'.mul_mem (w734074 (hd.w012600 p.1).1) (prod_mem fun x _ => pow_mem (w188528 x) _)
  · exact (hd.w012600 p.1).2.1.mul (IsIntegral.prod _ fun x _ => (w372585 x).pow _)
  · have key : ((m * n ^ Fintype.card R : ℕ) : w687479) * (θ' p.1 * ∏ x, B x (p.2 x)) =
        (m * θ' p.1) * ∏ x, (f x /ₘ (X - C (α x))).coeff (p.2 x) * (n * s x) := by
      simp only [B, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      push_cast
      ring
    rw [key]
    exact (hd.w012600 p.1).2.2.mul (IsIntegral.prod _ fun x _ =>
      (w875934 (fun k => (hf x k).2) (w372585 x) _).mul (hns x))
  · have := w845182 (RingHom.id w687479) (RingHom.id w687479) θ θ' A B
    simp only [RingHom.id_apply] at this
    rw [this, hd.one, one_mul]
    refine Finset.prod_eq_one fun x _ => ?_
    simpa using w969759 (RingHom.id w687479) (RingHom.id w687479) (hα x) (hs x) fun k => rfl
  · intro σ hK hσ
    have := w845182 ((σ : ℂ →+* ℂ).comp (algebraMap w687479 ℂ)) (algebraMap w687479 ℂ) θ θ' A B
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at this
    rw [this]
    by_cases hL : w847327 σ L
    · obtain ⟨x, hx⟩ : ∃ x, σ (algebraMap w687479 ℂ (α x)) ≠ algebraMap w687479 ℂ (α x) := by
        by_contra! h
        exact hσ (hfix σ hL h)
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x) ?_)
      simpa [A, B, hx] using w969759 ((σ : ℂ →+* ℂ).comp (algebraMap w687479 ℂ)) (algebraMap w687479 ℂ) (hα x) (hs x)
        fun k => hL ⟨_, (hf x k).1⟩
    · rw [hd.zero σ hK hL, zero_mul]

theorem w083526.v852754 {L : w186652} [NumberField L] {m : ℕ} {J : Type} [Fintype J] {θ θ' : J → w687479}
    (hd : w083526 K L m θ θ') {ι : Type} [Fintype ι] {G δ n : ℕ} {u₀} {l : ι → MvPolynomial (Fin G) w687479}
    {Φ : ι → _} (hn : n ≠ 0) (hΦ : ∀ i, w148481 L δ n u₀ (l i) (Φ i)) :
    ∃ (L' : w186652) (_ : NumberField L') (J : Type) (_ : Fintype J) (θ θ' : J → w687479), L ≤ L' ∧
      (∀ i α, ((Φ i).map (w021680 u₀)).IsRoot α → α ∈ L') ∧ w083526 K L' (m * n ^ (Fintype.card ι * δ)) θ θ' := by
  classical
  choose a b r hab heq w157548 using fun i => (hΦ i).simple
  choose c hc w621878 using w157548
  set f : ι → w687479[X] := fun i => (Φ i).map (w021680 u₀) with w388461
  have hn' : (n : w687479) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hm : ∀ i, (f i).Monic := fun i => (hΦ i).monic.map _
  have hf : ∀ i k, (f i).coeff k ∈ L ∧ IsIntegral ℤ ((f i).coeff k) := fun i k => by
    rw [w388461, coeff_map]
    exact w932859 ((hΦ i).w012600.2 k) u₀
  have w741401 : ∀ i k, IsIntegral ℤ (((b i).map (w021680 u₀)).coeff k) := fun i k => by
    rw [coeff_map]
    exact (w932859 (hab i k).2 u₀).2
  have hbf : ∀ i α, (f i).IsRoot α →
      ((b i).map (w021680 u₀)).eval α * (f i).derivative.eval α = w021680 u₀ (r i) := by
    intro i α hα
    have h := congrArg (fun P => (P.map (w021680 u₀)).eval α) (heq i)
    have h0 : ((Φ i).map (w021680 u₀)).eval α = 0 := hα
    simp only [Polynomial.map_add, Polynomial.map_mul, ← derivative_map, map_C, eval_add, eval_mul, eval_C, h0,
      mul_zero, zero_add] at h
    exact h
  have w432456 : ∀ i α, α ∈ (f i).roots.toFinset ↔ (f i).IsRoot α := fun i α => by
    rw [Multiset.mem_toFinset, mem_roots (hm i).ne_zero]
  set S : Finset w687479 := Finset.univ.biUnion fun i => (f i).roots.toFinset
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set w687479)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  set L' : w186652 := L ⊔ IntermediateField.adjoin ℚ (S : Set w687479)
  have : NumberField L' := { }
  have w567361 : ∀ i α, (f i).IsRoot α → α ∈ L' := fun i α h => (le_sup_right : _ ≤ L')
    (IntermediateField.subset_adjoin ℚ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (w432456 i α).2 h⟩))
  let R := Σ i : ι, {α // α ∈ (f i).roots.toFinset}
  have hcard : Fintype.card R ≤ Fintype.card ι * δ := by
    rw [Fintype.card_sigma]
    calc ∑ i, Fintype.card {α // α ∈ (f i).roots.toFinset} ≤ ∑ _i : ι, δ := Finset.sum_le_sum fun i _ => by
          rw [Fintype.card_coe]
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (hΦ i).degree))
      _ = Fintype.card ι * δ := by simp
  have hs : ∀ x : R, (f x.1).derivative.eval (x.2 : w687479) *
      (((b x.1).map (w021680 u₀)).eval (x.2 : w687479) * c x.1 / n) = 1 := by
    rintro ⟨i, α, hα⟩
    have h1 := hbf i α ((w432456 i α).1 hα)
    calc (f i).derivative.eval α * (((b i).map (w021680 u₀)).eval α * c i / n)
        = ((b i).map (w021680 u₀)).eval α * (f i).derivative.eval α * c i / n := by ring
      _ = 1 := by rw [h1, w621878 i, div_self hn']
  have hns : ∀ x : R, IsIntegral ℤ ((n : w687479) * (((b x.1).map (w021680 u₀)).eval (x.2 : w687479) * c x.1 / n)) := by
    rintro ⟨i, α, hα⟩
    have h2 : (n : w687479) * (((b i).map (w021680 u₀)).eval α * c i / n) = ((b i).map (w021680 u₀)).eval α * c i := by
      field_simp
    rw [h2]
    exact (w415627 (w741401 i) (w802934 (hm i) (fun k => (hf i k).2) ((w432456 i α).1 hα))).mul (hc i)
  have hfix : ∀ σ, w847327 σ L → (∀ x : R, σ (algebraMap w687479 ℂ x.2) = algebraMap w687479 ℂ x.2) → w847327 σ L' := by
    intro σ hL hR
    have hle : L' ≤ v716946 σ := sup_le (fun y hy => hL ⟨y, hy⟩) (IntermediateField.adjoin_le_iff.2 fun y hy => by
      obtain ⟨i, -, hy⟩ := Finset.mem_biUnion.1 hy
      exact v122736.2 (hR ⟨i, y, hy⟩))
    exact fun y => hle y.2
  obtain ⟨J', _, ϑ, w769879, hd'⟩ := hd.v760076 (L' := L') (n := n) (R := R) (fun x => f x.1) (fun x => (x.2 : w687479))
    (fun x => ((b x.1).map (w021680 u₀)).eval (x.2 : w687479) * c x.1 / n) (fun x => hm x.1) (fun x => hf x.1)
    (fun x => (w432456 _ _).1 x.2.2) hs hns le_sup_left (fun x => w567361 _ _ ((w432456 _ _).1 x.2.2)) hfix
  exact ⟨L', inferInstance, J', inferInstance, ϑ, w769879, le_sup_left, w567361,
    hd'.v873494 (mul_dvd_mul_left _ (pow_dvd_pow _ hcard))⟩

end

open MvPolynomial in
theorem w083526.v457027 {L : w186652} {m : ℕ} {J I R : Type} [Fintype J] [Fintype R] {θ θ' : J → w687479}
    (hd : w083526 K L m θ θ') {T : I × J → ℂ} (τ : R → ℂ ≃+* ℂ) (hT : AlgebraicIndependent w687479 T)
    (hK : ∀ r r', w847327 ((τ r')⁻¹ * τ r) K) (hτ : ∀ r r', w847327 ((τ r')⁻¹ * τ r) L → r = r') :
    AlgebraicIndependent w687479 fun a : R × I => ∑ j, τ a.1 (algebraMap w687479 ℂ (θ j)) * T (a.2, j) := by
  classical
  choose c hc using fun (r : R) (j : J) => w992112.w785329 (τ r) (θ j)
  choose c' hc' using fun (r : R) (j : J) => w992112.w785329 (τ r) (θ' j)
  have w637352 : ∀ r r', ∑ j, c r j * c' r' j = if r = r' then 1 else 0 := by
    intro r r'
    apply (algebraMap w687479 ℂ).injective
    have hsum : algebraMap w687479 ℂ (∑ j, c r j * c' r' j) = τ r' (∑ j, ((τ r')⁻¹ * τ r)
        (algebraMap w687479 ℂ (θ j)) * algebraMap w687479 ℂ (θ' j)) := by
      simp only [map_sum, map_mul, hc, hc', RingAut.mul_apply]
      exact Finset.sum_congr rfl fun j _ => by rw [← RingAut.mul_apply, mul_inv_cancel, RingAut.one_apply]
    rw [hsum]
    split_ifs with h
    · subst h
      rw [inv_mul_cancel]
      simp only [RingAut.one_apply, ← map_mul, ← map_sum, hd.one, map_one]
    · rw [hd.zero _ (hK r r') fun hf => h (hτ r r' hf), map_zero, map_zero]
  let Y : R × I → MvPolynomial (I × J) w687479 := fun a => ∑ j, C (c a.1 j) * X (a.2, j)
  let ψ : MvPolynomial (I × J) w687479 →ₐ[w687479] MvPolynomial (R × I) w687479 :=
    aeval fun b => ∑ r, C (c' r b.2) * X (r, b.1)
  have hleft : ψ.comp (aeval Y) = AlgHom.id w687479 _ := by
    refine algHom_ext fun a => ?_
    simp only [AlgHom.comp_apply, aeval_X, AlgHom.id_apply, Y, ψ, map_sum, map_mul, aeval_C,
      algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp only [← mul_assoc, ← map_mul, ← Finset.sum_mul, ← map_sum, w637352]
    simp
  have hY : AlgebraicIndependent w687479 Y := algebraicIndependent_iff_injective_aeval.mpr
    (Function.LeftInverse.injective (g := ψ) fun p => DFunLike.congr_fun hleft p)
  have w428092 := hY.map' (algebraicIndependent_iff_injective_aeval.mp hT)
  convert w428092 using 1
  ext a
  simp [Y, map_sum, hc]

end w439130.w611278.v274497
