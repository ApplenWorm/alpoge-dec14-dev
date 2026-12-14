import Mathlib

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w803620.w475470
open IntermediateField Set PowerSeries
section
variable {k K S M L σ I J : Type} [Field k] [Field K] [Field S] [Field M] [Field L]
theorem w402793 [Algebra K S] [Fintype σ] (ξ : σ → S) (ω : σ → ℕ) (hω : ∀ i, 0 < ω i) : ∃ Θ : MvPowerSeries σ K →+* S⟦X⟧,
    (∀ a, Θ (MvPowerSeries.C a) = C (algebraMap K S a)) ∧ (∀ i, Θ (MvPowerSeries.X i) = C (ξ i) * X ^ ω i) ∧
    ∀ f n, coeff n (Θ f) = ∑ᶠ d : σ →₀ ℕ, if n = Finsupp.weight ω d then algebraMap K S (MvPowerSeries.coeff d f) * ∏ i, ξ i ^ d i else 0 := by
  have h : MvPowerSeries.HasSubst fun i => (C (ξ i) * X ^ ω i : S⟦X⟧) := MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
    show constantCoeff (C (ξ i) * X ^ ω i : S⟦X⟧) = 0
    simp [(hω i).ne']
  refine ⟨(MvPowerSeries.substAlgHom (R := K) h).toRingHom, fun a => ?_, fun i => MvPowerSeries.substAlgHom_X h i, fun f n => ?_⟩
  · have := (MvPowerSeries.substAlgHom (R := K) h).commutes a
    rw [MvPowerSeries.algebraMap_apply, MvPowerSeries.algebraMap_apply] at this
    exact this
  have e : (MvPowerSeries.substAlgHom (R := K) h).toRingHom f = MvPowerSeries.subst (fun i => (C (ξ i) * X ^ ω i : S⟦X⟧)) f :=
    congrFun (MvPowerSeries.coe_substAlgHom h) f
  rw [e]
  refine (MvPowerSeries.coeff_subst h f (Finsupp.single () n)).trans (finsum_congr fun d => ?_)
  have p : (d.prod fun s e => (C (ξ s) * X ^ ω s : S⟦X⟧) ^ e) = C (∏ i, ξ i ^ d i) * X ^ Finsupp.weight ω d := by
    rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _, Finsupp.weight_apply, Finsupp.sum_fintype d (fun i c => c • ω i) fun _ => zero_smul _ _]
    simp only [mul_pow, Finset.prod_mul_distrib, map_prod, map_pow, ← pow_mul, Finset.prod_pow_eq_pow_sum, smul_eq_mul, mul_comm]
  show MvPowerSeries.coeff d f • coeff n (d.prod fun s e => (C (ξ s) * X ^ ω s : S⟦X⟧) ^ e) = _
  rw [p, coeff_C_mul, coeff_X_pow, Algebra.smul_def]
  split_ifs <;> simp
theorem lead [Algebra K S] [Fintype σ] {ξ : σ → S} {ω : σ → ℕ} {g : S⟦X⟧} {f : MvPowerSeries σ K}
    (h : ∀ n, coeff n g = ∑ᶠ d : σ →₀ ℕ, if n = Finsupp.weight ω d then algebraMap K S (MvPowerSeries.coeff d f) * ∏ i, ξ i ^ d i else 0) (γ : σ →₀ ℕ)
    (m : ∀ γ' ≠ γ, MvPowerSeries.coeff γ' f ≠ 0 → Finsupp.weight ω γ < Finsupp.weight ω γ') :
    ∃ g', g = X ^ Finsupp.weight ω γ * g' ∧ constantCoeff g' = algebraMap K S (MvPowerSeries.coeff γ f) * ∏ i, ξ i ^ γ i := by
  have z : ∀ n ≤ Finsupp.weight ω γ, ∀ d ≠ γ, (if n = Finsupp.weight ω d then algebraMap K S (MvPowerSeries.coeff d f) * ∏ i, ξ i ^ d i else 0) = 0 := fun n l d ne => by
    split_ifs with e
    · rw [not_not.1 fun c => (m d ne c).not_ge (e ▸ l), map_zero, zero_mul]
    · rfl
  obtain ⟨g', rfl⟩ : X ^ Finsupp.weight ω γ ∣ g := X_pow_dvd_iff.2 fun n l => by
    rw [h, finsum_eq_single _ γ (z n l.le)]
    simp [l.ne]
  refine ⟨g', rfl, ?_⟩
  have := h (0 + Finsupp.weight ω γ)
  rw [coeff_X_pow_mul, zero_add, finsum_eq_single _ γ (z _ le_rfl)] at this
  simpa using this
theorem w579066 {ω : σ → ℕ} (hω : ∀ i, 0 < ω i) {γ : σ →₀ ℕ} (n : γ ≠ 0) : Finsupp.weight ω (0 : σ →₀ ℕ) < Finsupp.weight ω γ := by
  obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 n
  rw [map_zero]
  exact (Nat.pos_of_ne_zero hi).trans_le (Finsupp.le_weight ω (hω i).ne' γ)
variable (K σ) in
theorem w792042 : ∃ (S : Type) (_ : Field S) (_ : Algebra K S) (ξ : σ → S), AlgebraicIndependent K ξ ∧ adjoin K (range ξ) = ⊤ := by
  let f := IsScalarTower.toAlgHom K (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))
  refine ⟨FractionRing (MvPolynomial σ K), inferInstance, inferInstance, f ∘ MvPolynomial.X,
    (MvPolynomial.algebraicIndependent_X σ K).map' (f := f) (IsFractionRing.injective _ _), top_unique fun x _ => ?_⟩
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ K) x
  have e : ∀ a, MvPolynomial.aeval (f ∘ MvPolynomial.X) a = f a := fun a =>
    (MvPolynomial.comp_aeval_apply MvPolynomial.X f a).symm.trans (congrArg f (MvPolynomial.aeval_X_left_apply a))
  exact (mem_adjoin_range_iff K _ _).2 ⟨a, b, by rw [e, e]; rfl⟩
variable (S) in
theorem w994915 : ∃ (M : Type) (_ : Field M) (ι : S⟦X⟧ →+* M), Function.Injective ι ∧ ∀ x, (∃ g, ι g = x) ∨ ∃ g, ι g = x⁻¹ :=
  ⟨FractionRing S⟦X⟧, inferInstance, algebraMap _ _, IsFractionRing.injective _ _, ValuationRing.isInteger_or_isInteger S⟦X⟧⟩
theorem w789748 (ι : S⟦X⟧ →+* M) (inj : Function.Injective ι) (w573381 : ∀ x, (∃ g, ι g = x) ∨ ∃ g, ι g = x⁻¹) (e : L →+* M) :
    ∃ (O : ValuationSubring L) (φ : O →+* S), (∀ x g, e x = ι g → ∃ h : x ∈ O, φ ⟨x, h⟩ = constantCoeff g) ∧ (∀ x : O, ∃ g, e x = ι g ∧ φ x = constantCoeff g) ∧ IsLocalHom φ ∧
      ∀ π, e π = ι X → π ≠ 0 ∧ O.valuation π < 1 ∧ ∀ a, O.valuation a < 1 → O.valuation a ≤ O.valuation π := by
  obtain ⟨O, hO⟩ : ∃ O : ValuationSubring L, ∀ x, x ∈ O ↔ ∃ g, ι g = e x :=
    ⟨ValuationSubring.ofSubring (ι.range.comap e) fun x => (w573381 (e x)).imp id fun ⟨g, h⟩ => ⟨g, h.trans (map_inv₀ e x).symm⟩, fun _ => Iff.rfl⟩
  choose G hG using fun x : O => (hO x).1 x.2
  let G' : O →+* S⟦X⟧ := ⟨⟨⟨G, inj (by simp [hG])⟩, fun a b => inj (by simp [hG])⟩, inj (by simp [hG]), fun a b => inj (by simp [hG])⟩
  have a : ∀ x g, e x = ι g → ∃ h : x ∈ O, (constantCoeff.comp G') ⟨x, h⟩ = constantCoeff g := fun x g h =>
    ⟨(hO x).2 ⟨g, h.symm⟩, congrArg constantCoeff (inj ((hG _).trans h))⟩
  have b : ∀ x : O, ∃ g, e x = ι g ∧ (constantCoeff.comp G') x = constantCoeff g := fun x => ⟨G x, (hG x).symm, rfl⟩
  generalize constantCoeff.comp G' = φ at a b
  have loc : ∀ x : O, φ x ≠ 0 → IsUnit x := fun x n => by
    obtain ⟨g, p, q⟩ := b x
    obtain ⟨g', o⟩ := (isUnit_iff_constantCoeff.2 (q ▸ n).isUnit).exists_right_inv
    have o' : e x * ι g' = 1 := by rw [p, ← map_mul, o, map_one]
    obtain ⟨m, -⟩ := a (x : L)⁻¹ g' (by rw [map_inv₀, eq_inv_of_mul_eq_one_right o'])
    exact .of_mul_eq_one ⟨_, m⟩ (Subtype.ext (mul_inv_cancel₀ fun z => n (by rw [show x = 0 from Subtype.ext z, map_zero])))
  refine ⟨O, φ, a, b, ⟨fun x u => loc x u.ne_zero⟩, fun π h => ?_⟩
  have w214124 : ι X ≠ 0 := fun z => X_ne_zero (inj (z.trans (map_zero ι).symm))
  have w837908 : π ≠ 0 := fun z => w214124 (by rw [← h, z, map_zero])
  obtain ⟨m, r⟩ := a π X h
  refine ⟨w837908, (O.valuation_lt_one_iff ⟨π, m⟩).1 fun u => (u.map φ).ne_zero (r.trans constantCoeff_X), fun x l => ?_⟩
  have w790841 := (O.valuation_le_one_iff x).1 l.le
  obtain ⟨g, p, q⟩ := b ⟨x, w790841⟩
  obtain ⟨g', rfl⟩ := X_dvd_iff.2 (q.symm.trans (not_not.1 fun n => (O.valuation_lt_one_iff ⟨x, w790841⟩).2 l (loc _ n)))
  obtain ⟨m', -⟩ := a (x / π) g' (by rw [map_div₀, h, show e x = _ from p, map_mul, mul_div_cancel_left₀ _ w214124])
  exact (O.valuation_le_iff x π).2 ⟨⟨_, m'⟩, div_mul_cancel₀ x w837908⟩
open MvPolynomial in
theorem w553883 [Algebra k L] [Algebra k S] [Finite I] (O : ValuationSubring L) (φ : O →+* S) (loc : IsLocalHom φ) (hc : ∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c)
    (u : I → L) (r : I → S) (hu : ∀ i, ∃ h, φ ⟨u i, h⟩ = r i) (i₀ : I) (w575353 : r i₀ = 0) (u0 : u i₀ ≠ 0) (f : J → I) (w379032 : Function.Injective f) (fr : ∀ i ≠ i₀, i ∈ range f)
    (w465623 : AlgebraicIndependent k (r ∘ f)) : AlgebraicIndependent k u ∧ ∀ P : MvPolynomial I k, P ≠ 0 → i₀ ∉ P.vars → O.valuation (aeval u P) = 1 := by
  classical
  have ev : ∀ P : MvPolynomial I k, ∃ x : O, x.1 = aeval u P ∧ φ x = aeval r P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact (hc c).elim fun h e => ⟨⟨_, h⟩, (aeval_C _ c).symm, e.trans (aeval_C _ c).symm⟩
    | add p q a b =>
      obtain ⟨x, a, a'⟩ := a
      obtain ⟨y, b, b'⟩ := b
      exact ⟨x + y, by rw [map_add, ← a, ← b]; rfl, by rw [map_add, map_add, a', b']⟩
    | mul_X p i a =>
      obtain ⟨x, a, a'⟩ := a
      obtain ⟨h, e⟩ := hu i
      exact ⟨x * ⟨_, h⟩, by rw [map_mul, ← a, aeval_X]; rfl, by rw [map_mul, map_mul, a', e, aeval_X]⟩
  have nz : ∀ P : MvPolynomial I k, i₀ ∉ P.vars → aeval r P = 0 → P = 0 := fun P n z => by
    obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range P f w379032 fun i m => fr i fun e => n (e ▸ m)
    rw [aeval_rename] at z
    rw [algebraicIndependent_iff.1 w465623 Q z, map_zero]
  refine ⟨algebraicIndependent_iff.2 fun P z => by_contra fun n => ?_, fun P n v => ?_⟩
  · obtain ⟨m, Q, d, rfl⟩ := WfDvdMonoid.max_power_factor' n (x := MvPolynomial.X i₀) fun h => by simpa using h.map (eval 0)
    rw [map_mul, map_pow, aeval_X] at z
    obtain ⟨x, a, b⟩ := ev Q
    rw [show x = 0 from Subtype.ext (a.trans ((mul_eq_zero.1 z).resolve_left (pow_ne_zero _ u0))), map_zero, ← divMonomial_add_modMonomial_single Q i₀,
      map_add, map_mul, aeval_X, w575353, zero_mul, zero_add] at b
    refine d (X_dvd_iff_modMonomial_eq_zero.2 (nz _ (fun v => ?_) b.symm))
    obtain ⟨α, s, t⟩ := (mem_vars_iff_mem_support i₀).1 v
    exact mem_support_iff.1 s (coeff_modMonomial_of_le Q (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 t))))
  · obtain ⟨x, a, b⟩ := ev P
    rw [← a]
    exact (O.valuation_eq_one_iff x).1 (loc.1 x (b.trans_ne fun z => n (nz P v z)).isUnit)
end
variable {Q k F K S E M Ω L I : Type} [Field Q] [Field k] [Field F] [Field K] [Field S] [Field E] [Field M] [Field Ω] [Field L]
theorem w993321 [Algebra F M] (A : Set M) (T : Set (adjoin F A)) (h : A ⊆ (↑) '' T) : adjoin F T = ⊤ := top_unique fun x _ => by
  obtain ⟨y, m, e⟩ := (adjoin_le_iff (T := (adjoin F T).map (adjoin F A).val)).2 (fun a s => let ⟨b, t, e⟩ := h s; ⟨b, subset_adjoin F T t, e⟩) x.2
  exact (Subtype.ext e : y = x) ▸ m
variable (Q) in
theorem w858987 [Algebra Q F] [Algebra k F] [Algebra k K] (θ : F →+* M) (c : K →+* M) (h : ∀ a, θ (algebraMap k F a) = c (algebraMap k K a)) (P : M) :
    ∃ (Ω L : Type) (_ : Field Ω) (_ : Field L) (_ : Algebra F Ω) (_ : Algebra Q Ω) (_ : Algebra k Ω) (_ : Algebra Ω L) (_ : Algebra Q L) (_ : Algebra k L)
      (_ : IsScalarTower Q F Ω) (_ : IsScalarTower Q Ω L) (_ : IsScalarTower k Ω L) (p : Ω) (j : K →ₐ[k] L) (e : L →+* M), adjoin F {p} = ⊤ ∧ adjoin Ω (range j) = ⊤ ∧
        (∀ f, e (algebraMap Ω L (algebraMap F Ω f)) = θ f) ∧ e (algebraMap Ω L p) = P ∧ ∀ a, e (j a) = c a := by
  letI : Algebra F M := θ.toAlgebra
  letI : Algebra Q (adjoin F {P}) := ((algebraMap F _).comp (algebraMap Q F)).toAlgebra
  letI : Algebra k (adjoin F {P}) := ((algebraMap F _).comp (algebraMap k F)).toAlgebra
  letI : Algebra Q (adjoin (adjoin F {P}) (range c)) := ((algebraMap (adjoin F {P}) _).comp (algebraMap Q _)).toAlgebra
  letI : Algebra k (adjoin (adjoin F {P}) (range c)) := ((algebraMap (adjoin F {P}) _).comp (algebraMap k _)).toAlgebra
  exact ⟨adjoin F {P}, adjoin (adjoin F {P}) (range c), inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    .of_algebraMap_eq' rfl, .of_algebraMap_eq' rfl, .of_algebraMap_eq' rfl, AdjoinSimple.gen F P,
    ⟨c.codRestrict _ fun a => subset_adjoin _ _ ⟨a, rfl⟩, fun a => Subtype.ext (h a).symm⟩, (IntermediateField.val _).toRingHom,
    w993321 _ _ fun a s => ⟨_, rfl, s.symm⟩, w993321 _ _ fun _ ⟨a, s⟩ => ⟨_, ⟨a, rfl⟩, s⟩, fun _ => rfl, rfl, fun _ => rfl⟩
section
variable [Algebra F S] [Algebra F Ω] {ι : S⟦X⟧ →+* M} (inj : Function.Injective ι) {θ : F →+* S⟦X⟧} {p : Ω} (top : adjoin F {p} = ⊤) {e : Ω →+* M}
  (h1 : ∀ f, e (algebraMap F Ω f) = ι (θ f)) (h2 : e p = ι X)
include inj top h1 h2
theorem w346158 (h0 : ∀ f, constantCoeff (θ f) = algebraMap F S f) (x : Ω) (g : S⟦X⟧) (h : e x = ι g) : constantCoeff g ∈ range (algebraMap F S) := by
  have c0 : ∀ r : Polynomial F, constantCoeff (Polynomial.eval₂RingHom θ X r) = algebraMap F S (r.coeff 0) := fun r => by
    rw [Polynomial.coe_eval₂RingHom, Polynomial.hom_eval₂, constantCoeff_X, Polynomial.eval₂_at_zero]
    exact h0 _
  have ev : ∀ r : Polynomial F, e (Polynomial.aeval p r) = ι (Polynomial.eval₂RingHom θ X r) := fun r => by
    rw [Polynomial.coe_eval₂RingHom, Polynomial.aeval_def, Polynomial.hom_eval₂, Polynomial.hom_eval₂, h2, show e.comp (algebraMap F Ω) = ι.comp θ from RingHom.ext h1]
  have w417174 : Polynomial.eval₂RingHom θ X Polynomial.X = X := Polynomial.eval₂_X _ _
  generalize Polynomial.eval₂RingHom θ X = v at c0 ev w417174
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_simple_iff F x).1 (top.ge trivial)
  by_cases z : Polynomial.aeval p q = 0
  · rw [z, div_zero, map_zero, ← map_zero ι] at h
    exact ⟨0, by rw [← inj h, map_zero, map_zero]⟩
  have m : g * v q = v r := inj (by rw [map_mul, ← h, ← ev, ← ev, ← map_mul, div_mul_cancel₀ _ z])
  obtain ⟨n, q, d, rfl⟩ := WfDvdMonoid.max_power_factor (a₀ := q) (fun o => z (by rw [o, map_zero])) Polynomial.irreducible_X
  rw [Polynomial.X_dvd_iff] at d
  clear h z
  induction n generalizing r with
  | zero =>
    have := congrArg constantCoeff m
    rw [pow_zero, one_mul, map_mul, c0, c0] at this
    exact ⟨r.coeff 0 / q.coeff 0, by rw [map_div₀, ← this, mul_div_cancel_right₀ _ ((map_ne_zero _).2 d)]⟩
  | succ n ih =>
    rw [pow_succ', mul_assoc, map_mul, w417174, mul_left_comm] at m
    have := congrArg constantCoeff m
    rw [map_mul, constantCoeff_X, zero_mul, c0] at this
    obtain ⟨r', rfl⟩ := Polynomial.X_dvd_iff.2 ((_root_.map_eq_zero _).1 this.symm)
    rw [map_mul v Polynomial.X r', w417174] at m
    exact ih r' (mul_left_cancel₀ X_ne_zero m)
theorem w261992 [Algebra E S] (hE : ∀ f n, coeff n (θ f) ∈ range (algebraMap E S)) (x : Ω) : ∃ (n : ℕ) (g : E⟦X⟧), ι X ^ n * e x = ι (PowerSeries.map (algebraMap E S) g) := by
  obtain ⟨l, hl⟩ : ∃ l : E⟦X⟧ →+* M, ∀ g, ι (PowerSeries.map (algebraMap E S) g) = l g := ⟨ι.comp (PowerSeries.map _), fun _ => rfl⟩
  have w688841 : l X = ι X := by rw [← hl, map_X]
  have w214124 : ι X ≠ 0 := fun z => X_ne_zero (inj (z.trans (map_zero ι).symm))
  simp only [hl]
  have m : x ∈ adjoin F {p} := top.ge trivial
  induction m using adjoin_induction with
  | mem x hx => exact ⟨0, X, by rw [hx, pow_zero, one_mul, h2, w688841]⟩
  | algebraMap f =>
    choose a ha using hE f
    exact ⟨0, PowerSeries.mk a, by rw [pow_zero, one_mul, h1, ← hl]; exact congrArg ι (PowerSeries.ext fun n => by rw [coeff_map, coeff_mk, ha])⟩
  | add x y _ _ a b =>
    obtain ⟨n, g, a⟩ := a
    obtain ⟨n', g', b⟩ := b
    exact ⟨n + n', X ^ n' * g + X ^ n * g', by rw [map_add l, map_mul, map_mul, map_pow, map_pow, w688841, ← a, ← b, map_add]; ring⟩
  | inv x _ a =>
    obtain ⟨n, g, a⟩ := a
    by_cases z : e x = 0
    · exact ⟨0, 0, by rw [map_inv₀, z, inv_zero, mul_zero, map_zero]⟩
    obtain ⟨m, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible (x := g) (fun o => mul_ne_zero (pow_ne_zero n w214124) z (by rw [a, o, map_zero])) X_irreducible
    refine ⟨m, (u⁻¹).val * X ^ n, ?_⟩
    rw [map_mul, map_pow, w688841] at a ⊢
    rw [map_inv₀, mul_inv_eq_iff_eq_mul₀ z, mul_assoc, a, ← mul_assoc, ← map_mul, u.inv_mul, map_one, one_mul]
  | mul x y _ _ a b =>
    obtain ⟨n, g, a⟩ := a
    obtain ⟨n', g', b⟩ := b
    exact ⟨n + n', g * g', by rw [map_mul l, ← a, ← b, map_mul]; ring⟩
end
theorem w784326 [Algebra E S] [Algebra Ω L] {ι : S⟦X⟧ →+* M} (inj : Function.Injective ι) {e : L →+* M}
    (h : ∀ x : Ω, ∃ (n : ℕ) (g : E⟦X⟧), ι X ^ n * e (algebraMap Ω L x) = ι (PowerSeries.map (algebraMap E S) g)) (T : Submodule E S) (A : Set L)
    (hA : ∀ a ∈ A, ∃ b ∈ T, e a = ι (C b)) {x : L} (m : x ∈ Submodule.span Ω A) {g : S⟦X⟧} (o : e x = ι g) : constantCoeff g ∈ T := by
  have mu : ∀ (g₀ : E⟦X⟧) (g : S⟦X⟧), (∀ m, coeff m g ∈ T) → ∀ m, coeff m (PowerSeries.map (algebraMap E S) g₀ * g) ∈ T := fun g₀ g t m => by
    rw [coeff_mul]
    exact sum_mem fun q _ => by rw [coeff_map, ← Algebra.smul_def]; exact T.smul_mem _ (t _)
  obtain ⟨n, g', a, t⟩ : ∃ (n : ℕ) (g : S⟦X⟧), ι X ^ n * e x = ι g ∧ ∀ m, coeff m g ∈ T := by
    clear o
    induction m using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, t, o⟩ := hA x hx
      exact ⟨0, C b, by rw [pow_zero, one_mul, o], fun m => by rw [coeff_C]; split_ifs; exacts [t, T.zero_mem]⟩
    | zero => exact ⟨0, 0, by simp, fun m => by simp⟩
    | add x y _ _ a b =>
      obtain ⟨n, g, a, t⟩ := a
      obtain ⟨n', g', b, t'⟩ := b
      exact ⟨n + n', PowerSeries.map (algebraMap E S) (X ^ n') * g + PowerSeries.map (algebraMap E S) (X ^ n) * g', by
        simp only [map_add, map_mul, map_pow, map_X, ← a, ← b]
        ring, fun m => by rw [map_add]; exact add_mem (mu _ _ t m) (mu _ _ t' m)⟩
    | smul c x _ a =>
      obtain ⟨n, g, a, t⟩ := a
      obtain ⟨n', g', b⟩ := h c
      exact ⟨n + n', _, by rw [map_mul ι, ← a, ← b, Algebra.smul_def, map_mul]; ring, mu g' g t⟩
  rw [o, ← map_pow, ← map_mul] at a
  have := t (0 + n)
  rwa [← inj a, coeff_X_pow_mul, coeff_zero_eq_constantCoeff] at this
theorem w766262 [Algebra K S] {O : Type} [CommRing O] (φ : O →+* S) (loc : IsLocalHom φ) {A : Set S} (top : adjoin K A = ⊤) (h1 : A ⊆ range φ)
    (h2 : ∀ a, algebraMap K S a ∈ range φ) : Function.Surjective φ := fun x => by
  have m : x ∈ adjoin K A := top.ge trivial
  show x ∈ φ.range
  induction m using adjoin_induction with
  | mem x hx => exact h1 hx
  | algebraMap f => exact h2 f
  | add x y _ _ a b => exact add_mem a b
  | mul x y _ _ a b => exact mul_mem a b
  | inv x _ a =>
    obtain ⟨y, rfl⟩ := a
    by_cases z : φ y = 0
    · exact ⟨0, by rw [z, inv_zero, map_zero]⟩
    · obtain ⟨u, rfl⟩ := loc.1 y (Ne.isUnit z)
      exact ⟨↑u⁻¹, map_units_inv φ u⟩
theorem w066701 [Algebra F Ω] (A : Set Ω) (h : ∀ x : Ω, IsAlgebraic (adjoin F A) x) : Algebra.trdeg F Ω ≤ Cardinal.mk A :=
  have := IntermediateField.isAlgebraic_adjoin_iff_top.1 (⟨h⟩ : Algebra.IsAlgebraic (adjoin F A) Ω)
  Algebra.IsAlgebraic.trdeg_le_cardinalMk F A
section
variable [Algebra k K] [Algebra k Ω] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] (j : K →ₐ[k] L) (top : adjoin Ω (range j) = ⊤)
theorem w874362 (A : Set K) {a : K} (m : a ∈ adjoin k A) : j a ∈ adjoin Ω (j '' A) :=
  (adjoin_le_iff (T := ((adjoin Ω (j '' A)).restrictScalars k).comap j)).2 (fun b s => subset_adjoin Ω (j '' A) ⟨b, s, rfl⟩) m
include top
theorem w690286 (h : (⊤ : IntermediateField k K).FG) : (⊤ : IntermediateField Ω L).FG := by
  classical
  obtain ⟨G, hG⟩ := h
  refine ⟨G.image j, top_unique (top.ge.trans (adjoin_le_iff.2 ?_))⟩
  rintro _ ⟨a, rfl⟩
  rw [Finset.coe_image]
  exact w874362 j _ (hG.ge trivial)
theorem w220432 : Algebra.trdeg Ω L ≤ Algebra.trdeg k K := by
  obtain ⟨A, hA⟩ := exists_isTranscendenceBasis k K
  have al := hA.isAlgebraic_field
  rw [Subtype.range_coe] at al
  refine (w066701 (j '' A) fun x => ?_).trans (Cardinal.mk_image_le.trans_eq hA.cardinalMk_eq_trdeg)
  refine mem_algebraicClosure_iff.1 ((adjoin_le_iff (T := (algebraicClosure (adjoin Ω (j '' A)) L).restrictScalars Ω)).2 ?_ (top.ge trivial))
  rintro _ ⟨a, rfl⟩
  exact mem_algebraicClosure_iff.2 ((al.isAlgebraic a).ringHom_of_comp_eq
    ((j.toRingHom.comp (algebraMap (adjoin k A) K)).codRestrict (adjoin Ω (j '' A)) fun b => w874362 j A b.2) j.toRingHom (RingHom.injective _) rfl)
end
theorem w844369 [Algebra k Ω] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L] (a : (⊤ : IntermediateField k Ω).FG) (b : (⊤ : IntermediateField Ω L).FG) :
    (⊤ : IntermediateField k L).FG := by
  obtain ⟨A, hA⟩ := a
  obtain ⟨B, hB⟩ := b
  have m : ∀ x, algebraMap Ω L x ∈ adjoin k (algebraMap Ω L '' A ∪ B) := fun x =>
    adjoin.mono k _ _ subset_union_left (w874362 (Ω := k) (IsScalarTower.toAlgHom k Ω L) A (hA.ge trivial))
  have : adjoin k (algebraMap Ω L '' A ∪ B) = ⊤ := top_unique fun x _ =>
    (adjoin_le_iff (T := (adjoin k (algebraMap Ω L '' A ∪ B)).toSubfield.toIntermediateField m)).2 (fun y s => subset_adjoin k _ (.inr s)) (hB.ge trivial)
  exact this ▸ fg_adjoin_of_finite ((A.finite_toSet.image _).union B.finite_toSet)
def w988684 {σ : Type} (ω : σ → ℕ) (a : K) (γ : σ →₀ ℕ) (f : MvPowerSeries σ K) : Prop := (∃ m : ℕ, m ≠ 0 ∧ MvPowerSeries.coeff γ f = m * a) ∧
  ∀ γ' ≠ γ, MvPowerSeries.coeff γ' f ≠ 0 → Finsupp.weight ω γ < Finsupp.weight ω γ'
theorem v105279 {σ : Type} (ω : σ → ℕ) (a : K) (Z : Set (MvPowerSeries σ K))
    (h : ∀ f ∈ Z, ∀ i, ∃ g ∈ Z, ∀ α, MvPowerSeries.coeff α g = (α i + 1) * MvPowerSeries.coeff (α + Finsupp.single i 1) f) (δ : σ →₀ ℕ) :
    ∀ γ, (∃ f ∈ Z, w988684 ω a (γ + δ) f) → ∃ f ∈ Z, w988684 ω a γ f := by
  induction δ using Finsupp.induction_linear with
  | zero => exact fun γ p => by rwa [add_zero] at p
  | add x y p q => exact fun γ r => p γ (q _ (by rwa [add_assoc]))
  | single i n =>
    induction n with
    | zero => exact fun γ p => by rwa [Finsupp.single_zero, add_zero] at p
    | succ n ih =>
      rintro γ ⟨f, z, p⟩
      rw [Finsupp.single_add, ← add_assoc] at p
      generalize hγ : γ + Finsupp.single i n = γ₁ at p
      obtain ⟨⟨m, m0, e⟩, p⟩ := p
      obtain ⟨g, z', q⟩ := h f z i
      refine ih γ ⟨g, z', hγ ▸ ⟨⟨(γ₁ i + 1) * m, mul_ne_zero (Nat.succ_ne_zero _) m0, by rw [q, e]; push_cast; ring⟩, fun γ' ne c => ?_⟩⟩
      have := p (γ' + Finsupp.single i 1) (fun o => ne (add_right_cancel o)) (right_ne_zero_of_mul ((q γ').symm.trans_ne c))
      rwa [map_add, map_add, add_lt_add_iff_right] at this
variable (k K S) in
theorem w072863 [Algebra k K] [Algebra K S] : ∃ _ : Algebra k S, IsScalarTower k K S :=
  letI : Algebra k S := ((algebraMap K S).comp (algebraMap k K)).toAlgebra
  ⟨this, .of_algebraMap_eq' rfl⟩
theorem w935812 [Algebra k L] [Algebra k S] {β J : Type} [Finite β] [Finite J] (O : ValuationSubring L) (φ : O →+* S) (loc : IsLocalHom φ)
    (hc : ∀ c : k, ∃ h, φ ⟨algebraMap k L c, h⟩ = algebraMap k S c) (v : Option β → L) (w : J → L) (v' : β → S) (w' : J → S) (h0 : ∃ h, φ ⟨v none, h⟩ = 0)
    (h1 : ∀ i, ∃ h, φ ⟨v (some i), h⟩ = v' i) (h2 : ∀ i, ∃ h, φ ⟨w i, h⟩ = w' i) (n : v none ≠ 0) (w465623 : AlgebraicIndependent k (Sum.elim w' v')) :
    AlgebraicIndependent k (Sum.elim v w) ∧ ∀ P : MvPolynomial (Option β ⊕ J) k, P ≠ 0 → Sum.inl none ∉ P.vars → O.valuation (MvPolynomial.aeval (Sum.elim v w) P) = 1 := by
  refine w553883 O φ loc hc (Sum.elim v w) (Sum.elim (fun o => o.elim 0 v') w') (fun i => ?_) (.inl none) rfl n (Sum.elim Sum.inr fun i => Sum.inl (some i)) ?_ (fun i n => ?_) ?_
  · rcases i with (_ | i) | i
    exacts [h0, h1 i, h2 i]
  · rintro (a | a) (b | b) e <;> simp_all
  · rcases i with (_ | i) | i
    exacts [(n rfl).elim, ⟨.inr i, rfl⟩, ⟨.inl i, rfl⟩]
  · convert w465623 using 1
    funext i
    cases i <;> rfl
theorem w074208 [Algebra Q F] [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K] [Algebra F Ω] [Algebra Q Ω] [Algebra k Ω] [Algebra Ω L] [Algebra Q L] [Algebra k L]
    [IsScalarTower Q F Ω] [IsScalarTower Q Ω L] [IsScalarTower k Ω L] {σ β κ : Type} [Finite σ] [Finite β] [Finite κ] {z : σ → F} (w317680 : IsTranscendenceBasis k z) {s : β → F}
    (w684822 : IsTranscendenceBasis Q s) {y : κ → K} (ty : IsTranscendenceBasis F y) (t : Option β → Ω) (w504903 : adjoin F {t none} = ⊤) (j : K →ₐ[k] L) (w210497 : adjoin Ω (range j) = ⊤)
    (w : σ ⊕ κ → L) (w109143 : AlgebraicIndependent Q (Sum.elim (algebraMap Ω L ∘ t) w)) :
    IsTranscendenceBasis Q t ∧ IsTranscendenceBasis Q (Sum.elim (algebraMap Ω L ∘ t) w) ∧ Algebra.trdeg Ω L = Algebra.trdeg k K := by
  have a1 : AlgebraicIndependent Q t := .of_comp (IsScalarTower.toAlgHom Q Ω L) (w109143.comp Sum.inl Sum.inl_injective)
  have w157946 : IsTranscendenceBasis Q t := a1.isTranscendenceBasis_of_trdeg_le_of_finite (by
    rw [← trdeg_add_eq Q F (A := Ω), ← w684822.cardinalMk_eq_trdeg, Cardinal.mk_option]
    exact add_le_add le_rfl ((w066701 {t none} fun x => isAlgebraic_algebraMap (⟨x, w504903.ge trivial⟩ : adjoin F {t none})).trans_eq (Cardinal.mk_singleton _)))
  have w067778 : Cardinal.mk (Option β ⊕ σ ⊕ κ) = Cardinal.mk (Option β) + Algebra.trdeg k K := by
    rw [← trdeg_add_eq k F (A := K), ← w317680.cardinalMk_eq_trdeg, ← ty.cardinalMk_eq_trdeg, Cardinal.add_def, Cardinal.add_def]
  have w809109 : Algebra.trdeg Q L = Cardinal.mk (Option β) + Algebra.trdeg Ω L := by rw [← trdeg_add_eq Q Ω (A := L), ← w157946.cardinalMk_eq_trdeg]
  have w951282 := w109143.isTranscendenceBasis_of_trdeg_le_of_finite (by
    rw [w067778, w809109]
    exact add_le_add le_rfl (w220432 j w210497))
  exact ⟨w157946, w951282, Cardinal.eq_of_add_eq_add_left (w809109.symm.trans (w951282.cardinalMk_eq_trdeg.symm.trans w067778)) Cardinal.mk_lt_aleph0⟩
theorem w573768 [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K] [Algebra K S] [Algebra F S] [IsScalarTower F K S] {σ : Type} [Fintype σ] {z : σ → F}
    (τ : F →ₐ[k] MvPowerSeries σ F) (w416359 : ∀ f, MvPowerSeries.constantCoeff (τ f) = f) (w829318 : ∀ i, τ (z i) = MvPowerSeries.C (z i) + MvPowerSeries.X i) (ω : σ → ℕ)
    (hω : ∀ i, 0 < ω i) (w005195 : σ → S) : ∃ θ : F →+* S⟦X⟧, (∀ f, constantCoeff (θ f) = algebraMap F S f) ∧ (∀ f n, coeff n (θ f) ∈ range (algebraMap (adjoin F (range w005195)) S)) ∧
      (∀ a, θ (algebraMap k F a) = C (algebraMap K S (algebraMap k K a))) ∧ (∀ i, θ (z i) = C (algebraMap K S (algebraMap F K (z i))) + C (w005195 i) * X ^ ω i) ∧
      ∀ a γ n (u : Fin n → K) (c : Fin n → F), w988684 ω a γ (∑ i, MvPowerSeries.C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))) → ∃ (m w : ℕ) (g : S⟦X⟧), m ≠ 0 ∧
        ∑ i, θ (c i) * C (algebraMap K S (u i)) = X ^ w * g ∧ constantCoeff g = m * (algebraMap K S a * ∏ i, w005195 i ^ γ i) := by
  obtain ⟨Θ, T1, w074002, w561525⟩ := w402793 (K := K) w005195 ω hω
  obtain ⟨θ, hθ⟩ : ∃ θ : F →+* S⟦X⟧, ∀ f, θ f = Θ (MvPowerSeries.map (algebraMap F K) (τ f)) := ⟨(Θ.comp (MvPowerSeries.map _)).comp τ.toRingHom, fun _ => rfl⟩
  refine ⟨θ, fun f => ?_, fun f n => ?_, fun a => ?_, fun i => ?_, fun a γ n u c h => ?_⟩
  · obtain ⟨g, p, q⟩ := lead (w561525 (MvPowerSeries.map (algebraMap F K) (τ f))) 0 fun _ n _ => w579066 hω n
    rw [hθ, p, map_zero, pow_zero, one_mul, q, MvPowerSeries.coeff_map, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, w416359, IsScalarTower.algebraMap_apply F K S]
    simp
  · have : coeff n (θ f) ∈ adjoin F (range w005195) := by
      rw [hθ, w561525]
      refine finsum_induction (· ∈ adjoin F (range w005195)) (zero_mem _) (fun _ _ => add_mem) fun d => ?_
      split_ifs
      · rw [MvPowerSeries.coeff_map, ← IsScalarTower.algebraMap_apply]
        exact mul_mem (IntermediateField.algebraMap_mem _ _) (prod_mem fun i _ => pow_mem (subset_adjoin F _ (mem_range_self i)) _)
      · exact zero_mem _
    exact ⟨⟨coeff n (θ f), this⟩, rfl⟩
  · rw [hθ, τ.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.map_C, T1, ← IsScalarTower.algebraMap_apply k F K]
  · rw [hθ, w829318, map_add, map_add, MvPowerSeries.map_C, MvPowerSeries.map_X, T1, w074002]
  · obtain ⟨⟨m, m0, hm⟩, w544947⟩ := h
    obtain ⟨g, a1, a2⟩ := lead (w561525 _) γ w544947
    refine ⟨m, _, g, m0, Eq.trans ?_ a1, by rw [a2, hm, map_mul, map_natCast, mul_assoc]⟩
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, T1, hθ, mul_comm]
theorem w566256 [Algebra Ω L] [CharZero S] {ι : S⟦X⟧ →+* M} (w214124 : ι X ≠ 0) {e : L →+* M} {p : Ω} (e2 : e (algebraMap Ω L p) = ι X) {x : L} {m w : ℕ} {g : S⟦X⟧} {b : S}
    (m0 : m ≠ 0) (q : e x = ι (X ^ w * g)) (r : constantCoeff g = m * b) : ∃ (c : Ω) (g' : S⟦X⟧), e (c • x) = ι g' ∧ constantCoeff g' = b := by
  have : ι (C (m : S)⁻¹) = (m : M)⁻¹ := (map_inv₀ (ι.comp C) (m : S)).trans (by rw [map_natCast])
  refine ⟨(m : Ω)⁻¹ * (p ^ w)⁻¹, C (m : S)⁻¹ * g, ?_, by rw [map_mul, constantCoeff_C, r, inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 m0)]⟩
  rw [Algebra.smul_def, map_mul e, q, map_mul ι (C _), this]
  simp only [map_mul, map_inv₀, map_pow, map_natCast, e2]
  rw [mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ w214124)]
theorem w165965 [CharZero k] [Algebra Q F] [Algebra k F] [Algebra F K] [Algebra k K] [IsScalarTower k F K] {σ β κ : Type} [Fintype σ] [Fintype β] [Fintype κ]
    (w461042 : (⊤ : IntermediateField Q F).FG) (w413455 : (⊤ : IntermediateField k K).FG) {z : σ → F} (w317680 : IsTranscendenceBasis k z) {s : β → F} (w684822 : IsTranscendenceBasis Q s)
    {y : κ → K} (ty : IsTranscendenceBasis F y) (τ : F →ₐ[k] MvPowerSeries σ F) (w416359 : ∀ f, MvPowerSeries.constantCoeff (τ f) = f)
    (w829318 : ∀ i, τ (z i) = MvPowerSeries.C (z i) + MvPowerSeries.X i) (ω : σ → ℕ) (hω : ∀ i, 0 < ω i) :
    ∃ (Ω L S : Type) (_ : Field Ω) (_ : Field L) (_ : Field S) (_ : Algebra Q Ω) (_ : Algebra k Ω) (_ : Algebra Ω L) (_ : Algebra Q L) (_ : Algebra k L) (_ : IsScalarTower Q Ω L)
      (_ : IsScalarTower k Ω L) (_ : Algebra K S) (_ : Algebra F S) (_ : Algebra Q S) (_ : IsScalarTower F K S) (_ : IsScalarTower Q F S) (O : ValuationSubring L) (φ : O →+* S)
      (t : Option β → Ω) (ξ : σ → L) (w005195 : σ → S) (j : K →ₐ[k] L), (adjoin Ω (range j) = ⊤ ∧ Algebra.trdeg Ω L = Algebra.trdeg k K) ∧
      (∀ i, ∃ c ≠ (0 : Ω), ∃ c' : Ω, ξ i = c • j (algebraMap F K (z i)) + algebraMap Ω L c') ∧ (⊤ : IntermediateField Q L).FG ∧ IsTranscendenceBasis Q t ∧
      IsTranscendenceBasis Q (Sum.elim (algebraMap Ω L ∘ t) (Sum.elim ξ (j ∘ y))) ∧ (∀ P : MvPolynomial (Option β ⊕ σ ⊕ κ) Q, P ≠ 0 → Sum.inl none ∉ P.vars →
        O.valuation (MvPolynomial.aeval (Sum.elim (algebraMap Ω L ∘ t) (Sum.elim ξ (j ∘ y))) P) = 1) ∧
      (algebraMap Ω L (t none) ≠ 0 ∧ O.valuation (algebraMap Ω L (t none)) < 1 ∧ ∀ a, O.valuation a < 1 → O.valuation a ≤ O.valuation (algebraMap Ω L (t none))) ∧
      Function.Surjective φ ∧ IsLocalHom φ ∧ (∀ c : Q, ∃ h, φ ⟨algebraMap Q L c, h⟩ = algebraMap Q S c) ∧ (∀ i, ∃ h, φ ⟨algebraMap Ω L (t (some i)), h⟩ = algebraMap F S (s i)) ∧
      (∀ i, ∃ h, φ ⟨ξ i, h⟩ = w005195 i) ∧ (∀ f, ∃ h, φ ⟨j f, h⟩ = algebraMap K S f) ∧ range (algebraMap F S) = φ '' {g | g.1 ∈ range (algebraMap Ω L)} ∧ AlgebraicIndependent K w005195 ∧
      (∀ V : Set K, φ '' {g | g.1 ∈ (Submodule.span Ω (j '' V) : Set L)} ⊆ Submodule.span (adjoin F (range w005195)) (algebraMap K S '' V)) ∧
      ∀ (U : Set K) a γ n (u : Fin n → K) (c : Fin n → F), range u ⊆ U → w988684 ω a γ (∑ i, MvPowerSeries.C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))) →
        algebraMap K S a * ∏ i, w005195 i ^ γ i ∈ φ '' {g | g.1 ∈ (Submodule.span Ω (j '' U) : Set L)} := by
  obtain ⟨S, w609057, w181762, w005195, w465623, w014643⟩ := w792042 K σ
  obtain ⟨w552612, w850106⟩ := w072863 F K S
  obtain ⟨w742451, w392929⟩ := w072863 Q F S
  obtain ⟨M, _, ι, inj, w573381⟩ := w994915 S
  obtain ⟨θ, h0, hE, hk, hz, hl⟩ := w573768 (K := K) τ w416359 w829318 ω hω w005195
  obtain ⟨Ω, L, w616722, iL, w163613, w119408, w594692, w298439, w535439, w026482, w565384, w247127, w187560, p, j, e, w504903, w210497, w791086, e2, w447797⟩ :=
    w858987 (k := k) Q (ι.comp θ) (ι.comp (C.comp (algebraMap K S))) (fun a => congrArg ι (hk a)) (ι X)
  have e1 : ∀ f, e (algebraMap Ω L (algebraMap F Ω f)) = ι (θ f) := w791086
  have w694113 : ∀ a, e (j a) = ι (C (algebraMap K S a)) := w447797
  obtain ⟨O, φ, w802905, w538570, loc, un⟩ := w789748 ι inj w573381 e
  have w214124 : ι X ≠ 0 := fun z => X_ne_zero (inj (z.trans (map_zero ι).symm))
  have p0 : p ≠ 0 := fun z => w214124 (by rw [← e2, z, map_zero, map_zero])
  obtain ⟨ξ, x1, w838305⟩ : ∃ ξ : σ → L, (∀ i, ∃ c ≠ (0 : Ω), ∃ c' : Ω, ξ i = c • j (algebraMap F K (z i)) + algebraMap Ω L c') ∧ ∀ i, e (ξ i) = ι (C (w005195 i)) :=
    ⟨fun i => (-(p ^ ω i)⁻¹) • j (algebraMap F K (z i)) + algebraMap Ω L ((p ^ ω i)⁻¹ * algebraMap F Ω (z i)),
      fun i => ⟨_, neg_ne_zero.2 (inv_ne_zero (pow_ne_zero _ p0)), _, rfl⟩, fun i => by
      simp only [Algebra.smul_def, map_add, map_mul, map_neg, map_inv₀, map_pow, e1, e2, w694113, hz]
      rw [mul_add, neg_mul, neg_add_cancel_left, mul_comm (ι (C _)), inv_mul_cancel_left₀ (pow_ne_zero _ w214124)]⟩
  have w371417 : ∀ f, ∃ h, φ ⟨algebraMap Ω L (algebraMap F Ω f), h⟩ = algebraMap F S f := fun f => (w802905 _ _ (e1 f)).imp fun _ q => q.trans (h0 f)
  have w600159 : ∀ c : Q, ∃ h, φ ⟨algebraMap Q L c, h⟩ = algebraMap Q S c := fun c => by
    rw [IsScalarTower.algebraMap_apply Q Ω L, IsScalarTower.algebraMap_apply Q F Ω, IsScalarTower.algebraMap_apply Q F S]
    exact w371417 _
  have w949345 : ∀ i, ∃ h, φ ⟨ξ i, h⟩ = w005195 i := fun i => (w802905 _ _ (w838305 i)).imp fun _ q => q.trans (constantCoeff_C _)
  have rj : ∀ f, ∃ h, φ ⟨j f, h⟩ = algebraMap K S f := fun f => (w802905 _ _ (w694113 f)).imp fun _ q => q.trans (constantCoeff_C _)
  obtain ⟨t, t0, t1⟩ : ∃ t : Option β → Ω, t none = p ∧ ∀ i, t (some i) = algebraMap F Ω (s i) := ⟨fun o => o.elim p (algebraMap F Ω ∘ s), rfl, fun _ => rfl⟩
  subst t0
  have w398963 : ∀ i, ∃ h, φ ⟨algebraMap Ω L (t (some i)), h⟩ = algebraMap F S (s i) := fun i => by
    rw [t1]
    exact w371417 _
  obtain ⟨w109143, w269440⟩ := w935812 O φ loc w600159 (algebraMap Ω L ∘ t) (Sum.elim ξ (j ∘ y)) (algebraMap F S ∘ s) (Sum.elim w005195 (algebraMap K S ∘ y))
    ((w802905 _ _ e2).imp fun _ q => q.trans constantCoeff_X) w398963 (Sum.forall.2 ⟨w949345, fun i => rj (y i)⟩) (un _ e2).1 (w684822.1.sumElim_comp (ty.1.sumElim_comp w465623))
  obtain ⟨w157946, w951282, tr⟩ := w074208 w317680 w684822 ty t w504903 j w210497 _ w109143
  have la := w261992 inj w504903 (e := e.comp (algebraMap Ω L)) e1 e2 hE
  have w442252 : (⊤ : IntermediateField F Ω).FG := by
    rw [← w504903]
    exact fg_adjoin_of_finite (finite_singleton _)
  have w592866 := w766262 φ loc w014643 (range_subset_iff.2 fun i => (w949345 i).elim fun _ q => ⟨_, q⟩) fun a => (rj a).elim fun _ q => ⟨_, q⟩
  refine ⟨Ω, L, S, w616722, iL, w609057, w119408, w594692, w298439, w535439, w026482, w247127, w187560, w181762, w552612, w742451, w850106, w392929, O, φ, t, ξ, w005195, j, ⟨w210497, tr⟩, x1, w844369 (w844369 w461042 w442252) (w690286 j w210497 w413455), w157946, w951282, w269440, un _ e2,
    w592866, loc, w600159, w398963, w949345, rj, Subset.antisymm ?_ ?_, w465623, fun V => ?_, fun U a γ n u c hU w544947 => ?_⟩
  · rintro _ ⟨f, rfl⟩
    obtain ⟨h, q⟩ := w371417 f
    exact ⟨⟨_, h⟩, ⟨_, rfl⟩, q⟩
  · rintro _ ⟨x, ⟨w, hw⟩, rfl⟩
    obtain ⟨g, a, b⟩ := w538570 x
    rw [b]
    exact w346158 inj w504903 (e := e.comp (algebraMap Ω L)) e1 e2 h0 w g ((congrArg e hw).trans a)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨g, a, b⟩ := w538570 x
    rw [b]
    refine w784326 (E := adjoin F (range w005195)) (Ω := Ω) (e := e) inj la _ (j '' V) ?_ hx a
    rintro _ ⟨v, m, rfl⟩
    exact ⟨_, Submodule.subset_span ⟨v, m, rfl⟩, w694113 v⟩
  · obtain ⟨m, w, g, m0, a1, a2⟩ := hl a γ n u c w544947
    have : CharZero S := charZero_of_injective_ringHom ((algebraMap K S).comp (algebraMap k K)).injective
    obtain ⟨b, g', w747348, w583709⟩ := w566256 w214124 e2 (x := ∑ i, algebraMap F Ω (c i) • j (u i)) m0 (by
      rw [← a1, map_sum, map_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [Algebra.smul_def, map_mul, map_mul, e1, w694113]) a2
    obtain ⟨h, r⟩ := w802905 _ _ w747348
    exact ⟨⟨_, h⟩, Submodule.smul_mem _ _ (sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, hU ⟨i, rfl⟩, rfl⟩)), r.trans w583709⟩
end w803620.w475470
