import P.M75394

set_option autoImplicit false
noncomputable section
namespace w581521.v974137.T
open MvPolynomial
variable {σ : Type} {p : ℕ}

theorem w117207 {R : Type} [CommRing R] {f : MvPolynomial σ R} {a : σ} (h : pderiv a f ≠ 0) : (pderiv a f).totalDegree < f.totalDegree := by
  obtain ⟨m, q, e⟩ := Finset.exists_mem_eq_sup _ (support_nonempty.2 h) fun s => s.sum fun _ e => e
  have := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul (coeff_pderiv f m ▸ mem_support_iff.1 q)))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  exact e.trans_lt this
theorem w944889 [Fact p.Prime] {f : MvPolynomial σ (ZMod p)} (h : ∀ a, pderiv a f = 0) : ∃ g, expand p g = f := by
  refine ⟨∑ m ∈ f.support, monomial (m.mapRange (· / p) (Nat.zero_div p)) (f.coeff m), .trans ?_ f.as_sum.symm⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun m q => (expand_monomial _ _ _).trans (congrArg (monomial · _) (Finsupp.ext fun a => Nat.mul_div_cancel' ?_))
  by_cases z : m a = 0
  · simp [z]
  obtain ⟨m, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero z) : Finsupp.single a 1 ≤ m)
  have := (coeff_pderiv f m).symm.trans (congrArg (·.coeff m) (h a))
  rw [add_comm] at q ⊢
  simpa [← ZMod.natCast_eq_zero_iff] using (mul_eq_zero.1 this).resolve_left (mem_support_iff.1 q)
theorem w873302 [hp : Fact p.Prime] {k : Type} [Field k] [Algebra (ZMod p) k] (β : MvPowerSeries σ k) (n : ℕ) :
    ∀ f : MvPolynomial (Option σ) (ZMod p), f.totalDegree = n → f ≠ 0 → aeval (·.elim β .X) f = 0 →
      ∃ f : MvPolynomial (Option σ) (ZMod p), aeval (·.elim β .X) f = 0 ∧ aeval (·.elim β .X) (pderiv none f) ≠ 0 := by
  classical
  have ch : ∀ i (f : MvPolynomial (Option σ) (ZMod p)), MvPowerSeries.pderiv i (aeval (·.elim β .X) f) =
      aeval (·.elim β .X) (pderiv none f) * MvPowerSeries.pderiv i β + aeval (·.elim β .X) (pderiv (some i) f) := fun i f => by
    induction f using MvPolynomial.induction_on with
    | C a => obtain ⟨a, rfl⟩ := ZMod.natCast_zmod_surjective a; simp
    | add a b u v => simp only [map_add, u, v]; ring
    | mul_X a o u =>
      rcases o with _ | j
      · simp [u]; ring
      · by_cases c : j = i <;> simp [u, c, MvPowerSeries.pderiv_X, Pi.single_apply] <;> ring
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro f rfl w085608 e
    by_contra c
    have z : aeval (·.elim β .X) (pderiv none f) = 0 := by_contra fun z => c ⟨f, e, z⟩
    obtain ⟨g, rfl⟩ := w944889 (f := f) fun a => by_contra fun q => c (ih _ (w117207 q) _ rfl q (by
      rcases a with _ | i; exacts [z, by simpa [e, z] using (ch i f).symm]))
    rw [expand_zmod, map_pow, pow_eq_zero_iff hp.out.ne_zero] at e
    have w586492 : g ≠ 0 := fun q => w085608 (by simp [q])
    refine c (ih _ ?_ g rfl w586492 e)
    rw [totalDegree_expand]
    refine (Nat.lt_mul_iff_one_lt_right (Nat.pos_of_ne_zero fun q => w586492 ?_)).2 hp.out.one_lt
    rw [totalDegree_eq_zero_iff_eq_C.1 q] at e ⊢
    rw [(map_eq_zero _).1 ((aeval_C _ _).symm.trans e), map_zero]
theorem v418731 (hp : p.Prime) {N : Type} [CommRing N] [Algebra ℤ N] [IsDomain N] [CharZero N] (y : σ → N) (d : σ →₀ ℕ) (n : ℕ) : ∀ f : MvPolynomial σ ℤ,
    (f.coeff d).natAbs = n → n ≠ 0 → aeval y f = 0 → ∃ f : MvPolynomial σ ℤ, map (algebraMap ℤ (ZMod p)) f ≠ 0 ∧ aeval y f = 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro f rfl q e
    by_cases c : map (algebraMap ℤ (ZMod p)) f = 0
    swap
    · exact ⟨f, c, e⟩
    obtain ⟨g, rfl⟩ := (C_dvd_iff_zmod p f).2 c
    rw [coeff_C_mul, Int.natAbs_mul] at q ih
    exact ih _ ((Nat.lt_mul_iff_one_lt_left (Nat.pos_of_ne_zero (right_ne_zero_of_mul q))).2 hp.one_lt) g rfl (right_ne_zero_of_mul q)
      (by simpa [hp.ne_zero] using e)
theorem w704693 {N : Type} [CommRing N] [Algebra ℤ N] [Algebra (ZMod p) N] (y : σ → N) (f : MvPolynomial σ ℤ) :
    aeval y (map (algebraMap ℤ (ZMod p)) f) = aeval y f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add a b u v => simp only [map_add, u, v]
  | mul_X a o u => simp only [map_mul, u, map_X, aeval_X]
theorem w786356 {N : Type} [CommRing N] [Algebra ℤ N] (b δ : N) (x : σ → N) (f : MvPolynomial (Option σ) ℤ) :
    ∃ e, aeval (·.elim (b + δ) x) f = aeval (·.elim b x) f + δ * (aeval (·.elim b x) (pderiv none f) + δ * e) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => exact ⟨0, by simp⟩
  | add f g u v => exact let ⟨e, u⟩ := u; let ⟨e', v⟩ := v; ⟨e + e', by simp only [map_add, u, v]; ring⟩
  | mul_X f o u =>
    obtain ⟨e, u⟩ := u
    rcases o with _ | j
    · exact ⟨e * b + aeval (·.elim b x) (pderiv none f) + δ * e, by simp [u]; ring⟩
    · exact ⟨e * x j, by simp [u]; ring⟩
theorem w535090 {O k : Type} [CommRing O] [CommRing k] (ρ : O →+* k) (β : MvPowerSeries σ O) (f : MvPolynomial (Option σ) ℤ) :
    MvPowerSeries.map ρ (aeval (·.elim β .X) f) = aeval (·.elim (MvPowerSeries.map ρ β) .X) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add a b u v => simp only [map_add, u, v]
  | mul_X a o u => cases o <;> simp [u]
theorem w103319 [hp : Fact p.Prime] {O k : Type} [CommRing O] [IsDomain O] [CharZero O] [Field k] [CharP k p] (ρ : O →+* k) {π : O}
    (w837908 : π ≠ 0) (hk : ∀ a, ρ a = 0 ↔ π ∣ a) (S : Subring (MvPowerSeries σ O × MvPowerSeries σ O)) (x : ∀ i, (.X i, .X i) ∈ S)
    (w269440 : ∀ a b, (.C π * a, .C π * b) ∈ S → (a, b) ∈ S) (w711549 : ∀ s ∈ S, MvPowerSeries.map ρ s.2 = MvPowerSeries.map ρ s.1)
    (al : ∀ s ∈ S, ∃ f : MvPolynomial (Option σ) ℤ, f ≠ 0 ∧ aeval (·.elim s.1 .X) f = 0) (N : ℕ) :
    ∀ s ∈ S, .C π ^ N ∣ s.2 - s.1 := by
  letI := ZMod.algebra k p
  haveI := NoZeroDivisors.to_isDomain (MvPowerSeries σ O)
  haveI := charZero_of_injective_ringHom (MvPowerSeries.C_injective (σ := σ) (R := O))
  have w595371 : ∀ φ : MvPowerSeries σ O, MvPowerSeries.map ρ φ = 0 → .C π ∣ φ := fun φ z => by
    choose c e using fun m => (hk _).1 (congrArg (MvPowerSeries.coeff m) z)
    exact ⟨c, MvPowerSeries.ext fun m => (e m).trans (MvPowerSeries.coeff_C_mul m c π).symm⟩
  induction N with
  | zero => simp
  | succ N ih =>
    rintro ⟨β, β'⟩ s
    obtain ⟨η, e⟩ := ih _ s
    obtain ⟨f, w085608, r⟩ := al _ s
    obtain ⟨d, q⟩ := ne_zero_iff.1 w085608
    obtain ⟨f, w085608, r⟩ := v418731 hp.out _ d _ f rfl (Int.natAbs_ne_zero.2 q) r
    obtain ⟨F, r1, r2⟩ := w873302 (MvPowerSeries.map ρ β) _ _ rfl w085608 ((w704693 _ f).trans ((w535090 ρ β f).symm.trans
      ((congrArg _ r).trans (map_zero _))))
    obtain ⟨F, rfl⟩ := map_surjective (algebraMap ℤ (ZMod p)) (ZMod.ringHom_surjective _) F
    rw [pderiv_map] at r2
    rw [w704693] at r1 r2
    have m : (aeval (·.elim β .X) F, aeval (·.elim β' .X) F) ∈ S := by
      clear r1 r2
      induction F using MvPolynomial.induction_on with
      | C a => simp only [eq_intCast, map_intCast]; exact intCast_mem S a
      | add a b u v => simpa using add_mem u v
      | mul_X a o u => rcases o with _ | j; exacts [by simpa using mul_mem u s, by simpa using mul_mem u (x j)]
    obtain ⟨c, e1⟩ := w595371 _ ((w535090 ρ β F).trans r1)
    obtain ⟨c', e2⟩ := w595371 _ ((w711549 _ m).trans ((w535090 ρ β F).trans r1))
    obtain ⟨η', w694113⟩ := ih _ (w269440 c c' (by rw [← e1, ← e2]; exact m))
    obtain ⟨t, w033666⟩ := w786356 β (β' - β) .X F
    rw [add_sub_cancel] at w033666
    have w574061 := congrArg (MvPowerSeries.map ρ) (mul_left_cancel₀ (pow_ne_zero N ((map_ne_zero_iff _ MvPowerSeries.C_injective).2 w837908))
      (show .C π ^ N * (η * (aeval (·.elim β .X) (pderiv none F) + (β' - β) * t)) = .C π ^ N * (.C π * η') by
        simp only at e e2 w694113
        linear_combination -(aeval (·.elim β .X) (pderiv none F) + (β' - β) * t) * e - w033666 + e2 - e1 + .C π * w694113))
    rw [map_mul, map_mul, map_add, map_mul, map_sub, show MvPowerSeries.map ρ β' = _ from w711549 _ s, sub_self, zero_mul, add_zero, w535090,
      MvPowerSeries.map_C, (hk π).2 dvd_rfl, map_zero, zero_mul] at w574061
    rw [e, pow_succ]
    exact mul_dvd_mul_left _ (w595371 η ((mul_eq_zero.1 w574061).resolve_right r2))
theorem v840001 {A S Ω : Type} [CommRing A] [CommRing S] [CommRing Ω] {j : S →+* Ω} (inj : Function.Injective j) (g : A →+* Ω)
    (h : ∀ a, g a ∈ j.range) : ∃ g' : A →+* S, ∀ a, j (g' a) = g a :=
  let q := RingEquiv.ofBijective j.rangeRestrict ⟨fun _ _ h => inj (congrArg Subtype.val h), j.rangeRestrict_surjective⟩
  ⟨q.symm.toRingHom.comp (g.codRestrict _ h), fun a => congrArg Subtype.val (q.apply_symm_apply ⟨_, h a⟩)⟩
theorem w115850 {O k : Type} [CommRing O] [Field k] {n : ℕ} (φ : O →+* k) (c : Fin (n + 1) → k) (c0 : c 0 ≠ 0)
    (χ : MvPolynomial (Fin (n + 1)) O →+* Polynomial (MvPowerSeries (Fin n) k)) (h : ∀ a, χ (C a) = .monomial 0 (.C (φ a)))
    (h0 : χ (X 0) = .monomial 1 (.C (c 0))) (h1 : ∀ b, χ (X b.succ) = .monomial 1 (.C (c b.succ) + .X b))
    {a : MvPolynomial (Fin (n + 1)) O} (z : χ a = 0) (m : Fin (n + 1) →₀ ℕ) : φ (a.coeff m) = 0 := by
  let E : MvPolynomial (Fin (n + 1)) O →+* Polynomial (MvPolynomial (Fin n) k) := eval₂Hom ((Polynomial.C.comp C).comp φ)
    (Fin.cons (.monomial 1 (C (c 0))) fun b => .monomial 1 (C (c b.succ) + X b))
  have e : χ = (Polynomial.mapRingHom coeToMvPowerSeries.ringHom).comp E :=
    ringHom_ext (fun _ => by simp [E, h]) (Fin.cases (by simp [E, h0]) fun _ => by simp [E, h1])
  let ι := algebraMap (MvPolynomial (Fin (n + 1)) k) (FractionRing (MvPolynomial (Fin (n + 1)) k))
  have i : Function.Injective ι := IsFractionRing.injective _ _
  have n1 := (map_ne_zero_iff ι i).2 (X_ne_zero 0)
  have w570428 := (map_ne_zero_iff ι i).2 (C_ne_zero.2 c0)
  have e' : (Polynomial.eval₂RingHom (eval₂Hom (ι.comp C) fun b => ι (X b.succ) * ι (C (c 0)) / ι (X 0) - ι (C (c b.succ)))
      (ι (X 0) / ι (C (c 0)))).comp E = ι.comp (map φ) :=
    ringHom_ext (fun _ => by simp [E]) (Fin.cases (by simp [E]; field_simp) fun _ => by
      first | (simp [E, div_mul_div_cancel₀ n1, w570428]; done) | (simp [E]; field_simp; ring) | (simp [E]; field_simp [n1, w570428]))
  rw [e, RingHom.comp_apply, map_eq_zero_iff _ (Polynomial.map_injective _ (coe_injective _ _))] at z
  have := RingHom.congr_fun e' a
  rw [RingHom.comp_apply, z, map_zero, eq_comm, RingHom.comp_apply, map_eq_zero_iff ι i] at this
  rw [← coeff_map, this]; simp
open TensorProduct in
theorem w479509 {S₀ M P S : Type} [CommRing S₀] [IsDomain S₀] [CommRing M] [IsDomain M] [Algebra S₀ M] [FaithfulSMul S₀ M] [CommRing P]
    [CommRing S] {f : P →+* S} {h : S} (e : ((algebraMap S (Localization.Away h)).comp f).Etale) (ψ : S →+* M) (n : ψ h ≠ 0)
    (a : ∀ a, IsAlgebraic S₀ (ψ (f a))) (b : S) : IsAlgebraic S₀ (ψ b) := by
  let L := FractionRing M
  have i := IsFractionRing.injective M L
  letI := FractionRing.liftAlgebra S₀ L
  haveI := FractionRing.isScalarTower_liftAlgebra S₀ L
  let k := algebraicClosure (FractionRing S₀) L
  have mk : ∀ y, algebraMap M L y ∈ k ↔ IsAlgebraic S₀ y := fun y => mem_algebraicClosure_iff.trans
    ((IsFractionRing.isAlgebraic_iff S₀ _ L).symm.trans (isAlgebraic_algebraMap_iff i))
  obtain ⟨j, hj⟩ : ∃ j : Localization.Away h →+* L, ∀ b, j (algebraMap _ _ b) = algebraMap M L (ψ b) :=
    ⟨_, IsLocalization.Away.lift_eq (g := (algebraMap M L).comp ψ) h ((map_ne_zero_iff _ i).2 n).isUnit⟩
  letI := ((algebraMap S (Localization.Away h)).comp f).toAlgebra
  haveI : Algebra.Etale P (Localization.Away h) := RingHom.etale_algebraMap.1 e
  letI := ((((algebraMap M L).comp ψ).comp f).codRestrict k fun x => (mk _).2 (a x)).toAlgebra
  letI := (((algebraMap M L).comp ψ).comp f).toAlgebra
  haveI : IsScalarTower P k L := .of_algebraMap_eq fun _ => rfl
  haveI := Module.Free.of_divisionRing k (k ⊗[P] Localization.Away h)
  haveI := Algebra.FormallyUnramified.finite_of_free k (k ⊗[P] Localization.Away h)
  have := (Algebra.IsIntegral.isIntegral (R := k) (1 ⊗ₜ[P] algebraMap S (Localization.Away h) b)).map
    (Algebra.TensorProduct.lift (Algebra.ofId k L) ⟨j, fun x => hj _⟩ fun _ _ => .all _ _)
  rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul] at this
  exact (mk _).1 (mem_algebraicClosure_iff.2 (hj b ▸ this.trans_isAlgebraic _))

end w581521.v974137.T
