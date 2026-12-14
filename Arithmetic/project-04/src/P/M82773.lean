import P.M33801
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField Filter E291425
noncomputable section
variable {k K L Ω ι : Type} [Field k] [Field K] [Field L] [Field Ω]

theorem w108803 [Algebra K L] (O : ValuationSubring K) (x : ι → L)
    (hx : AlgebraicIndependent K x) :
    ∃ O' : ValuationSubring L, ∀ Q : MvPolynomial ι O,
      (MvPolynomial.map (IsLocalRing.residue O) Q = 0 → O'.valuation (aeval x (MvPolynomial.map O.subtype Q)) < 1) ∧
      (MvPolynomial.map (IsLocalRing.residue O) Q ≠ 0 → O'.valuation (aeval x (MvPolynomial.map O.subtype Q)) = 1) := by
  classical
  let p : Ideal (MvPolynomial ι O) := RingHom.ker (MvPolynomial.map (IsLocalRing.residue O))
  have : p.IsPrime := RingHom.ker_isPrime _
  let φ : MvPolynomial ι O →+* L :=
    (aeval x : MvPolynomial ι K →ₐ[K] L).toRingHom.comp (MvPolynomial.map O.subtype)
  have hφ : Function.Injective φ :=
    (algebraicIndependent_iff_injective_aeval.mp hx).comp
      (MvPolynomial.map_injective _ Subtype.val_injective)
  have hunit : ∀ y : p.primeCompl, IsUnit (φ y) := by
    intro y
    refine isUnit_iff_ne_zero.mpr fun h => y.2 ?_
    have : (y : MvPolynomial ι O) = 0 := hφ (h.trans (map_zero φ).symm)
    rw [this]
    exact p.zero_mem
  let f : Localization.AtPrime p →+* L := IsLocalization.lift (M := p.primeCompl) hunit
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  have hf : ∀ Q, f (algebraMap _ _ Q) = aeval x (MvPolynomial.map O.subtype Q) := fun Q =>
    IsLocalization.lift_eq (M := p.primeCompl) hunit Q
  refine ⟨A, fun Q => ⟨fun hQ => ?_, fun hQ => ?_⟩⟩
  · have h1 : algebraMap _ (Localization.AtPrime p) Q ∈ IsLocalRing.maximalIdeal _ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff _ p Q).mpr hQ
    have h2 : f.codRestrict A.toSubring hA (algebraMap _ _ Q) ∈ IsLocalRing.maximalIdeal A := by
      intro hu
      exact h1 (isUnit_of_map_unit (f.codRestrict A.toSubring hA) _ hu)
    have h3 := (A.valuation_lt_one_iff _).mp h2
    rw [← hf]
    exact h3
  · have h1 : IsUnit (algebraMap _ (Localization.AtPrime p) Q) :=
      IsLocalization.map_units (M := p.primeCompl) _ ⟨Q, hQ⟩
    have h3 := (A.valuation_eq_one_iff _).mp (h1.map (f.codRestrict A.toSubring hA))
    rw [← hf]
    exact h3

theorem w776436 [Algebra K L] (O : ValuationSubring K) (x : ι → L) (hx : AlgebraicIndependent K x) :
    ∃ O' : ValuationSubring L, O'.comap (algebraMap K L) = O ∧ ∀ P : MvPolynomial ι K,
      O'.valuation (aeval x P) = P.support.sup fun α => O'.valuation (algebraMap K L (P.coeff α)) := by
  classical
  obtain ⟨O', w494166⟩ := w108803 O x hx
  have hC : ∀ a : O, aeval x (MvPolynomial.map O.subtype (C a : MvPolynomial ι O)) = algebraMap K L a := by
    intro a
    simp
  have hle : ∀ a : O, O'.valuation (algebraMap K L a) ≤ 1 := by
    intro a
    rw [← hC a]
    by_cases h : MvPolynomial.map (IsLocalRing.residue O) (C a : MvPolynomial ι O) = 0
    · exact ((w494166 _).1 h).le
    · exact ((w494166 _).2 h).le
  have hlt : ∀ a : O, a ∈ IsLocalRing.maximalIdeal O → O'.valuation (algebraMap K L a) < 1 := by
    intro a ha
    rw [← hC a]
    apply (w494166 _).1
    rw [MvPolynomial.map_C, (IsLocalRing.residue_eq_zero_iff a).mpr ha, C_0]
  have hcomap : O'.comap (algebraMap K L) = O := by
    ext a
    rw [ValuationSubring.mem_comap]
    constructor
    · intro h
      by_contra ha
      have ha0 : a ≠ 0 := fun e => ha (e ▸ O.zero_mem)
      have hinv : a⁻¹ ∈ O := (O.mem_or_inv_mem a).resolve_left ha
      have w573381 : O.valuation a⁻¹ < 1 := by
        rw [map_inv₀]
        have : 1 < O.valuation a := lt_of_not_ge fun h' => ha ((O.valuation_le_one_iff a).mp h')
        exact inv_lt_one_of_one_lt₀ this
      have h2 := hlt ⟨a⁻¹, hinv⟩ ((O.valuation_lt_one_iff ⟨a⁻¹, hinv⟩).mpr w573381)
      have h3 : O'.valuation (algebraMap K L a) ≤ 1 := (O'.valuation_le_one_iff _).mpr h
      have h4 : O'.valuation (algebraMap K L a) * O'.valuation (algebraMap K L a⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]
      have h5 : O'.valuation (algebraMap K L a) * O'.valuation (algebraMap K L a⁻¹) < 1 :=
        calc _ ≤ 1 * O'.valuation (algebraMap K L a⁻¹) := by gcongr
          _ < 1 := by rw [one_mul]; exact h2
      exact absurd h4 h5.ne
    · intro h
      exact (O'.valuation_le_one_iff _).mp (hle ⟨a, h⟩)
  refine ⟨O', hcomap, fun P => ?_⟩
  by_cases hP : P = 0
  · subst hP
    simp only [map_zero, support_zero, Finset.sup_empty]
    first
      | exact bot_eq_zero'.symm
      | exact le_antisymm zero_le bot_le
  obtain ⟨α₀, hα₀, hmax⟩ := Finset.exists_max_image P.support
    (fun α => O'.valuation (algebraMap K L (P.coeff α))) (Finset.nonempty_iff_ne_empty.mpr (by rwa [Ne, MvPolynomial.support_eq_empty]))
  have hc0 : P.coeff α₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hα₀
  have hsup : (P.support.sup fun α => O'.valuation (algebraMap K L (P.coeff α))) =
      O'.valuation (algebraMap K L (P.coeff α₀)) :=
    le_antisymm (Finset.sup_le hmax) (Finset.le_sup (f := fun α => O'.valuation (algebraMap K L (P.coeff α))) hα₀)
  rw [hsup]
  have w961853 : O'.valuation (algebraMap K L (P.coeff α₀)) ≠ 0 := by
    rw [Ne, map_eq_zero, map_eq_zero]
    exact hc0
  have hcoeff : ∀ α, (P.coeff α₀)⁻¹ * P.coeff α ∈ O := by
    intro α
    rw [← hcomap, ValuationSubring.mem_comap]
    apply O'.mem_of_valuation_le_one
    rw [map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hα : α ∈ P.support
    · calc _ ≤ (O'.valuation (algebraMap K L (P.coeff α₀)))⁻¹ * O'.valuation (algebraMap K L (P.coeff α₀)) := by
            gcongr
            exact hmax α hα
        _ = 1 := inv_mul_cancel₀ w961853
    · rw [MvPolynomial.notMem_support_iff.mp hα]
      simp
  obtain ⟨Q, hQ⟩ : C (P.coeff α₀)⁻¹ * P ∈ Set.range (MvPolynomial.map O.subtype) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨n, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.mp hc
    rw [coeff_C_mul]
    exact ⟨⟨_, hcoeff n⟩, rfl⟩
  have w307765 : Q.coeff α₀ = 1 := by
    apply Subtype.val_injective
    have := congrArg (fun R => R.coeff α₀) hQ
    simp only [coeff_map, coeff_C_mul] at this
    rw [inv_mul_cancel₀ hc0] at this
    exact this
  have hres : MvPolynomial.map (IsLocalRing.residue O) Q ≠ 0 := by
    intro h
    have := congrArg (fun R => R.coeff α₀) h
    simp [coeff_map, w307765] at this
  have h1 := (w494166 Q).2 hres
  rw [hQ, map_mul, aeval_C, map_mul] at h1
  rw [map_inv₀, map_inv₀] at h1
  calc O'.valuation (aeval x P)
      = O'.valuation (algebraMap K L (P.coeff α₀)) * ((O'.valuation (algebraMap K L (P.coeff α₀)))⁻¹ * O'.valuation (aeval x P)) := by
        rw [← mul_assoc, mul_inv_cancel₀ w961853, one_mul]
    _ = O'.valuation (algebraMap K L (P.coeff α₀)) := by rw [h1, mul_one]

theorem w281792 (R : Subring Ω) (ξ : R →+* K) : ∃ (B : Subring Ω) (w544230 : R ≤ B) (g : B →+* K),
    (∀ a : R, g (Subring.inclusion w544230 a) = ξ a) ∧ ∀ (C : Subring Ω) (hBC : B ≤ C) (g' : C →+* K),
      (∀ b : B, g' (Subring.inclusion hBC b) = g b) → C ≤ B := by
  classical
  let P := {p : Subring Ω × (Ω → K) // R ≤ p.1 ∧ p.2 1 = 1 ∧
    (∀ a ∈ p.1, ∀ b ∈ p.1, p.2 (a + b) = p.2 a + p.2 b ∧ p.2 (a * b) = p.2 a * p.2 b) ∧
    ∀ a : R, p.2 a = ξ a}
  let r : P → P → Prop := fun p q => p.1.1 ≤ q.1.1 ∧ ∀ a ∈ p.1.1, q.1.2 a = p.1.2 a
  have hrefl : ∀ p, r p p := fun p => ⟨le_rfl, fun _ _ => rfl⟩
  have w208364 : ∀ {a b c : P}, r a b → r b c → r a c := fun hab hbc =>
    ⟨hab.1.trans hbc.1, fun x hx => (hbc.2 x (hab.1 hx)).trans (hab.2 x hx)⟩
  let base : P := ⟨(R, fun x => if h : x ∈ R then ξ ⟨x, h⟩ else 0), le_rfl, by
      show (if h : (1 : Ω) ∈ R then ξ ⟨1, h⟩ else 0) = 1
      rw [dite_eq_left R.one_mem]; exact ξ.map_one, by
      intro a ha b hb
      show (if h : a + b ∈ R then ξ ⟨a + b, h⟩ else 0) =
          (if h : a ∈ R then ξ ⟨a, h⟩ else 0) + (if h : b ∈ R then ξ ⟨b, h⟩ else 0) ∧
        (if h : a * b ∈ R then ξ ⟨a * b, h⟩ else 0) =
          (if h : a ∈ R then ξ ⟨a, h⟩ else 0) * (if h : b ∈ R then ξ ⟨b, h⟩ else 0)
      rw [dite_eq_left (R.add_mem ha hb), dite_eq_left (R.mul_mem ha hb), dite_eq_left ha, dite_eq_left hb]
      exact ⟨ξ.map_add ⟨a, ha⟩ ⟨b, hb⟩, ξ.map_mul ⟨a, ha⟩ ⟨b, hb⟩⟩, by
      intro a
      show (if h : (a : Ω) ∈ R then ξ ⟨a, h⟩ else 0) = ξ a
      rw [dite_eq_left a.2]⟩
  obtain ⟨m, hm⟩ := exists_maximal_of_chains_bounded (r := r) (fun c hc => by
    by_cases w713276 : c.Nonempty
    swap
    · exact ⟨base, fun a ha => (w713276 ⟨a, ha⟩).elim⟩
    obtain ⟨y, hy⟩ := w713276
    have hdir : ∀ p ∈ c, ∀ q ∈ c, r p q ∨ r q p := by
      intro p hp q hq
      by_cases hpq : p = q
      · subst hpq; exact Or.inl (hrefl p)
      · exact hc hp hq hpq
    have w900903 : ∀ p ∈ c, ∀ q ∈ c, ∃ s ∈ c, r p s ∧ r q s := by
      intro p hp q hq
      rcases hdir p hp q hq with h | h
      · exact ⟨q, hq, h, hrefl q⟩
      · exact ⟨p, hp, hrefl p, h⟩
    let U : Subring Ω :=
      { carrier := {x | ∃ p ∈ c, x ∈ p.1.1}
        mul_mem' := by
          rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
          obtain ⟨s, hs, hps, hqs⟩ := w900903 p hp q hq
          exact ⟨s, hs, s.1.1.mul_mem (hps.1 ha) (hqs.1 hb)⟩
        one_mem' := ⟨y, hy, y.1.1.one_mem⟩
        add_mem' := by
          rintro a b ⟨p, hp, ha⟩ ⟨q, hq, hb⟩
          obtain ⟨s, hs, hps, hqs⟩ := w900903 p hp q hq
          exact ⟨s, hs, s.1.1.add_mem (hps.1 ha) (hqs.1 hb)⟩
        zero_mem' := ⟨y, hy, y.1.1.zero_mem⟩
        neg_mem' := by
          rintro a ⟨p, hp, ha⟩
          exact ⟨p, hp, p.1.1.neg_mem ha⟩ }
    have hU : ∀ x, x ∈ U ↔ ∃ p ∈ c, x ∈ p.1.1 := fun x => Iff.rfl
    let F : Ω → K := fun x => if h : ∃ p ∈ c, x ∈ p.1.1 then h.choose.1.2 x else 0
    have hF : ∀ p ∈ c, ∀ x ∈ p.1.1, F x = p.1.2 x := by
      intro p hp x hx
      have h : ∃ p ∈ c, x ∈ p.1.1 := ⟨p, hp, hx⟩
      obtain ⟨hq, hxq⟩ := h.choose_spec
      show (if h : ∃ p ∈ c, x ∈ p.1.1 then h.choose.1.2 x else 0) = p.1.2 x
      rw [dite_eq_left h]
      rcases hdir p hp _ hq with h1 | h1
      · exact h1.2 x hx
      · exact (h1.2 x hxq).symm
    let ub : P := ⟨(U, F), fun a ha => ⟨y, hy, y.2.1 ha⟩, (hF y hy 1 y.1.1.one_mem).trans y.2.2.1, by
        intro a ha b hb
        obtain ⟨p, hp, ha⟩ := (hU a).1 ha
        obtain ⟨q, hq, hb⟩ := (hU b).1 hb
        obtain ⟨s, hs, hps, hqs⟩ := w900903 p hp q hq
        have ha' := hps.1 ha
        have hb' := hqs.1 hb
        show F (a + b) = F a + F b ∧ F (a * b) = F a * F b
        rw [hF s hs _ (s.1.1.add_mem ha' hb'), hF s hs _ (s.1.1.mul_mem ha' hb'), hF s hs _ ha',
          hF s hs _ hb']
        exact s.2.2.2.1 a ha' b hb', by
        intro a
        show F a = ξ a
        rw [hF y hy a (y.2.1 a.2)]
        exact y.2.2.2.2 a⟩
    exact ⟨ub, fun p hp => ⟨fun x hx => ⟨p, hp, hx⟩, fun x hx => hF p hp x hx⟩⟩) w208364
  let g : m.1.1 →+* K := RingHom.mk' ⟨⟨fun b => m.1.2 b, m.2.2.1⟩, fun a b => (m.2.2.2.1 a a.2 b b.2).2⟩
    (fun a b => (m.2.2.2.1 a a.2 b b.2).1)
  refine ⟨m.1.1, m.2.1, g, fun a => m.2.2.2.2 a, ?_⟩
  intro C hBC g' hg'
  let q : P := ⟨(C, fun x => if h : x ∈ C then g' ⟨x, h⟩ else 0), m.2.1.trans hBC, by
      show (if h : (1 : Ω) ∈ C then g' ⟨1, h⟩ else 0) = 1
      rw [dite_eq_left C.one_mem]; exact g'.map_one, by
      intro a ha b hb
      show (if h : a + b ∈ C then g' ⟨a + b, h⟩ else 0) =
          (if h : a ∈ C then g' ⟨a, h⟩ else 0) + (if h : b ∈ C then g' ⟨b, h⟩ else 0) ∧
        (if h : a * b ∈ C then g' ⟨a * b, h⟩ else 0) =
          (if h : a ∈ C then g' ⟨a, h⟩ else 0) * (if h : b ∈ C then g' ⟨b, h⟩ else 0)
      rw [dite_eq_left (C.add_mem ha hb), dite_eq_left (C.mul_mem ha hb), dite_eq_left ha, dite_eq_left hb]
      exact ⟨g'.map_add ⟨a, ha⟩ ⟨b, hb⟩, g'.map_mul ⟨a, ha⟩ ⟨b, hb⟩⟩, by
      intro a
      show (if h : (a : Ω) ∈ C then g' ⟨a, h⟩ else 0) = ξ a
      rw [dite_eq_left (hBC (m.2.1 a.2))]
      exact (hg' ⟨a, m.2.1 a.2⟩).trans (m.2.2.2.2 a)⟩
  have hr : r m q := ⟨hBC, fun x hx => by
    show (if h : x ∈ C then g' ⟨x, h⟩ else 0) = m.1.2 x
    rw [dite_eq_left (hBC hx)]
    exact hg' ⟨x, hx⟩⟩
  exact (hm q hr).1

theorem w809460 (A : Subring Ω) (f : A →+* K) : ∃ (C : Subring Ω) (hAC : A ≤ C) (f' : C →+* K),
    (∀ a : A, f' (Subring.inclusion hAC a) = f a) ∧ ∀ c : C, f' c ≠ 0 → (c : Ω)⁻¹ ∈ C := by
  have hP : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  have hu : ∀ y : (RingHom.ker f).primeCompl, IsUnit (f y) := by
    rintro ⟨y, hy⟩
    exact isUnit_iff_ne_zero.mpr (fun h => hy (RingHom.mem_ker.mpr h))
  refine ⟨(LocalSubring.ofPrime A (RingHom.ker f)).toSubring, LocalSubring.le_ofPrime A (RingHom.ker f),
    IsLocalization.lift (M := (RingHom.ker f).primeCompl)
      (S := (LocalSubring.ofPrime A (RingHom.ker f)).toSubring) hu, ?_, ?_⟩
  · intro a
    exact IsLocalization.lift_eq (M := (RingHom.ker f).primeCompl)
      (S := (LocalSubring.ofPrime A (RingHom.ker f)).toSubring) hu a
  · intro c hc
    have hmax : IsLocalRing.maximalIdeal (LocalSubring.ofPrime A (RingHom.ker f)).toSubring ≤
        RingHom.ker (IsLocalization.lift (M := (RingHom.ker f).primeCompl)
          (S := (LocalSubring.ofPrime A (RingHom.ker f)).toSubring) hu) := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (RingHom.ker f)
        (LocalSubring.ofPrime A (RingHom.ker f)).toSubring, Ideal.map_le_iff_le_comap]
      intro a ha
      simp only [Ideal.mem_comap, RingHom.mem_ker]
      rw [IsLocalization.lift_eq]
      exact RingHom.mem_ker.mp ha
    have hcu : IsUnit c := by
      by_contra h
      exact hc (RingHom.mem_ker.mp (hmax ((IsLocalRing.mem_maximalIdeal c).mpr h)))
    obtain ⟨u, hu'⟩ := hcu
    have h1 : ((u⁻¹ : _) : (LocalSubring.ofPrime A (RingHom.ker f)).toSubring) * c = 1 := by
      rw [← hu']; exact u.inv_mul
    have h2 : (((u⁻¹ : _) : (LocalSubring.ofPrime A (RingHom.ker f)).toSubring) : Ω) * (c : Ω) = 1 := by
      exact_mod_cast congrArg Subtype.val h1
    rw [← eq_inv_of_mul_eq_one_left h2]
    exact Subtype.property _

theorem w951274 (A : Subring Ω) (f : A →+* K) (hf : ∀ a : A, f a ≠ 0 → (a : Ω)⁻¹ ∈ A) :
    (RingHom.ker f).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by simp [RingHom.mem_ker], fun J a _ ha haJ => ?_⟩
  have ha' : f a ≠ 0 := fun h => ha (RingHom.mem_ker.2 h)
  have ha0 : (a : Ω) ≠ 0 := fun h => ha' (by rw [show a = 0 from Subtype.ext h, map_zero])
  have h1 : a * ⟨_, hf a ha'⟩ = 1 := Subtype.ext (by simp [ha0])
  rw [← h1]
  exact J.mul_mem_right _ haJ

theorem w919410 [IsAlgClosed K] (A : Subring Ω) (f : A →+* K)
    (hf : ∀ a : A, f a ≠ 0 → (a : Ω)⁻¹ ∈ A) (x : Ω) (M : Ideal (Algebra.adjoin A {x}))
    (hM : M.IsMaximal) (w441061 : RingHom.ker f ≤ M.comap (algebraMap A (Algebra.adjoin A {x}))) :
    ∃ f' : Algebra.adjoin A {x} →+* K, ∀ a : A, f' (algebraMap A _ a) = f a := by
  classical
  let _ : (RingHom.ker f).IsMaximal := w951274 A f hf
  let _ : M.IsMaximal := hM
  let _ : Field (A ⧸ RingHom.ker f) := Ideal.Quotient.field _
  let _ : Field (Algebra.adjoin A {x} ⧸ M) := Ideal.Quotient.field _
  let _ : Algebra (A ⧸ RingHom.ker f) (Algebra.adjoin A {x} ⧸ M) :=
    (Ideal.quotientMap M (algebraMap A (Algebra.adjoin A {x})) w441061).toAlgebra
  let _ : Algebra (A ⧸ RingHom.ker f) K := (RingHom.kerLift f).toAlgebra
  have hφ : ∀ a : A, algebraMap (A ⧸ RingHom.ker f) (Algebra.adjoin A {x} ⧸ M) (Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk M (algebraMap A (Algebra.adjoin A {x}) a) := fun a => Ideal.quotientMap_mk
  have w264725 : ∀ (s : Ω) (hs : s ∈ Algebra.adjoin A {x}), Ideal.Quotient.mk M ⟨s, hs⟩ ∈
      Algebra.adjoin (A ⧸ RingHom.ker f)
        {Ideal.Quotient.mk M (⟨x, Algebra.self_mem_adjoin_singleton A x⟩ : Algebra.adjoin A {x})} := by
    intro s hs
    induction hs using Algebra.adjoin_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst hy
      exact Algebra.subset_adjoin rfl
    | algebraMap r =>
      have := hφ r
      rw [show (⟨algebraMap A Ω r, _⟩ : Algebra.adjoin A {x}) = algebraMap A (Algebra.adjoin A {x}) r from rfl,
        ← this]
      exact Subalgebra.algebraMap_mem _ _
    | add a b ha hb iha ihb =>
      rw [show (⟨a + b, _⟩ : Algebra.adjoin A {x}) = ⟨a, ha⟩ + ⟨b, hb⟩ from rfl, map_add]
      exact add_mem iha ihb
    | mul a b ha hb iha ihb =>
      rw [show (⟨a * b, _⟩ : Algebra.adjoin A {x}) = ⟨a, ha⟩ * ⟨b, hb⟩ from rfl, map_mul]
      exact mul_mem iha ihb
  have htop : Algebra.adjoin (A ⧸ RingHom.ker f)
      {Ideal.Quotient.mk M (⟨x, Algebra.self_mem_adjoin_singleton A x⟩ : Algebra.adjoin A {x})} = ⊤ := by
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨⟨s, hs⟩, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact w264725 s hs
  have : Algebra.FiniteType (A ⧸ RingHom.ker f) (Algebra.adjoin A {x} ⧸ M) :=
    ⟨⟨{Ideal.Quotient.mk M (⟨x, Algebra.self_mem_adjoin_singleton A x⟩ : Algebra.adjoin A {x})},
      by rw [Finset.coe_singleton, htop]⟩⟩
  have : Module.IsTorsionFree (A ⧸ RingHom.ker f) (Algebra.adjoin A {x} ⧸ M) :=
    Module.IsTorsionFree.of_smul_eq_zero fun r m h => by
      rw [Algebra.smul_def, mul_eq_zero] at h
      exact h.imp_left fun h => (map_eq_zero _).1 h
  have := finite_of_finite_type_of_isJacobsonRing (A ⧸ RingHom.ker f) (Algebra.adjoin A {x} ⧸ M)
  have : Algebra.IsAlgebraic (A ⧸ RingHom.ker f) (Algebra.adjoin A {x} ⧸ M) :=
    Algebra.IsAlgebraic.of_finite (A ⧸ RingHom.ker f) (Algebra.adjoin A {x} ⧸ M)
  let ψ : (Algebra.adjoin A {x} ⧸ M) →ₐ[A ⧸ RingHom.ker f] K := IsAlgClosed.lift
  refine ⟨ψ.toRingHom.comp (Ideal.Quotient.mk M), fun a => ?_⟩
  change ψ (Ideal.Quotient.mk M (algebraMap A (Algebra.adjoin A {x}) a)) = f a
  rw [← hφ, ψ.commutes]
  exact RingHom.kerLift_mk f a

theorem w593874 [IsAlgClosed K] (R : Subring Ω) (ξ : R →+* K) : ∃ (O : ValuationSubring Ω) (h : R ≤ O.toSubring)
    (w005195 : O →+* K), (∀ a : R, w005195 ⟨a, h a.2⟩ = ξ a) ∧ ∀ a : O, w005195 a = 0 ↔ O.valuation a < 1 := by
  obtain ⟨B, w544230, g, w939040, hmax⟩ := w281792 R ξ
  have w183632 : ∀ b : B, g b ≠ 0 → (b : Ω) ≠ 0 := fun b hb h0 => hb (by
    have : b = 0 := Subtype.ext h0
    rw [this, map_zero])
  have hinv : ∀ b : B, g b ≠ 0 → (b : Ω)⁻¹ ∈ B := by
    intro b hb
    obtain ⟨C, hBC, g', hg', hC⟩ := w809460 B g
    exact hmax C hBC g' hg' (hC (Subring.inclusion hBC b) (by rw [hg']; exact hb))
  have hunit : ∀ b : B, g b ≠ 0 → IsUnit b := fun b hb =>
    isUnit_iff_exists_inv.mpr ⟨⟨(b : Ω)⁻¹, hinv b hb⟩, Subtype.ext (mul_inv_cancel₀ (w183632 b hb))⟩
  have w247855 : (RingHom.ker g).IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h => by simp at h, fun J b w513829 hb w841186 => ?_⟩
    obtain ⟨u, rfl⟩ := hunit b hb
    have := J.mul_mem_left (↑u⁻¹ : B) w841186
    rwa [Units.inv_mul] at this
  have w855606 : ∀ (y : Ω) (M : Ideal (Algebra.adjoin B {y})), M.IsMaximal →
      RingHom.ker g ≤ M.comap (algebraMap B (Algebra.adjoin B {y})) → y ∈ B := by
    intro y M hM hle
    obtain ⟨f', hf'⟩ := w919410 B g hinv y M hM hle
    have hBC : B ≤ (Algebra.adjoin B {y}).toSubring := fun b hb =>
      (Algebra.adjoin B {y}).algebraMap_mem (⟨b, hb⟩ : B)
    exact hmax _ hBC f' (fun b => hf' b) (Algebra.subset_adjoin rfl)
  have w107972 : ∀ x : Ω, x ∈ B ∨ x⁻¹ ∈ B := by
    intro x
    by_cases hx : x ∈ B
    · exact Or.inl hx
    right
    have hx0 : x ≠ 0 := fun h => hx (h ▸ B.zero_mem)
    have htop : (RingHom.ker g).map (algebraMap B (Algebra.adjoin B {x})) = ⊤ := by
      by_contra w713276
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ w713276
      exact hx (w855606 x M hM (Ideal.map_le_iff_le_comap.mp hle))
    let := invertibleOfNonzero hx0
    obtain ⟨p, hp, hpx⟩ := Algebra.exists_aeval_invOf_eq_zero_of_idealMap_adjoin_sup_span_eq_top
      (R := B) x (RingHom.ker g) w247855.ne_top (top_unique (htop.ge.trans le_sup_left))
    have H : IsUnit p.leadingCoeff := by
      apply hunit
      rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero] at hp
      rw [hp]; exact one_ne_zero
    have hint : IsIntegral B x⁻¹ :=
      ⟨.C H.unit⁻¹.1 * p, by simp [Polynomial.Monic], by simpa using .inr hpx⟩
    have : Algebra.IsIntegral B (Algebra.adjoin B {x⁻¹}) := Algebra.IsIntegral.adjoin (by simpa)
    obtain ⟨Q, hQ, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
      (S := Algebra.adjoin B {x⁻¹}) (RingHom.ker g) (by
        intro b hb
        have h0 : ((algebraMap B (Algebra.adjoin B {x⁻¹}) b : Algebra.adjoin B {x⁻¹}) : Ω) = 0 := by
          rw [RingHom.mem_ker] at hb; rw [hb]; rfl
        have : b = 0 := Subtype.ext h0
        rw [this]; exact (RingHom.ker g).zero_mem)
    exact w855606 x⁻¹ Q hQ e.ge
  let O : ValuationSubring Ω := { B with mem_or_inv_mem' := w107972 }
  refine ⟨O, w544230, g, w939040, fun a => ?_⟩
  rw [← ValuationSubring.valuation_lt_one_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h hu
    exact (hu.map g).ne_zero h
  · intro w247376
    by_contra h
    exact w247376 (hunit a h)

theorem w512935 {B : Type} [CommRing B] (Q : Ideal B) (ψ : B →+* K)
    (h : RingHom.ker ψ = Q) :
    Function.Injective (Ideal.Quotient.lift Q ψ (fun a ha => by rw [← h] at ha; exact RingHom.mem_ker.mp ha)) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.Quotient.lift_mk] at hy
  rw [Ideal.Quotient.eq_zero_iff_mem, ← h]
  exact hy

theorem w396344 {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (Q : Ideal B) [Q.IsPrime]
    (P : Ideal A) [Q.LiesOver P] (ψ₁ ψ₂ : B →+* K) (h₁ : RingHom.ker ψ₁ = Q) (h₂ : RingHom.ker ψ₂ = Q)
    (hA : ∀ a : A, ψ₁ (algebraMap A B a) = ψ₂ (algebraMap A B a))
    (hr : ∀ b, ∃ c, ψ₂ b = ψ₁ c) (hr' : ∀ b, ∃ c, ψ₁ b = ψ₂ c) :
    ∃ f : (B ⧸ Q) ≃ₐ[A ⧸ P] (B ⧸ Q), ∀ b c : B,
      Ideal.Quotient.mk Q c = f (Ideal.Quotient.mk Q b) → ψ₁ c = ψ₂ b := by
  classical
  set φ₁ := Ideal.Quotient.lift Q ψ₁ (fun a ha => by rw [← h₁] at ha; exact RingHom.mem_ker.mp ha) with hφ₁
  set φ₂ := Ideal.Quotient.lift Q ψ₂ (fun a ha => by rw [← h₂] at ha; exact RingHom.mem_ker.mp ha) with hφ₂
  have i₁ : Function.Injective φ₁ := w512935 Q ψ₁ h₁
  have i₂ : Function.Injective φ₂ := w512935 Q ψ₂ h₂
  have hrange : φ₂.range = φ₁.range := by
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨c, hc⟩ := hr b
      exact ⟨Ideal.Quotient.mk Q c, by simp only [φ₁, φ₂, Ideal.Quotient.lift_mk]; exact hc.symm⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
      obtain ⟨c, hc⟩ := hr' b
      exact ⟨Ideal.Quotient.mk Q c, by simp only [φ₁, φ₂, Ideal.Quotient.lift_mk]; exact hc.symm⟩
  let e₁ : (B ⧸ Q) ≃+* φ₁.range :=
    RingEquiv.ofBijective φ₁.rangeRestrict ⟨fun x y hxy => i₁ (congrArg Subtype.val hxy), φ₁.rangeRestrict_surjective⟩
  let e₂ : (B ⧸ Q) ≃+* φ₂.range :=
    RingEquiv.ofBijective φ₂.rangeRestrict ⟨fun x y hxy => i₂ (congrArg Subtype.val hxy), φ₂.rangeRestrict_surjective⟩
  let f : (B ⧸ Q) ≃+* (B ⧸ Q) := e₂.trans ((RingEquiv.subringCongr hrange).trans e₁.symm)
  have key : ∀ y, φ₁ (f y) = φ₂ y := by
    intro y
    have h1 : e₁ (f y) = (RingEquiv.subringCongr hrange) (e₂ y) := by
      simp [f]
    calc φ₁ (f y) = ((e₁ (f y) : φ₁.range) : K) := rfl
      _ = ((RingEquiv.subringCongr hrange (e₂ y) : φ₁.range) : K) := congrArg Subtype.val h1
      _ = φ₂ y := rfl
  have hc : ∀ x : A ⧸ P, f (algebraMap (A ⧸ P) (B ⧸ Q) x) = algebraMap (A ⧸ P) (B ⧸ Q) x := by
    intro x
    apply i₁
    rw [key]
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.algebraMap_mk_of_liesOver]
    simp only [φ₁, φ₂]
    rw [Ideal.Quotient.lift_mk, Ideal.Quotient.lift_mk]
    exact (hA a).symm
  refine ⟨AlgEquiv.ofRingEquiv (f := f) hc, ?_⟩
  intro b c hbc
  have := key (Ideal.Quotient.mk Q b)
  rw [AlgEquiv.ofRingEquiv_apply] at hbc
  rw [← hbc] at this
  simpa only [φ₁, φ₂, Ideal.Quotient.lift_mk] using this

open scoped Polynomial in
theorem w222814 [IsAlgClosed Ω] (R : Subring Ω) (ψ : integralClosure R Ω →+* K) (n : ℕ) :
    ∀ q : (integralClosure R Ω)[X], q.Monic → q.natDegree = n → ∀ x : K, (q.map ψ).IsRoot x →
      ∃ c, x = ψ c := by
  induction n with
  | zero =>
    intro q hq hn x hx
    rw [Polynomial.eq_one_of_monic_natDegree_zero hq hn] at hx
    simp at hx
  | succ n ih =>
    intro q hq hn x hx
    have w795580 : (q.map (algebraMap (integralClosure R Ω) Ω)).degree ≠ 0 := by
      rw [Polynomial.degree_eq_natDegree (hq.map _).ne_zero, hq.natDegree_map, hn]
      exact_mod_cast Nat.succ_ne_zero n
    obtain ⟨ω, hω⟩ := IsAlgClosed.exists_root _ w795580
    have w034748 : IsIntegral (integralClosure R Ω) ω := by
      refine ⟨q, hq, ?_⟩
      rwa [Polynomial.IsRoot, Polynomial.eval_map] at hω
    have w510444 : IsIntegral R ω := isIntegral_trans ω w034748
    let s : integralClosure R Ω := ⟨ω, w510444⟩
    have hs : q.IsRoot s := by
      have h1 : (q.map (algebraMap (integralClosure R Ω) Ω)).IsRoot (algebraMap _ Ω s) := hω
      rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply] at h1
      exact (FaithfulSMul.algebraMap_injective (integralClosure R Ω) Ω) (h1.trans (map_zero _).symm)
    have hfac := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr hs
    have hq' : (q /ₘ (Polynomial.X - Polynomial.C s)).Monic := (Polynomial.monic_X_sub_C s).of_mul_monic_left
      (show ((Polynomial.X - Polynomial.C s) * (q /ₘ (Polynomial.X - Polynomial.C s))).Monic by rw [hfac]; exact hq)
    have hn' : (q /ₘ (Polynomial.X - Polynomial.C s)).natDegree = n := by
      rw [Polynomial.natDegree_divByMonic q (Polynomial.monic_X_sub_C s), hn, Polynomial.natDegree_X_sub_C]
      rfl
    rw [← hfac, Polynomial.map_mul, Polynomial.IsRoot, Polynomial.eval_mul] at hx
    rcases mul_eq_zero.mp hx with h0 | h0
    · refine ⟨s, ?_⟩
      simpa [sub_eq_zero] using h0
    · exact ih _ hq' hn' x h0

open scoped Polynomial in
theorem w537794 [IsAlgClosed Ω] (R : Subring Ω) (ψ₁ ψ₂ : integralClosure R Ω →+* K)
    (h : ∀ a : R, ψ₁ (algebraMap _ _ a) = ψ₂ (algebraMap _ _ a)) (b : integralClosure R Ω) :
    ∃ c, ψ₂ b = ψ₁ c := by
  obtain ⟨p, hp, hpb⟩ := Algebra.IsIntegral.isIntegral (R := R) b
  have hc : ψ₁.comp (algebraMap R (integralClosure R Ω)) = ψ₂.comp (algebraMap R (integralClosure R Ω)) :=
    RingHom.ext h
  refine w222814 R ψ₁ _ (p.map (algebraMap R (integralClosure R Ω))) (hp.map _) rfl (ψ₂ b) ?_
  rw [Polynomial.IsRoot, Polynomial.map_map, hc, ← Polynomial.map_map, Polynomial.eval_map, Polynomial.eval₂_map, ← Polynomial.hom_eval₂, hpb, map_zero]

theorem w686450 (R : Subring Ω) [IsIntegrallyClosed R] (x : Ω)
    (hx : x ∈ Subfield.closure (R : Set Ω)) (hi : IsIntegral R x) : x ∈ R := by
  have hg : Function.Injective (algebraMap R Ω) := Subtype.val_injective
  have hr : (IsFractionRing.lift (K := FractionRing R) hg).fieldRange = Subfield.closure (R : Set Ω) := by
    apply IsFractionRing.lift_fieldRange_eq_of_range_eq
    rw [Subring.closure_eq]
    ext z
    simp only [RingHom.mem_range, SetLike.mem_coe]
    constructor
    · rintro ⟨a, rfl⟩
      exact a.2
    · intro hz
      exact ⟨⟨z, hz⟩, rfl⟩
  rw [← hr] at hx
  obtain ⟨w, rfl⟩ := hx
  let φ : FractionRing R →ₐ[R] Ω :=
    { IsFractionRing.lift (K := FractionRing R) hg with
      commutes' := fun r => IsFractionRing.lift_algebraMap hg r }
  have hw : IsIntegral R w := (isIntegral_algHom_iff φ (IsFractionRing.lift (K := FractionRing R) hg).injective).mp hi
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hw
  rw [IsFractionRing.lift_algebraMap]
  exact y.2

theorem w980356 [IsAlgClosed Ω] (R : Subring Ω) [IsIntegrallyClosed R]
    (ξ w005195 : integralClosure R Ω →+* K) (h : ∀ a : R, ξ (algebraMap _ _ a) = w005195 (algebraMap _ _ a))
    (b : integralClosure R Ω) (hb : (b : Ω) ∈ perfectClosure (Subfield.closure (R : Set Ω)) Ω) :
    ξ b = w005195 b := by
  obtain ⟨q, hq⟩ := ExpChar.exists (Subfield.closure (R : Set Ω))
  obtain ⟨n, f, hf⟩ := (mem_perfectClosure_iff_pow_mem q).mp hb
  have hmem : (b : Ω) ^ q ^ n ∈ R := by
    refine w686450 R _ ?_ ?_
    · rw [← hf]
      exact f.2
    · exact (b.2 : IsIntegral R (b : Ω)).pow _
  have key : ξ (b ^ q ^ n) = w005195 (b ^ q ^ n) := by
    have e : (b ^ q ^ n : integralClosure R Ω) = algebraMap R (integralClosure R Ω) ⟨_, hmem⟩ := by
      apply Subtype.ext
      simp only [SubmonoidClass.coe_pow]
      rfl
    rw [e]
    exact h _
  rw [map_pow, map_pow] at key
  cases hq with
  | zero => simpa using key
  | prime hp =>
    have h0 : ((q : ℕ) : Ω) = 0 := by
      have := congrArg (algebraMap (Subfield.closure (R : Set Ω)) Ω)
        (CharP.cast_eq_zero (Subfield.closure (R : Set Ω)) q)
      rw [map_natCast, map_zero] at this
      exact this
    have h1 : ((q : ℕ) : integralClosure R Ω) = 0 := by
      apply Subtype.ext
      simpa using h0
    have hK : ((q : ℕ) : K) = 0 := by
      rw [← map_natCast ξ, h1, map_zero]
    have : CharP K q := (CharP.charP_iff_prime_eq_zero hp).mpr hK
    have : ExpChar K q := ExpChar.prime hp
    exact iterateFrobenius_inj K q n (by simpa [iterateFrobenius_def] using key)

theorem w593372 (R : Subring Ω) [Algebra.IsAlgebraic R Ω] :
    Algebra.IsAlgebraic (perfectClosure (Subfield.closure (R : Set Ω)) Ω) Ω := by
  have hmem : ∀ r : R, (r : Ω) ∈ perfectClosure (Subfield.closure (R : Set Ω)) Ω := fun r =>
    (perfectClosure (Subfield.closure (R : Set Ω)) Ω).algebraMap_mem
      ⟨(r : Ω), Subfield.subset_closure r.2⟩
  let _ : Algebra R (perfectClosure (Subfield.closure (R : Set Ω)) Ω) :=
    ((R.subtype).codRestrict (perfectClosure (Subfield.closure (R : Set Ω)) Ω) hmem).toAlgebra
  have : IsScalarTower R (perfectClosure (Subfield.closure (R : Set Ω)) Ω) Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  refine Algebra.IsAlgebraic.extendScalars (R := R) ?_
  intro a b hab
  exact Subtype.ext (congrArg Subtype.val hab :)

theorem w151450 [IsAlgClosed Ω] (R : Subring Ω) [Algebra.IsAlgebraic R Ω] :
    IsGalois (perfectClosure (Subfield.closure (R : Set Ω)) Ω) Ω := by
  have := w593372 R
  have : IsAlgClosure (perfectClosure (Subfield.closure (R : Set Ω)) Ω) Ω := ⟨inferInstance, inferInstance⟩
  exact ⟨⟩

theorem w417535 (F : Type) [Field F] [Algebra F Ω] [Algebra.IsIntegral F Ω] (U : Subring Ω)
    [IsInvariantSubring (Ω ≃ₐ[F] Ω) U] [TopologicalSpace U] [DiscreteTopology U] :
    ContinuousSMul (Ω ≃ₐ[F] Ω) U := by
  refine ⟨?_⟩
  rw [continuous_discrete_rng]
  intro v
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨g₀, u₀⟩ w573381
  refine ⟨{g | g₀⁻¹ * g ∈ MulAction.stabilizer (Ω ≃ₐ[F] Ω) (u₀ : Ω)} ×ˢ {u₀}, ?_, ?_, ?_⟩
  · rintro ⟨g, u⟩ ⟨hg, hu⟩
    simp only [Set.mem_singleton_iff] at hu
    rw [hu] at hg ⊢
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at w573381 ⊢
    rw [← w573381]
    apply Subtype.ext
    have hs : (g₀⁻¹ * g) • (u₀ : Ω) = u₀ := hg
    show g • (u₀ : Ω) = g₀ • (u₀ : Ω)
    calc g • (u₀ : Ω) = g₀ • ((g₀⁻¹ * g) • (u₀ : Ω)) := by rw [smul_smul, mul_inv_cancel_left]
      _ = g₀ • (u₀ : Ω) := by rw [hs]
  · exact ((stabilizer_isOpen_of_isIntegral (u₀ : Ω)).preimage (continuous_const.mul continuous_id : Continuous fun g : Ω ≃ₐ[F] Ω => g₀⁻¹ * g)).prod
      (isOpen_discrete _)
  · refine ⟨?_, rfl⟩
    show g₀⁻¹ * g₀ ∈ MulAction.stabilizer (Ω ≃ₐ[F] Ω) (u₀ : Ω)
    rw [inv_mul_cancel]
    exact one_mem _

theorem w477573 (R : Subring Ω) (E : Type) [Field E] [Algebra E Ω]
    (hR : ∀ r : R, (r : Ω) ∈ Set.range (algebraMap E Ω)) (σ : Ω ≃ₐ[E] Ω) :
    ∃ τ : Ω ≃ₐ[R] Ω, ∀ x, τ x = σ x :=
  ⟨{ σ.toRingEquiv with
      commutes' := fun r => by
        obtain ⟨e, he⟩ := hR r
        show σ (algebraMap R Ω r) = algebraMap R Ω r
        have h1 : algebraMap R Ω r = (r : Ω) := rfl
        rw [h1, ← he, σ.commutes] }, fun _ => rfl⟩

theorem conj [IsAlgClosed Ω] (R : Subring Ω) [IsIntegrallyClosed R] [Algebra.IsAlgebraic R Ω]
    (ξ w005195 : integralClosure R Ω →+* K) (h : ∀ a : R, ξ (algebraMap _ _ a) = w005195 (algebraMap _ _ a)) :
    ∃ τ : Ω ≃ₐ[R] Ω, ∀ a b : integralClosure R Ω, (b : Ω) = τ a → w005195 a = ξ b := by
  classical
  let F' := perfectClosure (Subfield.closure (R : Set Ω)) Ω
  have : IsGalois F' Ω := w151450 R
  have w845738 : ∀ r : R, (r : Ω) ∈ Set.range (algebraMap F' Ω) := fun r =>
    ⟨⟨(r : Ω), F'.algebraMap_mem ⟨(r : Ω), Subfield.subset_closure r.2⟩⟩, rfl⟩
  let S := (integralClosure R Ω).toSubring
  have : IsInvariantSubring (Ω ≃ₐ[F'] Ω) S := ⟨fun σ x hx => by
    obtain ⟨τ, hτ⟩ := w477573 R F' w845738 σ
    have : IsIntegral R (τ x) := (hx : IsIntegral R x).map τ
    rw [hτ] at this
    exact this⟩
  let _ : TopologicalSpace S := ⊥
  have : DiscreteTopology S := ⟨rfl⟩
  have : ContinuousSMul (Ω ≃ₐ[F'] Ω) S := w417535 F' S
  let A := FixedPoints.subring S (Ω ≃ₐ[F'] Ω)
  have : SMulCommClass (Ω ≃ₐ[F'] Ω) A S := ⟨fun g a b => by
    change g • ((a : S) * b) = (a : S) * (g • b)
    rw [smul_mul', a.2 g]⟩
  have : Algebra.IsInvariant A S (Ω ≃ₐ[F'] Ω) := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩
  let w270005 : S →+* K := ξ
  let w481197 : S →+* K := w005195
  have hfix : ∀ a : A, w270005 (algebraMap A S a) = w481197 (algebraMap A S a) := by
    intro a
    apply w980356 R ξ w005195 h
    have h1 : ((a : S) : Ω) ∈ (⊥ : IntermediateField F' Ω) := by
      rw [InfiniteGalois.mem_bot_iff_fixed]
      intro f
      exact congrArg Subtype.val (a.2 f)
    obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp h1
    show ((a : S) : Ω) ∈ perfectClosure _ Ω
    rw [← hy]
    exact y.2
  let Q₁ := RingHom.ker w270005
  let Q₂ := RingHom.ker w481197
  have : Q₁.IsPrime := RingHom.ker_isPrime w270005
  have : Q₂.IsPrime := RingHom.ker_isPrime w481197
  have hPQ : Q₁.under A = Q₂.under A := by
    ext a
    simp only [Ideal.under, Ideal.mem_comap, Q₁, Q₂, RingHom.mem_ker]
    rw [hfix a]
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (A := A) (G := Ω ≃ₐ[F'] Ω) Q₁ Q₂ hPQ
  let ψ₁ : S →+* K := w270005.comp (MulSemiringAction.toRingHom _ S g⁻¹)
  have hψ₁ : RingHom.ker ψ₁ = Q₂ := by
    ext b
    rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    rfl
  have w920820 : ∀ a : A, ψ₁ (algebraMap A S a) = w481197 (algebraMap A S a) := by
    intro a
    have : g⁻¹ • (algebraMap A S a) = algebraMap A S a := a.2 g⁻¹
    simp only [ψ₁, RingHom.comp_apply, MulSemiringAction.toRingHom_apply, this]
    exact hfix a
  have w525823 : ∀ r : R, ψ₁ (algebraMap R (integralClosure R Ω) r) =
      w005195 (algebraMap R (integralClosure R Ω) r) := by
    intro r
    let r' : S := algebraMap R (integralClosure R Ω) r
    have hr : g⁻¹ • r' = r' := by
      apply Subtype.ext
      obtain ⟨y, hy⟩ := w845738 r
      change g⁻¹ (r : Ω) = (r : Ω)
      rw [← hy]
      exact g⁻¹.commutes y
    show w270005 (g⁻¹ • r') = w005195 r'
    rw [hr]
    exact h r
  let P := Q₂.under A
  have : Q₂.LiesOver P := ⟨rfl⟩
  obtain ⟨f, hf⟩ := w396344 Q₂ P ψ₁ w481197 hψ₁ rfl w920820
    (fun b => w537794 R ψ₁ w005195 w525823 b)
    (fun b => w537794 R w005195 ψ₁ (fun r => (w525823 r).symm) b)
  obtain ⟨hh, hhf⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite
    (G := Ω ≃ₐ[F'] Ω) P Q₂ f
  have key : ∀ b : S, w481197 b = w270005 ((g⁻¹ * hh.1) • b) := by
    intro b
    have := hf b (hh.1 • b) (by rw [← hhf]; rfl)
    rw [mul_smul]
    exact this.symm
  obtain ⟨τ, hτ⟩ := w477573 R F' w845738 (g⁻¹ * hh.1)
  refine ⟨τ, fun a b hab => ?_⟩
  let a' : S := a
  let b' : S := b
  have hb : b' = (g⁻¹ * hh.1) • a' := Subtype.ext (by
    rw [show (b' : Ω) = τ a from hab, hτ]
    rfl)
  exact (key a').trans (congrArg w270005 hb.symm)

abbrev w770264 [Algebra k K] (v : w877358 k K) : ValuationSubring K := v.val.valuationSubring
abbrev v949032 [Algebra k K] (v : w877358 k K) : Type := IsLocalRing.ResidueField (w770264 v)
theorem w509576 [Algebra k K] (v : w877358 k K) (c : k) : algebraMap k K c ∈ w770264 v := by
  by_cases h : c = 0
  · simp [h]
  · exact (v.const c h).le
instance [Algebra k K] (v : w877358 k K) : Algebra k (v949032 v) :=
  ((IsLocalRing.residue (w770264 v)).comp ((algebraMap k K).codRestrict (w770264 v) (w509576 v))).toAlgebra
open Classical in
def v040221 [Algebra k K] (v : w877358 k K) (a : K) : v949032 v := if h : a ∈ w770264 v then IsLocalRing.residue _ ⟨a, h⟩ else 0

def w070328 [Algebra k K] [Algebra k L] (φ : K →ₐ[k] L) (w : w877358 k L) (v : w877358 k K) (e : ℕ) : Prop :=
  0 < e ∧ ∀ a, w.v121985 (φ a) = e * v.v121985 a

section
variable [Algebra k K] [Algebra k L] (φ : K →ₐ[k] L)
theorem w505952 (hφ : 0 < v857391 φ) (w : w877358 k L) : ∃ a : K, w.v121985 (φ a) ≠ 0 := by
  by_contra hcon
  push Not at hcon
  have : FiniteDimensional φ.fieldRange L := Module.finite_of_finrank_pos hφ
  have hx0 : w.w405995 ≠ 0 := w.w366030
  have hx1 : w.w961495 w.w405995 1 := (w.v364476 hx0).2 (by simp)
  have hint : IsIntegral φ.fieldRange w.w405995 := IsIntegral.of_finite _ _
  have hc0 : (minpoly φ.fieldRange w.w405995).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint hx0
  have hF : ∀ c : φ.fieldRange, c ≠ 0 → w.v121985 (algebraMap φ.fieldRange L c) = 0 := by
    intro c _
    obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.1 c.2
    rw [IntermediateField.algebraMap_apply, ← ha]; exact hcon a
  have hF0 : ∀ c : φ.fieldRange, w.w961495 (algebraMap φ.fieldRange L c) 0 := by
    intro c
    by_cases hc : c = 0
    · simp [hc]
    · exact (w.v364476 (by simpa using hc)).2 (by rw [hF c hc])
  have w372025 := minpoly.aeval φ.fieldRange w.w405995
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ'] at w372025
  have hS : w.w961495 (∑ i ∈ Finset.range (minpoly φ.fieldRange w.w405995).natDegree,
      (minpoly φ.fieldRange w.w405995).coeff (i+1) • w.w405995 ^ (i+1)) 1 := by
    apply w877358.w961495.v078602
    intro i _
    rw [Algebra.smul_def]
    have := (hF0 ((minpoly φ.fieldRange w.w405995).coeff (i+1))).mul
      ((hx1.pow (i+1)).mono (m := 1) (by push_cast; omega))
    simpa using this
  rw [pow_zero, Algebra.smul_def, mul_one] at w372025
  have h0 : algebraMap φ.fieldRange L ((minpoly φ.fieldRange w.w405995).coeff 0) = -(∑ i ∈ Finset.range (minpoly φ.fieldRange w.w405995).natDegree,
      (minpoly φ.fieldRange w.w405995).coeff (i+1) • w.w405995 ^ (i+1)) := by
    linear_combination w372025
  have h1 := hS.v480196
  rw [← h0, w.v364476 (by simpa using hc0), hF _ hc0] at h1
  omega

theorem w143867 (w : w877358 k L) (v v' : w877358 k K) (e e' : ℕ) (h : w070328 φ w v e)
    (h' : w070328 φ w v' e') : v = v' ∧ e = e' := by
  obtain ⟨he, h⟩ := h
  obtain ⟨w681963, h'⟩ := h'
  have h1 := (h v.w405995).symm.trans (h' v.w405995)
  have h2 := (h v'.w405995).symm.trans (h' v'.w405995)
  rw [v.w732602] at h1
  rw [v'.w732602] at h2
  have he0 : (0:ℤ) < e := by exact_mod_cast he
  have w533272 : (0:ℤ) < e' := by exact_mod_cast w681963
  have hee : e = e' := by
    have hn : 0 < v'.v121985 v.w405995 := by
      by_contra hn; push Not at hn; nlinarith
    have hm : 0 < v.v121985 v'.w405995 := by
      by_contra hm; push Not at hm; nlinarith
    have : (e:ℤ) = e' := by nlinarith
    exact_mod_cast this
  subst hee
  refine ⟨?_, rfl⟩
  have w472461 : ∀ a, v.v121985 a = v'.v121985 a := fun a =>
    (mul_right_inj' he0.ne').1 ((h a).symm.trans (h' a))
  apply w877358.ext
  ext a
  by_cases ha : a = 0
  · simp [ha]
  · rw [v.v994837 ha, v'.v994837 ha, w472461 a]

theorem w286440 (w : w877358 k L) (e : ℕ) (he : 0 < e) (b : K) (hb : w.v121985 (φ b) = e)
    (hd : ∀ a, (e:ℤ) ∣ w.v121985 (φ a)) : ∃ v : w877358 k K, w070328 φ w v e := by
  classical
  have he0 : (0:ℤ) < e := by exact_mod_cast he
  have w018247 : ∀ a : K, a ≠ 0 → φ a ≠ 0 := fun a ha => (map_ne_zero φ).2 ha
  have w055743 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, w877358.v511322] at hb
    omega
  let V : Valuation K (WithZero (Multiplicative ℤ)) :=
    { toFun := fun a => if a = 0 then 0 else WithZero.exp (-(w.v121985 (φ a) / e))
      map_zero' := by simp
      map_one' := by simp
      map_mul' := by
        intro x y
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [mul_eq_zero, hx, hy, or_self, ite_false, map_mul]
        rw [w.v232594 (w018247 x hx) (w018247 y hy), Int.add_ediv_of_dvd_left (hd x), ← WithZero.exp_add]
        congr 1
        ring
      map_add_le_max' := by
        intro x y
        by_cases hxy : x + y = 0
        · simp [hxy]
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [hxy, hx, hy, ite_false]
        have key : min (w.v121985 (φ x)) (w.v121985 (φ y)) ≤ w.v121985 (φ (x + y)) := by
          have g1 := (w.w271392 (φ x)).mono (min_le_left (w.v121985 (φ x)) (w.v121985 (φ y)))
          have g2 := (w.w271392 (φ y)).mono (min_le_right (w.v121985 (φ x)) (w.v121985 (φ y)))
          have g := g1.add g2
          rw [← map_add, w.v364476 (w018247 _ hxy)] at g
          exact g
        rcases le_total (w.v121985 (φ x)) (w.v121985 (φ y)) with hle | hle
        · rw [min_eq_left hle] at key
          have := Int.ediv_le_ediv he0 key
          exact le_max_of_le_left (WithZero.exp_le_exp.2 (by omega))
        · rw [min_eq_right hle] at key
          have := Int.ediv_le_ediv he0 key
          exact le_max_of_le_right (WithZero.exp_le_exp.2 (by omega)) }
  have hV : ∀ a, V a = if a = 0 then 0 else WithZero.exp (-(w.v121985 (φ a) / e)) := fun a => rfl
  have hsurj : Function.Surjective V := by
    intro z
    by_cases hz : z = 0
    · exact ⟨0, by rw [hz, map_zero]⟩
    refine ⟨b ^ (-WithZero.log z), ?_⟩
    rw [hV, ite_eq_right (zpow_ne_zero _ w055743), map_zpow₀, w.w674486, hb, Int.mul_ediv_cancel _ he0.ne',
      neg_neg, WithZero.exp_log hz]
  have hconst : ∀ c : k, c ≠ 0 → V (algebraMap k K c) = 1 := by
    intro c hc
    rw [hV, ite_eq_right ((map_ne_zero (algebraMap k K)).2 hc), AlgHom.commutes, w.w621130]
    simp
  refine ⟨⟨V, hsurj, hconst⟩, he, fun a => ?_⟩
  by_cases ha : a = 0
  · subst ha
    rw [map_zero, w877358.v511322, w877358.v511322, mul_zero]
  · show w.v121985 (φ a) = e * (-WithZero.log (V a))
    rw [hV, ite_eq_right ha, WithZero.log_exp, neg_neg, Int.mul_ediv_cancel' (hd a)]

theorem w171239 (hφ : 0 < v857391 φ) (w : w877358 k L) : ∃! p : w877358 k K × ℕ, w070328 φ w p.1 p.2 := by
  classical
  obtain ⟨a0, ha0⟩ := w505952 φ hφ w
  have hpos : ∃ n : ℕ, 0 < n ∧ ∃ b : K, w.v121985 (φ b) = n := by
    rcases lt_or_gt_of_ne ha0 with h | h
    · refine ⟨(-(w.v121985 (φ a0))).toNat, by omega, a0⁻¹, ?_⟩
      rw [map_inv₀, w.w926864]
      omega
    · exact ⟨(w.v121985 (φ a0)).toNat, by omega, a0, by omega⟩
  obtain ⟨e, ⟨he, b, hb⟩, w159613⟩ : ∃ e : ℕ, (0 < e ∧ ∃ b : K, w.v121985 (φ b) = e) ∧
      ∀ n : ℕ, n < e → ¬ (0 < n ∧ ∃ b : K, w.v121985 (φ b) = n) :=
    ⟨Nat.find hpos, Nat.find_spec hpos, fun n hn => Nat.find_min hpos hn⟩
  have he0 : (0:ℤ) < e := by exact_mod_cast he
  have w055743 : b ≠ 0 := by
    rintro rfl
    rw [map_zero, w877358.v511322] at hb
    omega
  have hd : ∀ a, (e:ℤ) ∣ w.v121985 (φ a) := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    have hr : w.v121985 (φ (a * b ^ (-(w.v121985 (φ a) / e)))) = w.v121985 (φ a) % e := by
      rw [map_mul, map_zpow₀, w.v232594 ((map_ne_zero φ).2 ha) (zpow_ne_zero _ ((map_ne_zero φ).2 w055743)),
        w.w674486, hb]
      have := Int.emod_def (w.v121985 (φ a)) e
      linear_combination -this
    have h0 : 0 ≤ w.v121985 (φ a) % e := Int.emod_nonneg _ he0.ne'
    have h1 : w.v121985 (φ a) % e < e := Int.emod_lt_of_pos _ he0
    have : w.v121985 (φ a) % e = 0 := by
      by_contra w713276
      exact w159613 (w.v121985 (φ a) % e).toNat (by omega) ⟨by omega, _, by rw [hr]; omega⟩
    exact Int.dvd_of_emod_eq_zero this
  obtain ⟨v, w573381⟩ := w286440 φ w e he b hb hd
  refine ⟨(v, e), w573381, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := w143867 φ w p.1 v p.2 e hp w573381
  exact Prod.ext h1 h2
theorem w321903 {M : Type} [Field M] [Algebra k M] (u : w877358 k M) (x : M) :
    x ∈ w770264 u ↔ x = 0 ∨ 0 ≤ u.v121985 x := by
  rw [Valuation.mem_valuationSubring_iff, ← u.w000389, u.w520643]

theorem w543140 {w : w877358 k L} {v : w877358 k K} {e : ℕ} (h : w070328 φ w v e) (a : K) :
    φ a ∈ w770264 w ↔ a ∈ w770264 v := by
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  rw [w321903, w321903, map_eq_zero, h.2 a, mul_nonneg_iff_of_pos_left he]

def w650735 {w : w877358 k L} {v : w877358 k K} {e : ℕ} (h : w070328 φ w v e) : w770264 v →+* w770264 w :=
  φ.toRingHom.restrict (w770264 v) (w770264 w) fun a ha => (w543140 φ h a).2 ha

theorem w567534 {w : w877358 k L} {v : w877358 k K} {e : ℕ} (h : w070328 φ w v e) :
    IsLocalHom (w650735 φ h) := by
  constructor
  intro a ha
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 ha
  have hb' : φ (a : K) * (b : L) = 1 := congrArg Subtype.val hb
  have ha0 : (a : K) ≠ 0 := by
    intro h0
    rw [h0, map_zero, zero_mul] at hb'
    exact zero_ne_one hb'
  have hinv : (a : K)⁻¹ ∈ w770264 v := by
    rw [← w543140 φ h, map_inv₀, inv_eq_of_mul_eq_one_right hb']
    exact b.2
  exact isUnit_iff_exists_inv.2 ⟨⟨(a : K)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩

theorem w802534 {w : w877358 k L} {v : w877358 k K} {e : ℕ} (h : w070328 φ w v e) :
    ∃ ψ : v949032 v →ₐ[k] v949032 w, ∀ a, ψ (v040221 v a) = v040221 w (φ a) := by
  have := w567534 φ h
  refine ⟨{ IsLocalRing.ResidueField.map (w650735 φ h) with
    commutes' := fun c => ?_ }, fun a => ?_⟩
  · change IsLocalRing.ResidueField.map (w650735 φ h) (IsLocalRing.residue _ _) =
      IsLocalRing.residue _ _
    rw [IsLocalRing.ResidueField.map_residue]
    congr 1
    exact Subtype.ext (φ.commutes c)
  · change IsLocalRing.ResidueField.map (w650735 φ h) (v040221 v a) = v040221 w (φ a)
    by_cases ha : a ∈ w770264 v
    · have hb : φ a ∈ w770264 w := (w543140 φ h a).2 ha
      simp only [v040221, ha, hb, dite_true, IsLocalRing.ResidueField.map_residue]
      rfl
    · have hb : φ a ∉ w770264 w := fun hb => ha ((w543140 φ h a).1 hb)
      simp only [v040221, ha, hb, dite_false, map_zero]
theorem w479997 (v : w877358 k K) (O : ValuationSubring L)
    (h : O.comap φ.toRingHom = w770264 v) (a : K) : O.valuation (φ a) ≤ 1 ↔ v.val a ≤ 1 := by
  rw [ValuationSubring.valuation_le_one_iff, ← Valuation.mem_valuationSubring_iff]
  change φ a ∈ O ↔ a ∈ w770264 v
  rw [← h]
  exact Iff.rfl

theorem w385114 (v : w877358 k K) (O : ValuationSubring L)
    (h : O.comap φ.toRingHom = w770264 v) (a : K) (ha : a ≠ 0) : O.valuation (φ a) = 1 ↔ v.val a = 1 := by
  have h1 := w479997 φ v O h a
  have h2 := w479997 φ v O h a⁻¹
  simp only [map_inv₀] at h2
  have hu : O.valuation (φ a) ≠ 0 := by simp [ha]
  have w573381 : v.val a ≠ 0 := by simp [ha]
  constructor
  · intro e
    rw [e] at h1 h2
    exact le_antisymm (h1.1 le_rfl) ((inv_le_one₀ (zero_lt_iff.2 w573381)).1 (h2.1 (by simp)))
  · intro e
    rw [e] at h1 h2
    exact le_antisymm (h1.2 le_rfl) ((inv_le_one₀ (zero_lt_iff.2 hu)).1 (h2.2 (by simp)))

theorem w501658 (hφ : 0 < v857391 φ) (O : ValuationSubring L) (x : L)
    (hx : x ≠ 0) : ∃ m, 0 < m ∧ m ≤ v857391 φ ∧ ∃ a : K, a ≠ 0 ∧ O.valuation (x ^ m) = O.valuation (φ a) := by
  classical
  by_contra w713276
  simp only [not_exists, not_and] at w713276
  have hfin : Module.Finite φ.fieldRange L := Module.finite_of_finrank_pos hφ
  have key : ∀ (i j : ℕ) (c d : φ.fieldRange), i < j → j ≤ v857391 φ → c ≠ 0 → d ≠ 0 →
      O.valuation ((c : L) * x ^ i) ≠ O.valuation ((d : L) * x ^ j) := by
    intro i j c d hij hj hc hd e
    obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.1 (c / d).2
    have hxi : O.valuation (x ^ i) ≠ 0 := by simp [hx]
    have hdj : (d : L) * x ^ j = ((d : L) * x ^ (j - i)) * x ^ i := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hij.le]
    rw [hdj, map_mul, map_mul O.valuation ((d : L) * _)] at e
    have e2 := mul_right_cancel₀ hxi e
    rw [map_mul] at e2
    have w672845 : O.valuation (d : L) ≠ 0 := by simpa using hd
    refine w713276 (j - i) (by omega) (by omega) a ?_ ?_
    · rintro rfl
      simp only [map_zero, IntermediateField.coe_div] at ha
      exact div_ne_zero (by simpa using hc) (by simpa using hd) ha.symm
    · rw [ha]
      push_cast
      rw [map_div₀, e2]
      exact (mul_div_cancel_left₀ _ w672845).symm
  have hli : LinearIndependent φ.fieldRange (fun i : Fin (v857391 φ + 1) => x ^ (i : ℕ)) := by
    rw [linearIndependent_iff']
    intro s g hg i0 w802658
    by_contra w934268
    have w387345 : ∀ (c : φ.fieldRange) (y : L), c • y = (c : L) * y := fun c y => rfl
    simp only [w387345] at hg
    have hs' : (s.filter fun i => g i ≠ 0).Nonempty := ⟨i0, by simp [w802658, w934268]⟩
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image _ (fun i => O.valuation ((g i : L) * x ^ (i : ℕ))) hs'
    have hsum : ∑ i ∈ s.filter (fun i => g i ≠ 0), (g i : L) * x ^ (i : ℕ) = 0 := by
      rw [Finset.sum_filter_of_ne]
      · exact hg
      · intro i _ w183632 hgi
        apply w183632
        simp [hgi]
    have w107972 := Valuation.map_sum_eq_of_lt O.valuation hj (f := fun i => (g i : L) * x ^ (i : ℕ)) (by
      intro i hi
      simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_filter] at hi
      have hj' := (Finset.mem_filter.1 hj).2
      refine lt_of_le_of_ne (hmax i (Finset.mem_filter.2 hi.1)) ?_
      have hij : (i : ℕ) ≠ (j : ℕ) := fun e => hi.2 (Fin.ext e)
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact key i j (g i) (g j) hlt (by omega) hi.1.2 hj'
      · exact (key j i (g j) (g i) hlt (by omega) hj' hi.1.2).symm)
    rw [hsum, map_zero] at w107972
    have hj' := (Finset.mem_filter.1 hj).2
    have : (g j : L) * x ^ (j : ℕ) ≠ 0 := mul_ne_zero (by simpa using hj') (pow_ne_zero _ hx)
    exact this ((Valuation.zero_iff _).1 w107972.symm)
  have hc := hli.fintype_card_le_finrank
  simp only [Fintype.card_fin] at hc
  unfold v857391 at hφ
  have : Module.finrank φ.fieldRange L = v857391 φ := rfl
  omega

theorem w020873 (hφ : 0 < v857391 φ) (v : w877358 k K) (O : ValuationSubring L)
    (h : O.comap φ.toRingHom = w770264 v) : ∃ w : w877358 k L, w770264 w = O := by
  classical
  have w313712 := w385114 φ v O h
  let ψ : Kˣ →* (O.ValueGroup)ˣ :=
    Units.map (O.valuation.toMonoidWithZeroHom.toMonoidHom.comp φ.toRingHom.toMonoidHom)
  let χ : Kˣ →* (WithZero (Multiplicative ℤ))ˣ := Units.map v.val.toMonoidWithZeroHom.toMonoidHom
  have hψ : ∀ a : Kˣ, ((ψ a : (O.ValueGroup)ˣ) : O.ValueGroup) = O.valuation (φ a) := fun a => rfl
  have hχ : ∀ a : Kˣ, ((χ a : (WithZero (Multiplicative ℤ))ˣ) : WithZero (Multiplicative ℤ)) = v.val a :=
    fun a => rfl
  have w441061 : ψ.ker = χ.ker := by
    ext a
    rw [MonoidHom.mem_ker, MonoidHom.mem_ker, Units.ext_iff, Units.ext_iff, hψ, hχ, Units.val_one,
      Units.val_one]
    exact w313712 a a.ne_zero
  let θ : ψ.range →* (WithZero (Multiplicative ℤ))ˣ := (QuotientGroup.kerLift χ).comp
    ((QuotientGroup.quotientMulEquivOfEq w441061).toMonoidHom.comp
      (QuotientGroup.quotientKerEquivRange ψ).symm.toMonoidHom)
  have hθ : Function.Injective θ := by
    simp only [θ, MonoidHom.coe_comp]
    exact (QuotientGroup.kerLift_injective χ).comp ((MulEquiv.injective _).comp (MulEquiv.injective _))
  have w462571 : ∀ γ : (O.ValueGroup)ˣ, γ ^ (v857391 φ).factorial ∈ ψ.range := by
    intro γ
    obtain ⟨x, hx⟩ := ValuationSubring.valuation_surjective O (γ : O.ValueGroup)
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact (Units.ne_zero γ) (by rw [← hx, map_zero])
    obtain ⟨m, hm0, hmn, a, ha0, hxa⟩ := w501658 φ hφ O x hx0
    have w418518 : γ ^ m = ψ (Units.mk0 a ha0) := by
      ext
      rw [Units.val_pow_eq_pow_val, hψ, Units.val_mk0, ← hx, ← map_pow, hxa]
    obtain ⟨q, hq⟩ := Nat.dvd_factorial hm0 hmn
    rw [hq, pow_mul, w418518]
    exact Subgroup.pow_mem ψ.range (MonoidHom.mem_range.2 ⟨_, rfl⟩) q
  let P : (O.ValueGroup)ˣ →* ψ.range := (powMonoidHom (v857391 φ).factorial).codRestrict ψ.range w462571
  have hP : Function.Injective P := by
    intro γ δ e
    have e' : γ ^ (v857391 φ).factorial = δ ^ (v857391 φ).factorial := congrArg Subtype.val e
    exact pow_left_injective (Nat.factorial_ne_zero _) e'
  have : IsCyclic (O.ValueGroup)ˣ := isCyclic_of_injective (θ.comp P) (hθ.comp hP)
  have hunif : v.val v.w405995 ≠ 1 := by simp [v.w275531]
  have hπ : ψ (Units.mk0 v.w405995 v.w366030) ≠ 1 := by
    intro e
    apply hunif
    refine (w313712 _ v.w366030).1 ?_
    have e' := congrArg Units.val e
    rwa [hψ, Units.val_mk0, Units.val_one] at e'
  have : Nontrivial (MonoidWithZeroHom.valueGroup (MonoidWithZeroHom.ofClass O.valuation)) :=
    ⟨⟨⟨ψ (Units.mk0 v.w405995 v.w366030),
      MonoidWithZeroHom.mem_valueGroup _ ⟨φ v.w405995, rfl⟩⟩, 1, fun e => hπ (congrArg Subtype.val e)⟩⟩
  have : O.valuation.IsRankOneDiscrete := Valuation.IsRankOneDiscrete.mk' _
  have hE := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt_strictMono O.valuation
  let E := Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt O.valuation
  let w454046 : Valuation L (WithZero (Multiplicative ℤ)) :=
    O.valuation.restrict.map (MonoidWithZeroHom.ofClass E) hE.monotone
  have hwv : ∀ x, w454046 x = E (O.valuation.restrict x) := fun x => rfl
  have hmono : ∀ x y : L, w454046 x ≤ w454046 y ↔ O.valuation x ≤ O.valuation y := by
    intro x y
    rw [hwv, hwv, hE.le_iff_le, ← MonoidWithZeroHom.ValueGroup₀.embedding_strictMono.le_iff_le,
      Valuation.restrict_def, Valuation.restrict_def, MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀,
      MonoidWithZeroHom.ValueGroup₀.embedding_restrict₀]
    rfl
  refine ⟨⟨w454046, ?_, ?_⟩, ?_⟩
  · intro z
    obtain ⟨g, rfl⟩ := E.surjective z
    obtain ⟨x, hx⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
      (f := MonoidWithZeroHom.ofClass O.valuation) g
    exact ⟨x, by rw [hwv, Valuation.restrict_def, hx]; rfl⟩
  · intro c hc
    have hc' : algebraMap k K c ≠ 0 := by simpa using hc
    have h1 : O.valuation (algebraMap k L c) = 1 := by
      rw [← φ.commutes c]
      exact (w313712 _ hc').2 (v.const c hc)
    rw [hwv, Valuation.restrict_def,
      (MonoidWithZeroHom.ValueGroup₀.restrict₀_eq_one_iff (f := MonoidWithZeroHom.ofClass O.valuation)).2 h1,
      map_one]
  · ext x
    change w454046 x ≤ 1 ↔ x ∈ O
    rw [← map_one w454046, hmono, map_one, ValuationSubring.valuation_le_one_iff]
open WithZero in
theorem w748488 {F : Type} [Field F] (v₁ v₂ : Valuation F ℤᵐ⁰) (h₁ : Function.Surjective v₁)
    (h₂ : Function.Surjective v₂) (h : v₁.valuationSubring = v₂.valuationSubring) : v₁ = v₂ := by
  have he : v₁.IsEquiv v₂ := (Valuation.isEquiv_iff_valuationSubring v₁ v₂).2 h
  obtain ⟨π₁, hπ₁⟩ := h₁ (exp 1)
  obtain ⟨π₂, hπ₂⟩ := h₂ (exp 1)
  have one_lt : (1 : ℤᵐ⁰) < exp 1 := by rw [← exp_zero, exp_lt_exp]; norm_num
  have key : v₂ π₁ = exp 1 := by
    have a1 : 1 < v₂ π₁ := by
      have : v₁ 1 < v₁ π₁ := by rw [map_one, hπ₁]; exact one_lt
      simpa using (he.lt_iff_lt).1 this
    have a2 : 1 < v₁ π₂ := by
      have : v₂ 1 < v₂ π₂ := by rw [map_one, hπ₂]; exact one_lt
      simpa using (he.lt_iff_lt).2 this
    have hne2 : v₁ π₂ ≠ 0 := ne_of_gt (lt_trans zero_lt_one a2)
    have a3 : v₁ π₁ ≤ v₁ π₂ := by
      rw [hπ₁, ← exp_log hne2, exp_le_exp]
      rw [← exp_log hne2, ← exp_zero, exp_lt_exp] at a2
      omega
    have w560602 : v₂ π₁ ≤ v₂ π₂ := (he.le_iff_le).1 a3
    rw [hπ₂] at w560602
    have w713276 : v₂ π₁ ≠ 0 := ne_of_gt (lt_trans zero_lt_one a1)
    rw [← exp_log w713276] at a1 w560602 ⊢
    rw [← exp_zero, exp_lt_exp] at a1
    rw [exp_le_exp] at w560602
    congr 1
    omega
  have w452736 : π₁ ≠ 0 := by
    rintro rfl
    simp at hπ₁
    exact exp_ne_zero hπ₁.symm
  ext x
  by_cases hx : x = 0
  · simp [hx]
  have w713276 : v₁ x ≠ 0 := by simpa using hx
  set n := log (v₁ x) with hn
  have hy : v₁ (x * (π₁ ^ n)⁻¹) = v₁ 1 := by
    rw [map_mul, map_inv₀, map_zpow₀, hπ₁, map_one, ← exp_zsmul, ← exp_log w713276, ← hn]
    simp [← exp_neg, ← exp_add]
  have hy2 : v₂ (x * (π₁ ^ n)⁻¹) = v₂ 1 :=
    le_antisymm ((he.le_iff_le).1 hy.le) ((he.le_iff_le).1 hy.ge)
  rw [map_mul, map_inv₀, map_zpow₀, key, map_one] at hy2
  have hz : (exp 1 : ℤᵐ⁰) ^ n ≠ 0 := by simp
  rw [← exp_log w713276, ← hn]
  rw [mul_inv_eq_one₀ hz] at hy2
  rw [hy2, ← exp_zsmul]
  simp

open WithZero in
theorem w820517 (v : w877358 k K) (a : w770264 v) : IsUnit a ↔ v.val (a : K) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hu : ((u : w770264 v) : K) * (((u⁻¹ : (w770264 v)ˣ) : w770264 v) : K) = 1 := by
      rw [← MulMemClass.coe_mul, u.mul_inv]
      rfl
    have ha : v.val ((u : w770264 v) : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 (u : w770264 v).2
    have hb : v.val (((u⁻¹ : (w770264 v)ˣ) : w770264 v) : K) ≤ 1 :=
      (Valuation.mem_valuationSubring_iff _ _).1 ((u⁻¹ : (w770264 v)ˣ) : w770264 v).2
    have h1 := congrArg v.val hu
    rw [map_mul, map_one] at h1
    refine le_antisymm ha ?_
    calc (1 : ℤᵐ⁰) = _ := h1.symm
      _ ≤ v.val ((u : w770264 v) : K) * 1 := by gcongr
      _ = _ := mul_one _
  · intro h
    have ha0 : (a : K) ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h
      exact zero_ne_one h
    let b : w770264 v := ⟨(a : K)⁻¹, by rw [Valuation.mem_valuationSubring_iff, map_inv₀, h, inv_one]⟩
    exact IsUnit.of_mul_eq_one (b := b) (Subtype.ext (by simp [b, mul_inv_cancel₀ ha0]))

open WithZero in
theorem w261507 (v : w877358 k K) : IsDiscreteValuationRing (w770264 v) := by
  obtain ⟨π, hπ⟩ := v.surj (exp (-1))
  have w422071 : π ∈ w770264 v := by
    rw [Valuation.mem_valuationSubring_iff, hπ, ← exp_zero, exp_le_exp]
    norm_num
  have w452736 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact exp_ne_zero hπ.symm
  have w472461 : v.v121985 π = 1 := by simp [w877358.v121985, hπ]
  apply IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
  refine ⟨⟨π, w422071⟩, ?_, ?_⟩
  · refine ⟨fun hu => ?_, fun {a b} hab => ?_⟩
    · rw [w820517] at hu
      simp only at hu
      rw [hu, ← exp_zero] at hπ
      have := exp_injective hπ
      norm_num at this
    · rw [w820517, w820517]
      have h1 : v.val (a : K) * v.val (b : K) = exp (-1) := by
        rw [← map_mul, ← MulMemClass.coe_mul, ← hab]
        exact hπ
      have ha : v.val (a : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 a.2
      have hb : v.val (b : K) ≤ 1 := (Valuation.mem_valuationSubring_iff _ _).1 b.2
      have ha0 : v.val (a : K) ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h1
        exact exp_ne_zero h1.symm
      have w055743 : v.val (b : K) ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at h1
        exact exp_ne_zero h1.symm
      rw [← exp_log ha0, ← exp_log w055743, ← exp_add] at h1
      have h2 := exp_injective h1
      rw [← exp_log ha0, ← exp_zero, exp_le_exp] at ha
      rw [← exp_log w055743, ← exp_zero, exp_le_exp] at hb
      rw [← exp_log ha0, ← exp_log w055743, ← exp_zero]
      by_cases hA : log (v.val (a : K)) = 0
      · left
        rw [hA]
      · right
        congr 1
        omega
  · intro x hx
    have hx0 : (x : K) ≠ 0 := fun h => hx (Subtype.ext h)
    have hxo : 0 ≤ v.v121985 (x : K) := by
      rw [← v.v364476 hx0, v.w000389]
      exact (Valuation.mem_valuationSubring_iff _ _).1 x.2
    refine ⟨(v.v121985 (x : K)).toNat, ?_⟩
    have hpn : π ^ (v.v121985 (x : K)).toNat ≠ 0 := pow_ne_zero _ w452736
    have w107972 : v.val ((x : K) / π ^ (v.v121985 (x : K)).toNat) = 1 := by
      have hq : (x : K) / π ^ (v.v121985 (x : K)).toNat ≠ 0 := div_ne_zero hx0 hpn
      rw [v.v994837 hq, v.w620740 hx0 hpn, w877358.v182947, w472461, Int.toNat_of_nonneg hxo]
      simp
    let q : w770264 v := ⟨(x : K) / π ^ (v.v121985 (x : K)).toNat, by
      rw [Valuation.mem_valuationSubring_iff, w107972]⟩
    have hq : IsUnit q := (w820517 v q).2 w107972
    refine ⟨hq.unit, Subtype.ext ?_⟩
    simp [q, mul_div_cancel₀ _ hpn]

theorem w521298 (v : w877358 k K) : IsLocalRing.maximalIdeal (w770264 v) ≠ ⊥ := by
  have := w261507 v
  exact IsDiscreteValuationRing.not_a_field _

theorem w926566 (v : w877358 k K) [IsDedekindDomain (w770264 v)]
    (p : IsDedekindDomain.HeightOneSpectrum (w770264 v)) : p.valuation K = v.val := by
  refine w748488 _ _ (p.valuation_surjective K) v.surj ?_
  rw [← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring]
  symm
  refine ValuationSubring.eq_of_le_of_ne_top (w770264 v) ?_ ?_
  · intro x hx
    rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring,
      Valuation.mem_valuationSubring_iff]
    have : x = algebraMap (w770264 v) K ⟨x, hx⟩ := rfl
    rw [this, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact p.intValuation_le_one _
  · rw [IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring, ne_eq,
      Valuation.valuationSubring_eq_top_iff, not_not]
    infer_instance

theorem w689151 [Algebra K L] [IsScalarTower k K L] (v : w877358 k K)
    (w : w877358 k L) (e : ℕ) (h : w070328 (IsScalarTower.toAlgHom k K L) w v e) (a : K) :
    (v.val a ≤ 1 ↔ w.val (algebraMap K L a) ≤ 1) ∧ (v.val a < 1 ↔ w.val (algebraMap K L a) < 1) := by
  obtain ⟨he, w472461⟩ := h
  have h1 : w.v121985 (algebraMap K L a) = e * v.v121985 a := by simpa using w472461 a
  have h0 : algebraMap K L a = 0 ↔ a = 0 := map_eq_zero_iff _ (algebraMap K L).injective
  have w022898 : (0:ℤ) < e := by exact_mod_cast he
  constructor
  · rw [← v.w000389, ← w.w000389, v.w520643, w.w520643, h1, h0]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by nlinarith)
    · rintro (h | h)
      · exact Or.inl h
      · right; by_contra hc; push Not at hc; nlinarith
  · rw [← v.w263539, ← w.w263539, v.w520643, w.w520643, h1, h0]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (by nlinarith)
    · rintro (h | h)
      · exact Or.inl h
      · right; by_contra hc; push Not at hc; nlinarith

theorem w151543 [Algebra K L] [IsScalarTower k K L] (v : w877358 k K)
    {S : Type} [CommRing S] [IsDedekindDomain S] [Algebra S L] [IsFractionRing S L]
    [Algebra (w770264 v) S] [Algebra (w770264 v) L] [IsScalarTower (w770264 v) K L] [IsScalarTower (w770264 v) S L]
    [IsIntegralClosure S (w770264 v) L] (P : IsDedekindDomain.HeightOneSpectrum S) :
    ∃ w : w877358 k L, w.val = P.valuation L := by
  refine ⟨⟨P.valuation L, P.valuation_surjective L, fun c hc => ?_⟩, rfl⟩
  have key : ∀ c : k, ∃ s : S, algebraMap S L s = algebraMap k L c := by
    intro c
    refine ⟨algebraMap (w770264 v) S ⟨algebraMap k K c, w509576 v c⟩, ?_⟩
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (w770264 v) K L,
      IsScalarTower.algebraMap_apply k K L]
    rfl
  obtain ⟨s, hs⟩ := key c
  obtain ⟨t, ht⟩ := key c⁻¹
  have h1 : P.valuation L (algebraMap k L c) ≤ 1 := hs ▸ P.valuation_le_one (K := L) s
  have h2 : P.valuation L (algebraMap k L c⁻¹) ≤ 1 := ht ▸ P.valuation_le_one (K := L) t
  have h3 : P.valuation L (algebraMap k L c) * P.valuation L (algebraMap k L c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  have h4 := mul_le_of_le_one_right' (a := P.valuation L (algebraMap k L c)) h2
  rwa [h3] at h4

theorem w447767 [Algebra K L] [IsScalarTower k K L] (v : w877358 k K)
    {S : Type} [CommRing S] [IsDedekindDomain S] [Algebra S L] [IsFractionRing S L]
    [Algebra (w770264 v) S] [Algebra (w770264 v) L] [IsScalarTower (w770264 v) K L] [IsScalarTower (w770264 v) S L]
    [IsIntegralClosure S (w770264 v) L] (w : w877358 k L) (e : ℕ) (h : w070328 (IsScalarTower.toAlgHom k K L) w v e) :
    ∃ P : IsDedekindDomain.HeightOneSpectrum S, w.val = P.valuation L ∧
      P.asIdeal.LiesOver (IsLocalRing.maximalIdeal (w770264 v)) := by
  have w573381 := w689151 v w e h
  have hequiv : ∀ x : L, w.val x < 1 ↔ (w770264 w).valuation x < 1 := fun x =>
    Valuation.isEquiv_iff_val_lt_one.mp (Valuation.isEquiv_valuation_valuationSubring w.val)
  have w591314 : ∀ x : K, v.val x < 1 ↔ (w770264 v).valuation x < 1 := fun x =>
    Valuation.isEquiv_iff_val_lt_one.mp (Valuation.isEquiv_valuation_valuationSubring v.val)
  have w903114 : ∀ r : w770264 v, algebraMap S L (algebraMap (w770264 v) S r) = algebraMap K L (r : K) := by
    intro r
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (w770264 v) K L]
    rfl
  have hR : ∀ r : w770264 v, algebraMap (w770264 v) L r ∈ w770264 w := by
    intro r
    rw [IsScalarTower.algebraMap_apply (w770264 v) K L]
    exact (w573381 (r : K)).1.1 r.2
  let w425015 : w770264 v →+* w770264 w := (algebraMap (w770264 v) L).codRestrict (w770264 w) hR
  have hS : ∀ s : S, algebraMap S L s ∈ w770264 w := by
    intro s
    have hi : IsIntegral (w770264 v) s := IsIntegralClosure.isIntegral (w770264 v) L s
    have w264240 : IsIntegral (w770264 w) (algebraMap S L s) :=
      IsIntegral.map_of_comp_eq w425015 (algebraMap S L)
        (RingHom.ext fun r => IsScalarTower.algebraMap_apply (w770264 v) S L r) hi
    obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp w264240
    exact hy ▸ y.2
  let σ : S →+* w770264 w := (algebraMap S L).codRestrict (w770264 w) hS
  let P0 : Ideal S := (IsLocalRing.maximalIdeal (w770264 w)).comap σ
  have hmem : ∀ s, s ∈ P0 ↔ w.val (algebraMap S L s) < 1 := fun s => by
    rw [Ideal.mem_comap, ValuationSubring.valuation_lt_one_iff, hequiv]
    rfl
  have hprime : P0.IsPrime := Ideal.comap_isPrime σ _
  have w213936 : v.val v.w405995 ≤ 1 := v.w000389.1 (v.w520643.2 (Or.inr (by simp)))
  have w381906 : v.val v.w405995 < 1 := v.w263539.1 (v.w520643.2 (Or.inr (by simp)))
  have w713276 : P0 ≠ ⊥ := by
    intro hbot
    have hm : algebraMap (w770264 v) S ⟨v.w405995, w213936⟩ ∈ P0 := by
      rw [hmem, w903114]
      exact (w573381 v.w405995).2.1 w381906
    rw [hbot, Ideal.mem_bot] at hm
    have := congrArg (algebraMap S L) hm
    rw [w903114, map_zero, map_eq_zero_iff _ (algebraMap K L).injective] at this
    exact v.w366030 this
  let P : IsDedekindDomain.HeightOneSpectrum S := ⟨P0, hprime, w713276⟩
  have w953168 : P.asIdeal.LiesOver (IsLocalRing.maximalIdeal (w770264 v)) := by
    constructor
    ext r
    show r ∈ IsLocalRing.maximalIdeal (w770264 v) ↔ algebraMap (w770264 v) S r ∈ P0
    rw [hmem, w903114, ValuationSubring.valuation_lt_one_iff, ← w591314]
    exact (w573381 (r : K)).2
  refine ⟨P, ?_, w953168⟩
  have hle : IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime L P ≤ w770264 w := by
    rintro x ⟨a, s, hs, rfl⟩
    have ha : w.val (algebraMap S L a) ≤ 1 := hS a
    have hs1 : w.val (algebraMap S L s) = 1 := by
      refine le_antisymm (hS s) ?_
      by_contra hc
      push Not at hc
      exact hs ((hmem s).2 hc)
    show w.val _ ≤ 1
    simp only [map_mul, map_inv₀]
    rw [hs1, inv_one, mul_one]
    exact ha
  have hne_top : w770264 w ≠ ⊤ := by
    intro htop
    have hx : w.w405995⁻¹ ∈ w770264 w := htop ▸ ValuationSubring.mem_top _
    have h1 : w.w961495 w.w405995⁻¹ 0 := w.w000389.2 hx
    rcases w.w520643.1 h1 with h2 | h2
    · exact inv_ne_zero w.w366030 h2
    · simp at h2
  have heq := ValuationSubring.eq_of_le_of_ne_top _ hle hne_top
  apply w748488 w.val (P.valuation L) w.surj (P.valuation_surjective L)
  rw [← IsDedekindDomain.HeightOneSpectrum.valuationSubringAtPrime_eq_valuationSubring, heq]

theorem w688545 [Algebra K L] [IsScalarTower k K L] (v : w877358 k K)
    [IsDedekindDomain (w770264 v)]
    {S : Type} [CommRing S] [IsDedekindDomain S] [Algebra S L] [IsFractionRing S L]
    [Algebra (w770264 v) S] [Algebra (w770264 v) L] [IsScalarTower (w770264 v) K L] [IsScalarTower (w770264 v) S L]
    [Module.IsTorsionFree (w770264 v) S]
    (P : IsDedekindDomain.HeightOneSpectrum S) [P.asIdeal.LiesOver (IsLocalRing.maximalIdeal (w770264 v))]
    (w : w877358 k L) (hw : w.val = P.valuation L) :
    w070328 (IsScalarTower.toAlgHom k K L) w v ((IsLocalRing.maximalIdeal (w770264 v)).ramificationIdx' P.asIdeal) := by
  have hp := w521298 v
  let p : IsDedekindDomain.HeightOneSpectrum (w770264 v) := ⟨IsLocalRing.maximalIdeal (w770264 v), inferInstance, hp⟩
  have : P.asIdeal.LiesOver p.asIdeal := inferInstance
  refine ⟨Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver P.asIdeal p.ne_bot), fun a => ?_⟩
  have key := IsDedekindDomain.HeightOneSpectrum.valuation_liesOver L p P a
  rw [w926566 v p] at key
  simp only [w877358.v121985, IsScalarTower.coe_toAlgHom', hw, ← key, WithZero.log_pow]
  push_cast
  ring

theorem w754989 [Algebra K L] [IsScalarTower k K L] (v : w877358 k K)
    {S : Type} [CommRing S] [IsDedekindDomain S] [Algebra S L] [IsFractionRing S L]
    [Algebra (w770264 v) S] [Algebra (w770264 v) L] [IsScalarTower (w770264 v) K L] [IsScalarTower (w770264 v) S L]
    [IsIntegralClosure S (w770264 v) L]
    (P : IsDedekindDomain.HeightOneSpectrum S) [P.asIdeal.LiesOver (IsLocalRing.maximalIdeal (w770264 v))]
    (w : w877358 k L) (hw : w.val = P.valuation L) (ψ : v949032 v →ₐ[k] v949032 w)
    (hψ : ∀ a, ψ (v040221 v a) = v040221 w (algebraMap K L a)) :
    v857391 ψ = (IsLocalRing.maximalIdeal (w770264 v)).inertiaDeg' P.asIdeal := by
  classical
  have : P.asIdeal.IsMaximal := P.isMaximal
  let _ : Field (S ⧸ P.asIdeal) := Ideal.Quotient.field _
  have hmem : ∀ x : S, algebraMap S L x ∈ w770264 w := by
    intro x
    show w.val (algebraMap S L x) ≤ 1
    rw [hw]; exact P.valuation_le_one x
  have hmax : ∀ y : w770264 w, y ∈ IsLocalRing.maximalIdeal (w770264 w) ↔ w.val (y : L) < 1 := by
    intro y
    rw [ValuationSubring.valuation_lt_one_iff]
    exact ((Valuation.isEquiv_valuation_valuationSubring w.val).lt_one_iff_lt_one).symm
  let g : S →+* w770264 w := (algebraMap S L).codRestrict (w770264 w) hmem
  let w085608 : S →+* v949032 w := (IsLocalRing.residue (w770264 w)).comp g
  have w029106 : ∀ a ∈ P.asIdeal, w085608 a = 0 := by
    intro a ha
    show IsLocalRing.residue (w770264 w) (g a) = 0
    rw [IsLocalRing.residue_eq_zero_iff, hmax]
    show w.val (algebraMap S L a) < 1
    rw [hw]; exact (P.valuation_lt_one_iff_mem a).2 ha
  let w271445 : S ⧸ P.asIdeal →+* v949032 w := Ideal.Quotient.lift P.asIdeal w085608 w029106
  have hj0 : Function.Bijective w271445 := by
    refine ⟨w271445.injective, ?_⟩
    intro z
    obtain ⟨y, rfl⟩ := IsLocalRing.residue_surjective z
    have hy : P.valuation L (y : L) ≤ 1 := by rw [← hw]; exact y.2
    obtain ⟨n, d, hnd⟩ := P.exists_primeCompl_mul_eq_of_integer (y : L) hy
    have hd : w085608 d ≠ 0 := by
      intro h0
      have h1 : g d ∈ IsLocalRing.maximalIdeal (w770264 w) := (IsLocalRing.residue_eq_zero_iff _).1 h0
      rw [hmax] at h1
      change w.val (algebraMap S L d) < 1 at h1
      rw [hw, P.valuation_lt_one_iff_mem] at h1
      exact d.2 h1
    refine ⟨Ideal.Quotient.mk _ n * (Ideal.Quotient.mk _ (d : S))⁻¹, ?_⟩
    rw [map_mul, map_inv₀]
    show w085608 n * (w085608 d)⁻¹ = _
    rw [mul_inv_eq_iff_eq_mul₀ hd]
    show IsLocalRing.residue (w770264 w) (g n) = IsLocalRing.residue (w770264 w) y * IsLocalRing.residue (w770264 w) (g d)
    rw [← map_mul]
    congr 1
    apply Subtype.ext
    simp [g, hnd]
  let j : S ⧸ P.asIdeal ≃+* v949032 w := RingEquiv.ofBijective w271445 hj0
  let i0 : v949032 v →+* ψ.fieldRange := ψ.toRingHom.codRestrict ψ.fieldRange (fun x => ⟨x, rfl⟩)
  have w802658 : Function.Bijective i0 := by
    refine ⟨i0.injective, ?_⟩
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  let i : (w770264 v ⧸ IsLocalRing.maximalIdeal (w770264 v)) ≃+* ψ.fieldRange := RingEquiv.ofBijective i0 w802658
  have hc : (algebraMap ψ.fieldRange (v949032 w)).comp i.toRingHom =
      j.toRingHom.comp (algebraMap (w770264 v ⧸ IsLocalRing.maximalIdeal (w770264 v)) (S ⧸ P.asIdeal)) := by
    ext r
    have hr : v040221 v (r : K) = Ideal.Quotient.mk (IsLocalRing.maximalIdeal (w770264 v)) r := by
      rw [v040221, dif_pos r.2]; rfl
    show ψ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (w770264 v)) r) = w271445 (algebraMap _ _ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (w770264 v)) r))
    have hl : ψ (Ideal.Quotient.mk (IsLocalRing.maximalIdeal (w770264 v)) r) = v040221 w (algebraMap K L r) := by
      rw [← hr, hψ]
    rw [hl, Ideal.Quotient.algebraMap_mk_of_liesOver]
    show v040221 w (algebraMap K L r) = IsLocalRing.residue (w770264 w) (g (algebraMap (w770264 v) S r))
    have w455385 : algebraMap K L r ∈ w770264 w := by
      have : algebraMap K L r = algebraMap S L (algebraMap (w770264 v) S r) := by
        rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (w770264 v) K L]; rfl
      rw [this]; exact hmem _
    rw [v040221, dif_pos w455385]
    congr 1
    apply Subtype.ext
    show algebraMap K L r = algebraMap S L (algebraMap (w770264 v) S r)
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (w770264 v) K L]; rfl
  rw [Ideal.inertiaDeg'_algebraMap, v857391]
  exact (Algebra.finrank_eq_of_equiv_equiv i j hc).symm

theorem w160785 [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (v : w877358 k K) :
    ∃ (s : Finset (w877358 k L)) (e f : w877358 k L → ℕ),
      (∀ w e', w070328 (IsScalarTower.toAlgHom k K L) w v e' ↔ w ∈ s ∧ e' = e w) ∧
      (∀ w ∈ s, ∀ ψ : v949032 v →ₐ[k] v949032 w, (∀ a, ψ (v040221 v a) = v040221 w (algebraMap K L a)) → v857391 ψ = f w) ∧
      (∀ w ∈ s, 0 < f w) ∧ ∑ w ∈ s, e w * f w = Module.finrank K L := by
  classical
  haveI := w261507 v
  letI : Algebra (w770264 v) L := ((algebraMap K L).comp (algebraMap (w770264 v) K)).toAlgebra
  haveI : IsScalarTower (w770264 v) K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : Module.IsTorsionFree (w770264 v) L := Module.isTorsionFree_iff_algebraMap_injective.mpr
    ((algebraMap K L).injective.comp (IsFractionRing.injective (w770264 v) K))
  haveI : IsDedekindDomain (integralClosure (w770264 v) L) := integralClosure.isDedekindDomain (w770264 v) K L
  haveI : IsFractionRing (integralClosure (w770264 v) L) L :=
    IsIntegralClosure.isFractionRing_of_finite_extension (w770264 v) K L (integralClosure (w770264 v) L)
  haveI : Module.Finite (w770264 v) (integralClosure (w770264 v) L) :=
    IsIntegralClosure.finite (w770264 v) K L (integralClosure (w770264 v) L)
  haveI : Module.IsTorsionFree (w770264 v) (integralClosure (w770264 v) L) :=
    IsIntegralClosure.isTorsionFree (w770264 v) L
  have hp0 := w521298 v
  have hsum := Ideal.sum_ramification_inertia (integralClosure (w770264 v) L) K L hp0
  set p := IsLocalRing.maximalIdeal (w770264 v) with w218842
  set T := IsDedekindDomain.primesOverFinset p (integralClosure (w770264 v) L) with hT
  have w467158 : ∀ P, P ∈ T ↔ P.IsPrime ∧ P.LiesOver p := fun P => by
    rw [hT, IsDedekindDomain.mem_primesOverFinset_iff hp0]
    exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩
  choose W hW using fun (P : IsDedekindDomain.HeightOneSpectrum (integralClosure (w770264 v) L)) =>
    w151543 (k := k) (L := L) v P
  have w996341 : Function.Injective W := fun P Q h => by
    apply IsDedekindDomain.HeightOneSpectrum.valuation_injective (K := L)
    rw [← hW P, ← hW Q, h]
  let H : T → IsDedekindDomain.HeightOneSpectrum (integralClosure (w770264 v) L) := fun P =>
    ⟨P.1, ((w467158 P.1).1 P.2).1, by
      haveI := ((w467158 P.1).1 P.2).2
      exact Ideal.ne_bot_of_liesOver_of_ne_bot hp0 P.1⟩
  have w099530 : Function.Injective H := fun P Q h => Subtype.ext (congrArg (·.asIdeal) h)
  let w353565 : w877358 k L → Ideal (integralClosure (w770264 v) L) := fun w =>
    if h : ∃ P, W P = w then h.choose.asIdeal else ⊥
  have w106157 : ∀ P, w353565 (W P) = P.asIdeal := fun P => by
    have h : ∃ Q, W Q = W P := ⟨P, rfl⟩
    simp only [w353565, dif_pos h]
    rw [w996341 h.choose_spec]
  refine ⟨T.attach.image (fun P => W (H P)), fun w => p.ramificationIdx' (w353565 w),
    fun w => p.inertiaDeg' (w353565 w), ?_, ?_, ?_, ?_⟩
  · intro w e'
    constructor
    · intro h
      obtain ⟨P, hP, hlo⟩ := w447767 v (S := integralClosure (w770264 v) L) w e' h
      have hwP : w = W P := w877358.ext (by rw [hP, hW P])
      subst hwP
      have w790002 : P.asIdeal ∈ T := (w467158 _).2 ⟨P.isPrime, hlo⟩
      refine ⟨Finset.mem_image.2 ⟨⟨P.asIdeal, w790002⟩, Finset.mem_attach _ _, ?_⟩, ?_⟩
      · congr 1
      · have hl := w688545 v P (W P) (hW P)
        have h1 := h.2 v.w405995
        have h2 := hl.2 v.w405995
        beta_reduce
        rw [w106157 P]
        simp only [w877358.w732602, mul_one] at h1 h2
        exact_mod_cast h1.symm.trans h2
    · rintro ⟨hw, rfl⟩
      obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
      haveI : (H P).asIdeal.LiesOver p := ((w467158 P.1).1 P.2).2
      beta_reduce
      rw [w106157]
      exact w688545 v (H P) (W (H P)) (hW _)
  · intro w hw ψ hψ
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
    haveI : (H P).asIdeal.LiesOver p := ((w467158 P.1).1 P.2).2
    beta_reduce
    rw [w106157]
    exact w754989 v (H P) (W (H P)) (hW _) ψ hψ
  · intro w hw
    obtain ⟨P, -, rfl⟩ := Finset.mem_image.1 hw
    haveI : (H P).asIdeal.LiesOver p := ((w467158 P.1).1 P.2).2
    beta_reduce
    rw [w106157]
    exact Ideal.inertiaDeg'_pos p (H P).asIdeal
  · rw [Finset.sum_image (fun P _ Q _ h => w099530 (w996341 h)), ← hsum, ← Finset.sum_attach T]
    refine Finset.sum_congr rfl fun P _ => ?_
    beta_reduce
    rw [w106157]

theorem w794760 (hφ : 0 < v857391 φ) [Algebra.IsSeparable φ.fieldRange L] (v : w877358 k K) :
    ∃ (s : Finset (w877358 k L)) (e f : w877358 k L → ℕ), (∀ w e', w070328 φ w v e' ↔ w ∈ s ∧ e' = e w) ∧
      (∀ w ∈ s, ∀ ψ : v949032 v →ₐ[k] v949032 w, (∀ a, ψ (v040221 v a) = v040221 w (φ a)) → v857391 ψ = f w) ∧
      (∀ w ∈ s, 0 < f w) ∧ ∑ w ∈ s, e w * f w = v857391 φ := by
  let _ : Algebra K L := φ.toRingHom.toAlgebra
  have : IsScalarTower k K L := IsScalarTower.of_algebraMap_eq (fun c => (φ.commutes c).symm)
  have w063781 : IsScalarTower.toAlgHom k K L = φ := AlgHom.ext fun _ => rfl
  let i : K ≃+* φ.fieldRange := RingEquiv.ofBijective
    ({ toFun := fun a => ⟨φ a, φ.mem_fieldRange.2 ⟨a, rfl⟩⟩
       map_one' := by ext; simp
       map_mul' := fun a b => by ext; simp
       map_zero' := by ext; simp
       map_add' := fun a b => by ext; simp } : K →+* φ.fieldRange)
    ⟨fun a b h => φ.toRingHom.injective (congrArg Subtype.val h), fun ⟨x, hx⟩ => by
      obtain ⟨a, rfl⟩ := φ.mem_fieldRange.1 hx
      exact ⟨a, rfl⟩⟩
  have he : (algebraMap K L).comp i.symm.toRingHom =
      (RingEquiv.refl L).toRingHom.comp (algebraMap φ.fieldRange L) := by
    ext ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := φ.mem_fieldRange.1 hx
    have : i.symm ⟨φ a, hx⟩ = a := i.symm_apply_eq.2 rfl
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, this]
    rfl
  have hfin : Module.finrank K L = v857391 φ :=
    (Algebra.finrank_eq_of_equiv_equiv i.symm (RingEquiv.refl L) he).symm
  have : Algebra.IsSeparable K L := Algebra.IsSeparable.of_equiv_equiv i.symm (RingEquiv.refl L) he
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (hfin ▸ hφ)
  obtain ⟨s, e, f, h1, h2, h3, h4⟩ := w160785 v (k := k) (K := K) (L := L)
  refine ⟨s, e, f, ?_, h2, h3, h4.trans hfin⟩
  rw [← w063781]
  exact h1
theorem w674500 (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Algebra.IsSeparable F E] :
    IsGalois F (IntermediateField.normalClosure F E (AlgebraicClosure E)) := by
  have : IsAlgClosure F (AlgebraicClosure E) :=
    ⟨AlgebraicClosure.isAlgClosed E, Algebra.IsAlgebraic.trans F E (AlgebraicClosure E)⟩
  have hle : IntermediateField.normalClosure F E (AlgebraicClosure E) ≤ separableClosure F (AlgebraicClosure E) := by
    rw [normalClosure_le_iff]
    rintro f _ ⟨x, rfl⟩
    rw [mem_separableClosure_iff]
    exact (Algebra.IsSeparable.isSeparable F x).map f f.injective
  have : Algebra.IsSeparable F (IntermediateField.normalClosure F E (AlgebraicClosure E)) :=
    Algebra.IsSeparable.of_algHom F _ (IntermediateField.inclusion hle)
  exact isGalois_iff.mpr ⟨inferInstance, inferInstance⟩

theorem w398685 (A T F M : Type) [CommRing A] [IsDomain A] [CommRing T] [IsDomain T] [Algebra A T]
    [FaithfulSMul A T] [Field F] [Field M] [Algebra A F] [IsFractionRing A F] [Algebra T M] [IsFractionRing T M]
    [Algebra F M] [Algebra A M] [IsScalarTower A F M] [IsScalarTower A T M] [IsGalois F M] :
    letI := FractionRing.liftAlgebra A (FractionRing T); IsGalois (FractionRing A) (FractionRing T) := by
  let _ : Algebra (FractionRing A) (FractionRing T) := FractionRing.liftAlgebra A _
  have := FractionRing.isScalarTower_liftAlgebra A (FractionRing T)
  exact IsGalois.of_equiv_equiv (F := F) (E := M) (f := (FractionRing.algEquiv A F).symm.toRingEquiv)
      (g := (FractionRing.algEquiv T M).symm.toRingEquiv) <| RingHom.ext fun x =>
        IsFractionRing.algEquiv_commutes (FractionRing.algEquiv A F).symm (FractionRing.algEquiv T M).symm x

theorem w589404 {A B T : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [CommRing T] [IsDedekindDomain T] [Algebra A B] [Algebra B T] [Algebra A T] [IsScalarTower A B T]
    [Module.Finite A B] [Module.Finite B T] [Module.Finite A T]
    [Module.IsTorsionFree A B] [Module.IsTorsionFree B T] [Module.IsTorsionFree A T]
    (hA : letI := FractionRing.liftAlgebra A (FractionRing T); IsGalois (FractionRing A) (FractionRing T))
    (hB : letI := FractionRing.liftAlgebra B (FractionRing T); IsGalois (FractionRing B) (FractionRing T))
    (P : Ideal B) (p : Ideal A) [P.LiesOver p] [P.IsMaximal] [p.IsMaximal] :
    Ideal.relNorm A P = p ^ P.inertiaDeg A := by
  let _ : Algebra (FractionRing A) (FractionRing T) := FractionRing.liftAlgebra A _
  let _ : Algebra (FractionRing B) (FractionRing T) := FractionRing.liftAlgebra B _
  obtain ⟨Q, hQ₁, hQ₂⟩ : ∃ Q : Ideal T, Q.IsMaximal ∧ Q.LiesOver P :=
    Ideal.exists_maximal_ideal_liesOver_of_isIntegral P
  have : Q.LiesOver p := Ideal.LiesOver.trans Q P p
  have h1 : Ideal.relNorm A Q = p ^ Q.inertiaDeg A := Ideal.relNorm_eq_pow_of_isPrime_isGalois Q p
  have h2 : Ideal.relNorm B Q = P ^ Q.inertiaDeg B := Ideal.relNorm_eq_pow_of_isPrime_isGalois Q P
  have h3 : Ideal.relNorm A (Ideal.relNorm B Q) = Ideal.relNorm A Q := Ideal.relNorm_relNorm A B Q
  have h4 : Q.inertiaDeg A = P.inertiaDeg A * Q.inertiaDeg B := Ideal.inertiaDeg_tower (R := A) P Q
  rw [← h3, h2, map_pow, h4, pow_mul] at h1
  exact (pow_left_inj (Ideal.inertiaDeg_pos Q B).ne').mp h1

theorem w296597 {A B F E : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B] [Field F] [Field E] [Algebra A F] [IsFractionRing A F]
    [Algebra B E] [IsFractionRing B E] [Algebra F E] [Algebra A E] [IsScalarTower A F E] [IsScalarTower A B E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] (P : Ideal B) (p : Ideal A) [P.LiesOver p] [P.IsMaximal] [p.IsMaximal] :
    Ideal.relNorm A P = p ^ P.inertiaDeg A := by
  let M := IntermediateField.normalClosure F E (AlgebraicClosure E)
  have : IsGalois F M := w674500 F E
  have : IsGalois E M := IsGalois.tower_top_of_isGalois F E M
  let _ : Algebra B M := ((algebraMap E M).comp (algebraMap B E)).toAlgebra
  have : IsScalarTower B E M := IsScalarTower.of_algebraMap_eq' rfl
  let _ : Algebra A M := ((algebraMap F M).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F M := IsScalarTower.of_algebraMap_eq' rfl
  have : FiniteDimensional E M := Module.Finite.right F E M
  have : FaithfulSMul B M := (faithfulSMul_iff_algebraMap_injective B M).mpr
    ((FaithfulSMul.algebraMap_injective E M).comp (FaithfulSMul.algebraMap_injective B E))
  let T := integralClosure B M
  have : IsFractionRing T M := integralClosure.isFractionRing_of_finite_extension E M
  have : IsIntegrallyClosed T := integralClosure.isIntegrallyClosedOfFiniteExtension E
  have : Module.Finite B T := IsIntegralClosure.finite B E M T
  have : IsDedekindDomain T := integralClosure.isDedekindDomain B E M
  let _ : Algebra A T := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq' rfl
  have : Module.Finite A T := Module.Finite.trans B T
  have : Module.IsTorsionFree B T := Subalgebra.instIsTorsionFree (integralClosure B M)
  have : IsScalarTower A T M := IsScalarTower.of_algebraMap_eq (fun a => by
    change algebraMap F M (algebraMap A F a) = algebraMap E M (algebraMap B E (algebraMap A B a))
    rw [← IsScalarTower.algebraMap_apply A B E, IsScalarTower.algebraMap_apply A F E,
      ← IsScalarTower.algebraMap_apply F E M])
  have : FaithfulSMul A T := (faithfulSMul_iff_algebraMap_injective A T).mpr
    ((FaithfulSMul.algebraMap_injective B T).comp (FaithfulSMul.algebraMap_injective A B))
  have : Module.IsTorsionFree A T := inferInstance
  have : IsScalarTower B T M := inferInstance
  exact w589404 (T := T) (w398685 A T F M)
    (w398685 B T E M) P p

theorem w487920 {A F : Type} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
    (P : IsDedekindDomain.HeightOneSpectrum A) (x : F) (hx : P.valuation F x ≤ 1) :
    ∃ a s : A, s ∉ P.asIdeal ∧ x * algebraMap A F s = algebraMap A F a := by
  obtain ⟨n, d, h | h⟩ := P.exists_primeCompl_mul_eq_or_mul_eq x
  · exact ⟨n, d, d.2, h⟩
  · refine ⟨d, n, ?_, h⟩
    intro hn
    have h1 : P.valuation F (algebraMap A F d) = 1 :=
      (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := F) P).2 d.2
    have h2 : P.valuation F (algebraMap A F n) < 1 :=
      (IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P n).2 hn
    have h3 := congrArg (P.valuation F) h
    rw [map_mul, h1] at h3
    have h4 : P.valuation F x * P.valuation F (algebraMap A F n) < 1 :=
      (mul_le_of_le_one_left' hx).trans_lt h2
    rw [h3] at h4
    exact lt_irrefl _ h4

theorem w913794 {A F : Type} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F]
    [IsFractionRing A F] (P : IsDedekindDomain.HeightOneSpectrum A) (u : Valuation F (WithZero (Multiplicative ℤ)))
    (h1 : ∀ a : A, u (algebraMap A F a) ≤ 1) (h2 : ∀ a : A, u (algebraMap A F a) < 1 ↔ a ∈ P.asIdeal)
    (y : F) (hy : P.valuation F y = 1) : u y = 1 := by
  obtain ⟨a, s, hs, h⟩ := w487920 P y hy.le
  have hus : u (algebraMap A F s) = 1 := le_antisymm (h1 s) (not_lt.1 fun h => hs ((h2 s).1 h))
  have hPa : P.valuation F (algebraMap A F a) = 1 := by
    rw [← h, map_mul, hy, one_mul]
    exact (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := F) P).2 hs
  have ha : a ∉ P.asIdeal :=
    (IsDedekindDomain.HeightOneSpectrum.valuation_eq_one_iff_notMem (K := F) P).1 hPa
  have hua : u (algebraMap A F a) = 1 := le_antisymm (h1 a) (not_lt.1 fun h => ha ((h2 a).1 h))
  have h3 := congrArg u h
  rw [map_mul, hus, hua, mul_one] at h3
  exact h3

theorem w632200 {A F : Type} [CommRing A] [IsDedekindDomain A] [Field F] [Algebra A F] [IsFractionRing A F]
    (P : IsDedekindDomain.HeightOneSpectrum A) (u : Valuation F (WithZero (Multiplicative ℤ))) (hu : Function.Surjective u)
    (h1 : ∀ a : A, u (algebraMap A F a) ≤ 1) (h2 : ∀ a : A, u (algebraMap A F a) < 1 ↔ a ∈ P.asIdeal) :
    u = P.valuation F := by
  obtain ⟨π, hπ⟩ := P.valuation_exists_uniformizer' F
  have hπ' : P.valuation F (algebraMap A F π) = WithZero.exp (-1) := hπ
  have w452736 : algebraMap A F π ≠ 0 := by
    intro h; rw [h, map_zero] at hπ'; exact WithZero.exp_ne_zero hπ'.symm
  have w635700 : π ∈ P.asIdeal := by
    rw [← IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P π]
    change P.valuation F (algebraMap A F π) < 1
    rw [hπ', ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  have hg1 : u (algebraMap A F π) < 1 := (h2 π).2 w635700
  have hg0 : u (algebraMap A F π) ≠ 0 := (Valuation.ne_zero_iff u).2 w452736
  have key : ∀ x : F, x ≠ 0 →
      WithZero.log (u x) = - WithZero.log (P.valuation F x) * WithZero.log (u (algebraMap A F π)) := by
    intro x hx
    have hPx : P.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    have w960908 : u x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
    set m := WithZero.log (P.valuation F x)
    have w573381 : P.valuation F (x * (algebraMap A F π) ^ m) = 1 := by
      rw [map_mul, map_zpow₀, hπ', ← WithZero.exp_log hPx, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp [m]
    have hu1 := w913794 P u h1 h2 _ w573381
    rw [map_mul, map_zpow₀] at hu1
    have := congrArg WithZero.log hu1
    rw [WithZero.log_mul w960908 (zpow_ne_zero _ hg0), WithZero.log_zpow, WithZero.log_one, smul_eq_mul] at this
    linarith
  have hc : WithZero.log (u (algebraMap A F π)) = -1 := by
    obtain ⟨z, hz⟩ := hu (WithZero.exp (-1))
    have w333658 : z ≠ 0 := by
      rintro rfl; rw [map_zero] at hz; exact WithZero.exp_ne_zero hz.symm
    have hk := key z w333658
    rw [hz, WithZero.log_exp] at hk
    have hneg : WithZero.log (u (algebraMap A F π)) < 0 := by
      rw [← WithZero.log_one]
      exact (WithZero.log_lt_log hg0 one_ne_zero).2 hg1
    have hmul : (WithZero.log (P.valuation F z)) * WithZero.log (u (algebraMap A F π)) = 1 := by linarith
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hmul with h | h <;> omega
  ext x
  by_cases hx : x = 0
  · simp [hx]
  have hPx : P.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have w960908 : u x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  have hk := key x hx
  rw [hc] at hk
  rw [← WithZero.exp_log w960908, ← WithZero.exp_log hPx, hk]
  congr 1
  ring

theorem w446028 {k K : Type} [Field k] [Field K] [Algebra k K] (v : w877358 k K) :
    IsDiscreteValuationRing (w770264 v) := by
  have hP : IsPrincipalIdealRing (w770264 v) := by
    rw [(Valuation.valuationSubring.integers v.val).isPrincipalIdealRing_iff_not_denselyOrdered,
      WithZero.denselyOrdered_set_iff_subsingleton]
    intro h
    have h1 := h (Set.mem_range_self (1 : K)) (Set.mem_range_self v.w405995)
    rw [map_one, v.w275531] at h1
    have h2 := congrArg WithZero.log h1
    rw [WithZero.log_exp] at h2
    simp at h2
  refine { toIsPrincipalIdealRing := hP, toIsLocalRing := inferInstance, not_a_field' := ?_ }
  intro h
  have hle : v.val v.w405995 ≤ 1 := by rw [v.w275531]; decide
  have hu : (⟨v.w405995, hle⟩ : w770264 v) ∈ IsLocalRing.maximalIdeal (w770264 v) := by
    rw [Valuation.mem_maximalIdeal_iff]
    change v.val v.w405995 < 1
    rw [v.w275531]; decide
  rw [h, Ideal.mem_bot] at hu
  exact v.w366030 (congrArg Subtype.val hu)

theorem w016414 {A B : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Algebra.IsIntegral A B] [IsLocalRing A] (p : IsDedekindDomain.HeightOneSpectrum A)
    (P : IsDedekindDomain.HeightOneSpectrum B) : P.asIdeal.LiesOver p.asIdeal := by
  have w527694 : p.asIdeal = IsLocalRing.maximalIdeal A := IsLocalRing.eq_maximalIdeal p.isMaximal
  have w713276 : P.asIdeal.under A ≠ ⊥ := fun h => P.ne_bot (Ideal.eq_bot_of_under_eq_bot h)
  have hmax : (P.asIdeal.under A).IsMaximal :=
    Ideal.IsPrime.isMaximal (Ideal.IsPrime.under A P.asIdeal) w713276
  constructor
  rw [w527694, IsLocalRing.eq_maximalIdeal hmax]

theorem w140989 {A B F E : Type} [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B] [Field F] [Field E] [Algebra A F] [IsFractionRing A F]
    [Algebra B E] [IsFractionRing B E] [Algebra F E] [Algebra A E] [IsScalarTower A F E] [IsScalarTower A B E]
    [FiniteDimensional F E] [Algebra.IsSeparable F E] [IsLocalRing A] (p : IsDedekindDomain.HeightOneSpectrum A)
    (S : Finset (IsDedekindDomain.HeightOneSpectrum B)) (hS : ∀ P, P ∈ S) (b : B) (hb : b ≠ 0) :
    -WithZero.log (p.intValuation (Algebra.intNorm A B b)) =
      ∑ P ∈ S, (P.asIdeal.inertiaDeg A : ℤ) * -WithZero.log (P.intValuation b) := by
  classical
  have w055743 : Ideal.span ({b} : Set B) ≠ 0 := by
    simpa [Ideal.span_singleton_eq_bot] using hb
  set c : IsDedekindDomain.HeightOneSpectrum B → ℕ := fun P =>
    (Associates.mk P.asIdeal).count (Associates.mk (Ideal.span ({b} : Set B))).factors with hc
  have w477261 : Ideal.span {Algebra.intNorm A B b} =
      p.asIdeal ^ (∑ P ∈ S, P.asIdeal.inertiaDeg A * c P) := by
    rw [← Ideal.relNorm_singleton, ← Ideal.finprod_heightOneSpectrum_factorization w055743,
      finprod_eq_prod_of_mulSupport_subset _ (s := S) (fun P _ => hS P), map_prod,
      ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun P _ => ?_
    have := w016414 p P
    have := P.isMaximal
    have := p.isMaximal
    rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, map_pow,
      w296597 (F := F) (E := E) P.asIdeal p.asIdeal, ← pow_mul]
  have hN : Algebra.intNorm A B b ≠ 0 := by
    intro h0
    rw [h0, Ideal.span_singleton_eq_bot.mpr rfl] at w477261
    exact pow_ne_zero _ p.ne_bot w477261.symm
  have hR : ∀ P : IsDedekindDomain.HeightOneSpectrum B, -WithZero.log (P.intValuation b) = (c P : ℤ) := by
    intro P
    rw [P.intValuation_if_neg hb, WithZero.log_exp, neg_neg]
  simp_rw [hR]
  rw [p.intValuation_if_neg hN, WithZero.log_exp, neg_neg, w477261, Associates.mk_pow,
    Associates.count_pow (Associates.mk_ne_zero.mpr p.ne_bot) p.associates_irreducible,
    Associates.count_self p.associates_irreducible, mul_one]
  push_cast
  rfl

theorem w954510 {k K L B : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (v : w877358 k K) (w : w877358 k L) [CommRing B] [IsDomain B] [Algebra B L] [Algebra (w770264 v) B]
    [Algebra (w770264 v) L] [IsScalarTower (w770264 v) K L] [IsScalarTower (w770264 v) B L] (P : Ideal B) [P.IsMaximal]
    [P.LiesOver (IsLocalRing.maximalIdeal (w770264 v))] (hle : ∀ b : B, w.val (algebraMap B L b) ≤ 1)
    (hlt : ∀ b : B, w.val (algebraMap B L b) < 1 ↔ b ∈ P)
    (hloc : ∀ x : L, w.val x ≤ 1 → ∃ b s : B, s ∉ P ∧ x * algebraMap B L s = algebraMap B L b)
    (ψ : v949032 v →ₐ[k] v949032 w) (hψ : ∀ a, ψ (v040221 v a) = v040221 w (algebraMap K L a)) :
    v857391 ψ = P.inertiaDeg (w770264 v) := by
  rw [Ideal.inertiaDeg_eq_of_isMaximal (IsLocalRing.maximalIdeal (w770264 v)) P, v857391]
  let g : B →+* v949032 w := (IsLocalRing.residue (w770264 w)).comp
    ((algebraMap B L).codRestrict (w770264 w).toSubring (fun b => (Valuation.mem_valuationSubring_iff _ _).2 (hle b)))
  have hg : ∀ b, g b = 0 ↔ b ∈ P := by
    intro b
    rw [← hlt b]
    simp only [g, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    rw [(Valuation.valuationSubring.integers w.val).isUnit_iff_valuation_eq_one]
    show ¬ w.val (algebraMap B L b) = 1 ↔ _
    exact ⟨fun h => lt_of_le_of_ne (hle b) h, fun h => h.ne⟩
  let gb : B ⧸ P →+* v949032 w := Ideal.Quotient.lift P g (fun b hb => (hg b).2 hb)
  have w062960 : ∀ b, gb (Ideal.Quotient.mk P b) = g b := fun b => Ideal.Quotient.lift_mk _ _ _
  have hinj : Function.Injective gb := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    rw [w062960] at hx
    exact (hg b).1 hx
  have hsurj : Function.Surjective gb := by
    intro y
    obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective y
    obtain ⟨b, s, hs, hbs⟩ := hloc x ((Valuation.mem_valuationSubring_iff _ _).1 x.2)
    have hs0 : Ideal.Quotient.mk P s ≠ 0 := by rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
    obtain ⟨t, ht⟩ := Ideal.Quotient.exists_inv hs0
    refine ⟨Ideal.Quotient.mk P b * t, ?_⟩
    have h1 : gb (Ideal.Quotient.mk P s) * gb t = 1 := by rw [← map_mul, ht, map_one]
    have h2 : IsLocalRing.residue (w770264 w) x * g s = g b := by
      simp only [g, RingHom.comp_apply, ← map_mul]
      congr 1
      exact Subtype.ext hbs
    rw [map_mul, w062960, ← h2, mul_assoc, ← w062960, h1, mul_one]
  let j : (B ⧸ P) ≃+* v949032 w := RingEquiv.ofBijective gb ⟨hinj, hsurj⟩
  let i : (w770264 v ⧸ IsLocalRing.maximalIdeal (w770264 v)) ≃+* ψ.fieldRange := (AlgEquiv.ofInjectiveField ψ).toRingEquiv
  symm
  apply Algebra.finrank_eq_of_equiv_equiv i j
  apply Ideal.Quotient.ringHom_ext
  ext a
  have hmem : algebraMap K L (a : K) = algebraMap B L (algebraMap (w770264 v) B a) := by
    rw [← IsScalarTower.algebraMap_apply (w770264 v) B L, IsScalarTower.algebraMap_apply (w770264 v) K L]
    rfl
  have hL : ψ (Ideal.Quotient.mk _ a) = v040221 w (algebraMap K L a) := by
    rw [← hψ]
    congr 1
    rw [v040221, dite_eq_left a.2]
    rfl
  have hR : j (algebraMap (w770264 v ⧸ IsLocalRing.maximalIdeal (w770264 v)) (B ⧸ P) (Ideal.Quotient.mk _ a)) =
      g (algebraMap (w770264 v) B a) := w062960 _
  show (ψ (Ideal.Quotient.mk _ a) : v949032 w) = j (algebraMap _ _ (Ideal.Quotient.mk _ a))
  rw [hL, hR, v040221, dite_eq_left (by rw [hmem]; exact (Valuation.mem_valuationSubring_iff _ _).2 (hle _))]
  simp only [g, RingHom.comp_apply]
  congr 1
  exact Subtype.ext hmem

theorem w488089 {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (v : w877358 k K) (w : w877358 k L) (e : ℕ) (h : w070328 (IsScalarTower.toAlgHom k K L) w v e)
    (a : K) : (v.val a ≤ 1 ↔ w.val (algebraMap K L a) ≤ 1) ∧ (v.val a < 1 ↔ w.val (algebraMap K L a) < 1) := by
  have ho := h.2 a
  simp only [IsScalarTower.coe_toAlgHom'] at ho
  by_cases ha : a = 0
  · simp [ha]
  have ha' : algebraMap K L a ≠ 0 := by simpa using ha
  have he : (0 : ℤ) < e := by exact_mod_cast h.1
  rw [← v.w000389, ← w.w000389, ← v.w263539, ← w.w263539, v.v364476 ha, w.v364476 ha', v.v364476 ha,
    w.v364476 ha', ho]
  constructor <;> constructor <;> intro hh <;> nlinarith

theorem w469559 {k K L : Type} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L] [Algebra K L]
    [IsScalarTower k K L] (v : w877358 k K) (w : w877358 k L) (e : ℕ) (h : w070328 (IsScalarTower.toAlgHom k K L) w v e)
    [Algebra (w770264 v) L] [IsScalarTower (w770264 v) K L] (x : L) (hx : IsIntegral (w770264 v) x) : w.val x ≤ 1 := by
  let φ : w770264 v →+* w770264 w := ((algebraMap K L).comp (algebraMap (w770264 v) K)).codRestrict (w770264 w).toSubring
    (fun a => (Valuation.mem_valuationSubring_iff _ _).2
      ((w488089 v w e h a).1.1 ((Valuation.mem_valuationSubring_iff _ _).1 a.2)))
  letI : Algebra (w770264 v) (w770264 w) := φ.toAlgebra
  haveI : IsScalarTower (w770264 v) (w770264 w) L := IsScalarTower.of_algebraMap_eq (fun a => by
    rw [IsScalarTower.algebraMap_apply (w770264 v) K L]; rfl)
  have hx' : IsIntegral (w770264 w) x := hx.tower_top
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hx'
  rw [← hy]
  exact (Valuation.mem_valuationSubring_iff _ _).1 y.2

theorem w432241 [Algebra K L] [IsScalarTower k K L] [FiniteDimensional K L] [Algebra.IsSeparable K L] (v : w877358 k K)
    (s : Finset (w877358 k L)) (f : w877358 k L → ℕ) (hs : ∀ w, w ∈ s ↔ ∃ e, w070328 (IsScalarTower.toAlgHom k K L) w v e)
    (hf : ∀ w ∈ s, ∀ ψ : v949032 v →ₐ[k] v949032 w, (∀ a, ψ (v040221 v a) = v040221 w (algebraMap K L a)) → v857391 ψ = f w) (a : L) :
    v.v121985 (Algebra.norm K a) = ∑ w ∈ s, f w * w.v121985 a := by
  classical
  letI : Algebra (w770264 v) L := ((algebraMap K L).comp (algebraMap (w770264 v) K)).toAlgebra
  haveI : IsScalarTower (w770264 v) K L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsDiscreteValuationRing (w770264 v) := w446028 v
  let B := integralClosure (w770264 v) L
  haveI : IsDedekindDomain B := IsIntegralClosure.isDedekindDomain (w770264 v) K L _
  haveI : IsFractionRing B L := integralClosure.isFractionRing_of_finite_extension K L
  haveI : Module.Finite (w770264 v) B := IsIntegralClosure.finite (w770264 v) K L _
  haveI : Module.IsTorsionFree (w770264 v) B := Module.isTorsionFree_iff_algebraMap_injective.2 (fun x y h => by
    have h' := congrArg (algebraMap B L) h
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply (w770264 v) K L, IsScalarTower.algebraMap_apply (w770264 v) K L] at h'
    exact Subtype.ext ((algebraMap K L).injective h'))
  let p : IsDedekindDomain.HeightOneSpectrum (w770264 v) :=
    ⟨IsLocalRing.maximalIdeal _, inferInstance, IsDiscreteValuationRing.not_a_field _⟩
  have w573381 : v.val = p.valuation K := w632200 p v.val v.surj
    (fun a => (Valuation.mem_valuationSubring_iff _ _).1 a.2) (fun a => (Valuation.mem_maximalIdeal_iff _ _).symm)
  have hle : ∀ w ∈ s, ∀ b : B, w.val (algebraMap B L b) ≤ 1 := fun w hw b => by
    obtain ⟨e, he⟩ := (hs w).1 hw
    exact w469559 v w e he _ b.2
  let ρ : ∀ w ∈ s, B →+* w770264 w := fun w hw => (algebraMap B L).codRestrict (w770264 w).toSubring
    (fun b => (Valuation.mem_valuationSubring_iff _ _).2 (hle w hw b))
  have hmem : ∀ w (hw : w ∈ s) (b : B), b ∈ Ideal.comap (ρ w hw) (IsLocalRing.maximalIdeal (w770264 w)) ↔
      w.val (algebraMap B L b) < 1 := fun w hw b => by
    rw [Ideal.mem_comap]; exact Valuation.mem_maximalIdeal_iff _ _
  have hu : v.w405995 ∈ w770264 v := (Valuation.mem_valuationSubring_iff _ _).2 (by rw [v.w275531]; decide)
  let c0 : B := algebraMap (w770264 v) B ⟨v.w405995, hu⟩
  have hc0 : algebraMap B L c0 = algebraMap K L v.w405995 := by
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (w770264 v) K L]; rfl
  have w777082 : c0 ≠ 0 := by
    intro h0
    have := congrArg (algebraMap B L) h0
    rw [hc0, map_zero] at this
    exact v.w366030 ((map_eq_zero_iff _ (algebraMap K L).injective).1 this)
  have w546427 : ∀ w ∈ s, w.val (algebraMap B L c0) < 1 := fun w hw => by
    obtain ⟨e, he⟩ := (hs w).1 hw
    rw [hc0]
    exact ((w488089 v w e he v.w405995).2).1 (by rw [v.w275531]; decide)
  let w353565 : ∀ w ∈ s, IsDedekindDomain.HeightOneSpectrum B := fun w hw =>
    ⟨Ideal.comap (ρ w hw) (IsLocalRing.maximalIdeal (w770264 w)), Ideal.comap_isPrime _ _, by
      intro hbot
      have h1 := (hmem w hw c0).2 (w546427 w hw)
      rw [hbot] at h1
      exact w777082 ((Submodule.mem_bot _).1 h1)⟩
  have w081837 : ∀ w (hw : w ∈ s), w.val = (w353565 w hw).valuation L := fun w hw =>
    w632200 (w353565 w hw) w.val w.surj (hle w hw) (fun b => (hmem w hw b).symm)

  have w257393 : ∀ Q : IsDedekindDomain.HeightOneSpectrum B, Q.asIdeal.LiesOver p.asIdeal := fun Q => by
    constructor
    haveI : Q.asIdeal.IsMaximal := Q.isMaximal
    have hm : (Q.asIdeal.under (w770264 v)).IsMaximal := inferInstance
    exact (IsLocalRing.eq_maximalIdeal hm).symm
  have hsurj : ∀ Q : IsDedekindDomain.HeightOneSpectrum B, ∃ w, ∃ hw : w ∈ s, w353565 w hw = Q := fun Q => by
    haveI := w257393 Q
    have hlo := fun x : K => IsDedekindDomain.HeightOneSpectrum.valuation_liesOver L p Q x
    have he : p.asIdeal.ramificationIdx' Q.asIdeal ≠ 0 := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver Q.asIdeal p.ne_bot
    let w467260 : w877358 k L := ⟨Q.valuation L, Q.valuation_surjective L, fun c hc => by
      rw [IsScalarTower.algebraMap_apply k K L, ← hlo, ← w573381, v.const c hc, one_pow]⟩
    have hL : w070328 (IsScalarTower.toAlgHom k K L) w467260 v (p.asIdeal.ramificationIdx' Q.asIdeal) :=
      ⟨Nat.pos_of_ne_zero he, fun a => by
        simp only [IsScalarTower.coe_toAlgHom', w877358.v121985]
        show -WithZero.log (Q.valuation L (algebraMap K L a)) = _
        rw [← hlo, ← w573381, WithZero.log_pow]; simp⟩
    have hw : w467260 ∈ s := (hs w467260).2 ⟨_, hL⟩
    refine ⟨w467260, hw, ?_⟩
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext b
    rw [hmem w467260 hw b]
    exact IsDedekindDomain.HeightOneSpectrum.valuation_lt_one_iff_mem Q b
  have hfw : ∀ w (hw : w ∈ s), (f w : ℤ) = ((w353565 w hw).asIdeal.inertiaDeg (w770264 v) : ℤ) := fun w hw => by
    obtain ⟨e, he⟩ := (hs w).1 hw
    obtain ⟨ψ, hψ⟩ := w802534 (IsScalarTower.toAlgHom k K L) he
    haveI : (w353565 w hw).asIdeal.LiesOver (IsLocalRing.maximalIdeal (w770264 v)) := w257393 _
    haveI : (w353565 w hw).asIdeal.IsMaximal := (w353565 w hw).isMaximal
    have h1 := hf w hw ψ (by simpa using hψ)
    have h2 := w954510 v w (w353565 w hw).asIdeal (hle w hw) (fun b => (hmem w hw b).symm)
      (fun x hx => w487920 (w353565 w hw) x (by rw [← w081837 w hw]; exact hx)) ψ (by simpa using hψ)
    rw [← h1, h2]
  let S : Finset (IsDedekindDomain.HeightOneSpectrum B) := s.attach.image (fun w => w353565 w.1 w.2)
  have hS : ∀ Q, Q ∈ S := fun Q => by
    obtain ⟨w, hw, h⟩ := hsurj Q
    exact Finset.mem_image.2 ⟨⟨w, hw⟩, Finset.mem_attach _ _, h⟩
  have hinj : ∀ w247127 (h1 : w247127 ∈ s) w187560 (h2 : w187560 ∈ s), w353565 w247127 h1 = w353565 w187560 h2 → w247127 = w187560 := fun w247127 h1 w187560 h2 h => by
    apply w877358.ext
    rw [w081837 w247127 h1, w081837 w187560 h2, h]
  have w593241 : ∀ w (hw : w ∈ s) (b : B), w.v121985 (algebraMap B L b) = -WithZero.log ((w353565 w hw).intValuation b) :=
    fun w hw b => by
      rw [w877358.v121985, w081837 w hw, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have key : ∀ b : B, b ≠ 0 → v.v121985 (Algebra.norm K (algebraMap B L b)) =
      ∑ w ∈ s, (f w : ℤ) * w.v121985 (algebraMap B L b) := fun b hb => by
    rw [← Algebra.algebraMap_intNorm (A := w770264 v), w877358.v121985, DFunLike.congr_fun w573381,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap, w140989 (F := K) (E := L) p S hS b hb,
      Finset.sum_image (fun x _ y _ h => Subtype.ext (hinj _ x.2 _ y.2 h))]
    conv_rhs => rw [← Finset.sum_attach]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [hfw w.1 w.2, w593241 w.1 w.2]
  by_cases ha : a = 0
  · subst ha; simp
  obtain ⟨x, y, hy, rfl⟩ := IsFractionRing.div_surjective (A := B) a
  have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
  have hyL : algebraMap B L y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective B L)).2 hy0
  have hx0 : x ≠ 0 := by rintro rfl; simp at ha
  set z := algebraMap B L x / algebraMap B L y with hz
  have hzy : algebraMap B L x = z * algebraMap B L y := by rw [hz, div_mul_cancel₀ _ hyL]
  have e1 := key x hx0
  have e2 := key y hy0
  rw [hzy, map_mul, v.v232594 (Algebra.norm_ne_zero_iff.2 ha) (Algebra.norm_ne_zero_iff.2 hyL)] at e1
  have w033666 : ∑ w ∈ s, (f w : ℤ) * w.v121985 (z * algebraMap B L y) =
      ∑ w ∈ s, (f w : ℤ) * w.v121985 z + ∑ w ∈ s, (f w : ℤ) * w.v121985 (algebraMap B L y) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun w _ => by rw [w.v232594 ha hyL, mul_add])
  linarith [e1, e2, w033666]
end

section w617758
variable [Algebra k K] [Fintype ι] (t : ι → K)
def w764325 (v : w877358 k K) : Prop := (∀ i, v.w961495 (t i) 0) ∧ v159054 k (Set.range fun i => v040221 v (t i)) + 1 = Algebra.trdeg k K
variable [FiniteDimensional (adjoin k (Set.range t)) K]
theorem w119396 (v : w877358 k K) (a : K) (h : a ∈ w770264 v) :
    v040221 v a = IsLocalRing.residue _ ⟨a, h⟩ := by
  simp only [v040221, h, dite_true]

theorem w918927 (v : w877358 k K) (a b : K) (ha : a ∈ w770264 v) (hb : b ∈ w770264 v) :
    v040221 v (a + b) = v040221 v a + v040221 v b := by
  rw [w119396 v _ (add_mem ha hb), w119396 v _ ha,
    w119396 v _ hb, ← map_add]
  rfl

theorem w628245 (v : w877358 k K) (a b : K) (ha : a ∈ w770264 v) (hb : b ∈ w770264 v) :
    v040221 v (a * b) = v040221 v a * v040221 v b := by
  rw [w119396 v _ (mul_mem ha hb), w119396 v _ ha,
    w119396 v _ hb, ← map_mul]
  rfl

theorem w566876 {σ : Type} (v : w877358 k K) (x : σ → K) (hx : ∀ i, v.w961495 (x i) 0)
    (h : MvPolynomial σ k) : v040221 v (aeval x h) = aeval (fun i => v040221 v (x i)) h := by
  have hm : ∀ p : MvPolynomial σ k, aeval x p ∈ w770264 v := fun p =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.w000389.1 (w877358.w961495.aeval hx p))
  induction h using MvPolynomial.induction_on with
  | C a =>
    have hc : algebraMap k K a ∈ w770264 v := by simpa using hm (C a)
    rw [aeval_C, aeval_C, w119396 v _ hc]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, ← hp, ← hq]
    exact w918927 v _ _ (hm p) (hm q)
  | mul_X p i hp =>
    have hxi : x i ∈ w770264 v := by simpa using hm (X i)
    rw [map_mul, map_mul, ← hp, aeval_X, aeval_X]
    exact w628245 v _ _ (hm p) hxi

theorem w545011 (v : w877358 k K) (y : K) (hy : v.w961495 y 0) :
    v040221 v y = 0 ↔ v.val y < 1 := by
  have hm : y ∈ w770264 v := (Valuation.mem_valuationSubring_iff _ _).2 (v.w000389.1 hy)
  rw [w119396 v y hm, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  have e := (Valuation.isEquiv_valuation_valuationSubring v.val) 1 y
  simp only [map_one] at e
  rw [← not_le, ← not_le, e]

theorem w676090 {n : ℕ} (x : Fin n → K) (f : MvPolynomial (Fin n) k)
    (u : w877358 k K) (w960908 : ∀ i, u.w961495 (x i) 0) (hu : ∀ h : MvPolynomial (Fin n) k, u.val (aeval x h) < 1 ↔ f ∣ h)
    (a : ℕ) (P : MvPolynomial (Fin n) k) (hP : ¬ f ∣ P) :
    aeval x P ≠ 0 ∧ u.v121985 (aeval x (f ^ a * P)) = a * u.v121985 (aeval x f) := by
  have h1 : ¬ u.val (aeval x P) < 1 := fun h => hP ((hu P).1 h)
  have hP0 : aeval x P ≠ 0 := fun h => h1 (by rw [h, map_zero]; exact zero_lt_one)
  refine ⟨hP0, ?_⟩
  have w112245 : 0 ≤ u.v121985 (aeval x P) := (u.v364476 hP0).1 (w877358.w961495.aeval w960908 P)
  have hlt : u.v121985 (aeval x P) < 1 := by
    by_contra hc
    exact h1 (u.w263539.1 ((u.v364476 hP0).2 (by omega)))
  by_cases w029106 : aeval x f = 0
  · rcases Nat.eq_zero_or_pos a with ha | ha
    · subst ha; simp; omega
    · rw [map_mul, map_pow, w029106, zero_pow ha.ne', zero_mul]; simp
  · rw [map_mul, map_pow, u.v232594 (pow_ne_zero _ w029106) hP0, u.v182947]; omega

theorem w700322 {n : ℕ} (x : Fin n → K) (f : MvPolynomial (Fin n) k) (hf : Irreducible f)
    (v w : w877358 k K) (hvx : ∀ i, v.w961495 (x i) 0) (hwx : ∀ i, w.w961495 (x i) 0)
    (w573381 : ∀ h : MvPolynomial (Fin n) k, v.val (aeval x h) < 1 ↔ f ∣ h)
    (hw : ∀ h : MvPolynomial (Fin n) k, w.val (aeval x h) < 1 ↔ f ∣ h)
    (c : K) (hc : c ∈ adjoin k (Set.range x)) (h1 : v.val c ≤ 1) : w.val c ≤ 1 := by
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_adjoin_iff_div.1 hc
  rw [Algebra.adjoin_range_eq_range_aeval] at hp hq
  obtain ⟨P, rfl⟩ := hp
  obtain ⟨Q, rfl⟩ := hq
  change v.val (aeval x P / aeval x Q) ≤ 1 at h1
  change w.val (aeval x P / aeval x Q) ≤ 1
  by_cases hP0 : aeval x P = 0
  · simp [hP0]
  by_cases w307765 : aeval x Q = 0
  · simp [w307765]
  have w773064 : P ≠ 0 := fun h => hP0 (by simp [h])
  have w398051 : Q ≠ 0 := fun h => w307765 (by simp [h])
  obtain ⟨a, P', hP', rfl⟩ := WfDvdMonoid.max_power_factor' w773064 hf.not_isUnit
  obtain ⟨b, Q', hQ', rfl⟩ := WfDvdMonoid.max_power_factor' w398051 hf.not_isUnit
  have hc0 : aeval x (f ^ a * P') / aeval x (f ^ b * Q') ≠ 0 := div_ne_zero hP0 w307765
  have key : ∀ u : w877358 k K, (∀ i, u.w961495 (x i) 0) → (∀ h : MvPolynomial (Fin n) k, u.val (aeval x h) < 1 ↔ f ∣ h) →
      (u.val (aeval x (f ^ a * P') / aeval x (f ^ b * Q')) ≤ 1 ↔ (b : ℤ) * u.v121985 (aeval x f) ≤ a * u.v121985 (aeval x f)) := by
    intro u w960908 hu
    rw [← u.w000389, u.v364476 hc0, u.w620740 hP0 w307765,
      (w676090 x f u w960908 hu a P' hP').2, (w676090 x f u w960908 hu b Q' hQ').2]
    omega
  have pos : ∀ u : w877358 k K, (∀ h : MvPolynomial (Fin n) k, u.val (aeval x h) < 1 ↔ f ∣ h) →
      aeval x f ≠ 0 → 0 < u.v121985 (aeval x f) := by
    intro u hu w029106
    have := (u.v364476 w029106).1 (u.w263539.2 ((hu f).2 dvd_rfl))
    omega
  rw [key w hwx hw]
  rw [key v hvx w573381] at h1
  by_cases w029106 : aeval x f = 0
  · have ha : a = 0 := by
      rcases Nat.eq_zero_or_pos a with h | h
      · exact h
      · exact absurd (by rw [map_mul, map_pow, w029106, zero_pow h.ne', zero_mul]) hP0
    have hb : b = 0 := by
      rcases Nat.eq_zero_or_pos b with h | h
      · exact h
      · exact absurd (by rw [map_mul, map_pow, w029106, zero_pow h.ne', zero_mul]) w307765
    simp [ha, hb]
  · have e1 := pos v w573381 w029106
    have e2 := pos w hw w029106
    have hab : (b : ℤ) ≤ a := le_of_mul_le_mul_right h1 e1
    exact mul_le_mul_of_nonneg_right hab e2.le

theorem w733674 {n : ℕ} (x : Fin n → K) (v : w877358 k K) (hx : ∀ i, v.w961495 (x i) 0)
    (y : K) (hy : v.w961495 y 0) (hint : IsIntegral (Algebra.adjoin k (Set.range x)) y) :
    IsIntegral (adjoin k (Set.range fun i => v040221 v (x i))) (v040221 v y) := by
  have hO : ∀ z : K, v.w961495 z 0 → z ∈ w770264 v := fun z hz =>
    (Valuation.mem_valuationSubring_iff _ _).2 (v.w000389.1 hz)
  have hB : ∀ b : Algebra.adjoin k (Set.range x), (b : K) ∈ w770264 v := by
    rintro ⟨b, hb⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨P, rfl⟩ := hb
    exact hO _ (w877358.w961495.aeval hx P)
  let ιB : Algebra.adjoin k (Set.range x) →+* w770264 v :=
    { toFun := fun b => ⟨b, hB b⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hmem : ∀ b : Algebra.adjoin k (Set.range x), IsLocalRing.residue (w770264 v) (ιB b) ∈ adjoin k (Set.range fun i => v040221 v (x i)) := by
    rintro ⟨b, hb⟩
    have hb' := hb
    rw [Algebra.adjoin_range_eq_range_aeval] at hb'
    obtain ⟨P, hP⟩ := hb'
    have e : IsLocalRing.residue (w770264 v) (ιB ⟨b, hb⟩) = v040221 v b :=
      (w119396 v b (hB ⟨b, hb⟩)).symm
    rw [e, ← hP]
    change v040221 v (aeval x P) ∈ _
    rw [w566876 v x hx P]
    apply algebra_adjoin_le_adjoin
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  let ρ : Algebra.adjoin k (Set.range x) →+* adjoin k (Set.range fun i => v040221 v (x i)) :=
    ((IsLocalRing.residue (w770264 v)).comp ιB).codRestrict (adjoin k (Set.range fun i => v040221 v (x i))).toSubalgebra hmem
  obtain ⟨p, w527694, hp⟩ := hint
  refine ⟨p.map ρ, w527694.map ρ, ?_⟩
  have hy' := hO y hy
  have h1 : (w770264 v).subtype (p.eval₂ ιB ⟨y, hy'⟩) = 0 := by
    rw [Polynomial.hom_eval₂]
    exact hp
  have h2 : p.eval₂ ιB ⟨y, hy'⟩ = 0 := by
    have := congrArg (fun z => z) h1
    exact Subtype.ext (by simpa using h1)
  have h3 := congrArg (IsLocalRing.residue (w770264 v)) h2
  rw [Polynomial.hom_eval₂, map_zero] at h3
  rw [Polynomial.eval₂_map, w119396 v y hy']
  convert h3 using 2
  ext b
  rfl

theorem w766924 {n : ℕ} (t : ι → K) (x : Fin n → K) (v : w877358 k K) (hx : ∀ i, v.w961495 (x i) 0)
    (ht : ∀ i, v.w961495 (t i) 0) (hint : ∀ i, IsIntegral (Algebra.adjoin k (Set.range x)) (t i)) :
    v159054 k (Set.range fun i => v040221 v (t i)) ≤ v159054 k (Set.range fun i => v040221 v (x i)) := by
  let R := adjoin k (Set.range fun i => v040221 v (x i))
  let T := IntermediateField.adjoin R (Set.range fun i => v040221 v (t i))
  have : Algebra.IsAlgebraic R T := by
    apply isAlgebraic_adjoin
    rintro _ ⟨i, rfl⟩
    exact w733674 x v hx (t i) (ht i) (hint i)
  have : FaithfulSMul k R := (faithfulSMul_iff_algebraMap_injective k R).2 (algebraMap k R).injective
  have : FaithfulSMul R T := (faithfulSMul_iff_algebraMap_injective R T).2 (algebraMap R T).injective
  have e1 := trdeg_add_eq k R (A := T)
  rw [trdeg_eq_zero (R := R) (A := T), add_zero] at e1
  have hle : adjoin k (Set.range fun i => v040221 v (t i)) ≤ T.restrictScalars k := by
    rw [adjoin_le_iff]
    exact fun z hz => subset_adjoin R _ hz
  have h2 := trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)
  unfold v159054
  refine h2.trans (le_of_eq ?_)
  exact e1.symm

theorem w239216 (v : w877358 k K) {z : K} (hz : z ≠ 0) :
    v.val z < 1 ↔ 0 < v.v121985 z := by
  rw [← v.w263539, v.v364476 hz]
  exact ⟨fun h => by omega, fun h => by omega⟩

theorem w027443 (v : w877358 k K) {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : v.v121985 a < v.v121985 b) : a + b ≠ 0 ∧ v.v121985 (a + b) = v.v121985 a := by
  have hlt : v.val b < v.val a := by
    rw [v.v994837 ha, v.v994837 hb, WithZero.exp_lt_exp]; omega
  have he : v.val (a + b) = v.val a := Valuation.map_add_eq_of_lt_left _ hlt
  refine ⟨fun h0 => ?_, by simp only [w877358.v121985, he]⟩
  rw [h0, map_zero, v.v994837 ha] at he
  exact WithZero.exp_ne_zero he.symm

theorem w056919 (v w : w877358 k K) (h : v ≠ w) :
    ∃ z : K, z ≠ 0 ∧ 0 ≤ v.v121985 z ∧ w.v121985 z < 0 := by
  by_contra H
  push Not at H
  apply h
  have h0 : ∀ u : K, u ≠ 0 → v.v121985 u = 0 → w.v121985 u = 0 := by
    intro u hu w573381
    have h1 := H u hu (by omega)
    have h2 := H u⁻¹ (inv_ne_zero hu) (by rw [w877358.w926864]; omega)
    rw [w877358.w926864] at h2
    omega
  have w452736 : v.w405995 ≠ 0 := v.w366030
  have w236690 : v.v121985 v.w405995 = 1 := v.w732602
  have he : ∀ z : K, z ≠ 0 → w.v121985 z = v.v121985 z * w.v121985 v.w405995 := by
    intro z hz
    have hu : z * v.w405995 ^ (-v.v121985 z) ≠ 0 := mul_ne_zero hz (zpow_ne_zero _ w452736)
    have hvu : v.v121985 (z * v.w405995 ^ (-v.v121985 z)) = 0 := by
      rw [v.v232594 hz (zpow_ne_zero _ w452736), w877358.w674486, w236690]; ring
    have hwu := h0 _ hu hvu
    rw [w.v232594 hz (zpow_ne_zero _ w452736), w877358.w674486] at hwu
    linarith
  obtain ⟨z, hz⟩ := w.surj (WithZero.exp (-1))
  have w333658 : z ≠ 0 := by
    rintro rfl
    rw [map_zero] at hz
    exact WithZero.exp_ne_zero hz.symm
  have hwz : w.v121985 z = 1 := by simp [w877358.v121985, hz]
  have hpos : 0 ≤ w.v121985 v.w405995 := H v.w405995 w452736 (by omega)
  have h1 : v.v121985 z * w.v121985 v.w405995 = 1 := by rw [← he z w333658, hwz]
  have w772612 : w.v121985 v.w405995 = 1 := Int.eq_one_of_mul_eq_one_left hpos h1
  apply w877358.ext
  refine Valuation.ext fun u => ?_
  by_cases hu : u = 0
  · simp [hu]
  · rw [v.v994837 hu, w.v994837 hu, he u hu, w772612, mul_one]

theorem w356159 (v w : w877358 k K) (h : v ≠ w) :
    ∃ z : K, z ≠ 0 ∧ 0 < v.v121985 z ∧ w.v121985 z < 0 := by
  obtain ⟨a, ha, hva, hwa⟩ := w056919 v w h
  obtain ⟨b, hb, hwb, hvb⟩ := w056919 w v (Ne.symm h)
  refine ⟨a / b, div_ne_zero ha hb, ?_, ?_⟩
  · rw [v.w620740 ha hb]; omega
  · rw [w.w620740 ha hb]; omega

theorem w243625 (v : w877358 k K) (T : Finset (w877358 k K)) (hT : ∀ w ∈ T, w ≠ v) :
    ∃ z : K, z ≠ 0 ∧ 0 < v.v121985 z ∧ ∀ w ∈ T, w.v121985 z < 0 := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨v.w405995, v.w366030, by simp, by simp⟩
  | insert w' T hw' ih =>
    obtain ⟨z, hz, w483633, w270907⟩ := ih fun w hw => hT w (Finset.mem_insert_of_mem hw)
    obtain ⟨y, hy, hvy, w355322⟩ :=
      w356159 v w' (Ne.symm (hT w' (Finset.mem_insert_self _ _)))
    have w463283 : ∀ w ∈ T, ((w.v121985 y).natAbs : ℤ) + 1 ≤ ((1 + ∑ u ∈ T, ((u.v121985 y).natAbs + 1) : ℕ) : ℤ) := by
      intro w hw
      have := Finset.single_le_sum (f := fun u : w877358 k K => (u.v121985 y).natAbs + 1)
        (fun _ _ => Nat.zero_le _) hw
      have h' : (w.v121985 y).natAbs + 1 ≤ 1 + ∑ u ∈ T, ((u.v121985 y).natAbs + 1) := by omega
      exact_mod_cast h'
    set M : ℕ := 1 + ∑ u ∈ T, ((u.v121985 y).natAbs + 1) with hM
    have hM1 : (1 : ℤ) ≤ M := by rw [hM]; exact_mod_cast Nat.le_add_right 1 _
    have w926280 : z ^ M ≠ 0 := pow_ne_zero _ hz
    rcases lt_trichotomy (w'.v121985 z) 0 with hneg | w579418 | hpos
    · refine ⟨z, hz, w483633, fun w hw => ?_⟩
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact hneg
      · exact w270907 w hw
    · refine ⟨z ^ M * y, mul_ne_zero w926280 hy, ?_, fun w hw => ?_⟩
      · rw [v.v232594 w926280 hy, w877358.v182947]; nlinarith
      · rw [w.v232594 w926280 hy, w877358.v182947]
        rcases Finset.mem_insert.1 hw with rfl | hw
        · rw [w579418]; simpa using w355322
        · have h1 := w463283 w hw
          have h2 := w270907 w hw
          have h3 : w.v121985 y ≤ ((w.v121985 y).natAbs : ℤ) := Int.le_natAbs
          nlinarith
    · have w472461 : ∀ w ∈ T, (M : ℤ) * w.v121985 z < w.v121985 y := by
        intro w hw
        have h1 := w463283 w hw
        have h2 := w270907 w hw
        have h3 : -((w.v121985 y).natAbs : ℤ) ≤ w.v121985 y := by
          have := Int.natAbs_neg (w.v121985 y) ▸ Int.le_natAbs (a := -w.v121985 y); omega
        nlinarith
      have w098949 : w'.v121985 y < w'.v121985 (z ^ M) := by rw [w877358.v182947]; nlinarith
      obtain ⟨w713276, w840514⟩ := w027443 w' hy w926280 w098949
      refine ⟨y + z ^ M, w713276, ?_, fun w hw => ?_⟩
      · have hg : v.w961495 (y + z ^ M) 1 := by
          refine w877358.w961495.add ((v.v364476 hy).2 (by omega)) ((v.v364476 w926280).2 ?_)
          rw [w877358.v182947]; nlinarith
        rw [v.v364476 w713276] at hg
        omega
      · rcases Finset.mem_insert.1 hw with rfl | hw
        · rw [w840514]; exact w355322
        · have h4 : w.v121985 (z ^ M) < w.v121985 y := by rw [w877358.v182947]; exact w472461 w hw
          obtain ⟨_, hwe⟩ := w027443                       w w926280 hy h4
          rw [add_comm, hwe, w877358.v182947]
          have h2 := w270907 w hw
          nlinarith

theorem w998026 (s : Finset (w877358 k K)) (v : w877358 k K) (w573381 : v ∈ s) :
    ∃ e : K, v.val (e - 1) < 1 ∧ ∀ w ∈ s, w ≠ v → w.val e < 1 := by
  classical
  obtain ⟨z, hz, w483633, w270907⟩ :=
    w243625 v (s.erase v) (fun w hw => Finset.ne_of_mem_erase hw)
  have h1 := w027443 v one_ne_zero hz (by simpa using w483633)
  refine ⟨(1 + z)⁻¹, ?_, fun w hw hwv => ?_⟩
  · have he : (1 + z)⁻¹ - 1 = -z * (1 + z)⁻¹ := by
      calc (1 + z)⁻¹ - 1 = (1 - (1 + z)) * (1 + z)⁻¹ := by rw [sub_mul, one_mul, mul_inv_cancel₀ h1.1]
        _ = -z * (1 + z)⁻¹ := by ring
    have hn : -z * (1 + z)⁻¹ ≠ 0 := mul_ne_zero (neg_ne_zero.2 hz) (inv_ne_zero h1.1)
    rw [he, w239216 v hn, v.v232594 (neg_ne_zero.2 hz) (inv_ne_zero h1.1),
      w877358.v755959, w877358.w926864, h1.2, w877358.v976526]
    omega
  · have hwz := w270907 w (Finset.mem_erase.2 ⟨hwv, hw⟩)
    have h2 := w027443 w hz one_ne_zero (by simpa using hwz)
    rw [add_comm] at h2
    rw [w239216 w (inv_ne_zero h2.1), w877358.w926864, h2.2]
    omega
theorem w985215 (F : IntermediateField k K) [FiniteDimensional F K] (S : Set (w877358 k K))
    (h : ∀ v ∈ S, ∀ w ∈ S, ∀ c ∈ F, v.val c ≤ 1 → w.val c ≤ 1) (s : Finset (w877358 k K)) (hs : ↑s ⊆ S) :
    s.card ≤ Module.finrank F K := by
  classical
  choose e he using fun v : s => w998026 s v.1 v.2
  have hli : LinearIndependent F (fun v : s => e v) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra w713276
    push Not at w713276
    obtain ⟨i0, w802658⟩ := w713276
    obtain ⟨w271445, -, hj0⟩ := Finset.exists_max_image Finset.univ (fun j : s => i0.1.val ((g j : F) : K))
      ⟨i0, Finset.mem_univ _⟩
    have w934268 : ((g i0 : F) : K) ≠ 0 := by simpa using w802658
    have w175895 : ((g w271445 : F) : K) ≠ 0 := by
      intro hz
      have := hj0 i0 (Finset.mem_univ _)
      rw [hz, map_zero] at this
      exact w934268 ((Valuation.zero_iff _).1 (le_antisymm this zero_le))
    set d : s → K := fun j => ((g j : F) : K) / ((g w271445 : F) : K) with hd
    have w418463 : ∀ j, d j ∈ F := fun j => div_mem (g j).2 (g w271445).2
    have w672845 : ∀ j, w271445.1.val (d j) ≤ 1 := by
      intro j
      apply h i0.1 (hs i0.2) w271445.1 (hs w271445.2) _ (w418463 j)
      rw [hd]; dsimp only
      rw [map_div₀]
      exact div_le_one_of_le₀ (hj0 j (Finset.mem_univ _)) zero_le
    have hsum : ∑ j, d j * e j = 0 := by
      have : ∑ j, ((g j : F) : K) * e j = 0 := by
        simpa [Algebra.smul_def] using hg
      rw [hd]; dsimp only
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, this, zero_div]
    have w603298 : d w271445 = 1 := div_self w175895
    have hlt : w271445.1.val (∑ j, d j * e j - 1) < 1 := by
      have heq : ∑ j, d j * e j - 1 = ∑ j, (d j * e j - if j = w271445 then 1 else 0) := by
        rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ w271445]; simp
      rw [heq]
      apply Valuation.map_sum_lt _ one_ne_zero
      intro j _
      by_cases hj : j = w271445
      · subst hj; simpa [w603298] using (he j).1
      · simp only [hj, ite_false, sub_zero, map_mul]
        have h2 := (he j).2 w271445.1 w271445.2 (fun hh => hj (Subtype.ext hh.symm))
        calc w271445.1.val (d j) * w271445.1.val (e j) ≤ 1 * w271445.1.val (e j) :=
              mul_le_mul_of_nonneg_right (w672845 j) zero_le
          _ < 1 := by rw [one_mul]; exact h2
    rw [hsum, zero_sub, Valuation.map_neg, map_one] at hlt
    exact lt_irrefl _ hlt
  have := hli.fintype_card_le_finrank
  simpa using this

theorem w846950 (F : IntermediateField k K) [FiniteDimensional F K] (S : Set (w877358 k K))
    (h : ∀ v ∈ S, ∀ w ∈ S, ∀ c ∈ F, v.val c ≤ 1 → w.val c ≤ 1) : S.Finite := by
  by_contra hinf
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (Module.finrank F K + 1)
  have := w985215 F S h s hs
  omega
theorem w619215 {E : Type} [Field E] [Algebra k E] {n : ℕ} (r : Fin n → E)
    [Algebra.IsAlgebraic (Algebra.adjoin k (Set.range r)) E]
    (w592256 : (n : Cardinal) ≤ Algebra.trdeg k E + 1) (w578199 : ¬ AlgebraicIndependent k r) :
    ∃ i : Fin n, AlgebraicIndependent k fun x : {j // j ≠ i} => r x := by
  classical
  obtain ⟨t, w082701, ht⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.range r)
  have hcard : Cardinal.mk t = Algebra.trdeg k E := ht.cardinalMk_eq_trdeg
  choose g hg using fun x : t => w082701 x.2
  have hginj : Function.Injective g := fun x y hxy =>
    Subtype.ext (by rw [← hg x, ← hg y, hxy])
  have hmem : ∀ j ∈ Set.range g, r j ∈ t := by
    rintro j ⟨x, rfl⟩
    rw [hg]
    exact x.2
  have key : ∀ P : Fin n → Prop, (∀ j, P j → j ∈ Set.range g) →
      AlgebraicIndependent k fun x : {j // P j} => r x := by
    intro P hP
    let ψ : {j // P j} → t := fun x => ⟨r x, hmem x (hP x x.2)⟩
    have hψ : Function.Injective ψ := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩ hab
      obtain ⟨x, rfl⟩ := hP a ha
      obtain ⟨y, rfl⟩ := hP b hb
      have hxy : x = y := by
        apply Subtype.ext
        have := congrArg Subtype.val hab
        simpa [ψ, hg] using this
      subst hxy
      rfl
    exact ht.1.comp ψ hψ
  have tfin : t.Finite := (Set.finite_range r).subset w082701
  have := tfin.to_subtype
  have hn : n ≤ Nat.card t + 1 := by
    have h1 : ((n : ℕ) : Cardinal) ≤ ((Nat.card t + 1 : ℕ) : Cardinal) := by
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_card, hcard]
      exact w592256
    exact_mod_cast h1
  have w840286 : Nat.card (Set.range g) = Nat.card t := Nat.card_range_of_injective hginj
  obtain ⟨i, hi⟩ : ∃ i, i ∉ Set.range g := by
    by_contra w264725
    push Not at w264725
    apply w578199
    exact (key (fun j => j ∈ Set.range g) fun j hj => hj).comp (fun j => ⟨j, w264725 j⟩)
      (fun a b h => congrArg Subtype.val h)
  refine ⟨i, key _ ?_⟩
  intro j hji
  by_contra hj
  have hsub : Set.range g ⊆ ({i, j}ᶜ : Set (Fin n)) := by
    intro x hx hx'
    rcases hx' with rfl | hx'
    · exact hi hx
    · rw [Set.mem_singleton_iff] at hx'
      subst hx'
      exact hj hx
  have hle : Nat.card (Set.range g) ≤ Nat.card ({i, j}ᶜ : Set (Fin n)) :=
    Nat.card_mono (Set.toFinite _) hsub
  have hc := Set.ncard_add_ncard_compl ({i, j} : Set (Fin n))
  rw [Set.ncard_pair (Ne.symm hji), Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  rw [← Nat.card_coe_set_eq ({i, j}ᶜ : Set (Fin n))] at hc
  omega
theorem w373327 {E : Type} [Field E] [Algebra k E] {n : ℕ}
    (f h : MvPolynomial (Fin n) k) (hf : Irreducible f) (r : Fin n → E) (hr : aeval r f = 0)
    (hh : aeval r h = 0) (i : Fin n) (hi : AlgebraicIndependent k fun x : {j // j ≠ i} => r x) :
    f ∣ h := by
  classical
  let e : MvPolynomial (Fin n) k ≃ₐ[k] Polynomial (MvPolynomial {j // j ≠ i} k) :=
    (renameEquiv k (Equiv.optionSubtypeNe i).symm).trans (optionEquivLeft k {j // j ≠ i})
  let φ : MvPolynomial {j // j ≠ i} k →+* E := (aeval fun x : {j // j ≠ i} => r x).toRingHom
  have hφ : Function.Injective φ := hi
  have heX : ∀ j, Polynomial.eval₂ φ (r i) (e (X j)) = r j := by
    intro j
    by_cases hj : j = i
    · subst hj
      simp [e, Equiv.optionSubtypeNe_symm_self, optionEquivLeft_X_none]
    · simp [e, Equiv.optionSubtypeNe_symm_of_ne hj, optionEquivLeft_X_some, φ]
  have heval : ∀ P, Polynomial.eval₂ φ (r i) (e P) = aeval r P := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a => simp [e, φ, optionEquivLeft_C]
    | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, Polynomial.eval₂_mul, hp, heX, aeval_X]
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : FractionRing (MvPolynomial {j // j ≠ i} k) →+* E,
      Φ.comp (algebraMap _ _) = φ :=
    ⟨IsFractionRing.lift hφ, RingHom.ext fun x => by
      rw [RingHom.comp_apply]; exact IsFractionRing.lift_algebraMap hφ x⟩
  have w920822 : ∀ P, Polynomial.eval₂ Φ (r i)
      ((e P).map (algebraMap _ (FractionRing (MvPolynomial {j // j ≠ i} k)))) = aeval r P := by
    intro P
    rw [Polynomial.eval₂_map, hΦ, heval]
  have w857105 : Irreducible (e f) := hf.map e
  have w591794 : (e f).natDegree ≠ 0 := by
    intro h0
    rw [Polynomial.natDegree_eq_zero] at h0
    obtain ⟨c, hc⟩ := h0
    have h1 : φ c = 0 := by rw [← hr, ← heval, ← hc, Polynomial.eval₂_C]
    have hc0 : c = 0 := hφ (by rw [h1, map_zero])
    apply hf.ne_zero
    apply e.injective
    rw [map_zero, ← hc, hc0, map_zero]
  have w193707 : (e f).IsPrimitive := w857105.isPrimitive w591794
  have w309168 := (w193707.irreducible_iff_irreducible_map_fraction_map
    (K := FractionRing (MvPolynomial {j // j ≠ i} k))).mp w857105
  have hdvd : (e f).map (algebraMap _ (FractionRing (MvPolynomial {j // j ≠ i} k))) ∣
      (e h).map (algebraMap _ (FractionRing (MvPolynomial {j // j ≠ i} k))) := by
    by_contra hnd
    obtain ⟨a, b, hab⟩ := w309168.coprime_iff_not_dvd.mpr hnd
    have h2 := congrArg (Polynomial.eval₂ Φ (r i)) hab
    rw [Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, w920822, w920822, hr, hh,
      Polynomial.eval₂_one] at h2
    simp at h2
  have h3 := w193707.dvd_of_fraction_map_dvd_fraction_map hdvd
  simpa using map_dvd e.symm h3
theorem w640654 {n : ℕ} (f : MvPolynomial (Fin n) k) (hf : Irreducible f) [Algebra k L]
    (r : Fin n → L) (hr : aeval r f = 0)
    (w592256 : (n : Cardinal) ≤ Algebra.trdeg k (adjoin k (Set.range r)) + 1)
    (h : MvPolynomial (Fin n) k) (hh : aeval r h = 0) : f ∣ h := by
  classical
  let r' : Fin n → adjoin k (Set.range r) := fun j => ⟨r j, subset_adjoin k _ ⟨j, rfl⟩⟩
  have w107972 : ∀ P : MvPolynomial (Fin n) k, ((aeval r' P : adjoin k (Set.range r)) : L) = aeval r P := by
    intro P
    change (adjoin k (Set.range r)).val (aeval r' P) = aeval r P
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rfl
  have hr' : aeval r' f = 0 := Subtype.ext (by rw [w107972, hr]; rfl)
  have hh' : aeval r' h = 0 := Subtype.ext (by rw [w107972, hh]; rfl)
  have hmem : ∀ P : MvPolynomial (Fin n) k, aeval r' P ∈ Algebra.adjoin k (Set.range r') := by
    intro P
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range r')) (adjoin k (Set.range r)) := by
    constructor
    intro x
    obtain ⟨a, ha, b, hb, hab⟩ := mem_adjoin_iff_div.mp x.2
    rw [Algebra.adjoin_range_eq_range_aeval] at ha hb
    obtain ⟨P, rfl⟩ := ha
    obtain ⟨Q, rfl⟩ := hb
    have hx : x = aeval r' P * (aeval r' Q)⁻¹ := by
      apply Subtype.ext
      rw [IntermediateField.coe_mul, IntermediateField.coe_inv, w107972, w107972, ← div_eq_mul_inv]
      exact hab
    rw [hx]
    exact (isAlgebraic_algebraMap (⟨_, hmem P⟩ : Algebra.adjoin k (Set.range r'))).mul
      (isAlgebraic_algebraMap (⟨_, hmem Q⟩ : Algebra.adjoin k (Set.range r'))).inv
  have w578199 : ¬ AlgebraicIndependent k r' := by
    intro hind
    apply hf.ne_zero
    apply hind
    rw [hr', map_zero]
  obtain ⟨i, hi⟩ := w619215 r' w592256 w578199
  exact w373327 f h hf r' hr' hh' i hi

theorem w696694 {s : ℕ} (A : Subalgebra k K) (g : MvPolynomial (Fin s) k →ₐ[k] A)
    (hint : g.IsIntegral) (S : Type) [CommRing S] [Algebra k S] [Algebra S K] [IsScalarTower k S K]
    (φ : MvPolynomial (Fin s) k →ₐ[k] S) (hφ : ∀ i, algebraMap S K (φ (X i)) = g (X i)) (a : A) :
    IsIntegral S (a : K) := by
  obtain ⟨p, hp, he⟩ := hint a
  refine ⟨p.map φ.toRingHom, hp.map _, ?_⟩
  have hc : (algebraMap S K).comp φ.toRingHom = A.val.toRingHom.comp g.toRingHom := by
    have : (IsScalarTower.toAlgHom k S K).comp φ = A.val.comp g := by
      apply MvPolynomial.algHom_ext
      intro i
      simpa using hφ i
    exact congrArg AlgHom.toRingHom this
  rw [Polynomial.eval₂_map, hc]
  have := Polynomial.hom_eval₂ p g.toRingHom A.val.toRingHom a
  simp only [AlgHom.toRingHom_eq_coe] at this he ⊢
  exact this.symm.trans (by rw [he, map_zero])

theorem w719546 (t : ι → K) [FiniteDimensional (adjoin k (Set.range t)) K] :
    ∃ (n : ℕ) (x : Fin n → K), AlgebraicIndependent k x ∧ (∀ i, x i ∈ Algebra.adjoin k (Set.range t)) ∧
      (∀ i, IsIntegral (Algebra.adjoin k (Set.range x)) (t i)) ∧ FiniteDimensional (adjoin k (Set.range x)) K := by
  classical
  have : Algebra.FiniteType k (Algebra.adjoin k (Set.range t)) :=
    Algebra.FiniteType.adjoin_of_finite (Set.finite_range t)
  obtain ⟨s, g, hg, hint⟩ := exists_integral_inj_algHom_of_fg k (Algebra.adjoin k (Set.range t))
  set x : Fin s → K := fun i => (g (X i) : K) with hx
  have htA : ∀ i, t i ∈ Algebra.adjoin k (Set.range t) := fun i => Algebra.subset_adjoin ⟨i, rfl⟩
  have w915935 : ∀ i, IsIntegral (Algebra.adjoin k (Set.range x)) (t i) := by
    intro i
    have := w696694 (Algebra.adjoin k (Set.range t)) g hint
      (Algebra.adjoin k (Set.range x))
      (MvPolynomial.aeval fun j => (⟨x j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : Algebra.adjoin k (Set.range x)))
      (fun j => by simp [hx]) ⟨t i, htA i⟩
    simpa using this
  have w896111 : ∀ i, IsIntegral (adjoin k (Set.range x)) (t i) := by
    intro i
    have := w696694 (Algebra.adjoin k (Set.range t)) g hint
      (adjoin k (Set.range x))
      (MvPolynomial.aeval fun j => (⟨x j, subset_adjoin k _ ⟨j, rfl⟩⟩ : adjoin k (Set.range x)))
      (fun j => by simp [hx]) ⟨t i, htA i⟩
    simpa using this
  refine ⟨s, x, ?_, fun i => (g (X i)).2, w915935, ?_⟩
  · have := (MvPolynomial.algebraicIndependent_X (Fin s) k).map'
      (f := (Algebra.adjoin k (Set.range t)).val.comp g) (by simpa using Subtype.val_injective.comp hg)
    simpa [hx, Function.comp_def] using this
  · set E := adjoin k (Set.range x)
    set E' := IntermediateField.adjoin E (Set.range t)
    have : FiniteDimensional E E' :=
      IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact w896111 i)
    have hle : ∀ y ∈ adjoin k (Set.range t), y ∈ E' := by
      intro y hy
      have h2 : adjoin k (Set.range t) ≤ E'.restrictScalars k := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact IntermediateField.subset_adjoin E _ ⟨i, rfl⟩
      exact h2 hy
    let ψ : adjoin k (Set.range t) →+* E' :=
      { toFun := fun a => ⟨a, hle a a.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    let _ : Algebra (adjoin k (Set.range t)) E' := ψ.toAlgebra
    have : IsScalarTower (adjoin k (Set.range t)) E' K :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have : Module.Finite E' K := Module.Finite.of_restrictScalars_finite (adjoin k (Set.range t)) E' K
    exact Module.Finite.trans E' K

theorem w913092 (v : w877358 k K) (w573381 : ∀ i, v.w961495 (t i) 0) (z : K)
    (hz : IsIntegral (Algebra.adjoin k (Set.range t)) z) : v.val z ≤ 1 := by
  let S' : Subalgebra k K := { (w770264 v).toSubring with algebraMap_mem' := w509576 v }
  have hle : Algebra.adjoin k (Set.range t) ≤ S' := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    show v.val (t i) ≤ 1
    exact v.w000389.mp (w573381 i)
  let φ : Algebra.adjoin k (Set.range t) →+* w770264 v :=
    (algebraMap (Algebra.adjoin k (Set.range t)) K).codRestrict (w770264 v) (fun a => hle a.2)
  have hz' : IsIntegral (w770264 v) z := by
    have := IsIntegral.map_of_comp_eq φ (RingHom.id K) (RingHom.ext fun a => rfl) hz
    simpa using this
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hz'
  have : z ∈ w770264 v := hy ▸ y.2
  exact this

theorem w358486 (a : K) (ha : a ∈ Algebra.adjoin k (Set.range t)) (ha0 : a ≠ 0) :
    {v : w877358 k K | w764325 t v ∧ v.val a < 1}.Finite := by
  classical
  obtain ⟨n, x, hind, hxA, hint, hfin⟩ := w719546 (k := k) t
  have hAB : Algebra.adjoin k (Set.range t) ≤
      (integralClosure (Algebra.adjoin k (Set.range x)) K).restrictScalars k := by
    rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact hint i
  have w239411 : IsIntegral (Algebra.adjoin k (Set.range x)) a := hAB ha
  obtain ⟨y, hy0, hyi⟩ := (w239411.isAlgebraic.inv).exists_integral_multiple
  obtain ⟨c, hc⟩ : ∃ c : MvPolynomial (Fin n) k, aeval x c = (y : K) := by
    have h : ∀ z ∈ Algebra.adjoin k (Set.range x), ∃ c : MvPolynomial (Fin n) k, aeval x c = z := by
      intro z hz
      rw [Algebra.adjoin_range_eq_range_aeval] at hz
      exact hz
    exact h _ y.2
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hy0 (Subtype.ext (by simpa using hc.symm))
  have hxv : ∀ v : w877358 k K, w764325 t v → ∀ i, v.w961495 (x i) 0 := fun v w573381 i =>
    v.w000389.mpr (w913092 t v w573381.1 _ (isIntegral_algebraMap (x := (⟨x i, hxA i⟩ :
      Algebra.adjoin k (Set.range t)))))
  have hle : ∀ v : w877358 k K, w764325 t v → ∀ h : MvPolynomial (Fin n) k, v.val (aeval x h) ≤ 1 :=
    fun v w573381 h => v.w000389.mp (E291425.w877358.w961495.aeval (hxv v w573381) h)
  have w144612 : ∀ v : w877358 k K, w764325 t v → v.val a < 1 → v.val (aeval x c) < 1 := by
    intro v w573381 hva
    have := hfin
    have hz := w913092 x v (hxv v w573381) _ hyi
    rw [hc]
    have e : (y : K) = a * (y • a⁻¹) := by
      rw [Subalgebra.smul_def, smul_eq_mul]; field_simp
    rw [e, map_mul]
    calc v.val a * v.val (y • a⁻¹) ≤ v.val a * 1 := mul_le_mul' le_rfl hz
      _ < 1 := by simpa using hva
  have hfac : ∀ v : w877358 k K, w764325 t v → v.val (aeval x c) < 1 →
      ∃ f ∈ UniqueFactorizationMonoid.factors c, v.val (aeval x f) < 1 := by
    intro v w573381 hlt
    by_contra hno
    push Not at hno
    have w728137 : ∀ s : Multiset (MvPolynomial (Fin n) k), (∀ f ∈ s, 1 ≤ v.val (aeval x f)) →
        v.val (aeval x s.prod) = 1 := by
      intro s
      induction s using Multiset.induction_on with
      | empty => intro _; simp
      | cons f s ih =>
        intro hs
        rw [Multiset.prod_cons, map_mul, map_mul, ih fun g hg => hs g (Multiset.mem_cons_of_mem hg),
          mul_one]
        exact le_antisymm (hle v w573381 f) (hs f (Multiset.mem_cons_self f s))
    obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hc0
    have hu1 : v.val (aeval x (u : MvPolynomial (Fin n) k)) = 1 := by
      have h1 := hle v w573381 (u : MvPolynomial (Fin n) k)
      have h2 := hle v w573381 (↑u⁻¹ : MvPolynomial (Fin n) k)
      have h3 : v.val (aeval x (u : MvPolynomial (Fin n) k)) * v.val (aeval x (↑u⁻¹ : MvPolynomial (Fin n) k)) = 1 := by
        rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
      by_contra w713276
      have := lt_of_le_of_ne h1 w713276
      have := mul_lt_one_of_lt_of_le this h2
      rw [h3] at this
      exact lt_irrefl _ this
    rw [← hu, map_mul, map_mul, w728137 _ hno, hu1, one_mul] at hlt
    exact lt_irrefl _ hlt
  have hS : ∀ f ∈ UniqueFactorizationMonoid.factors c,
      {v : w877358 k K | w764325 t v ∧ v.val (aeval x f) < 1}.Finite := by
    intro f hf
    have hirr : Irreducible f := UniqueFactorizationMonoid.irreducible_of_factor f hf
    have w441061 : ∀ v : w877358 k K, w764325 t v → v.val (aeval x f) < 1 →
        ∀ h : MvPolynomial (Fin n) k, v.val (aeval x h) < 1 ↔ f ∣ h := by
      intro v w573381 hvf h
      constructor
      · intro hh
        have hr : ∀ g : MvPolynomial (Fin n) k, v.val (aeval x g) < 1 →
            aeval (fun i => v040221 v (x i)) g = 0 := fun g hg => by
          rw [← w566876 v x (hxv v w573381) g,
            w545011 v _ (E291425.w877358.w961495.aeval (hxv v w573381) g)]
          exact hg
        refine w640654 f hirr (fun i => v040221 v (x i)) (hr f hvf) ?_ h (hr h hh)
        have h1 : (n : Cardinal) ≤ Algebra.trdeg k K := by
          simpa using hind.cardinalMk_le_trdeg
        have h2 := w766924 t x v (hxv v w573381) w573381.1 hint
        rw [← w573381.2] at h1
        exact h1.trans (by rw [add_comm, add_comm _ 1]; exact add_le_add_right h2 1)
      · rintro ⟨q, rfl⟩
        rw [map_mul, map_mul]
        calc v.val (aeval x f) * v.val (aeval x q) ≤ v.val (aeval x f) * 1 :=
              mul_le_mul' le_rfl (hle v w573381 q)
          _ < 1 := by simpa using hvf
    have := hfin
    refine w846950 (adjoin k (Set.range x)) _ ?_
    rintro v ⟨w573381, hvf⟩ w ⟨hw, hwf⟩ c' hc' h1
    exact w700322 x f hirr v w (hxv v w573381) (hxv w hw) (w441061 v w573381 hvf)
      (w441061 w hw hwf) c' hc' h1
  refine (Set.Finite.biUnion (UniqueFactorizationMonoid.factors c).toFinset.finite_toSet
    fun f hf => hS f (Multiset.mem_toFinset.mp hf)).subset ?_
  rintro v ⟨w573381, hva⟩
  obtain ⟨f, hf, hvf⟩ := hfac v w573381 (w144612 v w573381 hva)
  exact Set.mem_biUnion (Multiset.mem_toFinset.mpr hf) ⟨w573381, hvf⟩

theorem w903357 {g : K} (hg : g ≠ 0) : {v : w877358 k K | w764325 t v ∧ v.v121985 g ≠ 0}.Finite := by
  have halg : ∀ z : K, IsAlgebraic (Algebra.adjoin k (Set.range t)) z := fun z =>
    isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic z)
  obtain ⟨w223984, hy1, hi1⟩ := (halg g).exists_integral_multiple
  obtain ⟨y2, hy2, w264240⟩ := (halg g⁻¹).exists_integral_multiple
  have n1 : (w223984 : K) ≠ 0 := fun h => hy1 (Subtype.ext h)
  have w570428 : (y2 : K) ≠ 0 := fun h => hy2 (Subtype.ext h)
  refine ((w358486 t (w223984 : K) w223984.2 n1).union
    (w358486 t (y2 : K) y2.2 w570428)).subset ?_
  rintro v ⟨w573381, w472461⟩
  have w674330 := w913092 t v w573381.1 _ hi1
  have w399631 := w913092 t v w573381.1 _ w264240
  rw [Subalgebra.smul_def, smul_eq_mul, map_mul] at w674330 w399631
  have w961853 : v.val g ≠ 0 := by simpa using hg
  rcases lt_or_gt_of_ne w472461 with h | h
  · left
    refine ⟨w573381, ?_⟩
    have : 1 < v.val g := by
      rw [v.v994837 hg, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    by_contra hc
    push Not at hc
    exact absurd (lt_of_lt_of_le (one_lt_mul_of_le_of_lt hc this) w674330) (lt_irrefl _)
  · right
    refine ⟨w573381, ?_⟩
    have : 1 < v.val g⁻¹ := by
      rw [map_inv₀, v.v994837 hg]
      rw [← WithZero.exp_neg, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
    by_contra hc
    push Not at hc
    exact absurd (lt_of_lt_of_le (one_lt_mul_of_le_of_lt hc this) w399631) (lt_irrefl _)
open Classical WithZero in
theorem w583946 {R : Type} [CommRing R] [IsDomain R] [WfDvdMonoid R]
    (p : R) (hp : Prime p) :
    ∃ w : Valuation R ℤᵐ⁰, ∀ a : R, a ≠ 0 → w a = exp (-(multiplicity p a : ℤ)) := by
  have fin : ∀ a : R, a ≠ 0 → FiniteMultiplicity p a := fun a ha => FiniteMultiplicity.of_prime_left hp ha
  refine ⟨{ toFun := fun a => if a = 0 then 0 else exp (-(multiplicity p a : ℤ))
            map_zero' := by simp
            map_one' := by simp [multiplicity_one_right]
            map_mul' := ?_
            map_add_le_max' := ?_ }, fun a ha => ite_eq_right ha⟩
  · intro x y
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [ite_eq_right (mul_ne_zero hx hy), ite_eq_right hx, ite_eq_right hy]
    rw [multiplicity_mul hp (fin _ (mul_ne_zero hx hy)), ← exp_add]
    congr 1
    push_cast
    ring
  · intro x y
    by_cases hxy : x + y = 0
    · simp [hxy]
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    simp only [ite_eq_right hxy, ite_eq_right hx, ite_eq_right hy]
    rcases le_total (multiplicity p x) (multiplicity p y) with h | h
    · apply le_max_of_le_left
      rw [exp_le_exp, neg_le_neg_iff, Nat.cast_le]
      apply (fin _ hxy).le_multiplicity_of_pow_dvd
      exact dvd_add (pow_multiplicity_dvd p x) ((pow_dvd_pow p h).trans (pow_multiplicity_dvd p y))
    · apply le_max_of_le_right
      rw [exp_le_exp, neg_le_neg_iff, Nat.cast_le]
      apply (fin _ hxy).le_multiplicity_of_pow_dvd
      exact dvd_add ((pow_dvd_pow p h).trans (pow_multiplicity_dvd p x)) (pow_multiplicity_dvd p y)

open WithZero in
theorem w142830 {m : ℕ} (p : MvPolynomial (Fin m) k) (hp : Irreducible p) :
    ∃ v : w877358 k (FractionRing (MvPolynomial (Fin m) k)), ∀ a : MvPolynomial (Fin m) k,
      v.val (algebraMap _ _ a) ≤ 1 ∧ (v.val (algebraMap _ _ a) < 1 ↔ p ∣ a) := by
  have hpr : Prime p := hp.prime
  have fin : ∀ a : MvPolynomial (Fin m) k, a ≠ 0 → FiniteMultiplicity p a :=
    fun a ha => FiniteMultiplicity.of_prime_left hpr ha
  obtain ⟨w, hw⟩ := w583946 p hpr
  have hS : nonZeroDivisors (MvPolynomial (Fin m) k) ≤ w.supp.primeCompl := fun a ha => by
    rw [Ideal.mem_primeCompl_iff, Valuation.mem_supp_iff, hw a (nonZeroDivisors.ne_zero ha)]
    exact exp_ne_zero
  set w479769 := w.extendToLocalization hS (FractionRing (MvPolynomial (Fin m) k)) with w263956
  have key : ∀ a, w479769 (algebraMap _ _ a) = w a := fun a =>
    Valuation.extendToLocalization_apply_map_apply _ _ _ _
  have hmp : multiplicity p p = 1 := by
    have h1 := (fin p hpr.ne_zero).pow_dvd_iff_le_multiplicity (k := 1)
    have h2 := (fin p hpr.ne_zero).pow_dvd_iff_le_multiplicity (k := 2)
    rw [pow_one] at h1
    have a1 : 1 ≤ multiplicity p p := h1.1 dvd_rfl
    have a2 : ¬ 2 ≤ multiplicity p p := fun h => by
      obtain ⟨c, hc⟩ := h2.2 h
      have : p * (p * c - 1) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, ← pow_two, ← hc, sub_self]
      rcases mul_eq_zero.1 this with h0 | h0
      · exact hpr.ne_zero h0
      · exact hpr.not_isUnit (isUnit_iff_exists_inv.2 ⟨_, sub_eq_zero.1 h0⟩)
    omega
  have hu : w479769 (algebraMap _ _ p) = exp (-1) := by
    rw [key, hw p hpr.ne_zero, hmp]; rfl
  have hu0 : algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k)) p ≠ 0 :=
    (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hpr.ne_zero))
  have hui : w479769 (algebraMap _ _ p)⁻¹ = exp 1 := by
    rw [map_inv₀, hu]
    apply inv_eq_of_mul_eq_one_left
    rw [← exp_add]; rfl
  refine ⟨⟨w479769, ?_, ?_⟩, fun a => ?_⟩
  · intro x
    induction x using WithZero.expRecOn with
    | zero => exact ⟨0, map_zero _⟩
    | exp n =>
      obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg n
      · refine ⟨(algebraMap _ _ p)⁻¹ ^ j, ?_⟩
        rw [map_pow, hui, ← exp_nsmul, nsmul_one]
      · refine ⟨(algebraMap _ _ p) ^ j, ?_⟩
        rw [map_pow, hu, ← exp_nsmul]
        congr 1
        simp
  · intro c hc
    rw [IsScalarTower.algebraMap_apply k (MvPolynomial (Fin m) k), key, MvPolynomial.algebraMap_eq,
      hw _ (by simpa using hc), multiplicity_of_isUnit_right ((Ne.isUnit hc).map (MvPolynomial.C : k →+* MvPolynomial (Fin m) k))]
    rfl
  · by_cases ha : a = 0
    · subst ha
      simp
    rw [key, hw a ha, ← exp_zero, exp_le_exp, exp_lt_exp]
    refine ⟨by omega, ?_⟩
    have h1 := (fin a ha).pow_dvd_iff_le_multiplicity (k := 1)
    rw [pow_one] at h1
    rw [h1]
    omega

theorem w254919 {m : ℕ} (c : FractionRing (MvPolynomial (Fin m) k))
    (hc : c ∉ Set.range (algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k)))) :
    ∃ p : MvPolynomial (Fin m) k, Irreducible p ∧ ∀ v : w877358 k (FractionRing (MvPolynomial (Fin m) k)),
      (∀ a : MvPolynomial (Fin m) k, v.val (algebraMap _ _ a) ≤ 1 ∧ (v.val (algebraMap _ _ a) < 1 ↔ p ∣ a)) →
      ¬ v.w961495 c 0 := by
  have hd : ¬ IsUnit ((IsFractionRing.den (MvPolynomial (Fin m) k) c : MvPolynomial (Fin m) k)) := by
    rw [IsFractionRing.isUnit_den_iff]
    rintro ⟨a, ha⟩
    exact hc ⟨a, ha⟩
  have w579870 : ((IsFractionRing.den (MvPolynomial (Fin m) k) c : MvPolynomial (Fin m) k)) ≠ 0 :=
    nonZeroDivisors.ne_zero (IsFractionRing.den (MvPolynomial (Fin m) k) c).2
  obtain ⟨p, hp, hpd⟩ := WfDvdMonoid.exists_irreducible_factor hd w579870
  refine ⟨p, hp, fun v w573381 hvc => ?_⟩
  have hpn : ¬ p ∣ IsFractionRing.num (MvPolynomial (Fin m) k) c := fun h =>
    hp.not_isUnit ((IsFractionRing.num_den_reduced (MvPolynomial (Fin m) k) c) h hpd)
  have h1 := (w573381 (IsFractionRing.den (MvPolynomial (Fin m) k) c)).2.2 hpd
  have h2 : v.val (algebraMap _ (FractionRing (MvPolynomial (Fin m) k))
      (IsFractionRing.num (MvPolynomial (Fin m) k) c)) = 1 :=
    le_antisymm (w573381 _).1 (not_lt.1 fun h => hpn ((w573381 _).2.1 h))
  have h3 := IsFractionRing.mk'_num_den' (MvPolynomial (Fin m) k) c
  rw [w877358.w000389] at hvc
  have h4 : v.val c * v.val (algebraMap _ (FractionRing (MvPolynomial (Fin m) k))
      (IsFractionRing.den (MvPolynomial (Fin m) k) c : MvPolynomial (Fin m) k)) = 1 := by
    rw [← h2, ← map_mul, IsFractionRing.num_mul_den_eq_num_iff_eq.2 rfl]
  have h5 : v.val c * v.val (algebraMap _ (FractionRing (MvPolynomial (Fin m) k))
      (IsFractionRing.den (MvPolynomial (Fin m) k) c : MvPolynomial (Fin m) k)) < 1 :=
    (mul_le_mul_of_nonneg_right hvc zero_le').trans_lt (by rw [one_mul]; exact h1)
  rw [h4] at h5
  exact lt_irrefl _ h5

theorem w787883 {Ω : Type} [Field Ω] [Algebra k Ω] (S : Set Ω) :
    v159054 k S = Algebra.trdeg k (Algebra.adjoin k S) := by
  open scoped algebraAdjoinAdjoin in
  have h1 := trdeg_add_eq (A := adjoin k S) k (Algebra.adjoin k S)
  open scoped algebraAdjoinAdjoin in
  rw [trdeg_eq_zero (R := Algebra.adjoin k S) (A := adjoin k S), add_zero] at h1
  exact h1.symm

theorem w586862 {Ω ι : Type} [Field Ω] [Algebra k Ω] (f : ι → Ω)
    (hf : AlgebraicIndependent k f) : Algebra.trdeg k (Algebra.adjoin k (Set.range f)) = Cardinal.mk ι := by
  rw [← hf.aevalEquiv.trdeg_eq, MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id]

theorem w629959 {Ω : Type} [Field Ω] [Algebra k Ω] {E₁ E₂ : IntermediateField k Ω}
    (h : E₁ ≤ E₂) : Algebra.trdeg k E₁ ≤ Algebra.trdeg k E₂ :=
  trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion h).injective
theorem w450831 {Ω : Type} [Field Ω] [Algebra k Ω] {m : ℕ} (x : Fin m → Ω)
    (p : MvPolynomial (Fin m) k) (hp : Irreducible p) (hx : ∀ a, aeval x a = 0 ↔ p ∣ a) :
    v159054 k (Set.range x) + 1 = m := by
  classical
  have hpx : aeval x p = 0 := (hx p).2 dvd_rfl
  obtain ⟨j, hj⟩ : ∃ j, j ∈ p.vars := by
    by_contra hno
    push Not at hno
    have w573381 : p.vars = ∅ := Finset.eq_empty_of_forall_notMem hno
    obtain ⟨c, hc⟩ : ∃ c, p = C c := ⟨_, vars_eq_empty_iff_eq_C.1 w573381⟩
    rw [hc, aeval_C, map_eq_zero_iff _ (algebraMap k Ω).injective] at hpx
    exact hp.ne_zero (by rw [hc, hpx, map_zero])
  have H : AlgebraicIndependent k fun i : {i | i ≠ j} => x i := by
    rw [algebraicIndependent_iff]
    intro Q hQ
    by_contra w307765
    have h1 : aeval x (rename Subtype.val Q) = 0 := by rw [aeval_rename]; exact hQ
    obtain ⟨h, hh⟩ := (hx _).1 h1
    have w221876 : rename Subtype.val Q ≠ 0 := fun e =>
      w307765 ((map_eq_zero_iff _ (rename_injective _ Subtype.val_injective)).1 e)
    have w767044 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hh; exact w221876 hh
    have hd : degreeOf j (rename (Subtype.val : {i | i ≠ j} → Fin m) Q) = 0 := by
      by_contra w713276
      have := vars_rename (Subtype.val : {i | i ≠ j} → Fin m) Q ((mem_vars_iff_degreeOf_ne_zero).2 w713276)
      obtain ⟨i, -, hi⟩ := Finset.mem_image.1 this
      exact i.2 hi
    rw [hh, degreeOf_mul_eq hp.ne_zero w767044] at hd
    exact (mem_vars_iff_degreeOf_ne_zero.1 hj) (by omega)
  have halg : IsAlgebraic (Algebra.adjoin k (x '' {j}ᶜ)) (x j) :=
    ⟨toPolynomialAdjoinImageCompl p x j, (irreducible_toPolynomialAdjoinImageCompl hp j H).ne_zero,
      aeval_toPolynomialAdjoinImageCompl_eq_zero hpx j⟩
  have w102701 : x '' {j}ᶜ = Set.range fun i : {i | i ≠ j} => x i := by ext; simp
  set w042989 := adjoin k (x '' {j}ᶜ) with hF0
  have w082339 : Algebra.trdeg k w042989 = Cardinal.mk {i | i ≠ j} := by
    have := w787883 (k := k) (x '' {j}ᶜ)
    rw [v159054] at this
    rw [this, w102701, w586862 _ H]
  have w355375 : adjoin k (Set.range x) ≤ (algebraicClosure w042989 Ω).restrictScalars k := by
    rw [adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    show x i ∈ algebraicClosure w042989 Ω
    rw [mem_algebraicClosure_iff]
    by_cases hi : i = j
    · subst hi
      exact isAlgebraic_adjoin_iff.2 halg
    · have : x i ∈ w042989 := subset_adjoin k _ ⟨i, hi, rfl⟩
      exact isAlgebraic_algebraMap (⟨x i, this⟩ : w042989)
  have w039145 : Algebra.trdeg k ((algebraicClosure w042989 Ω).restrictScalars k) = Algebra.trdeg k w042989 := by
    have : FaithfulSMul w042989 (algebraicClosure w042989 Ω) :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 (algebraMap w042989 _).injective
    have h1 := trdeg_add_eq k w042989 (A := algebraicClosure w042989 Ω)
    rw [trdeg_eq_zero (R := w042989) (A := algebraicClosure w042989 Ω), add_zero] at h1
    exact h1.symm
  have w399561 := w629959 w355375
  have w400025 : w042989 ≤ adjoin k (Set.range x) := adjoin_le_iff.2 (by rintro _ ⟨i, -, rfl⟩; exact subset_adjoin k _ ⟨i, rfl⟩)
  have w689217 := w629959 w400025
  have heq : v159054 k (Set.range x) = Cardinal.mk {i | i ≠ j} := by
    rw [v159054, ← w082339]
    exact le_antisymm (w399561.trans w039145.le) w689217
  rw [heq, Cardinal.mk_fintype]
  have hc : Fintype.card {i | i ≠ j} = m - 1 := by
    simp [Fintype.card_subtype_compl, Finset.filter_ne', Finset.card_erase_of_mem]
  rw [hc]
  have := j.pos
  norm_cast
  omega
theorem w323348 {m : ℕ} (v : w877358 k (FractionRing (MvPolynomial (Fin m) k)))
    (w573381 : ∀ a : MvPolynomial (Fin m) k, v.val (algebraMap _ (FractionRing (MvPolynomial (Fin m) k)) a) ≤ 1)
    (a : MvPolynomial (Fin m) k) :
    aeval (fun i => v040221 v (algebraMap (MvPolynomial (Fin m) k) _ (X i))) a =
      v040221 v (algebraMap (MvPolynomial (Fin m) k) _ a) := by
  let φ : MvPolynomial (Fin m) k →+* w770264 v :=
    (algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k))).codRestrict (w770264 v)
      (fun a => (Valuation.mem_valuationSubring_iff _ _).2 (w573381 a))
  have w418967 : ∀ b, v040221 v (algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k)) b) =
      IsLocalRing.residue (w770264 v) (φ b) := fun b => dite_eq_left _
  have : (aeval (fun i => v040221 v (algebraMap (MvPolynomial (Fin m) k) _ (X i)))).toRingHom =
      (IsLocalRing.residue (w770264 v)).comp φ := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C, RingHom.coe_comp, Function.comp_apply]
      rfl
    · intro i
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, RingHom.coe_comp, Function.comp_apply]
      exact w418967 _
  rw [w418967, ← RingHom.comp_apply, ← this]
  rfl

theorem w265584 {m : ℕ} (p : MvPolynomial (Fin m) k) (hp : Irreducible p)
    (v : w877358 k (FractionRing (MvPolynomial (Fin m) k)))
    (w573381 : ∀ a : MvPolynomial (Fin m) k, v.val (algebraMap _ _ a) ≤ 1 ∧ (v.val (algebraMap _ _ a) < 1 ↔ p ∣ a)) :
    v159054 k (Set.range fun i => v040221 v (algebraMap (MvPolynomial (Fin m) k) _ (X i))) + 1 = m := by
  apply w450831 _ p hp
  intro a
  rw [w323348 v (fun a => (w573381 a).1) a, ← (w573381 a).2]
  have hm : algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k)) a ∈ w770264 v :=
    (Valuation.mem_valuationSubring_iff _ _).2 (w573381 a).1
  rw [v040221, dite_eq_left hm, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  exact (Valuation.isEquiv_iff_val_lt_one.1 (Valuation.isEquiv_valuation_valuationSubring v.val)).symm

theorem w154815 {A B : Type} [Field A] [Field B] [Algebra k A] [Algebra k B]
    (φ : A →ₐ[k] B) (v : w877358 k A) (w : w877358 k B) (hmem : ∀ a, φ a ∈ w770264 w ↔ a ∈ w770264 v) :
    ∃ ψ : v949032 v →ₐ[k] v949032 w, ∀ a, ψ (v040221 v a) = v040221 w (φ a) := by
  let f : w770264 v →+* w770264 w := φ.toRingHom.restrict (w770264 v) (w770264 w) fun a ha => (hmem a).2 ha
  have hloc : IsLocalHom f := by
    constructor
    intro a ha
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.1 ha
    have hb' : φ (a : A) * (b : B) = 1 := congrArg Subtype.val hb
    have ha0 : (a : A) ≠ 0 := by
      intro h0
      rw [h0, map_zero, zero_mul] at hb'
      exact zero_ne_one hb'
    have hinv : (a : A)⁻¹ ∈ w770264 v := by
      rw [← hmem, map_inv₀, inv_eq_of_mul_eq_one_right hb']
      exact b.2
    exact isUnit_iff_exists_inv.2 ⟨⟨(a : A)⁻¹, hinv⟩, Subtype.ext (mul_inv_cancel₀ ha0)⟩
  refine ⟨{ IsLocalRing.ResidueField.map f with commutes' := fun c => ?_ }, fun a => ?_⟩
  · change IsLocalRing.ResidueField.map f (IsLocalRing.residue _ _) = IsLocalRing.residue _ _
    rw [IsLocalRing.ResidueField.map_residue]
    congr 1
    exact Subtype.ext (φ.commutes c)
  · change IsLocalRing.ResidueField.map f (v040221 v a) = v040221 w (φ a)
    by_cases ha : a ∈ w770264 v
    · have hb : φ a ∈ w770264 w := (hmem a).2 ha
      simp only [v040221, ha, hb, dite_true, IsLocalRing.ResidueField.map_residue]
      rfl
    · have hb : φ a ∉ w770264 w := fun hb => ha ((hmem a).1 hb)
      simp only [v040221, ha, hb, dite_false, map_zero]

theorem w458483 {A B : Type} [Field A] [Field B] [Algebra k A] [Algebra k B]
    (ψ : A →ₐ[k] B) (S : Set A) : v159054 k (ψ '' S) = v159054 k S := by
  unfold v159054
  rw [← IntermediateField.adjoin_map]
  exact ((IntermediateField.adjoin k S).equivMap ψ).trdeg_eq.symm

theorem w502397 (F : IntermediateField k K) (v : w877358 k F) (w : w877358 k K)
    (hw : (w770264 w).comap (algebraMap F K) = w770264 v) {ι : Type} (x : ι → F) :
    v159054 k (Set.range fun i => v040221 w (x i : K)) = v159054 k (Set.range fun i => v040221 v (x i)) := by
  obtain ⟨ψ, hψ⟩ := w154815 F.val v w (fun a => by
    rw [← hw]; rfl)
  have hs : (Set.range fun i => v040221 w (x i : K)) = ψ '' Set.range (fun i => v040221 v (x i)) := by
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun i => (hψ (x i)).symm)
  rw [hs, w458483]

theorem w716547 {m : ℕ} (s : Fin m → K) (hs : AlgebraicIndependent k s) (c : adjoin k (Set.range s))
    (hc : (c : K) ∉ Algebra.adjoin k (Set.range s)) :
    ∃ v : w877358 k (adjoin k (Set.range s)), (∀ i, v.w961495 ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ 0) ∧ ¬ v.w961495 c 0 ∧
      v159054 k (Set.range fun i => v040221 v ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩) + 1 = m := by
  set e := hs.aevalEquivField with he
  have hX : ∀ i, e.symm ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩ =
      algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k)) (X i) := by
    intro i
    rw [AlgEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [he, AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, aeval_X]
  have hc' : e.symm c ∉ Set.range (algebraMap (MvPolynomial (Fin m) k) (FractionRing (MvPolynomial (Fin m) k))) := by
    rintro ⟨a, ha⟩
    apply hc
    have : c = e (algebraMap _ _ a) := by rw [ha, AlgEquiv.apply_symm_apply]
    rw [this, he, AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨a, rfl⟩
  obtain ⟨p, hp, hden⟩ := w254919 (e.symm c) hc'
  obtain ⟨v0, w961853⟩ := w142830 (k := k) p hp
  obtain ⟨v, w920957⟩ : ∃ v : w877358 k (adjoin k (Set.range s)), ∀ a, v.val a = v0.val (e.symm a) := ⟨
    { val := v0.val.comap e.symm.toAlgHom.toRingHom
      surj := fun x => by
        obtain ⟨y, hy⟩ := v0.surj x
        exact ⟨e y, by simp [hy]⟩
      const := fun a ha => by
        simp only [Valuation.comap_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgEquiv.coe_toAlgHom,
          AlgEquiv.commutes]
        exact v0.const a ha }, fun a => rfl⟩
  have hmem : ∀ a, e.symm.toAlgHom a ∈ w770264 v0 ↔ a ∈ w770264 v := by
    intro a
    simp only [Valuation.mem_valuationSubring_iff, w920957]
    rfl
  obtain ⟨ψ, hψ⟩ := w154815 e.symm.toAlgHom v v0 hmem
  refine ⟨v, fun i => ?_, ?_, ?_⟩
  · rw [w877358.w000389, w920957, hX]
    exact (w961853 (X i)).1
  · intro h
    apply hden v0 w961853
    rw [w877358.w000389] at h ⊢
    rw [w920957] at h
    exact h
  · rw [← w458483 ψ, ← Set.range_comp]
    have : (ψ ∘ fun i => v040221 v ⟨s i, subset_adjoin k _ ⟨i, rfl⟩⟩) =
        fun i => v040221 v0 (algebraMap (MvPolynomial (Fin m) k) _ (X i)) := by
      funext i
      simp only [Function.comp_apply, hψ]
      rw [← hX i]
      rfl
    rw [this]
    exact w265584 p hp v0 w961853

theorem w667137 {m : ℕ} (s : Fin m → K) (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] : Algebra.trdeg k K = m := by
  have h1 : Algebra.IsAlgebraic (adjoin k (Set.range s)) K := Algebra.IsAlgebraic.of_finite _ _
  have h2 : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range s)) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mp h1
  have hb : IsTranscendenceBasis k s := hs.isTranscendenceBasis_iff_isAlgebraic.mpr h2
  rw [← hb.cardinalMk_eq_trdeg, Cardinal.mk_fin]

theorem w402011 {ι : Type} [Fintype ι] (t : ι → K) : ∃ (m : ℕ) (s : Fin m → K),
    AlgebraicIndependent k s ∧ (∀ j, s j ∈ Algebra.adjoin k (Set.range t)) ∧
    ∀ i, IsIntegral (Algebra.adjoin k (Set.range s)) (t i) := by
  set A := Algebra.adjoin k (Set.range t) with hA
  have : Algebra.FiniteType k A := by
    classical
    rw [← Subalgebra.fg_iff_finiteType]
    exact ⟨Finset.univ.image t, by simp [hA]⟩
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  set s : Fin n → K := fun j => (g (X j) : K) with w039754
  have w535100 : (aeval s : MvPolynomial (Fin n) k →ₐ[k] K) = A.val.comp g := by
    ext j; simp [w039754]
  refine ⟨n, s, ?_, fun j => (g (X j)).2, fun i => ?_⟩
  · rw [algebraicIndependent_iff_injective_aeval, w535100, AlgHom.coe_comp]
    exact Subtype.val_injective.comp hinj
  · set S := Algebra.adjoin k (Set.range s) with hS
    let φ : MvPolynomial (Fin n) k →+* S :=
      (aeval (fun j => (⟨s j, Algebra.subset_adjoin ⟨j, rfl⟩⟩ : S))).toRingHom
    let _ : Algebra (MvPolynomial (Fin n) k) A := g.toRingHom.toAlgebra
    have ha : IsIntegral (MvPolynomial (Fin n) k) (⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ : A) := hint _
    have h : (algebraMap S K).comp φ = A.val.toRingHom.comp (algebraMap (MvPolynomial (Fin n) k) A) := by
      apply MvPolynomial.ringHom_ext
      · intro a
        simp [φ, RingHom.algebraMap_toAlgebra]
      · intro j
        simp [φ, RingHom.algebraMap_toAlgebra, w039754]
    exact IsIntegral.map_of_comp_eq φ A.val.toRingHom h ha
theorem w976671 {ι : Type} [Fintype ι] (t : ι → K) [FiniteDimensional (adjoin k (Set.range t)) K]
    {m : ℕ} (s : Fin m → K) (hs : ∀ i, IsIntegral (Algebra.adjoin k (Set.range s)) (t i)) :
    FiniteDimensional (adjoin k (Set.range s)) K := by
  set E := adjoin k (Set.range s) with hE
  set T := adjoin k (Set.range t) with hT
  have hint : ∀ x ∈ Set.range t, IsIntegral E x := by
    rintro _ ⟨i, rfl⟩
    let φ : Algebra.adjoin k (Set.range s) →+* E :=
      (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin k (Set.range s))).toRingHom
    have h : (algebraMap E K).comp φ = (RingHom.id K).comp (algebraMap (Algebra.adjoin k (Set.range s)) K) := by
      ext x; rfl
    exact IsIntegral.map_of_comp_eq φ (RingHom.id K) h (hs i)
  let L : IntermediateField E K := IntermediateField.adjoin E (Set.range t)
  have : FiniteDimensional E L := IntermediateField.finiteDimensional_adjoin hint
  have w762939 : T ≤ L.restrictScalars k :=
    IntermediateField.adjoin_le_iff.mpr (fun x hx => IntermediateField.subset_adjoin E _ hx)
  let φ : T →+* L :=
    { toFun := fun x => ⟨x, w762939 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let _ : Algebra T L := φ.toAlgebra
  have : IsScalarTower T L K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite L K := Module.Finite.of_restrictScalars_finite T L K
  exact Module.Finite.trans L K

theorem w845734 {Φ : Type} [Field Φ] [Algebra k Φ] (v : w877358 k Φ)
    (O' : ValuationSubring Φ) (h : w770264 v ≤ O') (w713276 : O' ≠ ⊤) : O' = w770264 v := by
  refine le_antisymm ?_ h
  intro a ha
  by_contra hav
  apply w713276
  refine top_unique fun b _ => ?_
  have ha' : ¬ v.w961495 a 0 := fun h' => hav ((w877358.w000389 _).1 h')
  have ha0 : a ≠ 0 := fun e => ha' (by simp [e])
  have w472461 : v.v121985 a < 0 := by
    by_contra hc
    exact ha' ((v.v364476 ha0).2 (by omega))
  by_cases hb : b = 0
  · rw [hb]; exact O'.zero_mem
  set n := (-(v.v121985 b)).toNat with hn
  have han : a ^ n ≠ 0 := pow_ne_zero _ ha0
  have hq : v.w961495 (b / a ^ n) 0 := by
    rw [v.v364476 (div_ne_zero hb han), v.w620740 hb han, w877358.v182947]
    have h1 : (n : ℤ) ≥ -(v.v121985 b) := by rw [hn]; exact Int.self_le_toNat _
    nlinarith
  have hq' : b / a ^ n ∈ O' := h ((w877358.w000389 _).1 hq)
  have : b = b / a ^ n * a ^ n := by field_simp
  rw [this]
  exact mul_mem hq' (pow_mem ha n)

theorem w758023 {R : Type} [CommRing R] [Algebra R K] (p : Polynomial K)
    (hp : p.Monic) (hc : ∀ n, p.coeff n ∈ Set.range (algebraMap R K)) (x : K) (hx : p.eval x = 0) :
    IsIntegral R x := by
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts p).2 hc) hp
  exact ⟨q, hqm, by rw [Polynomial.eval₂_eq_eval_map, hq, hx]⟩

theorem w203878 (F : IntermediateField k K) [FiniteDimensional F K] (v : w877358 k F) (g : K)
    (hg : ∀ w : w877358 k K, (w770264 w).comap (algebraMap F K) = w770264 v → w.w961495 g 0) :
    ∀ i, (minpoly F g).coeff i ∈ w770264 v := by
  intro i
  let : Algebra (w770264 v) K := ((algebraMap F K).comp (algebraMap (w770264 v) F)).toAlgebra
  have : IsScalarTower (w770264 v) F K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have w295084 : IsIntegral F g := IsIntegral.of_finite F g
  have hV : ∀ V : ValuationSubring K, Set.range (algebraMap (w770264 v) K) ⊆ V.toSubring → g ∈ V := by
    intro V w939350
    have hle : w770264 v ≤ V.comap (algebraMap F K) := fun a ha => w939350 ⟨⟨a, ha⟩, rfl⟩
    by_cases htop : V.comap (algebraMap F K) = ⊤
    · have hint : IsIntegral V g := by
        refine w758023 ((minpoly F g).map (algebraMap F K))
          ((minpoly.monic w295084).map _) (fun n => ?_) g ?_
        · rw [Polynomial.coeff_map]
          have hmem : ((minpoly F g).coeff n) ∈ V.comap (algebraMap F K) := by rw [htop]; trivial
          exact ⟨⟨_, hmem⟩, rfl⟩
        · rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
      rw [← hy]
      exact y.2
    · have hO := w845734 v _ hle htop
      have hrk : 0 < v857391 (IsScalarTower.toAlgHom k F K) := by
        have e : (IsScalarTower.toAlgHom k F K).fieldRange = F := by
          exact IntermediateField.fieldRange_val F
        unfold v857391
        have : FiniteDimensional (IsScalarTower.toAlgHom k F K).fieldRange K := by
          rw [e]; infer_instance
        exact Module.finrank_pos
      obtain ⟨w, hw⟩ := w020873 (IsScalarTower.toAlgHom k F K) hrk v V hO
      have := hg w (by rw [hw]; exact hO)
      rw [← hw]
      exact (w877358.w000389 _).1 this
  have hmem : g ∈ (⨅ V : {V : ValuationSubring K // Set.range (algebraMap (w770264 v) K) ⊆ V.toSubring},
      V.1.toSubring) := by
    rw [Subring.mem_iInf]
    rintro ⟨V, w939350⟩
    exact hV V w939350
  rw [iInf_valuationSubring_superset, ← RingHom.coe_range, Subring.closure_eq] at hmem
  obtain ⟨p, w527694, hp⟩ := hmem
  have hint : IsIntegral (w770264 v) g := by
    refine w758023 (p.map (algebraMap _ K)) (w527694.map _) (fun n => ?_) g ?_
    · rw [Polynomial.coeff_map]
      exact (p.coeff n).2
    · rw [Polynomial.eval_map]
      exact hp
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hint, Polynomial.coeff_map]
  exact ((minpoly (w770264 v) g).coeff i).2

theorem w116297 (v : w877358 k K) (a : K) : a ∈ w770264 v ↔ v.w961495 a 0 := by
  rw [w877358.w000389]
  exact Valuation.mem_valuationSubring_iff _ _

theorem w373412 (v : w877358 k K) {a b : K} (ha : a ∈ w770264 v) (hb : b ∈ w770264 v) :
    v040221 v (a + b) = v040221 v a + v040221 v b := by
  rw [v040221, v040221, v040221, dif_pos (add_mem ha hb), dif_pos ha, dif_pos hb]
  exact map_add (IsLocalRing.residue (w770264 v)) ⟨a, ha⟩ ⟨b, hb⟩

theorem w528796 (v : w877358 k K) {a b : K} (ha : a ∈ w770264 v) (hb : b ∈ w770264 v) :
    v040221 v (a * b) = v040221 v a * v040221 v b := by
  rw [v040221, v040221, v040221, dif_pos (mul_mem ha hb), dif_pos ha, dif_pos hb]
  exact map_mul (IsLocalRing.residue (w770264 v)) ⟨a, ha⟩ ⟨b, hb⟩

theorem w923090 (v : w877358 k K) (c : k) :
    v040221 v (algebraMap k K c) = algebraMap k (v949032 v) c := by
  rw [v040221, dif_pos (w509576 v c)]
  rfl

theorem w929208 (v : w877358 k K) {σ : Type} (x : σ → K) (hx : ∀ i, x i ∈ w770264 v)
    (P : MvPolynomial σ k) : aeval x P ∈ w770264 v ∧ v040221 v (aeval x P) = aeval (fun i => v040221 v (x i)) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C]
    exact ⟨w509576 v a, w923090 v a⟩
  | add p q hp hq =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hq.1, by rw [w373412 v hp.1 hq.1, hp.2, hq.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [w528796 v hp.1 (hx i), hp.2]⟩

theorem w732976 (v : w877358 k K) (A : Subalgebra k K) (hA : ∀ a ∈ A, a ∈ w770264 v)
    {x : K} (hx : IsIntegral A x) : x ∈ w770264 v := by
  let f : A →+* v.val.integer := (algebraMap A K).codRestrict v.val.integer (fun a => by
    have := (w116297 v a).1 (hA a a.2)
    rw [w877358.w000389] at this
    exact this)
  letI : Algebra A v.val.integer := f.toAlgebra
  haveI : IsScalarTower A v.val.integer K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have := (Valuation.integer.integers v.val).mem_of_integral hx.tower_top
  rw [w116297, w877358.w000389]
  exact this

theorem w605579 {L : Type} [Field L] [Algebra k L] (w926895 : IntermediateField k L)
    (T : Set L) (h : w926895 ≤ adjoin k T) (halg : ∀ x ∈ T, IsIntegral w926895 x) :
    Algebra.trdeg k w926895 = Algebra.trdeg k (adjoin k T) := by
  haveI : Algebra.IsAlgebraic w926895 (adjoin w926895 T) := isAlgebraic_adjoin halg
  have h0 : Algebra.trdeg w926895 (adjoin w926895 T) = 0 := trdeg_eq_zero
  haveI : FaithfulSMul k w926895 := (faithfulSMul_iff_algebraMap_injective k w926895).2 (algebraMap k w926895).injective
  haveI : FaithfulSMul w926895 (adjoin w926895 T) :=
    (faithfulSMul_iff_algebraMap_injective w926895 (adjoin w926895 T)).2 (algebraMap w926895 (adjoin w926895 T)).injective
  have w081924 := trdeg_add_eq k w926895 (A := adjoin w926895 T)
  have w399561 : Algebra.trdeg k w926895 ≤ Algebra.trdeg k (adjoin k T) :=
    trdeg_le_of_injective (IntermediateField.inclusion h) (IntermediateField.inclusion_injective h)
  have hsub : ∀ x ∈ adjoin k T, x ∈ adjoin w926895 T := by
    intro x hx
    have hle : adjoin k T ≤ (adjoin w926895 T).restrictScalars k :=
      adjoin_le_iff.2 (fun y hy => subset_adjoin w926895 T hy)
    exact hle hx
  let f : adjoin k T →ₐ[k] adjoin w926895 T :=
    { toFun := fun x => ⟨x, hsub x x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hf : Function.Injective f := fun a b hab => Subtype.ext (show (a : L) = b from congrArg (fun z : adjoin w926895 T => (z : L)) hab)
  refine le_antisymm w399561 ((trdeg_le_of_injective f hf).trans ?_)
  rw [← w081924, h0, add_zero]

theorem w357794 (v : w877358 k K) {σ : Type} (x : σ → K) (hx : ∀ i, x i ∈ w770264 v)
    {y : K} (hy : IsIntegral (Algebra.adjoin k (Set.range x)) y) :
    IsIntegral (Algebra.adjoin k (Set.range fun i => v040221 v (x i))) (v040221 v y) := by
  set A := Algebra.adjoin k (Set.range x) with w948971
  set B := Algebra.adjoin k (Set.range fun i => v040221 v (x i)) with w332491
  have hAB : ∀ a ∈ A, a ∈ w770264 v ∧ v040221 v a ∈ B := by
    intro a ha
    rw [w948971, Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, hP⟩ := ha
    have hP' : aeval x P = a := hP
    subst hP'
    obtain ⟨h1, h2⟩ := w929208 v x hx P
    refine ⟨h1, ?_⟩
    rw [h2, w332491, Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  have w598112 : y ∈ w770264 v := w732976 v A (fun a ha => (hAB a ha).1) hy
  let g : A →+* w770264 v := (algebraMap A K).codRestrict (w770264 v) (fun a => (hAB a a.2).1)
  let ρ : w770264 v →+* v949032 v := IsLocalRing.residue (w770264 v)
  let φ : A →+* B :=
    { toFun := fun a => ⟨v040221 v a, (hAB a a.2).2⟩
      map_one' := Subtype.ext (by simpa using w923090 v 1)
      map_mul' := fun a b => Subtype.ext (w528796 v (hAB a a.2).1 (hAB b b.2).1)
      map_zero' := Subtype.ext (by simpa using w923090 v 0)
      map_add' := fun a b => Subtype.ext (w373412 v (hAB a a.2).1 (hAB b b.2).1) }
  letI : Algebra A (w770264 v) := g.toAlgebra
  letI : Algebra A (v949032 v) := (ρ.comp g).toAlgebra
  letI : Algebra A B := φ.toAlgebra
  haveI : IsScalarTower A (w770264 v) K := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral A (⟨y, w598112⟩ : w770264 v) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom A (w770264 v) K) Subtype.val_injective).1 hy
  let w709331 : w770264 v →ₐ[A] v949032 v := { ρ with commutes' := fun _ => rfl }
  haveI : IsScalarTower A A (v949032 v) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsScalarTower A A (w770264 v) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h2 : IsIntegral A (ρ ⟨y, w598112⟩) := h1.map w709331
  haveI : IsScalarTower A B (v949032 v) := IsScalarTower.of_algebraMap_eq (fun a => by
    change ρ (g a) = v040221 v a
    rw [v040221, dif_pos (hAB a a.2).1]
    rfl)
  have h3 : IsIntegral B (ρ ⟨y, w598112⟩) := IsIntegral.tower_top (R := A) (A := B) h2
  have : v040221 v y = ρ ⟨y, w598112⟩ := by rw [v040221, dif_pos w598112]
  rw [this]
  exact h3

theorem w004482 {ι : Type} [Fintype ι] (t : ι → K) {m : ℕ} (s : Fin m → K)
    (hst : ∀ j, s j ∈ Algebra.adjoin k (Set.range t)) (w082701 : ∀ i, IsIntegral (Algebra.adjoin k (Set.range s)) (t i))
    (v : w877358 k K) (w573381 : w764325 (k := k) s v) : w764325 (k := k) t v := by
  obtain ⟨hs0, w598901⟩ := w573381
  have w290170 : ∀ j, s j ∈ w770264 v := fun j => (w116297 v _).2 (hs0 j)
  have w287946 : ∀ a ∈ Algebra.adjoin k (Set.range s), a ∈ w770264 v := by
    intro a ha
    rw [Algebra.adjoin_range_eq_range_aeval] at ha
    obtain ⟨P, rfl⟩ := ha
    exact (w929208 v s w290170 P).1
  have w686547 : ∀ i, t i ∈ w770264 v := fun i => w732976 v _ w287946 (w082701 i)
  refine ⟨fun i => (w116297 v _).1 (w686547 i), ?_⟩
  rw [← w598901]
  congr 1
  unfold v159054
  have hle : adjoin k (Set.range fun j => v040221 v (s j)) ≤ adjoin k (Set.range fun i => v040221 v (t i)) := by
    rw [adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have hsj := hst j
    rw [Algebra.adjoin_range_eq_range_aeval] at hsj
    obtain ⟨P, hP⟩ := hsj
    have h2 := (w929208 v t w686547 P).2
    have hP' : aeval t P = s j := hP
    rw [hP'] at h2
    show v040221 v (s j) ∈ _
    rw [h2]
    apply algebra_adjoin_le_adjoin k _
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  refine (w605579 _ _ hle (fun x hx => ?_)).symm
  obtain ⟨i, rfl⟩ := hx
  have hint := w357794 v s w290170 (w082701 i)
  have w550553 := algebra_adjoin_le_adjoin k (Set.range fun j => v040221 v (s j))
  letI : Algebra (Algebra.adjoin k (Set.range fun j => v040221 v (s j))) (adjoin k (Set.range fun j => v040221 v (s j))) :=
    (Subalgebra.inclusion w550553).toRingHom.toAlgebra
  haveI : IsScalarTower (Algebra.adjoin k (Set.range fun j => v040221 v (s j)))
      (adjoin k (Set.range fun j => v040221 v (s j))) (v949032 v) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact IsIntegral.tower_top (R := Algebra.adjoin k (Set.range fun j => v040221 v (s j)))
    (A := adjoin k (Set.range fun j => v040221 v (s j))) hint

theorem w699055 {m : ℕ} (s : Fin m → K) (hs : AlgebraicIndependent k s)
    [FiniteDimensional (adjoin k (Set.range s)) K] {g : K}
    (hg : ¬ IsIntegral (Algebra.adjoin k (Set.range s)) g) : ∃ v : w877358 k K, w764325 (k := k) s v ∧ ¬ v.w961495 g 0 := by
  set F := adjoin k (Set.range s) with hF
  have hsF : ∀ i, s i ∈ F := fun i => subset_adjoin k _ ⟨i, rfl⟩
  obtain ⟨i, hi⟩ : ∃ i, ((minpoly F g).coeff i : K) ∉ Algebra.adjoin k (Set.range s) := by
    by_contra hno
    push Not at hno
    apply hg
    have w295084 : IsIntegral F g := Algebra.IsIntegral.isIntegral g
    have hl : (minpoly F g).map (algebraMap F K) ∈ Polynomial.lifts (algebraMap (Algebra.adjoin k (Set.range s)) K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, hno n⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl ((minpoly.monic w295084).map _)
    refine ⟨q, hqm, ?_⟩
    rw [← Polynomial.eval_map, hq, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact minpoly.aeval F g
  obtain ⟨v, hvs, hvc, w371014⟩ := w716547 (k := k) s hs _ hi
  have : ¬ ∀ w : w877358 k K, (w770264 w).comap (algebraMap F K) = w770264 v → w.w961495 g 0 := by
    intro w264725
    apply hvc
    have := w203878 (k := k) F v g w264725 i
    rw [w877358.w000389]
    exact this
  push Not at this
  obtain ⟨w, hw, w316762⟩ := this
  refine ⟨w, ⟨fun j => ?_, ?_⟩, w316762⟩
  · have h1 : (⟨s j, hsF j⟩ : F) ∈ w770264 v := (w877358.w000389 _).1 (hvs j)
    rw [← hw] at h1
    exact (w877358.w000389 _).2 h1
  · rw [w667137 (k := k) s hs, ← w371014]
    congr 1
    exact w502397 (k := k) F v w hw (fun j => ⟨s j, hsF j⟩)

theorem w084222 {g : K} (h : ∀ v : w877358 k K, w764325 t v → v.w961495 g 0) :
    IsIntegral (Algebra.adjoin k (Set.range t)) g := by
  obtain ⟨m, s, hs, hst, w082701⟩ := w402011 (k := k) t
  have := w976671 (k := k) t s w082701
  have hle : Algebra.adjoin k (Set.range s) ≤ Algebra.adjoin k (Set.range t) :=
    Algebra.adjoin_le (by rintro _ ⟨j, rfl⟩; exact hst j)
  by_contra hg
  have hg' : ¬ IsIntegral (Algebra.adjoin k (Set.range s)) g := by
    intro hi
    apply hg
    letI : Algebra (Algebra.adjoin k (Set.range s)) (Algebra.adjoin k (Set.range t)) :=
      (Subalgebra.inclusion hle).toRingHom.toAlgebra
    have : IsScalarTower (Algebra.adjoin k (Set.range s)) (Algebra.adjoin k (Set.range t)) K :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact hi.tower_top
  obtain ⟨v, w573381, w247319⟩ := w699055 (k := k) s hs hg'
  exact w247319 (h v (w004482 (k := k) t s hst w082701 v w573381))
theorem w922562 (O : ValuationSubring K) (hO : Over k O) {σ : Type} (s : σ → K)
    (hs : ∀ i, s i ∈ O) (P : MvPolynomial σ k) : aeval s P ∈ O := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hO a
  | add p q hp hq => simpa using O.add_mem _ _ hp hq
  | mul_X p i hp => simpa using O.mul_mem _ _ hp (hs i)

theorem w553640 {L F Γ : Type} [Field L] [Field F] [Algebra F L]
    [LinearOrderedCommGroupWithZero Γ] (w : Valuation L Γ) (g : Γ) (hg : g ≠ 0) (M N : ℕ)
    (hF : ∀ c : F, c ≠ 0 → ∃ m : ℤ, w (algebraMap F L c) ^ M = g ^ m) (p : Polynomial F) (hp : p ≠ 0)
    (hN : p.natDegree ≤ N) (a : L) (ha : a ≠ 0) (hr : Polynomial.aeval a p = 0) :
    ∃ m : ℤ, w a ^ (N.factorial * M) = g ^ m := by
  classical
  simp only [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def] at hr
  set f : ℕ → L := fun i => algebraMap F L (p.coeff i) * a ^ i with w388461
  have w029106 : ∀ i ∈ p.support, w (f i) ≠ 0 := by
    intro i hi
    simp only [w388461, map_mul, map_pow, ne_eq, mul_eq_zero, map_eq_zero, pow_eq_zero_iff', not_or]
    refine ⟨?_, fun h => ha h.1⟩
    exact Polynomial.mem_support_iff.mp hi
  have hex : ∃ i ∈ p.support, ∃ j ∈ p.support, i < j ∧ w (f i) = w (f j) := by
    by_contra hcon
    push Not at hcon
    have w713276 : p.support.Nonempty := Polynomial.nonempty_support_iff.mpr hp
    obtain ⟨j, hj, w848892⟩ := Finset.exists_max_image p.support (fun i => w (f i)) w713276
    have hlt : ∀ i ∈ p.support \ {j}, w (f i) < w (f j) := by
      intro i hi
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hi
      refine lt_of_le_of_ne (w848892 i hi.1) ?_
      rcases lt_or_gt_of_ne hi.2 with h | h
      · exact hcon i hi.1 j hj h
      · exact fun e => hcon j hj i hi.1 h e.symm
    have := w.map_sum_eq_of_lt hj hlt
    rw [hr, map_zero] at this
    exact w029106 j hj this.symm
  obtain ⟨i, hi, j, hj, hij, heq⟩ := hex
  have hci : p.coeff i ≠ 0 := Polynomial.mem_support_iff.mp hi
  have hcj : p.coeff j ≠ 0 := Polynomial.mem_support_iff.mp hj
  obtain ⟨m768693, hmi⟩ := hF _ hci
  obtain ⟨w353001, w242643⟩ := hF _ hcj
  set x := w a with hx
  have hx0 : x ≠ 0 := by simpa [hx] using ha
  set d := j - i with hd
  have w080892 : j = i + d := by omega
  have w451025 : w (algebraMap F L (p.coeff j)) ≠ 0 := by
    rw [ne_eq, map_eq_zero, map_eq_zero_iff _ (algebraMap F L).injective]; exact hcj
  have key : w (algebraMap F L (p.coeff i)) = w (algebraMap F L (p.coeff j)) * x ^ d := by
    have h1 : w (algebraMap F L (p.coeff i)) * x ^ i = (w (algebraMap F L (p.coeff j)) * x ^ d) * x ^ i := by
      have := heq
      simp only [w388461, map_mul, map_pow] at this
      rw [← hx] at this
      rw [this, show x ^ j = x ^ i * x ^ d by rw [← pow_add, ← w080892]]; ac_rfl
    exact mul_right_cancel₀ (pow_ne_zero _ hx0) h1
  have w362322 : x ^ (d * M) = g ^ (m768693 - w353001) := by
    rw [zpow_sub₀ hg, ← hmi, ← w242643, key, mul_pow, pow_mul]
    field_simp
  have w579870 : 0 < d := by omega
  have w490760 : d ≤ N := by
    have := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  obtain ⟨q, hq⟩ := Nat.dvd_factorial w579870 w490760
  refine ⟨(m768693 - w353001) * q, ?_⟩
  rw [hq, show d * q * M = d * M * q by ring, pow_mul, w362322, zpow_mul, zpow_natCast]

theorem w875576 {σ : Type} (s : σ → K) (z : K) (P : MvPolynomial (Option σ) k) :
    aeval (fun o : Option σ => Option.elim o z s) P =
      (optionEquivLeft k σ P).eval₂ (aeval s : MvPolynomial σ k →ₐ[k] K).toRingHom z := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : optionEquivLeft k σ (C a) = Polynomial.C (C a) := by
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]; rfl
    rw [this]; simp
  | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
  | mul_X p i hp =>
    cases i with
    | none => simp [hp, optionEquivLeft_X_none, Polynomial.eval₂_mul]
    | some j => simp [hp, optionEquivLeft_X_some, Polynomial.eval₂_mul]

theorem w987261 {σ Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (s : σ → K) (hs : ∀ P : MvPolynomial σ k, P ≠ 0 → w (aeval s P) = 1) (z : K) (w333658 : z ≠ 0)
    (hz : w z < 1) (P : MvPolynomial (Option σ) k) (hP : P ≠ 0) :
    ∃ m : ℕ, w (aeval (fun o : Option σ => Option.elim o z s) P) = w z ^ m := by
  classical
  set Q := optionEquivLeft k σ P with w880091
  have hQ : Q ≠ 0 := by
    intro h; apply hP; exact (optionEquivLeft k σ).injective (by rw [← w880091, h, map_zero])
  have w220495 : ∀ n ∈ Q.support,
      w ((aeval s : MvPolynomial σ k →ₐ[k] K).toRingHom (Q.coeff n) * z ^ n) = w z ^ n := by
    intro n hn
    rw [map_mul, map_pow]
    have : w ((aeval s : MvPolynomial σ k →ₐ[k] K).toRingHom (Q.coeff n)) = 1 :=
      hs _ (Polynomial.mem_support_iff.mp hn)
    rw [this, one_mul]
  refine ⟨Q.natTrailingDegree, ?_⟩
  rw [w875576, ← w880091, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  have hm : Q.natTrailingDegree ∈ Q.support := Polynomial.natTrailingDegree_mem_support_of_nonzero hQ
  rw [Valuation.map_sum_eq_of_lt w hm, w220495 _ hm]
  intro n hn
  rw [Finset.mem_sdiff, Finset.mem_singleton] at hn
  rw [w220495 _ hn.1, w220495 _ hm]
  have hlt : Q.natTrailingDegree < n :=
    lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_mem_supp n hn.1) (Ne.symm hn.2)
  exact pow_lt_pow_right_of_lt_one₀ (zero_lt_iff.mpr ((map_ne_zero w).mpr w333658)) hz hlt

theorem w537288 {σ Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (s : σ → K) (hs : ∀ P : MvPolynomial σ k, P ≠ 0 → w (aeval s P) = 1) (z : K) (w333658 : z ≠ 0)
    (hz : w z < 1) : AlgebraicIndependent k (fun o : Option σ => Option.elim o z s) := by
  rw [algebraicIndependent_iff]
  intro P hP
  by_contra w713276
  obtain ⟨m, hm⟩ := w987261 w s hs z w333658 hz P w713276
  rw [hP, map_zero] at hm
  exact (pow_ne_zero m ((map_ne_zero w).mpr w333658)) hm.symm

theorem w827403 {σ Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (s : σ → K) (hs : ∀ P : MvPolynomial σ k, P ≠ 0 → w (aeval s P) = 1) (z : K) (w333658 : z ≠ 0)
    (hz : w z < 1) (c : K) (hc : c ∈ adjoin k (Set.range fun o : Option σ => Option.elim o z s))
    (hc0 : c ≠ 0) : ∃ m : ℤ, w c = w z ^ m := by
  rw [mem_adjoin_iff_div] at hc
  obtain ⟨r, hr, q, hq, rfl⟩ := hc
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hq
  obtain ⟨R, rfl⟩ := hr
  obtain ⟨S, rfl⟩ := hq
  have hR : R ≠ 0 := by rintro rfl; simp at hc0
  have hS : S ≠ 0 := by rintro rfl; simp at hc0
  obtain ⟨a, ha⟩ := w987261 w s hs z w333658 hz R hR
  obtain ⟨b, hb⟩ := w987261 w s hs z w333658 hz S hS
  refine ⟨(a : ℤ) - b, ?_⟩
  change w (aeval _ R / aeval _ S) = _
  rw [map_div₀, ha, hb, zpow_sub₀ ((map_ne_zero w).mpr w333658), zpow_natCast, zpow_natCast]

theorem w563796 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (g : Γ) (hg0 : g ≠ 0)
    (hg1 : g < 1) (m n : ℤ) : g ^ m ≤ g ^ n ↔ n ≤ m :=
  zpow_le_zpow_iff_right_of_lt_one₀ (zero_lt_iff.2 hg0) hg1

theorem w321365 (O : ValuationSubring K) (hO : Over k O) (z : K) (w333658 : z ≠ 0)
    (hz : O.valuation z < 1) (Q : ℕ) (hQ : 0 < Q)
    (h : ∀ a : K, a ≠ 0 → ∃ m : ℤ, O.valuation a ^ Q = O.valuation z ^ m) :
    ∃ v : w877358 k K, w770264 v = O := by
  classical
  have hg0 : O.valuation z ≠ 0 := (Valuation.ne_zero_iff _).2 w333658
  have hmono : ∀ m n : ℤ, O.valuation z ^ m ≤ O.valuation z ^ n ↔ n ≤ m :=
    w563796 _ hg0 hz
  have hinj : ∀ m n : ℤ, O.valuation z ^ m = O.valuation z ^ n → m = n := fun m n e =>
    le_antisymm ((hmono n m).1 e.ge) ((hmono m n).1 e.le)
  have h' : ∀ a : K, ∃ m : ℤ, a ≠ 0 → O.valuation a ^ Q = O.valuation z ^ m := fun a => by
    by_cases ha : a = 0
    · exact ⟨0, fun h => (h ha).elim⟩
    · obtain ⟨m, hm⟩ := h a ha
      exact ⟨m, fun _ => hm⟩
  choose e he using h'
  have w462571 : ∀ a b : K, a ≠ 0 → b ≠ 0 → (O.valuation a ≤ O.valuation b ↔ e b ≤ e a) := by
    intro a b ha hb
    rw [← pow_le_pow_iff_left₀ (zero_le) (zero_le) hQ.ne', he a ha, he b hb, hmono]
  have hmul : ∀ a b : K, a ≠ 0 → b ≠ 0 → e (a * b) = e a + e b := fun a b ha hb => by
    apply hinj
    rw [← he _ (mul_ne_zero ha hb), zpow_add₀ hg0, ← he a ha, ← he b hb, map_mul, mul_pow]
  have w042980 : ∀ (b : K) (q : ℤ), b ≠ 0 → e (b ^ q) = q * e b := fun b q hb => by
    apply hinj
    rw [← he _ (zpow_ne_zero q hb), mul_comm, zpow_mul, ← he b hb, map_zpow₀, ← zpow_natCast,
      ← zpow_natCast (O.valuation b), ← zpow_mul, ← zpow_mul, mul_comm]
  have he1 : e 1 = 0 := by
    apply hinj
    rw [← he 1 one_ne_zero]
    simp
  have w134867 : e z = Q := by
    apply hinj
    rw [← he z w333658]
    simp
  have hex : ∃ n : ℕ, 0 < n ∧ ∃ a : K, a ≠ 0 ∧ e a = n := ⟨Q, hQ, z, w333658, w134867⟩
  obtain ⟨w579870, b, w055743, w700477⟩ := Nat.find_spec hex
  have w441784 : (0 : ℤ) < (Nat.find hex : ℤ) := by exact_mod_cast w579870
  have hdvd : ∀ a : K, a ≠ 0 → (Nat.find hex : ℤ) ∣ e a := by
    intro a ha
    have hr0 : 0 ≤ e a % (Nat.find hex : ℤ) := Int.emod_nonneg _ w441784.ne'
    have hr1 : e a % (Nat.find hex : ℤ) < Nat.find hex := Int.emod_lt_of_pos _ w441784
    have hc : e (a * b ^ (-(e a / (Nat.find hex : ℤ)))) = e a % (Nat.find hex : ℤ) := by
      rw [hmul _ _ ha (zpow_ne_zero _ w055743), w042980 _ _ w055743, w700477]
      have := Int.emod_add_ediv_mul (e a) (Nat.find hex : ℤ)
      linarith
    by_contra hnd
    have hpos : 0 < e a % (Nat.find hex : ℤ) :=
      lt_of_le_of_ne hr0 (fun h0 => hnd (Int.dvd_of_emod_eq_zero h0.symm))
    have w159613 := Nat.find_min hex (m := (e a % (Nat.find hex : ℤ)).toNat) (by omega)
    apply w159613
    refine ⟨by omega, a * b ^ (-(e a / (Nat.find hex : ℤ))), mul_ne_zero ha (zpow_ne_zero _ w055743), ?_⟩
    rw [hc]
    omega
  let f : K → WithZero (Multiplicative ℤ) := fun a => if a = 0 then 0 else WithZero.exp (-(e a / (Nat.find hex : ℤ)))
  have w029106 : ∀ a : K, a ≠ 0 → f a = WithZero.exp (-(e a / (Nat.find hex : ℤ))) := fun a ha => by
    simp [f, ha]
  let val : Valuation K (WithZero (Multiplicative ℤ)) :=
    { toFun := f
      map_zero' := by simp [f]
      map_one' := by rw [w029106 1 one_ne_zero, he1]; simp
      map_mul' := by
        intro a b
        by_cases ha : a = 0
        · simp [f, ha]
        by_cases hb : b = 0
        · simp [f, hb]
        rw [w029106 _ (mul_ne_zero ha hb), w029106 a ha, w029106 b hb, hmul a b ha hb,
          Int.add_ediv_of_dvd_left (hdvd a ha), neg_add, WithZero.exp_add]
      map_add_le_max' := by
        intro a b
        by_cases hab : a + b = 0
        · simp [f, hab]
        by_cases ha : a = 0
        · simp [ha]
        by_cases hb : b = 0
        · simp [hb]
        rcases le_total (O.valuation a) (O.valuation b) with hle | hle
        · have h1 : O.valuation (a + b) ≤ O.valuation b :=
            (O.valuation.map_add a b).trans (max_le hle le_rfl)
          rw [w462571 _ _ hab hb] at h1
          refine le_trans ?_ (le_max_right _ _)
          rw [w029106 _ hab, w029106 _ hb, WithZero.exp_le_exp, neg_le_neg_iff]
          exact Int.ediv_le_ediv w441784 h1
        · have h1 : O.valuation (a + b) ≤ O.valuation a :=
            (O.valuation.map_add a b).trans (max_le le_rfl hle)
          rw [w462571 _ _ hab ha] at h1
          refine le_trans ?_ (le_max_left _ _)
          rw [w029106 _ hab, w029106 _ ha, WithZero.exp_le_exp, neg_le_neg_iff]
          exact Int.ediv_le_ediv w441784 h1 }
  have w107972 : ∀ a : K, val a = f a := fun a => rfl
  have hsurj : Function.Surjective val := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, by rw [hx]; exact val.map_zero⟩
    refine ⟨b ^ (-WithZero.log x), ?_⟩
    rw [w107972, w029106 _ (zpow_ne_zero _ w055743), w042980 _ _ w055743, w700477,
      Int.mul_ediv_cancel _ w441784.ne', neg_neg, WithZero.exp_log hx]
  have w399561 : ∀ a : K, a ≠ 0 → (O.valuation a ≤ 1 ↔ 0 ≤ e a) := fun a ha => by
    rw [← map_one O.valuation, w462571 a 1 ha one_ne_zero, he1]
  have hconst : ∀ c : k, c ≠ 0 → val (algebraMap k K c) = 1 := by
    intro c hc
    have hc' : algebraMap k K c ≠ 0 := (map_ne_zero _).2 hc
    have h1 : 0 ≤ e (algebraMap k K c) := (w399561 _ hc').1 ((O.valuation_le_one_iff _).2 (hO c))
    have h2 : 0 ≤ e ((algebraMap k K c) ^ (-1 : ℤ)) := by
      refine (w399561 _ (zpow_ne_zero _ hc')).1 ((O.valuation_le_one_iff _).2 ?_)
      rw [zpow_neg_one, ← map_inv₀]
      exact hO c⁻¹
    rw [w042980 _ _ hc'] at h2
    have h3 : e (algebraMap k K c) = 0 := by omega
    rw [w107972, w029106 _ hc', h3]
    simp
  refine ⟨⟨val, hsurj, hconst⟩, ?_⟩
  ext a
  show val a ≤ 1 ↔ a ∈ O
  rw [← O.valuation_le_one_iff]
  by_cases ha : a = 0
  · simp [ha]
  rw [w399561 a ha, w107972, w029106 a ha, ← WithZero.exp_zero, WithZero.exp_le_exp, neg_nonpos,
    Int.ediv_nonneg_iff_of_pos w441784]

theorem w444623 (v : w877358 k K) (x : K) (hx : x ∈ w770264 v) :
    v040221 v x = IsLocalRing.residue (w770264 v) ⟨x, hx⟩ := by
  simp [v040221, hx]

theorem w939365 (v : w877358 k K) {σ : Type} (s : σ → K) (hs : ∀ i, s i ∈ w770264 v)
    (P : MvPolynomial σ k) :
    aeval (fun i => v040221 v (s i)) P = v040221 v (aeval s P) := by
  have hO : Over k (w770264 v) := fun c => w509576 v c
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, w444623 v _ (w509576 v a)]
    rfl
  | add p q hp hq =>
    have hmp := w922562 (w770264 v) hO s hs p
    have w125084 := w922562 (w770264 v) hO s hs q
    rw [map_add, map_add, hp, hq, w444623 v _ hmp, w444623 v _ w125084,
      w444623 v _ ((w770264 v).add_mem _ _ hmp w125084), ← map_add]
    rfl
  | mul_X p i hp =>
    have hmp := w922562 (w770264 v) hO s hs p
    rw [map_mul, map_mul, hp, aeval_X, aeval_X, w444623 v _ hmp,
      w444623 v _ (hs i),
      w444623 v _ ((w770264 v).mul_mem _ _ hmp (hs i)), ← map_mul]
    rfl

open IntermediateField.algebraAdjoinAdjoin in
theorem w192036 {R : Type} [Field R] [Algebra k R] (f : ι → R) :
    Algebra.trdeg k (adjoin k (Set.range f)) =
      Algebra.trdeg k (MvPolynomial ι k ⧸ RingHom.ker (aeval f : MvPolynomial ι k →ₐ[k] R)) := by
  have h1 := trdeg_add_eq (A := adjoin k (Set.range f)) k (Algebra.adjoin k (Set.range f))
  rw [trdeg_eq_zero (R := Algebra.adjoin k (Set.range f)) (A := adjoin k (Set.range f)), add_zero] at h1
  rw [← h1, ((Ideal.quotientKerEquivRange (aeval f : MvPolynomial ι k →ₐ[k] R)).trans
    (Subalgebra.equivOfEq _ _ (Algebra.adjoin_range_eq_range_aeval k f).symm)).trdeg_eq]

theorem w492380 (v : w877358 k K) (D : Ideal (MvPolynomial ι k)) (h : w082618 (w770264 v) t D) :
    RingHom.ker (aeval (fun i => v040221 v (t i)) : MvPolynomial ι k →ₐ[k] v949032 v) = D := by
  ext P
  rw [RingHom.mem_ker, h.2.2 P, w939365 v t h.2.1 P,
    w444623 v _ (w922562 (w770264 v) h.1 t h.2.1 P),
    IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]

theorem w307797 (D : Ideal (MvPolynomial ι k)) (hD : D.IsPrime) :
    ∃ J : Set ι, Algebra.trdeg k (MvPolynomial ι k ⧸ D) = Cardinal.mk J ∧
      ∀ P : MvPolynomial J k, rename Subtype.val P ∈ D → P = 0 := by
  have w363334 : FaithfulSMul k (MvPolynomial ι k ⧸ D) :=
    (faithfulSMul_iff_algebraMap_injective k _).mpr (algebraMap k _).injective
  set s : Set (MvPolynomial ι k ⧸ D) := Set.range fun i => Ideal.Quotient.mk D (X i) with hs
  have htop : ∀ x : MvPolynomial ι k ⧸ D, x ∈ Algebra.adjoin k s := by
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction p using MvPolynomial.induction_on with
    | C a =>
      have : Ideal.Quotient.mk D (C a) = algebraMap k _ a := rfl
      rw [this]; exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq => rw [map_add]; exact Subalgebra.add_mem _ hp hq
    | mul_X p i hp =>
      rw [map_mul]; exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin ⟨i, rfl⟩)
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k s) (MvPolynomial ι k ⧸ D) := by
    refine ⟨fun x => ?_⟩
    have : x = algebraMap (Algebra.adjoin k s) _ ⟨x, htop x⟩ := rfl
    rw [this]
    exact isAlgebraic_algebraMap _
  obtain ⟨T, hTs, hT⟩ := exists_isTranscendenceBasis_subset (R := k) s
  have hch : ∀ x : T, ∃ i, Ideal.Quotient.mk D (X i) = (x : MvPolynomial ι k ⧸ D) := fun x => hTs x.2
  choose g hg using hch
  have ginj : Function.Injective g := by
    intro a b hab
    apply Subtype.ext
    rw [← hg a, ← hg b, hab]
  let e : T ≃ Set.range g := Equiv.ofInjective g ginj
  refine ⟨Set.range g, ?_, ?_⟩
  · rw [← hT.cardinalMk_eq_trdeg, Cardinal.mk_range_eq g ginj]
  · have hind : AlgebraicIndependent k (fun j : Set.range g => Ideal.Quotient.mk D (X (j : ι))) := by
      have h1 := hT.1.comp e.symm e.symm.injective
      convert h1 using 1
      funext j
      simp only [Function.comp_apply]
      have hj : g (e.symm j) = (j : ι) := by
        have := congrArg Subtype.val (e.apply_symm_apply j)
        simpa [e, Equiv.ofInjective] using this
      rw [← hj, hg]
    have hcomp : (Ideal.Quotient.mkₐ k D).comp (rename (Subtype.val : Set.range g → ι)) =
        aeval (fun j : Set.range g => Ideal.Quotient.mk D (X (j : ι))) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp
    intro P hP
    have h0 : aeval (fun j : Set.range g => Ideal.Quotient.mk D (X (j : ι))) P = 0 := by
      rw [← hcomp, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact hP
    exact (algebraicIndependent_iff_injective_aeval.mp hind) (h0.trans (map_zero _).symm)

theorem w214633 : Algebra.trdeg k (adjoin k (Set.range t)) = Algebra.trdeg k K := by
  have := trdeg_add_eq k (adjoin k (Set.range t)) (A := K)
  rw [trdeg_eq_zero (R := adjoin k (Set.range t)) (A := K), add_zero] at this
  exact this

theorem w685260 (t : ι → K) [FiniteDimensional (adjoin k (Set.range t)) K] :
    Algebra.trdeg k K < Cardinal.aleph0 := by
  rw [← w214633 t, w192036]
  exact trdeg_lt_aleph0_of_finiteType

theorem w785918 (D : Ideal (MvPolynomial ι k))
    (w441061 : RingHom.ker (aeval t : MvPolynomial ι k →ₐ[k] K) ≤ D)
    (hD : Algebra.trdeg k (MvPolynomial ι k ⧸ D) + 1 = Algebra.trdeg k K) :
    ∃ P ∈ D, aeval t P ≠ 0 := by
  by_contra w713276
  push Not at w713276
  have w732115 : D = RingHom.ker (aeval t : MvPolynomial ι k →ₐ[k] K) :=
    le_antisymm (fun P hP => RingHom.mem_ker.mpr (w713276 P hP)) w441061
  rw [w732115, ← w192036, w214633 t] at hD
  obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp (w685260 (k := k) t)
  rw [hn] at hD
  norm_cast at hD
  omega

theorem w232341 {σ Γ : Type} [LinearOrderedCommGroupWithZero Γ] (w : Valuation K Γ)
    (s : σ → K) (hs : ∀ P : MvPolynomial σ k, P ≠ 0 → w (aeval s P) = 1) (z : K) (w333658 : z ≠ 0)
    (hz : w z < 1)
    (halg : ∀ i, IsIntegral (adjoin k (Set.range fun o : Option σ => Option.elim o z s)) (t i)) :
    ∃ Q : ℕ, 0 < Q ∧ ∀ a : K, a ≠ 0 → ∃ m : ℤ, w a ^ Q = w z ^ m := by
  classical
  have hwz : w z ≠ 0 := by simpa using w333658
  have hE : ∀ c : adjoin k (Set.range fun o : Option σ => Option.elim o z s), c ≠ 0 →
      ∃ m : ℤ, w (algebraMap _ K c) ^ 1 = w z ^ m := by
    intro c hc
    obtain ⟨m, hm⟩ := w827403 w s hs z w333658 hz c c.2 (by simpa using hc)
    exact ⟨m, by simpa using hm⟩
  let E := adjoin k (Set.range fun o : Option σ => Option.elim o z s)
  let L₁ := IntermediateField.adjoin E (Set.range t)
  have : FiniteDimensional E L₁ := IntermediateField.finiteDimensional_adjoin (fun x hx => by
    obtain ⟨i, rfl⟩ := hx; exact halg i)
  have : Module.Free E L₁ := Module.Free.of_divisionRing _ _
  have h1 : ∀ a ∈ adjoin k (Set.range t), a ≠ 0 →
      ∃ m : ℤ, w a ^ ((Module.finrank E L₁).factorial * 1) = w z ^ m := by
    intro a ha ha0
    have hle : adjoin k (Set.range t) ≤ L₁.restrictScalars k := by
      rw [IntermediateField.adjoin_le_iff]
      exact fun x hx => IntermediateField.subset_adjoin E _ hx
    have w073567 : a ∈ L₁ := hle ha
    let x : L₁ := ⟨a, w073567⟩
    have w314189 : IsIntegral E x := IsIntegral.of_finite E x
    refine w553640 w (w z) hwz 1 (Module.finrank E L₁) hE (minpoly E x)
      (minpoly.ne_zero w314189) (minpoly.natDegree_le x) a ha0 ?_
    have h2 : Polynomial.aeval (algebraMap L₁ K x) (minpoly E x) = 0 := by
      rw [Polynomial.aeval_algebraMap_apply, minpoly.aeval, map_zero]
    exact h2
  have w636585 : ∀ c : adjoin k (Set.range t), c ≠ 0 →
      ∃ m : ℤ, w (algebraMap _ K c) ^ ((Module.finrank E L₁).factorial * 1) = w z ^ m :=
    fun c hc => h1 c c.2 (by simpa using hc)
  refine ⟨(Module.finrank (adjoin k (Set.range t)) K).factorial *
    ((Module.finrank E L₁).factorial * 1), by positivity, fun a ha => ?_⟩
  have hint : IsIntegral (adjoin k (Set.range t)) a := IsIntegral.of_finite _ a
  exact w553640 w (w z) hwz _ _ w636585 (minpoly _ a) (minpoly.ne_zero hint)
    (minpoly.natDegree_le a) a ha (minpoly.aeval _ a)

theorem w923763 (O : ValuationSubring K) (D : Ideal (MvPolynomial ι k)) (h : w082618 O t D)
    (hD : Algebra.trdeg k (MvPolynomial ι k ⧸ D) + 1 = Algebra.trdeg k K) : ∃ v : w877358 k K, w770264 v = O ∧ w764325 t v := by
  classical
  obtain ⟨hO, ht, w058356⟩ := h
  have hmem : ∀ P, aeval t P ∈ O := w922562 O hO t ht
  have hle : ∀ P, O.valuation (aeval t P) ≤ 1 := fun P => (O.valuation_le_one_iff _).2 (hmem P)
  have hprime : D.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ne, Ideal.eq_top_iff_one, w058356]; simp
    · intro P Q hPQ
      rw [w058356, map_mul, map_mul] at hPQ
      rw [w058356, w058356]
      by_contra hc
      push Not at hc
      have h1 : O.valuation (aeval t P) = 1 := le_antisymm (hle P) hc.1
      have h2 : O.valuation (aeval t Q) = 1 := le_antisymm (hle Q) hc.2
      rw [h1, h2, one_mul] at hPQ
      exact lt_irrefl _ hPQ
  obtain ⟨J, w380577, w513829⟩ := w307797 D hprime
  let s : J → K := fun j => t j
  have hs : ∀ P : MvPolynomial J k, P ≠ 0 → O.valuation (aeval s P) = 1 := by
    intro P hP
    have e : aeval s P = aeval t (rename Subtype.val P) := by
      rw [MvPolynomial.aeval_rename]; rfl
    rw [e]
    refine le_antisymm (hle _) ?_
    by_contra hc
    push Not at hc
    exact hP (w513829 P ((w058356 _).2 hc))
  have w441061 : RingHom.ker (aeval t : MvPolynomial ι k →ₐ[k] K) ≤ D := by
    intro P hP
    rw [RingHom.mem_ker] at hP
    rw [w058356]; simp [hP]
  obtain ⟨P₀, w798972, hP₀⟩ := w785918 t D w441061 hD
  have hz : O.valuation (aeval t P₀) < 1 := (w058356 P₀).1 w798972
  have hind := w537288 O.valuation s hs (aeval t P₀) hP₀ hz
  have hbasis : IsTranscendenceBasis k (fun o : Option J => Option.elim o (aeval t P₀) s) := by
    refine hind.isTranscendenceBasis_of_trdeg_le_of_finite ?_
    rw [← hD, w380577, Cardinal.mk_option]
  have halg : ∀ i, IsIntegral (adjoin k (Set.range fun o : Option J => Option.elim o (aeval t P₀) s))
      (t i) := by
    have := hbasis.isAlgebraic_field
    intro i
    exact (Algebra.IsAlgebraic.isAlgebraic (t i)).isIntegral
  obtain ⟨Q, hQ, w107972⟩ := w232341 t O.valuation s hs (aeval t P₀) hP₀ hz halg
  obtain ⟨v, w573381⟩ := w321365 O hO (aeval t P₀) hP₀ hz Q hQ w107972
  refine ⟨v, w573381, ?_, ?_⟩
  · intro i
    rw [w877358.w000389]
    have : t i ∈ w770264 v := w573381 ▸ ht i
    exact (Valuation.mem_valuationSubring_iff _ _).1 this
  · have hc : w082618 (w770264 v) t D := w573381 ▸ ⟨hO, ht, w058356⟩
    rw [v159054, w192036, w492380 t v D hc, hD]
theorem w275123 (u : w877358 k K) (p : Polynomial K) (hp : p.Monic)
    (hc : ∀ i, u.val (p.coeff i) ≤ 1) {x : K} (hx : p.eval x = 0) : u.val x ≤ 1 := by
  by_contra h
  push Not at h
  have hx0 : u.val x ≠ 0 := (lt_trans zero_lt_one h).ne'
  rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hp.coeff_natDegree, one_mul] at hx
  have hlt : u.val (∑ i ∈ Finset.range p.natDegree, p.coeff i * x ^ i) < u.val (x ^ p.natDegree) := by
    apply Valuation.map_sum_lt _ (by simpa using pow_ne_zero _ hx0)
    intro i hi
    rw [map_mul, map_pow, map_pow]
    calc u.val (p.coeff i) * u.val x ^ i ≤ 1 * u.val x ^ i := mul_le_mul' (hc i) le_rfl
      _ = u.val x ^ i := one_mul _
      _ < u.val x ^ p.natDegree := pow_lt_pow_right₀ h (Finset.mem_range.1 hi)
  have := Valuation.map_add_eq_of_lt_left u.val hlt
  rw [add_comm, hx, map_zero, map_pow] at this
  exact pow_ne_zero _ hx0 this.symm

theorem w263681 (u : w877358 k K) (ht : ∀ i, u.w961495 (t i) 0) {a : K}
    (ha : a ∈ Algebra.adjoin k (Set.range t)) : u.val a ≤ 1 := by
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact u.w000389.1 (ht i)
  | algebraMap c => exact u.w000389.1 (u.w133803 c)
  | add x y _ _ hx hy => exact u.val.map_add_le hx hy
  | mul x y _ _ hx hy => rw [map_mul]; exact mul_le_one' hx hy

theorem w261729 (u : w877358 k K) (ht : ∀ i, u.w961495 (t i) 0) {a : K}
    (ha : IsIntegral (Algebra.adjoin k (Set.range t)) a) : u.val a ≤ 1 := by
  obtain ⟨p, hp, hpa⟩ := ha
  refine w275123 u (p.map (algebraMap _ K)) (hp.map _) (fun i => ?_) (by rwa [Polynomial.eval_map])
  rw [Polynomial.coeff_map]
  exact w263681 t u ht (p.coeff i).2

theorem w487813 (u : w877358 k K) (ht : ∀ i, u.w961495 (t i) 0) :
    ∃ c : K, c ≠ 0 ∧ IsIntegral (Algebra.adjoin k (Set.range t)) c ∧ u.val c < 1 := by
  by_contra H
  push Not at H
  have hA : ∀ a ∈ Algebra.adjoin k (Set.range t), a ≠ 0 → u.val a = 1 := fun a ha ha0 =>
    le_antisymm (w263681 t u ht ha)
      (H a ha0 (by simpa using isIntegral_algebraMap (R := Algebra.adjoin k (Set.range t)) (A := K) (x := ⟨a, ha⟩)))
  have hF : ∀ x ∈ adjoin k (Set.range t), u.val x ≤ 1 := by
    intro x hx
    obtain ⟨r, hr, s, hs, rfl⟩ := mem_adjoin_iff_div.1 hx
    by_cases hr0 : r = 0
    · simp [hr0]
    by_cases hs0 : s = 0
    · simp [hs0]
    rw [map_div₀, hA r hr hr0, hA s hs hs0, div_one]
  have hint : IsIntegral (adjoin k (Set.range t)) u.w405995⁻¹ := IsIntegral.of_finite _ _
  obtain ⟨p, hp, hpa⟩ := hint
  have hle := w275123 u (p.map (algebraMap _ K)) (hp.map _) (fun i => by
    rw [Polynomial.coeff_map]; exact hF _ (p.coeff i).2) (x := u.w405995⁻¹) (by rwa [Polynomial.eval_map])
  rw [map_inv₀, u.w275531] at hle
  have h1 : 1 < (WithZero.exp (-1 : ℤ))⁻¹ := by
    rw [← WithZero.exp_neg, neg_neg, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  exact absurd hle (not_le.2 h1)

theorem w233311 (u : w877358 k K) {y : K} (hy : y ≠ 0) : u.val y < 1 ↔ 0 < u.v121985 y := by
  rw [u.v994837 hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem w284622 (u : w877358 k K) {y : K} (hy : y ≠ 0) : 1 < u.val y ↔ u.v121985 y < 0 := by
  rw [u.v994837 hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega

theorem w038271 (u : w877358 k K) {y : K} (hy : y ≠ 0) : u.val y ≤ 1 ↔ 0 ≤ u.v121985 y := by
  rw [u.v994837 hy, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega

theorem w298144 (u : w877358 k K) {a b : K} (ha : a ≠ 0)
    (h : b = 0 ∨ u.v121985 a < u.v121985 b) : a + b ≠ 0 ∧ u.v121985 (a + b) = u.v121985 a := by
  have hlt : u.val b < u.val a := by
    by_cases hb : b = 0
    · rw [hb, map_zero]
      exact (zero_lt_iff).2 (by simpa using ha)
    · rcases h with h | h
      · exact absurd h hb
      · rw [u.v994837 ha, u.v994837 hb, WithZero.exp_lt_exp]; omega
  have w573381 : u.val (a + b) = u.val a := Valuation.map_add_eq_of_lt_left _ hlt
  refine ⟨fun e => ?_, ?_⟩
  · rw [e, map_zero] at w573381
    exact ha (by simpa using w573381.symm)
  · simp only [w877358.v121985, w573381]

theorem w242326 (u w : w877358 k K) (h : u ≠ w) : ∃ a : K, u.val a ≤ 1 ∧ 1 < w.val a := by
  by_contra hc
  push Not at hc
  apply h
  have key : ∀ e : K, e ≠ 0 → 0 ≤ u.v121985 e → 0 ≤ w.v121985 e := fun e he h0 =>
    (w038271 w he).1 (hc e ((w038271 u he).2 h0))
  have unit : ∀ e : K, e ≠ 0 → u.v121985 e = 0 → w.v121985 e = 0 := by
    intro e he h0
    have h1 := key e he (by omega)
    have h2 := key e⁻¹ (inv_ne_zero he) (by rw [w877358.w926864]; omega)
    rw [w877358.w926864] at h2
    omega
  set π := u.w405995 with hπ
  have w452736 : π ≠ 0 := u.w366030
  have w237831 : u.v121985 π = 1 := u.w732602
  have lin : ∀ a : K, a ≠ 0 → w.v121985 a = u.v121985 a * w.v121985 π := by
    intro a ha
    have hp : π ^ (-(u.v121985 a)) ≠ 0 := zpow_ne_zero _ w452736
    have he : a * π ^ (-(u.v121985 a)) ≠ 0 := mul_ne_zero ha hp
    have hu : u.v121985 (a * π ^ (-(u.v121985 a))) = 0 := by
      rw [u.v232594 ha hp, w877358.w674486, w237831]; ring
    have hw := unit _ he hu
    rw [w.v232594 ha hp, w877358.w674486] at hw
    linarith
  have hm : 0 ≤ w.v121985 π := key π w452736 (by omega)
  have hρ := lin w.w405995 w.w366030
  rw [w877358.w732602] at hρ
  have m1 : w.v121985 π = 1 := Int.eq_one_of_dvd_one hm (Dvd.intro_left _ hρ.symm)
  apply w877358.ext
  apply Valuation.ext
  intro a
  by_cases ha : a = 0
  · simp [ha]
  · rw [u.v994837 ha, w.v994837 ha, lin a ha, m1, mul_one]

theorem w313571 (v u : w877358 k K) (h : v ≠ u) :
    ∃ z : K, z ≠ 0 ∧ v.v121985 z < 0 ∧ 0 < u.v121985 z := by
  obtain ⟨a, w350689, w158765⟩ := w242326 u v (Ne.symm h)
  obtain ⟨b, hb1, hb2⟩ := w242326 v u h
  have ha0 : a ≠ 0 := by rintro rfl; simp at w158765
  have w055743 : b ≠ 0 := by rintro rfl; simp at hb2
  refine ⟨a / b, div_ne_zero ha0 w055743, ?_, ?_⟩
  · rw [v.w620740 ha0 w055743]
    have := (w284622 v ha0).1 w158765
    have := (w038271 v w055743).1 hb1
    omega
  · rw [u.w620740 ha0 w055743]
    have := (w038271 u ha0).1 w350689
    have := (w284622 u w055743).1 hb2
    omega

theorem w628191 (v : w877358 k K) (s : Finset (w877358 k K)) (hs : v ∉ s) :
    ∃ y : K, y ≠ 0 ∧ v.v121985 y < 0 ∧ ∀ u ∈ s, 0 < u.v121985 y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨v.w405995⁻¹, inv_ne_zero v.w366030, by simp, by simp⟩
  | insert u' s hu' ih =>
    have hvu : v ≠ u' := fun e => hs (e ▸ Finset.mem_insert_self _ _)
    obtain ⟨y, hy0, hyv, w336925⟩ := ih (fun e => hs (Finset.mem_insert_of_mem e))
    obtain ⟨z, w333658, w525928, hzu⟩ := w313571 v u' hvu
    obtain ⟨m, hm1, w917482⟩ : ∃ m : ℕ, 1 ≤ m ∧ ∀ u ∈ s, 0 < (m : ℤ) * u.v121985 y + u.v121985 z := by
      refine ⟨s.sup (fun u => (u.v121985 z).natAbs) + 1, by omega, ?_⟩
      intro u hu
      have h1 : (u.v121985 z).natAbs ≤ s.sup (fun u => (u.v121985 z).natAbs) :=
        Finset.le_sup (f := fun u => (u.v121985 z).natAbs) hu
      have h2 := w336925 u hu
      have h4 : -(u.v121985 z) ≤ ((u.v121985 z).natAbs : ℤ) := by omega
      have h5 : ((s.sup (fun u => (u.v121985 z).natAbs) : ℕ) : ℤ) ≥ ((u.v121985 z).natAbs : ℤ) := by exact_mod_cast h1
      push_cast
      nlinarith
    have w597482 : y ^ m ≠ 0 := pow_ne_zero _ hy0
    by_cases hA : 0 ≤ u'.v121985 y
    · refine ⟨y ^ m * z, mul_ne_zero w597482 w333658, ?_, ?_⟩
      · rw [v.v232594 w597482 w333658, w877358.v182947]
        nlinarith
      · intro u hu
        rw [u.v232594 w597482 w333658, w877358.v182947]
        rcases Finset.mem_insert.1 hu with rfl | hu
        · nlinarith
        · exact w917482 u hu
    · push Not at hA
      have hv1 := w298144 v (a := y ^ m) (b := 1) w597482
        (Or.inr (by rw [w877358.v182947, w877358.v976526]; nlinarith))
      have hu1 := w298144 u' (a := y ^ m) (b := 1) w597482
        (Or.inr (by rw [w877358.v182947, w877358.v976526]; nlinarith))
      have hw0 : 1 + y ^ m ≠ 0 := by rw [add_comm]; exact hv1.1
      have w153730 : z * y ^ m ≠ 0 := mul_ne_zero w333658 w597482
      refine ⟨z * y ^ m / (1 + y ^ m), div_ne_zero w153730 hw0, ?_, ?_⟩
      · rw [v.w620740 w153730 hw0, v.v232594 w333658 w597482, add_comm (1 : K), hv1.2]
        omega
      · intro u hu
        rw [u.w620740 w153730 hw0, u.v232594 w333658 w597482]
        rcases Finset.mem_insert.1 hu with rfl | hu
        · rw [add_comm (1 : K), hu1.2]
          omega
        · have hs1 := w298144 u (a := (1 : K)) (b := y ^ m) one_ne_zero
            (Or.inr (by rw [w877358.v182947, w877358.v976526]; have := w336925 u hu; nlinarith))
          rw [hs1.2, w877358.v976526, w877358.v182947]
          have := w917482 u hu
          omega

theorem w450103 (v : w877358 k K) (s : Finset (w877358 k K)) (hs : v ∉ s) :
    ∃ y : K, 1 < v.val y ∧ ∀ u ∈ s, u.val y < 1 := by
  obtain ⟨y, hy0, w573381, hu⟩ := w628191 v s hs
  exact ⟨y, (w284622 v hy0).2 w573381, fun u h => (w233311 u hy0).2 (hu u h)⟩

theorem w861752 (u : w877358 k K) {a : K} (h : a ∈ w770264 u) :
    v040221 u a = IsLocalRing.residue (w770264 u) ⟨a, h⟩ := by
  simp [v040221, h]

theorem w098968 (u : w877358 k K) {a b : K} (ha : a ∈ w770264 u) (hb : b ∈ w770264 u) :
    v040221 u (a + b) = v040221 u a + v040221 u b := by
  rw [w861752 u ha, w861752 u hb,
    w861752 u (add_mem ha hb), ← map_add]
  rfl

theorem w099993 (u : w877358 k K) {a b : K} (ha : a ∈ w770264 u) (hb : b ∈ w770264 u) :
    v040221 u (a * b) = v040221 u a * v040221 u b := by
  rw [w861752 u ha, w861752 u hb,
    w861752 u (mul_mem ha hb), ← map_mul]
  rfl

theorem w811491 (u : w877358 k K) (ht : ∀ i, u.w961495 (t i) 0) (P : MvPolynomial ι k) :
    MvPolynomial.aeval t P ∈ w770264 u :=
  (u.w000389).1 (w877358.w961495.aeval ht P)

theorem w575793 (u : w877358 k K) (ht : ∀ i, u.w961495 (t i) 0) (P : MvPolynomial ι k) :
    MvPolynomial.aeval (fun i => v040221 u (t i)) P = v040221 u (MvPolynomial.aeval t P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, w861752 u (w509576 u a)]
    rfl
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, w098968 u (w811491 t u ht p)
      (w811491 t u ht q)]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
      w099993 u (w811491 t u ht p) ((u.w000389).1 (ht i))]

theorem w368609 (u : w877358 k K) (ht : ∀ i, u.w961495 (t i) 0) (P : MvPolynomial ι k) :
    P ∈ RingHom.ker (MvPolynomial.aeval (R := k) fun i => v040221 u (t i)) ↔ u.val (MvPolynomial.aeval t P) < 1 := by
  rw [RingHom.mem_ker, w575793 t u ht P,
    w861752 u (w811491 t u ht P),
    IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    (Valuation.isEquiv_valuation_valuationSubring u.val).lt_one_iff_lt_one]

open IntermediateField.algebraAdjoinAdjoin in
theorem w285324 {M : Type} [Field M] [Algebra k M] (y : ι → M) :
    Algebra.trdeg k (MvPolynomial ι k ⧸ RingHom.ker (MvPolynomial.aeval (R := k) y)) = v159054 k (Set.range y) := by
  rw [(Ideal.quotientKerEquivRange (MvPolynomial.aeval (R := k) y)).trdeg_eq, MvPolynomial.aeval_range, v159054,
    ← trdeg_add_eq (A := ↥(adjoin k (Set.range y))) k (Algebra.adjoin k (Set.range y)),
    trdeg_eq_zero (R := ↥(Algebra.adjoin k (Set.range y))) (A := ↥(adjoin k (Set.range y))), add_zero]

theorem w190271 (v : w877358 k K) (ht : ∀ i, v.w961495 (t i) 0) :
    ∃ P : Ideal (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring, P.IsPrime ∧
      ∀ b, b ∈ P ↔ v.val (b : K) < 1 := by
  have hle : ∀ b : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring, v.val (b : K) ≤ 1 :=
    fun b => w261729 t v ht b.2
  let P : Ideal (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring :=
    { carrier := {b | v.val (b : K) < 1}
      add_mem' := fun {a b} ha hb => by
        show v.val ((a : K) + (b : K)) < 1
        exact v.val.map_add_lt ha hb
      zero_mem' := by
        show v.val (0 : K) < 1
        simp
      smul_mem' := fun c b hb => by
        show v.val ((c : K) * (b : K)) < 1
        rw [map_mul]
        calc v.val (c : K) * v.val (b : K) ≤ 1 * v.val (b : K) := by gcongr; exact hle c
          _ < 1 := by rw [one_mul]; exact hb }
  refine ⟨P, ⟨?_, ?_⟩, fun b => Iff.rfl⟩
  · rw [Ne, Ideal.eq_top_iff_one]
    show ¬ v.val ((1 : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring) : K) < 1
    simp
  · intro a b hab
    by_contra hcon
    push Not at hcon
    have ha : ¬ v.val (a : K) < 1 := hcon.1
    have hb : ¬ v.val (b : K) < 1 := hcon.2
    have w350689 : v.val (a : K) = 1 := le_antisymm (hle a) (not_lt.mp ha)
    have hb1 : v.val (b : K) = 1 := le_antisymm (hle b) (not_lt.mp hb)
    have : v.val ((a : K) * (b : K)) < 1 := hab
    rw [map_mul, w350689, hb1, one_mul] at this
    exact lt_irrefl _ this

theorem w301068 (v : w877358 k K) (ht : ∀ i, v.w961495 (t i) 0) : ∃ R : LocalSubring K,
    IsIntegrallyClosedIn R.toSubring K ∧
    (∀ x ∈ R.toSubring, ∃ b s : K, IsIntegral (Algebra.adjoin k (Set.range t)) b ∧
        IsIntegral (Algebra.adjoin k (Set.range t)) s ∧ v.val s = 1 ∧ x * s = b) ∧
    (∀ b, IsIntegral (Algebra.adjoin k (Set.range t)) b → b ∈ R.toSubring) ∧
    (∀ V : ValuationSubring K, R ≤ V.toLocalSubring → ∀ b, IsIntegral (Algebra.adjoin k (Set.range t)) b →
        (V.valuation b < 1 ↔ v.val b < 1)) := by
  obtain ⟨P, hP, w022361⟩ := w190271 t v ht
  have hle : ∀ b : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring, v.val (b : K) ≤ 1 :=
    fun b => w261729 t v ht b.2
  refine ⟨LocalSubring.ofPrime _ P, ?_, ?_, ?_, ?_⟩
  · rw [Subring.isIntegrallyClosedIn_iff]
    intro x hx
    obtain ⟨m, hm⟩ := IsIntegral.exists_multiple_integral_of_isLocalization P.primeCompl x hx
    have w172686 : m • x ∈ (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring :=
      Subring.isIntegrallyClosedIn_iff.mp inferInstance hm
    have hm0 : ((m : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring) : K) ≠ 0 := by
      intro h0
      exact m.2 ((w022361 _).2 (by rw [h0]; simp))
    obtain ⟨z, hz⟩ : ∃ z : (LocalSubring.ofPrime _ P).toSubring, (z : K) * (m : K) = m • x := by
      refine ⟨IsLocalization.mk' (LocalSubring.ofPrime _ P).toSubring
        (⟨m • x, w172686⟩ : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring) m, ?_⟩
      have key := IsLocalization.mk'_spec (LocalSubring.ofPrime _ P).toSubring
        (⟨m • x, w172686⟩ : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring) m
      exact congrArg (fun z : (LocalSubring.ofPrime _ P).toSubring => (z : K)) key
    rw [Submonoid.smul_def, Algebra.smul_def] at hz
    have w694113 : algebraMap (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring K (m : _) = (m : K) := rfl
    rw [w694113, mul_comm (m : K) x] at hz
    have hxz : x = (z : K) := (mul_right_cancel₀ hm0 hz).symm
    rw [hxz]
    exact z.2
  · intro x hx
    obtain ⟨⟨b, s⟩, e⟩ := IsLocalization.mk'_surjective P.primeCompl
      (⟨x, hx⟩ : (LocalSubring.ofPrime _ P).toSubring)
    have e' : IsLocalization.mk' (LocalSubring.ofPrime _ P).toSubring b s = ⟨x, hx⟩ := e
    have key := IsLocalization.mk'_spec (LocalSubring.ofPrime _ P).toSubring b s
    rw [e'] at key
    have w415429 := congrArg (fun z : (LocalSubring.ofPrime _ P).toSubring => (z : K)) key
    simp only [Subring.coe_mul] at w415429
    refine ⟨(b : K), ((s : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring) : K),
      b.2, (s : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring).2, ?_, w415429⟩
    have hs : ¬ v.val ((s : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring) : K) < 1 := by
      rw [← w022361]; exact s.2
    exact le_antisymm (hle _) (not_lt.mp hs)
  · intro b hb
    exact LocalSubring.le_ofPrime _ P hb
  · rintro V ⟨h, hloc⟩ b hb
    have w457901 : b ∈ (LocalSubring.ofPrime _ P).toSubring := LocalSubring.le_ofPrime _ P hb
    have w632953 : b ∈ V := h w457901
    have h1 : V.valuation b < 1 ↔ ¬ IsUnit (⟨b, w632953⟩ : V) := by
      rw [ValuationSubring.valuation_eq_one_iff]
      constructor
      · intro hl he; rw [he] at hl; exact lt_irrefl _ hl
      · intro w713276; exact lt_of_le_of_ne (V.valuation_le_one ⟨b, w632953⟩) w713276
    have h2 : IsUnit (⟨b, w632953⟩ : V) ↔ IsUnit (⟨b, w457901⟩ : (LocalSubring.ofPrime _ P).toSubring) := by
      constructor
      · intro hu
        exact hloc.map_nonunit _ hu
      · intro hu
        exact hu.map (Subring.inclusion h)
    have h3 : IsUnit (⟨b, w457901⟩ : (LocalSubring.ofPrime _ P).toSubring) ↔
        (⟨b, hb⟩ : (integralClosure (Algebra.adjoin k (Set.range t)) K).toSubring) ∈ P.primeCompl :=
      IsLocalization.AtPrime.isUnit_to_map_iff (LocalSubring.ofPrime _ P).toSubring P ⟨b, hb⟩
    rw [h1, h2, h3]
    show ¬ (_ ∉ P) ↔ _
    rw [not_not, w022361]

theorem w101119 (v : w877358 k K) (w573381 : w764325 t v) (V : ValuationSubring K)
    (hB : ∀ b, IsIntegral (Algebra.adjoin k (Set.range t)) b → b ∈ V)
    (hc : ∀ b, IsIntegral (Algebra.adjoin k (Set.range t)) b → (V.valuation b < 1 ↔ v.val b < 1)) :
    ∃ w : w877358 k K, w770264 w = V ∧ w764325 t w ∧
      ∀ b, IsIntegral (Algebra.adjoin k (Set.range t)) b → (w.val b < 1 ↔ v.val b < 1) := by
  have hA : ∀ a ∈ Algebra.adjoin k (Set.range t), IsIntegral (Algebra.adjoin k (Set.range t)) a :=
    fun a ha => isIntegral_algebraMap (R := Algebra.adjoin k (Set.range t)) (A := K) (x := ⟨a, ha⟩)
  have hP : ∀ P : MvPolynomial ι k, MvPolynomial.aeval t P ∈ Algebra.adjoin k (Set.range t) := by
    intro P
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  have w829029 : w082618 V t (RingHom.ker (MvPolynomial.aeval (R := k) fun i => v040221 v (t i))) := by
    refine ⟨fun c => hB _ (hA _ (Subalgebra.algebraMap_mem _ c)),
      fun i => hB _ (hA _ (Algebra.subset_adjoin ⟨i, rfl⟩)), fun P => ?_⟩
    rw [w368609 t v w573381.1 P]
    exact (hc _ (hA _ (hP P))).symm
  have hD : Algebra.trdeg k (MvPolynomial ι k ⧸ RingHom.ker (MvPolynomial.aeval (R := k) fun i => v040221 v (t i)))
      + 1 = Algebra.trdeg k K := by
    rw [w285324]
    exact w573381.2
  obtain ⟨w, hw, w291673⟩ := w923763 t V _ w829029 hD
  refine ⟨w, hw, w291673, fun b hb => ?_⟩
  rw [← hc b hb, ← hw]
  have he := Valuation.isEquiv_valuation_valuationSubring w.val
  have := he.lt_iff_lt (x := b) (y := 1)
  simpa using this

theorem w160464 {v : w877358 k K} (w573381 : w764325 t v) {g : K} (hg : v.w961495 g 0) : ∃ s, v.val s = 1 ∧
    IsIntegral (Algebra.adjoin k (Set.range t)) s ∧ IsIntegral (Algebra.adjoin k (Set.range t)) (s * g) := by
  classical
  obtain ⟨R, w863065, w686916, w544230, w495512⟩ := w301068 t v w573381.1
  have := w863065
  have key : ∀ x : K, x ∉ R.toSubring → ∃ w : w877358 k K, w764325 t w ∧
      (∀ b, IsIntegral (Algebra.adjoin k (Set.range t)) b → (w.val b < 1 ↔ v.val b < 1)) ∧ 1 < w.val x := by
    intro x hx
    obtain ⟨V, w741127, hxV⟩ := LocalSubring.exists_le_valuationSubring_of_isIntegrallyClosedIn hx
    obtain ⟨w, hwV, hw, hwc⟩ := w101119 t v w573381 V (fun b hb => w741127.1 (w544230 b hb)) (w495512 V w741127)
    refine ⟨w, hw, hwc, ?_⟩
    rw [← hwV] at hxV
    simpa [w770264, Valuation.mem_valuationSubring_iff] using hxV
  obtain ⟨c, hc0, w782085, w144612⟩ := w487813 t v w573381.1
  have hfin := w903357 (k := k) t hc0
  have w697146 : ∀ w : w877358 k K, w764325 t w →
      (∀ b, IsIntegral (Algebra.adjoin k (Set.range t)) b → (w.val b < 1 ↔ v.val b < 1)) → w ∈ hfin.toFinset := by
    intro w hw hwc
    rw [Set.Finite.mem_toFinset]
    refine ⟨hw, fun h0 => ?_⟩
    have h1 : w.val c < 1 := (hwc c w782085).2 w144612
    rw [w.v994837 hc0, h0] at h1
    simp at h1
  obtain ⟨y, hyv, w336925⟩ := w450103 v (hfin.toFinset.erase v) (by simp)
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hyv
  have hvx : v.val (y / (1 + y)) = 1 := by
    have h : v.val (1 + y) = v.val y := Valuation.map_add_eq_of_lt_right _ (by simpa using hyv)
    rw [map_div₀, h, div_self (by simpa using hy0)]
  have w960908 : ∀ u ∈ hfin.toFinset.erase v, u.val (y / (1 + y)) < 1 := by
    intro u hu
    have h : u.val (1 + y) = 1 := by
      rw [Valuation.map_add_eq_of_lt_left _ (by simpa using w336925 u hu)]
      simp
    rw [map_div₀, h, div_one]
    exact w336925 u hu
  have hxR : y / (1 + y) ∈ R.toSubring := by
    by_contra hx
    obtain ⟨w, hw, hwc, hwx⟩ := key _ hx
    by_cases hwv : w = v
    · subst hwv
      rw [hvx] at hwx
      exact lt_irrefl _ hwx
    · exact lt_irrefl _ (hwx.trans (w960908 w (Finset.mem_erase.2 ⟨hwv, w697146 w hw hwc⟩)))
  obtain ⟨b, s, hb, hs, w401429, hxs⟩ := w686916 _ hxR
  have w939040 : g ∈ R.toSubring := by
    by_contra w939040
    obtain ⟨w, hw, hwc, w316762⟩ := key g w939040
    have hwv : w ≠ v := by
      intro h
      rw [h] at w316762
      exact absurd ((w877358.w000389 v).1 hg) (not_le.2 w316762)
    have hwx := w960908 w (Finset.mem_erase.2 ⟨hwv, w697146 w hw hwc⟩)
    have hws : w.val s ≤ 1 := w261729 t w hw.1 hs
    have hwb : w.val b < 1 := by
      calc w.val b = w.val (y / (1 + y)) * w.val s := by rw [← hxs, map_mul]
        _ ≤ w.val (y / (1 + y)) := mul_le_of_le_one_right' hws
        _ < 1 := hwx
    have hvb := (hwc b hb).1 hwb
    rw [← hxs, map_mul, hvx, w401429, one_mul] at hvb
    exact lt_irrefl _ hvb
  obtain ⟨b', s', hb', hs', w635114, hgs⟩ := w686916 g w939040
  exact ⟨s', w635114, hs', by rw [mul_comm, hgs]; exact hb'⟩
theorem w662314 (w : w877358 k K) (ht : ∀ i, w.w961495 (t i) 0) {x : K}
    (hx : IsIntegral (Algebra.adjoin k (Set.range t)) x) : w.val x ≤ 1 := by
  have hA : ∀ a : Algebra.adjoin k (Set.range t), w.val (algebraMap _ K a) ≤ 1 := by
    intro a
    obtain ⟨P, hP⟩ : (a : K) ∈ (MvPolynomial.aeval (R := k) t).range := by
      rw [← Algebra.adjoin_range_eq_range_aeval]; exact a.2
    have h1 := w877358.w961495.aeval ht P
    rw [w877358.w000389] at h1
    show w.val (a : K) ≤ 1
    rw [← hP]; exact h1
  obtain ⟨f, hm, hf⟩ := hx
  by_cases hn : f.natDegree = 0
  · rw [Polynomial.natDegree_eq_zero] at hn
    obtain ⟨c, rfl⟩ := hn
    have hc : c = 1 := by rw [Polynomial.Monic, Polynomial.leadingCoeff_C] at hm; exact hm
    simp [hc] at hf
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
      one_mul, add_eq_zero_iff_eq_neg] at hf
  apply_fun w.val at hf
  simp only [Valuation.map_neg, map_pow] at hf
  contrapose! hf
  refine ne_of_lt (w.val.map_sum_lt ?_ ?_)
  · simp [hn, (hf.trans' (zero_lt_one)).ne']
  · simp only [Finset.mem_range, map_mul, map_pow]
    intro _ hi
    exact mul_lt_of_le_one_of_lt (hA _) <| pow_lt_pow_right₀ hf hi

theorem w427528 (v w : w877358 k K) (H : ∀ g, v.val g ≤ 1 → w.val g ≤ 1) : v = w := by
  have H0 : ∀ g : K, g ≠ 0 → 0 ≤ v.v121985 g → 0 ≤ w.v121985 g := by
    intro g hg h0
    have h1 := H g (by rw [← v.w000389, v.v364476 hg]; exact h0)
    rwa [← w.w000389, w.v364476 hg] at h1
  have H1 : ∀ g : K, g ≠ 0 → 0 < v.v121985 g → 0 < w.v121985 g := by
    intro g hg hpos
    by_contra hc
    have hw0 : w.v121985 g = 0 := by have := H0 g hg hpos.le; omega
    obtain ⟨h, hh⟩ : ∃ h : K, h = w.w405995⁻¹ := ⟨_, rfl⟩
    have w767044 : h ≠ 0 := by rw [hh]; exact inv_ne_zero w.w366030
    have w291673 : w.v121985 h = -1 := by rw [hh, w877358.w926864, w877358.w732602]
    have w735866 : v.v121985 h < 0 := by
      by_contra hc'
      have := H0 h w767044 (by omega)
      omega
    have hz := zpow_ne_zero (-v.v121985 h) hg
    have e1 := v.v232594 hz w767044
    have e2 := w.v232594 hz w767044
    rw [w877358.w674486] at e1 e2
    have h2 := H0 _ (mul_ne_zero hz w767044) (by rw [e1]; nlinarith)
    rw [e2, hw0, w291673] at h2
    omega
  have H2 : ∀ g : K, g ≠ 0 → v.v121985 g = 0 → w.v121985 g = 0 := by
    intro g hg h0
    have a1 := H0 g hg h0.ge
    have a2 := H0 g⁻¹ (inv_ne_zero hg) (by rw [w877358.w926864]; omega)
    rw [w877358.w926864] at a2
    omega
  have key : ∀ g : K, g ≠ 0 → w.v121985 g = v.v121985 g * w.v121985 v.w405995 := by
    intro g hg
    have hu := zpow_ne_zero (-v.v121985 g) v.w366030
    have e1 := v.v232594 hg hu
    have e2 := w.v232594 hg hu
    rw [w877358.w674486, w877358.w732602] at e1
    rw [w877358.w674486] at e2
    have h3 := H2 _ (mul_ne_zero hg hu) (by rw [e1]; ring)
    rw [e2] at h3
    linear_combination h3
  have ha : w.v121985 v.w405995 = 1 := by
    have hpos := H1 _ v.w366030 (by simp)
    have h4 := key _ w.w366030
    rw [w877358.w732602] at h4
    exact Int.eq_one_of_mul_eq_one_left hpos.le h4.symm
  have w472461 : ∀ g, w.v121985 g = v.v121985 g := by
    intro g
    by_cases hg : g = 0
    · simp [hg]
    · rw [key g hg, ha, mul_one]
  apply w877358.ext
  ext g
  by_cases hg : g = 0
  · simp [hg]
  · rw [v.v994837 hg, w.v994837 hg, w472461]

theorem w268319 {v w : w877358 k K} (w573381 : w764325 t v) (hw : w764325 t w) (h : v ≠ w) :
    ∃ s, IsIntegral (Algebra.adjoin k (Set.range t)) s ∧ v.val s = 1 ∧ w.val s < 1 := by
  have hn : ¬ ∀ g, v.val g ≤ 1 → w.val g ≤ 1 := fun H => h (w427528 v w H)
  push Not at hn
  obtain ⟨g, w173606, w316762⟩ := hn
  obtain ⟨s, hs1, hsi, w036812⟩ := w160464 t w573381 (v.w000389.2 w173606)
  refine ⟨s, hsi, hs1, ?_⟩
  have hle := w662314 t w hw.1 w036812
  rw [map_mul] at hle
  by_contra hc
  push Not at hc
  have h5 : w.val g ≤ w.val s * w.val g := le_mul_of_one_le_left' hc
  exact absurd (h5.trans hle) (not_le.2 w316762)
theorem w151396 (P A : Type) [CommRing P] [IsDomain P] [IsIntegrallyClosed P]
    [IsNoetherianRing P] [CommRing A] [Algebra P A] [Algebra A K] [Algebra P K] [IsScalarTower P A K]
    [Algebra.IsIntegral P A] [FaithfulSMul P K] [CharZero K]
    (hfin : letI := FractionRing.liftAlgebra P K; FiniteDimensional (FractionRing P) K) :
    ∃ Z : Finset K, ∀ g, IsIntegral A g ↔ g ∈ Submodule.span A (Z : Set K) := by
  let _ := FractionRing.liftAlgebra P K
  have : CharZero (FractionRing P) :=
    (algebraMap (FractionRing P) K).charZero
  have : Algebra.IsIntegral (FractionRing P) K := Algebra.IsIntegral.of_finite _ _
  have : Algebra.IsSeparable (FractionRing P) K := Algebra.IsSeparable.of_integral _ _
  have : Module.Finite P (integralClosure P K) :=
    IsIntegralClosure.finite P (FractionRing P) K (integralClosure P K)
  obtain ⟨w065886, hZc⟩ := Module.Finite.fg_top (R := P) (M := integralClosure P K)
  classical
  refine ⟨w065886.image Subtype.val, fun g => ⟨fun hg => ?_, fun hg => ?_⟩⟩
  · have w220496 : IsIntegral P g := isIntegral_trans g hg
    have h1 : (⟨g, w220496⟩ : integralClosure P K) ∈ Submodule.span P (w065886 : Set _) := by
      rw [hZc]; exact Submodule.mem_top
    have h2 := Submodule.mem_map_of_mem (f := (integralClosure P K).val.toLinearMap) h1
    rw [Submodule.map_span] at h2
    have h3 := Submodule.span_le_restrictScalars P A _ h2
    simpa [Finset.coe_image] using h3
  · have hsub : Submodule.span A ((w065886.image Subtype.val : Finset K) : Set K) ≤
        Subalgebra.toSubmodule (integralClosure A K) := by
      rw [Submodule.span_le]
      intro z hz
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hz
      exact c.2.tower_top
    exact hsub hg

theorem w917979 [CharZero k] : ∃ Z : Finset K, ∀ g, IsIntegral (Algebra.adjoin k (Set.range t)) g ↔
    g ∈ Submodule.span (Algebra.adjoin k (Set.range t)) (Z : Set K) := by
  have hft : Algebra.FiniteType k (Algebra.adjoin k (Set.range t)) :=
    (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_def.mpr ⟨_, Set.finite_range t, rfl⟩)
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k (Algebra.adjoin k (Set.range t))
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let _ : Algebra (MvPolynomial (Fin s) k) (Algebra.adjoin k (Set.range t)) := g.toRingHom.toAlgebra
  let _ : Algebra (MvPolynomial (Fin s) k) K :=
    ((Algebra.adjoin k (Set.range t)).val.toRingHom.comp g.toRingHom).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin s) k) (Algebra.adjoin k (Set.range t)) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) (Algebra.adjoin k (Set.range t)) := ⟨hint⟩
  have : FaithfulSMul (MvPolynomial (Fin s) k) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (Subtype.val_injective.comp hinj)
  refine w151396 (MvPolynomial (Fin s) k) (Algebra.adjoin k (Set.range t)) ?_
  let _ := FractionRing.liftAlgebra (MvPolynomial (Fin s) k) K
  have hti : ∀ i, IsIntegral (FractionRing (MvPolynomial (Fin s) k)) (t i) := by
    intro i
    have h0 : IsIntegral (Algebra.adjoin k (Set.range t))
        (algebraMap (Algebra.adjoin k (Set.range t)) K ⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩) :=
      isIntegral_algebraMap
    exact (isIntegral_trans (R := MvPolynomial (Fin s) k) _ h0).tower_top
  have hM : FiniteDimensional (FractionRing (MvPolynomial (Fin s) k))
      (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin s) k)) (Set.range t)) :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hti i)
  have hle : ∀ x ∈ IntermediateField.adjoin k (Set.range t),
      x ∈ IntermediateField.adjoin (FractionRing (MvPolynomial (Fin s) k)) (Set.range t) := by
    intro x hx
    have hs : (IntermediateField.adjoin k (Set.range t)).toSubfield ≤
        (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin s) k)) (Set.range t)).toSubfield := by
      rw [IntermediateField.adjoin_toSubfield]
      apply Subfield.closure_le.mpr
      rintro _ (⟨c, rfl⟩ | ⟨i, rfl⟩)
      · have hc : algebraMap k K c = algebraMap (FractionRing (MvPolynomial (Fin s) k)) K
            (algebraMap (MvPolynomial (Fin s) k) _ (MvPolynomial.C c)) := by
          rw [← IsScalarTower.algebraMap_apply]
          show _ = ((Algebra.adjoin k (Set.range t)).val (g (MvPolynomial.C c)))
          rw [← MvPolynomial.algebraMap_eq, g.commutes, AlgHom.commutes]
        rw [hc]
        exact IntermediateField.algebraMap_mem _ _
      · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    exact hs hx
  let _ : Algebra (IntermediateField.adjoin k (Set.range t))
      (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin s) k)) (Set.range t)) :=
    RingHom.toAlgebra
      { toFun := fun e => ⟨e, hle e e.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
  have : IsScalarTower (IntermediateField.adjoin k (Set.range t))
      (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin s) k)) (Set.range t)) K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Module.Finite (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin s) k)) (Set.range t)) K :=
    Module.Finite.of_restrictScalars_finite (IntermediateField.adjoin k (Set.range t)) _ K
  exact Module.Finite.trans
    (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin s) k)) (Set.range t)) K
end w617758


theorem w802842 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra w439279 w925012] (O' : ValuationSubring w925012)
    (σ : w925012 ≃ₐ[w439279] w925012) (w573381 : ∀ x, O'.valuation (σ x) = O'.valuation x)
    (hw : ∀ x, x ≠ 0 → O'.valuation (σ x - x) < O'.valuation x) (i : ℕ) :
    ∀ x, x ≠ 0 → O'.valuation ((σ ^ i) x - x) < O'.valuation x := by
  induction i with
  | zero =>
    intro x hx
    simpa [zero_lt_iff] using hx
  | succ i ih =>
    intro x hx
    have e : (σ ^ (i + 1)) x - x = σ ((σ ^ i) x - x) + (σ x - x) := by
      rw [pow_succ', AlgEquiv.mul_apply, map_sub]; ring
    rw [e]
    refine Valuation.map_add_lt _ ?_ (hw x hx)
    rw [w573381]; exact ih x hx

theorem w350100 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra w439279 w925012]
    (σ : w925012 ≃ₐ[w439279] w925012) (a : w925012) (ha : σ a = a) (i : ℕ) : (σ ^ i) a = a := by
  induction i with
  | zero => simp
  | succ i ih => rw [pow_succ', AlgEquiv.mul_apply, ih, ha]

theorem w202868 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra w439279 w925012] [FiniteDimensional w439279 w925012]
    [IsGalois w439279 w925012] (O' : ValuationSubring w925012)
    (hn : ∀ m : ℕ, m ∣ Module.finrank w439279 w925012 → O'.valuation (m : w925012) = 1) (σ : w925012 ≃ₐ[w439279] w925012)
    (w573381 : ∀ x, O'.valuation (σ x) = O'.valuation x)
    (hw : ∀ x, x ≠ 0 → O'.valuation (σ x - x) < O'.valuation x) : σ = 1 := by
  classical
  set m := orderOf σ with hm
  have w424745 : m ∣ Module.finrank w439279 w925012 := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact orderOf_dvd_natCard σ
  have hvm : O'.valuation (m : w925012) = 1 := hn m w424745
  have hm0 : (m : w925012) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hvm; exact zero_ne_one hvm
  have w751958 : σ ^ m = 1 := pow_orderOf_eq_one σ
  have key : ∀ z : w925012, z ≠ 0 →
      O'.valuation (∑ i ∈ Finset.range m, ((σ ^ i) z - z)) < O'.valuation z := by
    intro z hz
    exact Valuation.map_sum_lt _ (by simpa using hz) fun i _ => w802842 w439279 w925012 O' σ w573381 hw i z hz
  by_contra w713276
  obtain ⟨x, hx⟩ : ∃ x, σ x ≠ x := by
    by_contra w264725
    push Not at w264725
    exact w713276 (AlgEquiv.ext fun x => by simpa using w264725 x)
  set S := ∑ i ∈ Finset.range m, (σ ^ i) x with hS
  have w413779 : σ S = S := by
    rw [hS, map_sum]
    have : ∀ i ∈ Finset.range m, σ ((σ ^ i) x) = (σ ^ (i + 1)) x := fun i _ => by
      rw [pow_succ', AlgEquiv.mul_apply]
    rw [Finset.sum_congr rfl this]
    have h1 := Finset.sum_range_succ (fun i => (σ ^ i) x) m
    have h2 := Finset.sum_range_succ' (fun i => (σ ^ i) x) m
    rw [w751958] at h1
    simp only [pow_zero, AlgEquiv.one_apply] at h1 h2
    linear_combination h1 - h2
  set P := (m : w925012)⁻¹ * S with hP
  have w775050 : σ P = P := by
    rw [hP, map_mul, w413779, map_inv₀, map_natCast]
  have hPi : ∀ i, (σ ^ i) P = P := w350100 w439279 w925012 σ P w775050
  set y := x - P with hy
  have hy0 : y ≠ 0 := by
    intro h0
    apply hx
    have : x = P := sub_eq_zero.1 h0
    rw [this, w775050]
  have hsum : ∑ i ∈ Finset.range m, (σ ^ i) y = 0 := by
    simp only [hy, map_sub, Finset.sum_sub_distrib, hPi, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hS, hP]
    field_simp
    ring
  have e2 : ∑ i ∈ Finset.range m, ((σ ^ i) y - y) = -((m : w925012) * y) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have := key y hy0
  rw [e2, Valuation.map_neg, map_mul, hvm, one_mul] at this
  exact lt_irrefl _ this

theorem w946976 (Γ₀ : Type) [LinearOrderedCommGroupWithZero Γ₀] (a t : Γ₀) (ha : a ≠ 0)
    (ht : t < 1) : a * t < a := by
  by_contra hc
  push Not at hc
  have : a⁻¹ * a ≤ a⁻¹ * (a * t) := by gcongr
  rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul] at this
  exact absurd this (not_le.2 ht)

theorem w575021 (w925012 : Type) [Field w925012] (O' : ValuationSubring w925012) (c : w925012)
    (hc : O'.valuation (c - 1) < 1) (j : ℤ) : O'.valuation (c ^ j - 1) < 1 := by
  have hc1 : O'.valuation c = 1 := by
    have e : c = 1 + (c - 1) := by ring
    rw [e, Valuation.map_one_add_of_lt _ hc]
  have w083233 : ∀ n : ℕ, O'.valuation (c ^ n - 1) < 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have e : c ^ (n + 1) - 1 = c ^ n * (c - 1) + (c ^ n - 1) := by ring
      rw [e]
      refine Valuation.map_add_lt _ ?_ ih
      rw [map_mul, map_pow, hc1, one_pow, one_mul]; exact hc
  have hc0 : c ≠ 0 := by
    intro h0; rw [h0, map_zero] at hc1; exact zero_ne_one hc1
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg j
  · simpa using w083233 n
  · have w621878 : c ^ n ≠ 0 := pow_ne_zero _ hc0
    have e : c ^ (-(n : ℤ)) - 1 = -(c ^ n - 1) / c ^ n := by
      rw [zpow_neg, zpow_natCast]; field_simp; ring
    rw [e, map_div₀, Valuation.map_neg, map_pow, hc1, one_pow, div_one]
    exact w083233 n

theorem w509377 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra w439279 w925012] (O' : ValuationSubring w925012)
    (π : w925012) (hπ : ∀ y : w925012, y ≠ 0 → ∃ j : ℤ, O'.valuation y = O'.valuation π ^ j) (σ : w925012 ≃ₐ[w439279] w925012)
    (hT : (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1)))
    (h : O'.valuation (σ π - π) < O'.valuation π) : ∀ y, y ≠ 0 → O'.valuation (σ y - y) < O'.valuation y := by
  intro y hy
  have w452736 : π ≠ 0 := by
    intro h0; rw [h0, map_zero, sub_zero, map_zero] at h; exact lt_irrefl _ h
  have w236690 : O'.valuation π ≠ 0 := by simpa using w452736
  obtain ⟨j, hj⟩ := hπ y hy
  set c := σ π / π with w839225
  have w207997 : σ π = c * π := by rw [w839225, div_mul_cancel₀ _ w452736]
  have hc : O'.valuation (c - 1) < 1 := by
    by_contra hc
    push Not at hc
    have e : (c - 1) * π = σ π - π := by rw [w207997]; ring
    have : 1 * O'.valuation π ≤ O'.valuation (c - 1) * O'.valuation π := by gcongr
    rw [one_mul, ← map_mul, e] at this
    exact absurd h (not_lt.2 this)
  have hc1 : O'.valuation c = 1 := by
    have e : c = 1 + (c - 1) := by ring
    rw [e, Valuation.map_one_add_of_lt _ hc]
  set u := y / π ^ j with hu
  have hvu : O'.valuation u = 1 := by
    rw [hu, map_div₀, map_zpow₀, hj, div_self (zpow_ne_zero _ w236690)]
  have w003997 : y = π ^ j * u := by
    rw [hu, mul_div_cancel₀ _ (zpow_ne_zero _ w452736)]
  have w180603 : σ y = c ^ j * π ^ j * σ u := by
    rw [w003997, map_mul, map_zpow₀, w207997, mul_zpow]
  have e : σ y - y = π ^ j * (c ^ j * (σ u - u) + (c ^ j - 1) * u) := by
    rw [w180603]; linear_combination (-1 : w925012) * w003997
  rw [e, map_mul]
  have hlt : O'.valuation (c ^ j * (σ u - u) + (c ^ j - 1) * u) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_
    · rw [map_mul, map_zpow₀, hc1, one_zpow, one_mul]
      exact (hT u).2 hvu.le
    · rw [map_mul, hvu, mul_one]
      exact w575021 w925012 O' c hc j
  have hyv : O'.valuation (π ^ j) = O'.valuation y := by rw [map_zpow₀, hj]
  rw [hyv]
  exact w946976 _ _ _ (by simpa using hy) hlt

theorem w488159 (R : Type) [CommRing R] [IsDomain R] (d : ℕ) :
    (Polynomial.nthRootsFinset d (1 : R)).card ≤ d := by
  classical
  rw [Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

theorem w901022 (w925012 : Type) [Field w925012] (O' : ValuationSubring w925012) (a b : O') :
    IsLocalRing.residue O' a = IsLocalRing.residue O' b ↔ O'.valuation ((a : w925012) - b) < 1 := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
  simp

theorem w426102 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra w439279 w925012] (O' : ValuationSubring w925012)
    (π : w925012) (σ τ : w925012 ≃ₐ[w439279] w925012)
    (hσ : (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1)))
    (hτ : (∀ x, O'.valuation (τ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (τ x - x) < 1)))
    (h : O'.valuation (σ π - τ π) < O'.valuation π) :
    (∀ x, O'.valuation ((τ⁻¹ * σ) x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation ((τ⁻¹ * σ) x - x) < 1)) ∧ O'.valuation ((τ⁻¹ * σ) π - π) < O'.valuation π := by
  have hs : ∀ y, O'.valuation (τ.symm y) = O'.valuation y := fun y => by
    have := (hτ (τ.symm y)).1
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.symm
  have hr : ∀ x, (τ⁻¹ * σ) x - x = τ.symm (σ x - τ x) := fun x => by
    rw [map_sub, AlgEquiv.symm_apply_apply]
    rfl
  refine ⟨fun x => ⟨?_, fun hx => ?_⟩, ?_⟩
  · show O'.valuation (τ.symm (σ x)) = _
    rw [hs, (hσ x).1]
  · rw [hr, hs]
    have e : σ x - τ x = (σ x - x) - (τ x - x) := by ring
    rw [e]
    exact Valuation.map_sub_lt _ ((hσ x).2 hx) ((hτ x).2 hx)
  · rw [hr, hs]
    exact h

open Classical in
theorem w883486 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra w439279 w925012] [FiniteDimensional w439279 w925012]
    [IsGalois w439279 w925012] (O' : ValuationSubring w925012)
    (hn : ∀ m : ℕ, m ∣ Module.finrank w439279 w925012 → O'.valuation (m : w925012) = 1)
    (π : w925012) (w452736 : π ≠ 0) (hπ : ∀ y : w925012, y ≠ 0 → ∃ j : ℤ, O'.valuation y = O'.valuation π ^ j)
    (S : Set w925012) (d : ℕ) (hd : 0 < d) (hS : ∃ b ∈ S, O'.valuation (π ^ d) = O'.valuation b) :
    (Finset.univ.filter fun σ : w925012 ≃ₐ[w439279] w925012 => (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1)) ∧
      ∀ x, x ≠ 0 → (∃ b ∈ S, O'.valuation x = O'.valuation b) → O'.valuation (σ x - x) < O'.valuation x).card
      ≤ d := by
  classical
  obtain ⟨b, w418262, hb⟩ := hS
  have w961853 : O'.valuation π ≠ 0 := (Valuation.ne_zero_iff _).2 w452736
  have hq : ∀ σ : w925012 ≃ₐ[w439279] w925012, O'.valuation (σ π) = O'.valuation π → σ π / π ∈ O' := fun σ hσ => by
    rw [← ValuationSubring.valuation_le_one_iff, map_div₀, hσ, div_self w961853]
  let θ : (w925012 ≃ₐ[w439279] w925012) → IsLocalRing.ResidueField O' := fun σ =>
    if h : σ π / π ∈ O' then IsLocalRing.residue O' ⟨σ π / π, h⟩ else 0
  refine le_trans (Finset.card_le_card_of_injOn θ ?_ ?_) (w488159 _ d)
  · intro σ hσ
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hσ
    have hm := hq σ (hσ.1 π).1
    rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset hd]
    simp only [θ, dite_eq_left hm]
    rw [← map_pow, ← map_one (IsLocalRing.residue O'), w901022]
    have hx := hσ.2 (π ^ d) (pow_ne_zero _ w452736) ⟨b, w418262, hb⟩
    have e : ((⟨σ π / π, hm⟩ ^ d : O') : w925012) - ((1 : O') : w925012) = (σ (π ^ d) - π ^ d) / π ^ d := by
      push_cast
      rw [map_pow, div_pow, sub_div, div_self (pow_ne_zero _ w452736)]
    rw [e, map_div₀]
    exact (div_lt_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (pow_ne_zero _ w452736)))).2 hx
  · intro σ hσ τ hτ hστ
    simp only [Finset.coe_filter, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hσ hτ
    have w934649 := hq σ (hσ.1 π).1
    have w146161 := hq τ (hτ.1 π).1
    simp only [θ, dite_eq_left w934649, dite_eq_left w146161] at hστ
    rw [w901022] at hστ
    have hlt : O'.valuation (σ π - τ π) < O'.valuation π := by
      have e : σ π - τ π = (σ π / π - τ π / π) * π := by
        field_simp
      rw [e, map_mul]
      simpa using mul_lt_mul_of_pos_right hστ (zero_lt_iff.2 w961853)
    obtain ⟨w313956, w545705⟩ := w426102 w439279 w925012 O' π σ τ hσ.1 hτ.1 hlt
    have w752278 := w509377 w439279 w925012 O' π hπ (τ⁻¹ * σ) w313956 w545705
    have h1 := w202868 w439279 w925012 O' hn (τ⁻¹ * σ) (fun x => (w313956 x).1) w752278
    exact (inv_mul_eq_one.1 h1).symm

theorem w813280 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra w439279 w925012] (O' : ValuationSubring w925012)
    (σ : w925012 ≃ₐ[w439279] w925012) (hT : (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1)))
    (b x : w925012) (hb : σ b = b) (hx : x ≠ 0) (hxb : O'.valuation x = O'.valuation b) :
    O'.valuation (σ x - x) < O'.valuation x := by
  have w055743 : b ≠ 0 := by
    rintro rfl
    rw [map_zero] at hxb
    exact hx ((Valuation.zero_iff _).1 hxb)
  have hxu : x = b * (x / b) := by field_simp
  have hvu : O'.valuation (x / b) = 1 := by
    rw [map_div₀, hxb, div_self]
    exact (Valuation.ne_zero_iff _).2 w055743
  have h1 : O'.valuation (σ (x / b) - x / b) < 1 := (hT (x / b)).2 hvu.le
  have e : σ x - x = b * (σ (x / b) - x / b) := by
    conv_lhs => rw [hxu]
    rw [map_mul, hb]; ring
  rw [e, map_mul, hxb]
  have hb' : 0 < O'.valuation b := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 w055743)
  calc O'.valuation b * O'.valuation (σ (x / b) - x / b) < O'.valuation b * 1 :=
        mul_lt_mul_of_pos_left h1 hb'
    _ = O'.valuation b := mul_one _

open Classical in
theorem w858519 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra w439279 w925012] [FiniteDimensional w439279 w925012]
    [IsGalois w439279 w925012] (O' : ValuationSubring w925012)
    (hn : ∀ m : ℕ, m ∣ Module.finrank w439279 w925012 → O'.valuation (m : w925012) = 1)
    (π : w925012) (w452736 : π ≠ 0) (hπ : ∀ y : w925012, y ≠ 0 → ∃ j : ℤ, O'.valuation y = O'.valuation π ^ j)
    (F₁ F₂ : IntermediateField w439279 w925012)
    (hc₁ : ∃ d, 0 < d ∧ (∃ b ∈ F₁, O'.valuation (π ^ d) = O'.valuation b) ∧
      d ≤ (Finset.univ.filter fun σ : w925012 ≃ₐ[w439279] w925012 => (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1)) ∧ ∀ x ∈ F₁, σ x = x).card)
    (hc₂ : ∃ d, 0 < d ∧ (∃ b ∈ F₂, O'.valuation (π ^ d) = O'.valuation b) ∧
      d ≤ (Finset.univ.filter fun σ : w925012 ≃ₐ[w439279] w925012 => (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1)) ∧ ∀ x ∈ F₂, σ x = x).card)
    (h : ∀ a ∈ F₂, ∃ b ∈ F₁, O'.valuation a = O'.valuation b) (x : w925012)
    (hx : ∀ σ : w925012 ≃ₐ[w439279] w925012, (∀ y ∈ F₁, σ y = y) → (∀ y ∈ F₂, σ y = y) → σ x = x) :
    ∃ b ∈ F₁, O'.valuation x = O'.valuation b := by
  classical
  obtain ⟨d₁, hd₁, ⟨b₁, w321241, hb₁⟩, hA₁⟩ := hc₁
  obtain ⟨d₂, hd₂, ⟨b₂, w951098, hb₂⟩, hA₂⟩ := hc₂
  let w355979 : (w925012 ≃ₐ[w439279] w925012) → Prop := fun σ => (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1))
  let w474742 : Set w925012 → Finset (w925012 ≃ₐ[w439279] w925012) := fun S => Finset.univ.filter fun σ : w925012 ≃ₐ[w439279] w925012 => w355979 σ ∧
      ∀ x, x ≠ 0 → (∃ b ∈ S, O'.valuation x = O'.valuation b) → O'.valuation (σ x - x) < O'.valuation x
  let A : Finset (w925012 ≃ₐ[w439279] w925012) := Finset.univ.filter fun σ : w925012 ≃ₐ[w439279] w925012 => w355979 σ ∧ ∀ x ∈ F₁, σ x = x
  let B : Finset (w925012 ≃ₐ[w439279] w925012) := Finset.univ.filter fun σ : w925012 ≃ₐ[w439279] w925012 => w355979 σ ∧ ∀ x ∈ F₂, σ x = x
  have hcard : ∀ (S : Set w925012) (d : ℕ), 0 < d → (∃ b ∈ S, O'.valuation (π ^ d) = O'.valuation b) →
      (w474742 S).card ≤ d := fun S d hd hS => w883486 w439279 w925012 O' hn π w452736 hπ S d hd hS
  have w306050 : ∀ (S : Set w925012) (σ : w925012 ≃ₐ[w439279] w925012), w355979 σ → (∀ y ∈ S, σ y = y) → σ ∈ w474742 S := by
    intro S σ hT hS
    simp only [w474742, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hT, fun x hx ⟨b, w418262, hxb⟩ => ?_⟩
    exact w813280 w439279 w925012 O' σ hT b x (hS b w418262) hx hxb
  have hA1 : A = w474742 (F₁ : Set w925012) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro σ hσ
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact w306050 _ σ hσ.1 (fun y hy => hσ.2 y hy)
    · exact (hcard _ d₁ hd₁ ⟨b₁, w321241, hb₁⟩).trans hA₁
  have w347809 : B = w474742 (F₂ : Set w925012) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro σ hσ
      simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      exact w306050 _ σ hσ.1 (fun y hy => hσ.2 y hy)
    · exact (hcard _ d₂ hd₂ ⟨b₂, w951098, hb₂⟩).trans hA₂
  have hmono : w474742 (F₁ : Set w925012) ⊆ w474742 (F₂ : Set w925012) := by
    intro σ hσ
    simp only [w474742, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    refine ⟨hσ.1, fun x hx ⟨a, haS, hxa⟩ => ?_⟩
    obtain ⟨b, w418262, hab⟩ := h a haS
    exact hσ.2 x hx ⟨b, w418262, hxa.trans hab⟩
  have hAB : ∀ σ ∈ A, (∀ y ∈ F₁, σ y = y) ∧ ∀ y ∈ F₂, σ y = y := by
    intro σ hσ
    have w553526 : σ ∈ B := by rw [w347809]; exact hmono (hA1 ▸ hσ)
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hσ w553526
    exact ⟨hσ.2, w553526.2⟩
  by_cases hx0 : x = 0
  · exact ⟨0, F₁.zero_mem, by rw [hx0]⟩
  obtain ⟨j, hj⟩ := hπ x hx0
  let S : Set w925012 := {y | ∀ σ ∈ A, σ y = y}
  have hxS : x ∈ S := fun σ hσ => hx σ (hAB σ hσ).1 (hAB σ hσ).2
  have w169878 : b₁ ∈ S := fun σ hσ => (hAB σ hσ).1 b₁ w321241
  set g := Int.gcd j (d₁ : ℤ) with hg
  have w453817 : 0 < g := Int.gcd_pos_of_ne_zero_right _ (by exact_mod_cast hd₁.ne')
  have w161552 : (g : ℤ) = j * Int.gcdA j d₁ + d₁ * Int.gcdB j d₁ := Int.gcd_eq_gcd_ab j d₁
  have w055033 : x ^ Int.gcdA j d₁ * b₁ ^ Int.gcdB j d₁ ∈ S := by
    intro σ hσ
    rw [map_mul, map_zpow₀, map_zpow₀, hxS σ hσ, w169878 σ hσ]
  have hz : O'.valuation (π ^ g) = O'.valuation (x ^ Int.gcdA j d₁ * b₁ ^ Int.gcdB j d₁) := by
    rw [map_mul, map_zpow₀, map_zpow₀, hj, ← hb₁, map_pow, map_pow, ← zpow_natCast (O'.valuation π) d₁,
      ← zpow_natCast (O'.valuation π) g, ← zpow_mul, ← zpow_mul, ← zpow_add₀ ((Valuation.ne_zero_iff _).2 w452736), w161552]
  have w168508 : A ⊆ w474742 S := fun σ hσ => w306050 S σ (by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hσ; exact hσ.1) (fun y hy => hy σ hσ)
  have hle : d₁ ≤ g := hA₁.trans ((Finset.card_le_card w168508).trans (hcard S g w453817 ⟨_, w055033, hz⟩))
  have hgd : g ∣ d₁ := by
    have := Int.gcd_dvd_right j (d₁ : ℤ)
    rw [← hg] at this
    exact_mod_cast this
  have w566702 : g = d₁ := le_antisymm (Nat.le_of_dvd hd₁ hgd) hle
  have hdj : (d₁ : ℤ) ∣ j := by
    have := Int.gcd_dvd_left j (d₁ : ℤ)
    rw [← hg, w566702] at this
    exact this
  obtain ⟨q, hq⟩ := hdj
  refine ⟨b₁ ^ q, zpow_mem w321241 q, ?_⟩
  rw [hj, hq, map_zpow₀, ← hb₁, map_pow, zpow_mul, zpow_natCast]


theorem w687469 (w925012 : Type) [Field w925012] [Algebra k w925012] (O' : ValuationSubring w925012) (w : w877358 k w925012)
    (hw : w770264 w = O') : ∀ y : w925012, y ≠ 0 → ∃ j : ℤ, O'.valuation y = O'.valuation w.w405995 ^ j := by
  intro y hy
  refine ⟨w.v121985 y, ?_⟩
  have hu0 : w.w405995 ≠ 0 := w.w366030
  set u : w925012 := y / w.w405995 ^ (w.v121985 y) with hu
  have w235109 : u ≠ 0 := div_ne_zero hy (zpow_ne_zero _ hu0)
  have hwu : w.val u = 1 := by
    rw [hu, map_div₀, map_zpow₀, w.w275531, w.v994837 hy, ← WithZero.exp_zsmul]
    simp
  have h1 : u ∈ O' := by
    rw [← hw]; exact (Valuation.mem_valuationSubring_iff _ _).2 hwu.le
  have h2 : u⁻¹ ∈ O' := by
    rw [← hw]; exact (Valuation.mem_valuationSubring_iff _ _).2 (by rw [map_inv₀, hwu, inv_one])
  have hv1 : O'.valuation u ≤ 1 := (O'.valuation_le_one_iff u).2 h1
  have w291978 : O'.valuation u⁻¹ ≤ 1 := (O'.valuation_le_one_iff _).2 h2
  have hm : O'.valuation u * O'.valuation u⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ w235109, map_one]
  have w107972 : O'.valuation u = 1 := by
    apply le_antisymm hv1
    calc (1 : O'.ValueGroup) = O'.valuation u * O'.valuation u⁻¹ := hm.symm
      _ ≤ O'.valuation u * 1 := by gcongr
      _ = O'.valuation u := mul_one _
  have hy' : y = u * w.w405995 ^ (w.v121985 y) := by
    rw [hu, div_mul_cancel₀]; exact zpow_ne_zero _ hu0
  calc O'.valuation y = O'.valuation (u * w.w405995 ^ (w.v121985 y)) := by rw [← hy']
    _ = O'.valuation w.w405995 ^ (w.v121985 y) := by rw [map_mul, w107972, one_mul, map_zpow₀]

theorem w647361 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra k w925012] [Algebra w439279 w925012]
    [FiniteDimensional w439279 w925012] (S : IntermediateField k w925012) (hS : ∀ b : w439279, algebraMap w439279 w925012 b ∈ S) :
    Module.Finite S w925012 := by
  obtain ⟨t, ht⟩ := (Module.Finite.fg_top : (⊤ : Submodule w439279 w925012).FG)
  refine ⟨⟨t, ?_⟩⟩
  rw [eq_top_iff]
  intro x hx0
  clear hx0
  have hx : x ∈ Submodule.span w439279 (t : Set w925012) := by rw [ht]; trivial
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul b y _ hy =>
    have : b • y = (⟨algebraMap w439279 w925012 b, hS b⟩ : S) • y := by
      rw [Algebra.smul_def]; rfl
    rw [this]; exact Submodule.smul_mem _ _ hy

theorem w346286 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra k w439279] [Algebra k w925012] [Algebra w439279 w925012]
    [IsScalarTower k w439279 w925012] [FiniteDimensional w439279 w925012] (O' : ValuationSubring w925012) (v : w877358 k w439279)
    (w573381 : O'.comap (algebraMap w439279 w925012) = w770264 v) : ∃ w : w877358 k w925012, w770264 w = O' := by
  have hfin : Module.Finite (IsScalarTower.toAlgHom k w439279 w925012).fieldRange w925012 :=
    w647361 w439279 w925012 _ (fun b => ⟨b, rfl⟩)
  have hφ : 0 < v857391 (IsScalarTower.toAlgHom k w439279 w925012) := Module.finrank_pos
  exact w020873 (IsScalarTower.toAlgHom k w439279 w925012) hφ v O' w573381

theorem w980465 (w925012 : Type) [Field w925012] [Algebra k w925012] (O' : ValuationSubring w925012)
    (w : w877358 k w925012) (hw : w770264 w = O') : w.val.IsEquiv O'.valuation := by
  subst hw; exact Valuation.isEquiv_valuation_valuationSubring _

theorem w941100 (w821864 w925012 : Type) [Field w821864] [Field w925012] [Algebra k w821864] [Algebra k w925012]
    (φ : w821864 →ₐ[k] w925012) (w : w877358 k w925012) (v : w877358 k w821864) (h : (w770264 w).comap φ.toRingHom = w770264 v) :
    ∃ e : ℕ, w070328 φ w v e ∧ (e : ℤ) = w.v121985 (φ v.w405995) := by
  have hmem : ∀ a, φ a ∈ w770264 w ↔ a ∈ w770264 v := fun a => by rw [← h]; rfl
  have w112245 : ∀ {M : Type} [Field M] [Algebra k M] (u : w877358 k M) (x : M), x ≠ 0 →
      (x ∈ w770264 u ↔ 0 ≤ u.v121985 x) := by
    intro M _ _ u x hx
    rw [Valuation.mem_valuationSubring_iff, ← u.w000389, u.v364476 hx]
  have w846707 : v.w405995 ≠ 0 := v.w366030
  have hpos : 0 < w.v121985 (φ v.w405995) := by
    have h1 : v.w405995⁻¹ ∉ w770264 v := by
      rw [w112245 v _ (inv_ne_zero w846707), w877358.w926864, w877358.w732602]; norm_num
    have h2 : φ v.w405995⁻¹ ∉ w770264 w := fun hh => h1 ((hmem _).1 hh)
    rw [w112245 w _ ((map_ne_zero φ).2 (inv_ne_zero w846707)), map_inv₀, w877358.w926864] at h2
    omega
  have key : ∀ a, w.v121985 (φ a) = w.v121985 (φ v.w405995) * v.v121985 a := by
    intro a
    by_cases ha : a = 0
    · simp [ha]
    have w147913 : v.w405995 ^ v.v121985 a ≠ 0 := zpow_ne_zero _ w846707
    have hu0 : a / v.w405995 ^ v.v121985 a ≠ 0 := div_ne_zero ha w147913
    have hvu : v.v121985 (a / v.w405995 ^ v.v121985 a) = 0 := by
      rw [v.w620740 ha w147913, w877358.w674486, w877358.w732602]; ring
    have h1 : φ (a / v.w405995 ^ v.v121985 a) ∈ w770264 w := (hmem _).2 ((w112245 v _ hu0).2 hvu.ge)
    have h2 : φ (a / v.w405995 ^ v.v121985 a)⁻¹ ∈ w770264 w :=
      (hmem _).2 ((w112245 v _ (inv_ne_zero hu0)).2 (by rw [w877358.w926864, hvu]; simp))
    rw [w112245 w _ ((map_ne_zero φ).2 hu0)] at h1
    rw [w112245 w _ ((map_ne_zero φ).2 (inv_ne_zero hu0)), map_inv₀, w877358.w926864] at h2
    have hwu : w.v121985 (φ (a / v.w405995 ^ v.v121985 a)) = 0 := by omega
    have hau : φ a = φ (a / v.w405995 ^ v.v121985 a) * φ v.w405995 ^ v.v121985 a := by
      rw [← map_zpow₀, ← map_mul, div_mul_cancel₀ _ w147913]
    rw [hau, w.v232594 ((map_ne_zero φ).2 hu0) (zpow_ne_zero _ ((map_ne_zero φ).2 w846707)), w877358.w674486, hwu]
    ring
  refine ⟨(w.v121985 (φ v.w405995)).toNat, ⟨by omega, fun a => ?_⟩, by omega⟩
  rw [key a, Int.toNat_of_nonneg hpos.le]

def w864663 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra k w439279] [Algebra k w925012] [Algebra w439279 w925012]
    [IsScalarTower k w439279 w925012] (σ : w925012 ≃ₐ[w439279] w925012) (w : w877358 k w925012) : w877358 k w925012 where
  val := w.val.comap (σ.symm : w925012 →+* w925012)
  surj := fun g => by
    obtain ⟨x, hx⟩ := w.surj g
    exact ⟨σ x, by simpa using hx⟩
  const := fun c hc => by
    have : σ.symm (algebraMap k w925012 c) = algebraMap k w925012 c := by
      rw [IsScalarTower.algebraMap_apply k w439279 w925012, AlgEquiv.commutes]
    show w.val (σ.symm (algebraMap k w925012 c)) = 1
    rw [this]
    exact w.const c hc

theorem w202493 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra k w439279] [Algebra k w925012]
    [Algebra w439279 w925012] [IsScalarTower k w439279 w925012] (σ : w925012 ≃ₐ[w439279] w925012) (w : w877358 k w925012) (x : w925012) :
    (w864663 w439279 w925012 σ w).val x = w.val (σ.symm x) := rfl

theorem w386285 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra k w439279] [Algebra k w925012]
    [Algebra w439279 w925012] [IsScalarTower k w439279 w925012] (σ : w925012 ≃ₐ[w439279] w925012) (w : w877358 k w925012) (x : w925012) :
    (w864663 w439279 w925012 σ w).v121985 x = w.v121985 (σ.symm x) := rfl

def w856460 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra k w925012] [Algebra w439279 w925012]
    (σ : w925012 ≃ₐ[w439279] w925012) (w w' : w877358 k w925012) (h : ∀ x, w'.val (σ x) = w.val x) : w770264 w ≃+* w770264 w' where
  toFun x := ⟨σ x, by rw [Valuation.mem_valuationSubring_iff, h]; exact x.2⟩
  invFun y := ⟨σ.symm y, by
    rw [Valuation.mem_valuationSubring_iff, ← h, AlgEquiv.apply_symm_apply]; exact y.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply x)
  right_inv y := Subtype.ext (σ.apply_symm_apply y)
  map_mul' x y := Subtype.ext (map_mul σ (x : w925012) (y : w925012))
  map_add' x y := Subtype.ext (map_add σ (x : w925012) (y : w925012))

def w034729 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra k w439279] [Algebra k w925012] [Algebra w439279 w925012]
    [IsScalarTower k w439279 w925012] (σ : w925012 ≃ₐ[w439279] w925012) (w w' : w877358 k w925012) (h : ∀ x, w'.val (σ x) = w.val x) :
    v949032 w ≃ₐ[k] v949032 w' :=
  AlgEquiv.ofRingEquiv (f := IsLocalRing.ResidueField.mapEquiv (w856460 w439279 w925012 σ w w' h))
    (fun c => by
      change IsLocalRing.ResidueField.map ((w856460 w439279 w925012 σ w w' h) : w770264 w →+* w770264 w')
        (IsLocalRing.residue _ ⟨algebraMap k w925012 c, w509576 w c⟩) =
          IsLocalRing.residue _ ⟨algebraMap k w925012 c, w509576 w' c⟩
      rw [IsLocalRing.ResidueField.map_residue]
      congr 1
      apply Subtype.ext
      show σ (algebraMap k w925012 c) = algebraMap k w925012 c
      rw [IsScalarTower.algebraMap_apply k w439279 w925012, AlgEquiv.commutes])

theorem w742517 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra k w439279] [Algebra k w925012]
    [Algebra w439279 w925012] [IsScalarTower k w439279 w925012] (σ : w925012 ≃ₐ[w439279] w925012) (w w' : w877358 k w925012)
    (h : ∀ x, w'.val (σ x) = w.val x) (x : w925012) :
    w034729 w439279 w925012 σ w w' h (v040221 w x) = v040221 w' (σ x) := by
  by_cases hx : x ∈ w770264 w
  · have hx' : σ x ∈ w770264 w' := by rw [Valuation.mem_valuationSubring_iff, h]; exact hx
    simp only [v040221, hx, hx', dite_true]
    change IsLocalRing.ResidueField.map ((w856460 w439279 w925012 σ w w' h) : w770264 w →+* w770264 w')
      (IsLocalRing.residue _ ⟨x, hx⟩)  = _
    rw [IsLocalRing.ResidueField.map_residue]
    rfl
  · have hx' : σ x ∉ w770264 w' := by rw [Valuation.mem_valuationSubring_iff, h]; exact hx
    simp only [v040221, hx, hx', dite_false, map_zero]

theorem w292464 (w439279 w925012 w821864 : Type) [Field w439279] [Field w925012] [Field w821864] [Algebra k w439279] [Algebra k w925012]
    [Algebra w439279 w925012] [IsScalarTower k w439279 w925012] [Algebra k w821864] (σ : w925012 ≃ₐ[w439279] w925012) (w w' : w877358 k w925012)
    (h : ∀ x, w'.val (σ x) = w.val x) (v : w877358 k w821864) (ψ : v949032 v →ₐ[k] v949032 w) :
    v857391 ((w034729 w439279 w925012 σ w w' h).toAlgHom.comp ψ) = v857391 ψ := by
  set E := w034729 w439279 w925012 σ w w' h
  let i : ψ.fieldRange ≃+* (E.toAlgHom.comp ψ).fieldRange :=
    { toFun := fun x => ⟨E x, by
        obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 x.2
        exact AlgHom.mem_fieldRange.2 ⟨y, by rw [AlgHom.comp_apply, hy]; rfl⟩⟩
      invFun := fun x => ⟨E.symm x, by
        obtain ⟨y, hy⟩ := AlgHom.mem_fieldRange.1 x.2
        refine AlgHom.mem_fieldRange.2 ⟨y, ?_⟩
        rw [← hy, AlgHom.comp_apply]
        exact (E.symm_apply_apply _).symm⟩
      left_inv := fun x => Subtype.ext (E.symm_apply_apply _)
      right_inv := fun x => Subtype.ext (E.apply_symm_apply _)
      map_mul' := fun x y => Subtype.ext (map_mul E _ _)
      map_add' := fun x y => Subtype.ext (map_add E _ _) }
  exact (Algebra.finrank_eq_of_equiv_equiv i E.toRingEquiv (by ext x; rfl)).symm

theorem w660915 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra k w439279] [Algebra k w925012]
    [Algebra w439279 w925012] [IsScalarTower k w439279 w925012] [FiniteDimensional w439279 w925012] [IsGalois w439279 w925012]
    (F : IntermediateField w439279 w925012) [IsScalarTower k F w925012] :
    v857391 (IsScalarTower.toAlgHom k F w925012) = Module.finrank F w925012 ∧
      Algebra.IsSeparable (IsScalarTower.toAlgHom k F w925012).fieldRange w925012 := by
  have : IsGalois F w925012 := IsGalois.tower_top_of_isGalois w439279 F w925012
  let i : F ≃+* (IsScalarTower.toAlgHom k F w925012).fieldRange :=
    { toFun := fun x => ⟨(x : w925012), AlgHom.mem_fieldRange.2 ⟨x, rfl⟩⟩
      invFun := fun y => ⟨(y : w925012), by
        obtain ⟨x, hx⟩ := AlgHom.mem_fieldRange.1 y.2
        rw [← hx]
        exact x.2⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      map_mul' := fun x y => rfl
      map_add' := fun x y => rfl }
  refine ⟨(Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl w925012) (by ext x; rfl)).symm, ?_⟩
  exact Algebra.IsSeparable.of_equiv_equiv i (RingEquiv.refl w925012) (by ext x; rfl)

open Classical in
theorem w595828 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra w439279 w925012] [FiniteDimensional w439279 w925012]
    [IsGalois w439279 w925012] (F : IntermediateField w439279 w925012) :
    (Finset.univ.filter fun σ : w925012 ≃ₐ[w439279] w925012 => ∀ x ∈ F, σ x = x).card = Module.finrank F w925012 := by
  rw [← IsGalois.card_fixingSubgroup_eq_finrank F, Nat.card_eq_fintype_card, ← Fintype.card_subtype]
  exact Fintype.card_congr (Equiv.subtypeEquivRight (fun σ => (mem_fixingSubgroup_iff F σ).symm))

theorem w512126 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra k w439279] [Algebra k w925012]
    [Algebra w439279 w925012] [IsScalarTower k w439279 w925012] (F : IntermediateField w439279 w925012) : IsScalarTower k F w925012 :=
  IsScalarTower.of_algebraMap_eq (fun c => by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one c]
    rw [IntermediateField.algebraMap_apply, IntermediateField.coe_smul, IntermediateField.coe_one])

theorem w453903 (w925012 : Type) [Field w925012] (Γ₁ Γ₂ : Type) [LinearOrderedCommGroupWithZero Γ₁]
    [LinearOrderedCommGroupWithZero Γ₂] (v₁ : Valuation w925012 Γ₁) (v₂ : Valuation w925012 Γ₂) (h : v₁.IsEquiv v₂)
    (a b : w925012) : v₁ a < v₁ b ↔ v₂ a < v₂ b := by
  rw [lt_iff_not_ge, lt_iff_not_ge, h b a]

theorem w442101 (w925012 : Type) [Field w925012] [Algebra k w925012] (w : w877358 k w925012) (a b : w925012)
    (ha : a ∈ w770264 w) (hb : b ∈ w770264 w) (h : v040221 w a = v040221 w b) : w.val (a - b) < 1 := by
  simp only [v040221, ha, hb, dite_true] at h
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff] at h
  have h2 := (ValuationSubring.valuation_lt_one_iff (w770264 w) _).1 h
  have h3 := (w453903 w925012 _ _ w.val (w770264 w).valuation
    (Valuation.isEquiv_valuation_valuationSubring w.val) (a - b) 1).2
  rw [map_one, map_one] at h3
  exact h3 (by simpa using h2)

theorem w028668 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra k w439279] [Algebra k w925012]
    [Algebra w439279 w925012] [IsScalarTower k w439279 w925012] (F : IntermediateField w439279 w925012) [IsScalarTower k F w925012]
    (σ : w925012 ≃ₐ[w439279] w925012) (w : w877358 k w925012) (h : ∀ x, w.val (σ x) = w.val x) (hF : ∀ x ∈ F, σ x = x)
    (w704305 : w877358 k F) (ψ : v949032 w704305 →ₐ[k] v949032 w)
    (hψ : ∀ a, ψ (v040221 w704305 a) = v040221 w (IsScalarTower.toAlgHom k F w925012 a)) (y : v949032 w704305) :
    w034729 w439279 w925012 σ w w h (ψ y) = ψ y := by
  obtain ⟨r, rfl⟩ := IsLocalRing.residue_surjective y
  have hr : IsLocalRing.residue _ r = v040221 w704305 (r : F) := by simp [v040221, r.2]
  rw [hr, hψ, w742517]
  congr 1
  exact hF _ (r : F).2

open Classical in
theorem w150104 (w439279 w925012 : Type) [Field w439279] [Field w925012] [Algebra k w439279] [Algebra k w925012] [Algebra w439279 w925012]
    [IsScalarTower k w439279 w925012] [FiniteDimensional w439279 w925012] [IsGalois w439279 w925012] (O' : ValuationSubring w925012)
    (v : w877358 k w439279) (w573381 : O'.comap (algebraMap w439279 w925012) = w770264 v) (w : w877358 k w925012) (hw : w770264 w = O')
    (F : IntermediateField w439279 w925012) :
    ∃ d, 0 < d ∧ (∃ b ∈ F, O'.valuation (w.w405995 ^ d) = O'.valuation b) ∧
      d ≤ (Finset.univ.filter fun σ : w925012 ≃ₐ[w439279] w925012 => (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1)) ∧ ∀ x ∈ F, σ x = x).card := by
  classical
  have := w512126 (k := k) w439279 w925012 F
  have : IsScalarTower k w439279 F := IsScalarTower.of_algebraMap_eq (fun c => by
    apply Subtype.ext
    rw [Algebra.algebraMap_eq_smul_one c, IntermediateField.coe_smul, IntermediateField.coe_one,
      ← Algebra.algebraMap_eq_smul_one, IsScalarTower.algebraMap_apply k w439279 w925012]
    rfl)
  obtain ⟨w704305, w498977⟩ := w346286 w439279 F (O'.comap (algebraMap F w925012)) v (by
    rw [← w573381]
    ext x
    simp only [ValuationSubring.mem_comap]
    rw [← IsScalarTower.algebraMap_apply])
  set φ := IsScalarTower.toAlgHom k F w925012 with w121837
  have w214820 := w980465 w925012 O' w hw
  obtain ⟨e, w628127, he⟩ := w941100 F w925012 φ w w704305 (by rw [hw, w498977]; rfl)
  obtain ⟨hrk, hsep⟩ := w660915 (k := k) w439279 w925012 F
  have w530885 : 0 < v857391 φ := by rw [hrk]; exact Module.finrank_pos
  obtain ⟨s, e', f, hs1, w344415, w874173, w122819⟩ := w794760 φ w530885 w704305
  obtain ⟨hws, hee⟩ := (hs1 w e).1 w628127
  obtain ⟨ψ, hψ⟩ := w802534 φ w628127
  have hfw : v857391 ψ = f w := w344415 w hws ψ hψ
  have w029106 : 0 < f w := w874173 w hws
  set H := Finset.univ.filter fun σ : w925012 ≃ₐ[w439279] w925012 => ∀ x ∈ F, σ x = x with hH
  set D := H.filter fun σ => ∀ x, w.val (σ x) = w.val x with hD
  set I := Finset.univ.filter fun σ : w925012 ≃ₐ[w439279] w925012 => (∀ x, O'.valuation (σ x) = O'.valuation x ∧ (O'.valuation x ≤ 1 → O'.valuation (σ x - x) < 1)) ∧ ∀ x ∈ F, σ x = x with hI
  refine ⟨e, w628127.1, ⟨φ w704305.w405995, w704305.w405995.2, ?_⟩, ?_⟩

  · have h0 : φ w704305.w405995 ≠ 0 := (map_ne_zero φ).2 w704305.w366030
    apply w214820.eq_iff.1
    rw [w.v994837 h0, w.v994837 (pow_ne_zero _ w.w366030), w877358.v182947, w877358.w732602, ← he, mul_one]
  have hact : ∀ σ ∈ H, w864663 w439279 w925012 σ w ∈ s ∧ e' (w864663 w439279 w925012 σ w) = e ∧
      f (w864663 w439279 w925012 σ w) = f w := by
    intro σ hσ
    have w001928 : ∀ x ∈ F, σ x = x := (Finset.mem_filter.1 hσ).2
    have hfix : ∀ a : F, σ (φ a) = φ a := fun a => w001928 _ a.2
    have w774790 : ∀ a : F, σ.symm (φ a) = φ a := fun a => by
      rw [AlgEquiv.symm_apply_eq]; exact (hfix a).symm
    have hL : w070328 φ (w864663 w439279 w925012 σ w) w704305 e := ⟨w628127.1, fun a => by
      rw [← w628127.2 a, w386285, w774790]⟩
    obtain ⟨hm, hem⟩ := (hs1 _ e).1 hL
    refine ⟨hm, hem.symm, ?_⟩
    have hh : ∀ x, (w864663 w439279 w925012 σ w).val (σ x) = w.val x := fun x => by
      rw [w202493, AlgEquiv.symm_apply_apply]
    rw [← hfw, ← w292464 w439279 w925012 F σ w _ hh w704305 ψ]
    refine (w344415 _ hm _ (fun a => ?_)).symm
    rw [AlgHom.comp_apply, hψ]
    exact (w742517 w439279 w925012 σ w _ hh (φ a)).trans (by rw [hfix])
  have w423081 : ∀ τ ∈ H.image (fun σ => w864663 w439279 w925012 σ w),
      (H.filter fun σ => w864663 w439279 w925012 σ w = τ).card ≤ D.card := by
    intro τ hτ
    obtain ⟨τ₀, w242663, rfl⟩ := Finset.mem_image.1 hτ
    have w268580 : ∀ x ∈ F, τ₀ x = x := (Finset.mem_filter.1 w242663).2
    apply Finset.card_le_card_of_injOn (fun σ => τ₀⁻¹ * σ)
    · intro σ hσ
      obtain ⟨w242735, w789497⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hσ)
      have w001928 : ∀ x ∈ F, σ x = x := (Finset.mem_filter.1 w242735).2
      rw [Finset.mem_coe, hD, Finset.mem_filter, hH, Finset.mem_filter]
      refine ⟨⟨Finset.mem_univ _, fun x hx => ?_⟩, fun x => ?_⟩
      · rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, w001928 x hx, AlgEquiv.symm_apply_eq]
        exact (w268580 x hx).symm
      · rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
        have h1 := congrArg (fun p : w877358 k w925012 => p.val (σ x)) w789497
        simp only [w202493, AlgEquiv.symm_apply_apply] at h1
        exact h1.symm
    · intro a _ b _ hab
      exact mul_left_cancel hab
  have w014067 := Finset.card_le_mul_card_image H D.card w423081
  have hsum : (H.image (fun σ => w864663 w439279 w925012 σ w)).card * (e * f w) ≤ H.card := by
    have h1 : ∑ x ∈ H.image (fun σ => w864663 w439279 w925012 σ w), e' x * f x =
        (H.image (fun σ => w864663 w439279 w925012 σ w)).card * (e * f w) := by
      rw [Finset.sum_congr rfl (g := fun _ => e * f w), Finset.sum_const, smul_eq_mul]
      intro x hx
      obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨_, h2, h3⟩ := hact σ hσ
      rw [h2, h3]
    have h2 : ∑ x ∈ H.image (fun σ => w864663 w439279 w925012 σ w), e' x * f x ≤ ∑ x ∈ s, e' x * f x :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => by
        obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 hx
        exact (hact σ hσ).1) (fun _ _ _ => Nat.zero_le _)
    rw [← h1]
    refine h2.trans ?_
    rw [w122819, hrk]
    exact (w595828 w439279 w925012 F).ge
  have w385406 : (1 : w925012 ≃ₐ[w439279] w925012) ∈ H := Finset.mem_filter.2 ⟨Finset.mem_univ _, fun x _ => rfl⟩
  have w102701 : 0 < (H.image (fun σ => w864663 w439279 w925012 σ w)).card :=
    Finset.card_pos.2 ⟨_, Finset.mem_image_of_mem _ w385406⟩
  have w193190 : e * f w ≤ D.card := by
    have := hsum.trans w014067
    rw [mul_comm D.card] at this
    exact Nat.le_of_mul_le_mul_left this w102701
  have w468990 : D.card ≤ I.card * f w := by
    have hfin : FiniteDimensional ψ.fieldRange (v949032 w) :=
      Module.finite_of_finrank_pos (by rw [← hfw] at w029106; exact w029106)
    let A : (w925012 ≃ₐ[w439279] w925012) → (v949032 w ≃ₐ[ψ.fieldRange] v949032 w) := fun σ =>
      if h : (∀ x, w.val (σ x) = w.val x) ∧ (∀ x ∈ F, σ x = x) then
        AlgEquiv.ofRingEquiv (f := (w034729 w439279 w925012 σ w w h.1).toRingEquiv) (fun y => by
          show (w034729 w439279 w925012 σ w w h.1) (y : v949032 w) = (y : v949032 w)
          obtain ⟨z, hz⟩ := AlgHom.mem_fieldRange.1 y.2
          rw [← hz]
          exact w028668 w439279 w925012 F σ w h.1 h.2 w704305 ψ hψ z)
      else 1
    have hA : ∀ σ ∈ D, ∀ x, A σ (v040221 w x) = v040221 w (σ x) := by
      intro σ hσ x
      have h : (∀ x, w.val (σ x) = w.val x) ∧ (∀ x ∈ F, σ x = x) :=
        ⟨(Finset.mem_filter.1 hσ).2, (Finset.mem_filter.1 (Finset.mem_filter.1 hσ).1).2⟩
      simp only [A, dif_pos h]
      exact w742517 w439279 w925012 σ w w h.1 x
    have w350628 : ∀ τ ∈ D.image A, (D.filter fun σ => A σ = τ).card ≤ I.card := by
      intro τ hτ
      obtain ⟨τ₀, w242663, rfl⟩ := Finset.mem_image.1 hτ
      have w509497 : ∀ x, w.val (τ₀ x) = w.val x := (Finset.mem_filter.1 w242663).2
      have w268580 : ∀ x ∈ F, τ₀ x = x := (Finset.mem_filter.1 (Finset.mem_filter.1 w242663).1).2
      have w187557 : ∀ x, w.val (τ₀.symm x) = w.val x := fun x => by
        have := w509497 (τ₀.symm x)
        rw [AlgEquiv.apply_symm_apply] at this
        exact this.symm
      apply Finset.card_le_card_of_injOn (fun σ => τ₀⁻¹ * σ)
      · intro σ hσ
        obtain ⟨w404064, w789497⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hσ)
        have w346909 : ∀ x, w.val (σ x) = w.val x := (Finset.mem_filter.1 w404064).2
        have w001928 : ∀ x ∈ F, σ x = x := (Finset.mem_filter.1 (Finset.mem_filter.1 w404064).1).2
        have w418967 : ∀ x, v040221 w (σ x) = v040221 w (τ₀ x) := fun x => by
          rw [← hA σ w404064, ← hA τ₀ w242663, w789497]
        rw [Finset.mem_coe, hI, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun x => ⟨?_, fun hx => ?_⟩, fun x hx => ?_⟩
        · rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
          apply w214820.eq_iff.1
          rw [w187557, w346909]
        · rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
          have hxw : x ∈ w770264 w := by rw [hw]; exact (ValuationSubring.valuation_le_one_iff _ _).1 hx
          have hyw : τ₀.symm (σ x) ∈ w770264 w := by
            rw [Valuation.mem_valuationSubring_iff, w187557, w346909]
            exact hxw
          have hr : v040221 w (τ₀.symm (σ x)) = v040221 w x := by
            rw [← w742517 w439279 w925012 τ₀.symm w w w187557, w418967, w742517,
              AlgEquiv.symm_apply_apply]
          have h3 := w442101 w925012 w _ _ hyw hxw hr
          have h4 := (w453903 w925012 _ _ w.val O'.valuation w214820 (τ₀.symm (σ x) - x) 1).1
            (by rwa [map_one])
          rwa [map_one] at h4
        · rw [AlgEquiv.mul_apply, AlgEquiv.aut_inv, w001928 x hx, AlgEquiv.symm_apply_eq]
          exact (w268580 x hx).symm
      · intro a _ b _ hab
        exact mul_left_cancel hab
    have h1 := Finset.card_le_mul_card_image D I.card w350628
    have h2 : (D.image A).card ≤ f w := by
      rw [← hfw]
      exact (Finset.card_le_univ _).trans AlgEquiv.card_le
    calc D.card ≤ I.card * (D.image A).card := h1
      _ ≤ I.card * f w := Nat.mul_le_mul_left _ h2
  have := w193190.trans w468990
  exact Nat.le_of_mul_le_mul_right this w029106

theorem w161702 (A B : Type) [Field A] [Field B] (f : A →+* B) (O : ValuationSubring B)
    (x y : A) : (O.comap f).valuation x = (O.comap f).valuation y ↔ O.valuation (f x) = O.valuation (f y) := by
  have he : (O.comap f).valuation.IsEquiv (O.valuation.comap f) := by
    rw [Valuation.isEquiv_iff_val_le_one]
    intro z
    rw [ValuationSubring.valuation_le_one_iff, Valuation.comap_apply, ValuationSubring.valuation_le_one_iff]
    rfl
  exact he.eq_iff

theorem w893168 (w925012 : Type) [Field w925012] [Algebra k w925012] (O' : ValuationSubring w925012)
    (hk : ∀ c : k, algebraMap k w925012 c ∈ O') (c : k) (hc : c ≠ 0) : O'.valuation (algebraMap k w925012 c) = 1 := by
  have h1 : O'.valuation (algebraMap k w925012 c) ≤ 1 := (O'.valuation_le_one_iff _).2 (hk c)
  have h2 : O'.valuation (algebraMap k w925012 c⁻¹) ≤ 1 := (O'.valuation_le_one_iff _).2 (hk c⁻¹)
  have h3 : O'.valuation (algebraMap k w925012 c) * O'.valuation (algebraMap k w925012 c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  refine le_antisymm h1 ?_
  calc (1 : _) = O'.valuation (algebraMap k w925012 c) * O'.valuation (algebraMap k w925012 c⁻¹) := h3.symm
    _ ≤ O'.valuation (algebraMap k w925012 c) * 1 := mul_le_mul_of_nonneg_left h2 zero_le'
    _ = O'.valuation (algebraMap k w925012 c) := mul_one _

theorem w582509 [Algebra k Ω] (O : ValuationSubring Ω) (hO : Over k O) (E E₁ E₂ G : IntermediateField k Ω)
    (h₁ : E ≤ E₁) (h₂ : E ≤ E₂) (h₁' : E₁ ≤ G) (h₂' : E₂ ≤ G) [IsGalois E (extendScalars (h₁.trans h₁'))]
    (hp : ((E.relfinrank G : ℕ) : k) ≠ 0) (v : w877358 k E) (w573381 : O.comap (algebraMap E Ω) = w770264 v)
    (h : w972657 O E₂ E₁) : w972657 O (E₁ ⊔ E₂ : IntermediateField k Ω) E₁ := by
  classical
  set G' := extendScalars (h₁.trans h₁') with hG'
  have hfr : E.relfinrank G = Module.finrank E G' := relfinrank_eq_finrank_of_le _
  have hpos : 0 < Module.finrank E G' := by
    rw [← hfr]; exact Nat.pos_of_ne_zero (fun h0 => hp (by rw [h0]; simp))
  have : FiniteDimensional E G' := Module.finite_of_finrank_pos hpos
  set O' : ValuationSubring G' := O.comap (algebraMap G' Ω) with w494166
  have hk : ∀ c : k, algebraMap k G' c ∈ O' := fun c => by
    show algebraMap G' Ω (algebraMap k G' c) ∈ O
    exact hO c
  have hn : ∀ m : ℕ, m ∣ Module.finrank E G' → O'.valuation (m : G') = 1 := by
    intro m hm
    have hm0 : (m : k) ≠ 0 := by
      obtain ⟨q, hq⟩ := hm
      intro h0; apply hp; rw [hfr, hq]; push_cast; rw [h0, zero_mul]
    have := w893168 G' O' hk (m : k) hm0
    simpa using this
  have hv' : O'.comap (algebraMap E G') = w770264 v := by
    rw [← w573381]; rfl
  obtain ⟨w, hw⟩ := w346286 E G' O' v hv'
  have hπ := w687469 G' O' w hw
  set F₁ : IntermediateField E G' := (extendScalars h₁).comap G'.val with hF₁
  set F₂ : IntermediateField E G' := (extendScalars h₂).comap G'.val with hF₂
  intro a ha
  have haG : a ∈ G := (sup_le h₁' h₂') ha
  have key := w858519 E G' O' hn w.w405995 w.w366030 hπ F₁ F₂
    (w150104 E G' O' v hv' w hw F₁) (w150104 E G' O' v hv' w hw F₂)
    (by
      intro y hy
      obtain ⟨b, hb, hyb⟩ := h (y : Ω) hy
      refine ⟨⟨b, h₁' hb⟩, hb, ?_⟩
      exact (w161702 G' Ω (algebraMap G' Ω) O y ⟨b, h₁' hb⟩).2 hyb)
    ⟨a, haG⟩
    (by
      intro σ w249129 w873795
      have hle : F₁ ⊔ F₂ ≤ fixedField (Subgroup.zpowers σ) := by
        apply sup_le
        · rw [le_iff_le, Subgroup.zpowers_le]; exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 w249129
        · rw [le_iff_le, Subgroup.zpowers_le]; exact (IntermediateField.mem_fixingSubgroup_iff _ _).2 w873795
      have hM : E₁ ⊔ E₂ ≤ ((F₁ ⊔ F₂).map G'.val).restrictScalars k := by
        apply sup_le
        · intro y hy
          exact ⟨⟨y, h₁' hy⟩, (le_sup_left : F₁ ≤ F₁ ⊔ F₂) hy, rfl⟩
        · intro y hy
          exact ⟨⟨y, h₂' hy⟩, (le_sup_right : F₂ ≤ F₁ ⊔ F₂) hy, rfl⟩
      obtain ⟨y, hy, hya⟩ := hM ha
      have hyx : y = ⟨a, haG⟩ := Subtype.ext hya
      rw [← hyx]
      exact ((mem_fixedField_iff _ _).1 (hle hy)) σ (Subgroup.mem_zpowers σ))
  obtain ⟨b, hb, hxb⟩ := key
  exact ⟨b, hb, (w161702 G' Ω (algebraMap G' Ω) O _ b).1 hxb⟩
theorem w676789 (O : ValuationSubring Ω) (χ : Polynomial Ω) (hm : χ.Monic)
    (hc : ∀ i, χ.coeff i ∈ O) (θ : Ω) (h0 : χ.eval θ = 0) : θ ∈ O := by
  have hs : (↑χ.coeffs : Set Ω) ⊆ ↑O.toSubring := by
    intro x hx
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.mp hx
    exact hc n
  have hint : IsIntegral O θ := by
    refine ⟨χ.toSubring O.toSubring hs, (Polynomial.monic_toSubring _ _ _).mpr hm, ?_⟩
    rw [← Polynomial.eval_map]
    convert h0
    exact Polynomial.map_toSubring χ O.toSubring hs
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  rw [← hy]; exact y.2

theorem w704021 [Algebra k Ω] (O : ValuationSubring Ω) (E : IntermediateField k Ω)
    (v : w877358 k E) (w573381 : O.comap (algebraMap E Ω) = w770264 v) (a : E) : (a : Ω) ∈ O ↔ v.val a ≤ 1 := by
  rw [← Valuation.mem_valuationSubring_iff]
  change _ ↔ a ∈ w770264 v
  rw [← w573381, ValuationSubring.mem_comap]
  rfl

theorem w488018 [Algebra k Ω] (O : ValuationSubring Ω) (E : IntermediateField k Ω)
    (v : w877358 k E) (w573381 : O.comap (algebraMap E Ω) = w770264 v) (a : E) : O.valuation (a : Ω) < 1 ↔ v.val a < 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  have ha' : (a : Ω) ≠ 0 := by exact_mod_cast ha
  rw [← not_le, ← not_le, O.valuation.one_le_val_iff ha', v.val.one_le_val_iff ha, O.valuation_le_one_iff,
    ← w704021 O E v w573381 a⁻¹]
  norm_cast

theorem w557568 [Algebra k Ω] (O : ValuationSubring Ω) (E : IntermediateField k Ω)
    (v : w877358 k E) (w573381 : O.comap (algebraMap E Ω) = w770264 v) : ∃ π : Ω, π ∈ E ∧ π ≠ 0 ∧ O.valuation π < 1 ∧
    (∀ a ∈ E, a ∈ O → O.valuation a < 1 → a / π ∈ O) ∧ (∀ a ∈ E, ∃ j : ℕ, π ^ j * a ∈ O) := by
  have hmem := w704021 O E v w573381
  have hlt := w488018 O E v w573381
  refine ⟨(v.w405995 : Ω), v.w405995.2, by exact_mod_cast v.w366030, ?_, ?_, ?_⟩
  · rw [hlt, v.w275531, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    norm_num
  · intro a w931121 w278159 w242314
    set a' : E := ⟨a, w931121⟩ with ha'
    have e1 : (a : Ω) = (a' : Ω) := rfl
    rw [e1] at w278159 w242314 ⊢
    rw [hlt] at w242314
    by_cases h0 : a' = 0
    · rw [h0]; simp
    have e2 : ((a' : Ω) / (v.w405995 : Ω)) = ((a' / v.w405995 : E) : Ω) := by norm_cast
    rw [e2, hmem, ← v.w000389, v.v364476 (div_ne_zero h0 v.w366030), v.w620740 h0 v.w366030,
      v.w732602]
    have h3 := (v.w263539 (u := a')).mpr w242314
    rw [v.v364476 h0] at h3
    omega
  · intro a w931121
    set a' : E := ⟨a, w931121⟩ with ha'
    have e1 : (a : Ω) = (a' : Ω) := rfl
    by_cases h0 : a' = 0
    · refine ⟨0, ?_⟩
      rw [e1, h0]; simp
    refine ⟨(-(v.v121985 a')).toNat, ?_⟩
    have e2 : (v.w405995 : Ω) ^ (-(v.v121985 a')).toNat * a = ((v.w405995 ^ (-(v.v121985 a')).toNat * a' : E) : Ω) := by
      rw [e1]; norm_cast
    rw [e2, hmem, ← v.w000389, v.v364476 (mul_ne_zero (pow_ne_zero _ v.w366030) h0),
      v.v232594 (pow_ne_zero _ v.w366030) h0, v.v182947, v.w732602]
    omega

theorem w973581 [Algebra k Ω] (O : ValuationSubring Ω) (E : IntermediateField k Ω) (π : Ω)
    (w346278 : π ∈ E) (w452736 : π ≠ 0) (w237831 : O.valuation π < 1) (w075085 : ∀ a ∈ E, ∃ j : ℕ, π ^ j * a ∈ O)
    (y : Ω) (hy : y ≠ 0) (halg : IsAlgebraic E y) : ∃ n : ℕ, O.valuation π ^ (n + 1) < O.valuation y := by
  by_contra hcon
  push Not at hcon
  set v := O.valuation with w826706
  have hint : IsIntegral E y := halg.isIntegral
  set f := minpoly E y with hf
  set d := f.natDegree with hd
  set c : ℕ → Ω := fun i => algebraMap E Ω (f.coeff i) with w839225
  have w613851 : ∀ i, c i ∈ E := fun i => (f.coeff i).2
  have hc0 : c 0 ≠ 0 := by
    simp only [w839225, ne_eq, map_eq_zero]
    exact minpoly.coeff_zero_ne_zero hint hy
  have hsum : ∑ i ∈ Finset.range (d + 1), c i * y ^ i = 0 := by
    have h := minpoly.aeval E y
    rw [Polynomial.aeval_eq_sum_range] at h
    simpa [Algebra.smul_def, w839225] using h
  have hj : ∀ i, ∃ j : ℕ, π ^ j * c i ∈ O := fun i => w075085 _ (w613851 i)
  choose j hj using hj
  obtain ⟨w271445, hj0⟩ := w075085 (c 0)⁻¹ (inv_mem (w613851 0))
  set J := ∑ i ∈ Finset.range (d + 1), j i with w513829
  set p := v π with w218842
  have hp1 : p < 1 := w237831
  have hp0 : p ≠ 0 := (Valuation.ne_zero_iff _).2 w452736
  have w710356 : v (c 0) ≠ 0 := (Valuation.ne_zero_iff _).2 hc0
  have hci : ∀ i ∈ Finset.range (d + 1), p ^ J * v (c i) ≤ 1 := by
    intro i hi
    have h1 : p ^ J ≤ p ^ (j i) := pow_le_pow_right_of_le_one' hp1.le
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi)
    have h2 : v (π ^ j i * c i) ≤ 1 := (O.valuation_le_one_iff _).2 (hj i)
    rw [map_mul, map_pow] at h2
    exact (mul_le_mul_left h1 _).trans h2
  have w918091 : p ^ w271445 ≤ v (c 0) := by
    have h2 : v (π ^ w271445 * (c 0)⁻¹) ≤ 1 := (O.valuation_le_one_iff _).2 hj0
    rw [map_mul, map_pow, map_inv₀] at h2
    calc p ^ w271445 = p ^ w271445 * (v (c 0))⁻¹ * v (c 0) := by rw [inv_mul_cancel_right₀ w710356]
      _ ≤ 1 * v (c 0) := mul_le_mul_left h2 _
      _ = v (c 0) := one_mul _
  have hy1 : v y ≤ 1 := (hcon 0).trans (by simpa using hp1.le)
  have hstrict : p ^ (w271445 + 1) < v (c 0) := by
    refine lt_of_lt_of_le ?_ w918091
    rw [pow_succ]
    have hpos : 0 < p ^ w271445 := by
      rw [pos_iff_ne_zero]; exact pow_ne_zero _ hp0
    calc p ^ w271445 * p < p ^ w271445 * 1 := mul_lt_mul_of_pos_left hp1 hpos
      _ = p ^ w271445 := mul_one _
  have w220495 : ∀ i ∈ Finset.range d, v (c (i + 1) * y ^ (i + 1)) < v (c 0 * y ^ 0) := by
    intro i hi
    rw [pow_zero, mul_one, map_mul, map_pow]
    have hi' : i + 1 ∈ Finset.range (d + 1) := by
      simp only [Finset.mem_range] at hi ⊢; omega
    have e1 : v y ^ (i + 1) ≤ v y := by
      rw [pow_succ]
      calc v y ^ i * v y ≤ 1 * v y := mul_le_mul_left (pow_le_one' hy1 _) _
        _ = v y := one_mul _
    calc v (c (i + 1)) * v y ^ (i + 1) ≤ v (c (i + 1)) * p ^ (J + w271445 + 1) :=
          mul_le_mul_right (e1.trans (hcon _)) _
      _ = (p ^ J * v (c (i + 1))) * p ^ (w271445 + 1) := by
        rw [show J + w271445 + 1 = J + (w271445 + 1) by omega, pow_add, mul_left_comm, ← mul_assoc]
      _ ≤ 1 * p ^ (w271445 + 1) := mul_le_mul_left (hci _ hi') _
      _ = p ^ (w271445 + 1) := one_mul _
      _ < v (c 0) := hstrict
  rw [Finset.sum_range_succ'] at hsum
  have hlt : v (∑ i ∈ Finset.range d, c (i + 1) * y ^ (i + 1)) < v (c 0 * y ^ 0) :=
    Valuation.map_sum_lt _ (by simpa using w710356) w220495
  have := Valuation.map_add_eq_of_lt_right _ hlt
  rw [hsum, map_zero] at this
  exact w710356 (by simpa using this.symm)

theorem w731589 (F K : Type) [Field F] [Field K] (ρ : F →+* K) (x : K)
    (c p : Polynomial F) (hc : c.eval₂ ρ x = 0) (hd : c.derivative.eval₂ ρ x ≠ 0) (hp : p.eval₂ ρ x = 0) :
    ∃ s r : Polynomial F, s.eval₂ ρ x ≠ 0 ∧ s * p = r * c := by
  classical
  obtain ⟨s, hs⟩ := EuclideanDomain.gcd_dvd_left c p
  obtain ⟨r, hr⟩ := EuclideanDomain.gcd_dvd_right c p
  have hg : (EuclideanDomain.gcd c p).eval₂ ρ x = 0 := by
    rw [EuclideanDomain.gcd_eq_gcd_ab, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hc, hp]
    ring
  refine ⟨s, r, ?_, ?_⟩
  · intro h
    apply hd
    rw [hs, Polynomial.derivative_mul, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_mul, hg, h]
    ring
  · calc s * p = s * (EuclideanDomain.gcd c p * r) := by rw [← hr]
      _ = r * (EuclideanDomain.gcd c p * s) := by ring
      _ = r * c := by rw [← hs]

theorem w026917 [Algebra k Ω] (O : ValuationSubring Ω) (E : IntermediateField k Ω) (π : Ω)
    (w346278 : π ∈ E) (w452736 : π ≠ 0) (w237831 : O.valuation π < 1)
    (w157548 : ∀ a ∈ E, a ∈ O → O.valuation a < 1 → a / π ∈ O) (χ : Polynomial Ω) (hm : χ.Monic)
    (hc : ∀ i, χ.coeff i ∈ E ∧ χ.coeff i ∈ O) (θ : Ω) (hθ : θ ∈ O) (h0 : χ.eval θ = 0)
    (h1 : O.valuation (χ.derivative.eval θ) = 1) (p : Polynomial Ω) (hp : ∀ i, p.coeff i ∈ E ∧ p.coeff i ∈ O)
    (hlt : O.valuation (p.eval θ) < 1) : ∃ s t : Polynomial Ω, (∀ i, s.coeff i ∈ E ∧ s.coeff i ∈ O) ∧
    (∀ i, t.coeff i ∈ E ∧ t.coeff i ∈ O) ∧ O.valuation (s.eval θ) = 1 ∧ s.eval θ * p.eval θ = π * t.eval θ := by
  classical
  have w997113 : π ∈ O := (O.valuation_le_one_iff π).1 w237831.le
  let T : Subring Ω := E.toSubalgebra.toSubring ⊓ O.toSubring
  have w510844 : ∀ {a : Ω}, a ∈ T ↔ a ∈ E ∧ a ∈ O := Iff.rfl
  have w700126 : ∀ a : T, O.valuation (a : Ω) = 1 → IsUnit a := by
    intro a ha
    have ha0 : (a : Ω) ≠ 0 := by
      intro h
      rw [h, map_zero] at ha
      exact zero_ne_one ha
    have hinv : (a : Ω)⁻¹ ∈ T := w510844.2 ⟨inv_mem (w510844.1 a.2).1,
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, ha, inv_one])⟩
    exact IsUnit.of_mul_eq_one (⟨_, hinv⟩ : T) (Subtype.ext (mul_inv_cancel₀ ha0))
  have w971819 : ∀ a : T, O.valuation (a : Ω) ≤ 1 := fun a => (O.valuation_le_one_iff _).2 (w510844.1 a.2).2
  have : IsLocalRing T := IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => by
    rcases (w971819 a).lt_or_eq with h | h
    · right
      apply w700126
      have := Valuation.map_one_sub_of_lt O.valuation h
      push_cast
      exact this
    · left
      exact w700126 a h
  have w973730 : ∀ a : T, a ∈ IsLocalRing.maximalIdeal T ↔ O.valuation (a : Ω) < 1 := by
    intro a
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    constructor
    · intro h
      exact (w971819 a).lt_of_ne (fun he => h (w700126 a he))
    · intro h hu
      obtain ⟨b, hb⟩ := hu.exists_right_inv
      have h2 : O.valuation ((a * b : T) : Ω) = 1 := by rw [hb]; simp
      have h3 : O.valuation ((a * b : T) : Ω) < 1 := by
        push_cast
        rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right' (w971819 b)) h
      rw [h2] at h3
      exact lt_irrefl _ h3
  let π₀ : T := ⟨π, w510844.2 ⟨w346278, w997113⟩⟩
  have w441061 : ∀ a : T, a ∈ IsLocalRing.maximalIdeal T → π₀ ∣ a := by
    intro a ha
    rw [w973730] at ha
    refine ⟨⟨(a : Ω) / π, w510844.2 ⟨div_mem (w510844.1 a.2).1 w346278, w157548 _ (w510844.1 a.2).1 (w510844.1 a.2).2 ha⟩⟩, ?_⟩
    apply Subtype.ext
    show (a : Ω) = π * ((a : Ω) / π)
    field_simp
  let θ' : O := ⟨θ, hθ⟩
  let incl : T →+* O :=
    { toFun := fun a => ⟨a, (w510844.1 a.2).2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let w968105 : O →+* Ω :=
    { toFun := fun a => a, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let ψ : T →+* IsLocalRing.ResidueField O := (IsLocalRing.residue O).comp incl
  have v1 : ∀ x : O, O.valuation (x : Ω) = 1 ↔ IsLocalRing.residue O x ≠ 0 := by
    intro x
    rw [Ne, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff]
    constructor
    · intro h h'
      rw [h] at h'
      exact lt_irrefl _ h'
    · intro h
      exact le_antisymm (O.valuation_le_one x) (not_lt.1 h)
  have : IsLocalHom ψ := ⟨fun a ha => by
    apply w700126
    exact (v1 (incl a)).2 ha.ne_zero⟩
  let ρ : IsLocalRing.ResidueField T →+* IsLocalRing.ResidueField O := IsLocalRing.ResidueField.lift ψ
  have hρ : ρ.comp (IsLocalRing.residue T) = (IsLocalRing.residue O).comp incl :=
    IsLocalRing.ResidueField.lift_comp_residue ψ
  have w479055 : ∀ S : Polynomial T, (S.map T.subtype).eval θ = ((S.eval₂ incl θ' : O) : Ω) := by
    intro S
    have e1 : w968105.comp incl = T.subtype := RingHom.ext fun _ => rfl
    rw [Polynomial.eval_map, ← e1]
    exact (Polynomial.hom_eval₂ S incl w968105 θ').symm
  have w969425 : ∀ S : Polynomial T, IsLocalRing.residue O (S.eval₂ incl θ') =
      (S.map (IsLocalRing.residue T)).eval₂ ρ (IsLocalRing.residue O θ') := by
    intro S
    rw [Polynomial.eval₂_map, hρ, Polynomial.hom_eval₂]
  have w908345 : ∀ q : Polynomial Ω, (∀ i, q.coeff i ∈ E ∧ q.coeff i ∈ O) → (↑q.coeffs : Set Ω) ⊆ T := by
    intro q hq a ha
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 ha
    exact w510844.2 (hq n)
  let C := χ.toSubring T (w908345 χ hc)
  let P := p.toSubring T (w908345 p hp)
  have hC : C.map T.subtype = χ := Polynomial.map_toSubring _ _ _
  have hP : P.map T.subtype = p := Polynomial.map_toSubring _ _ _
  have hc0 : (C.map (IsLocalRing.residue T)).eval₂ ρ (IsLocalRing.residue O θ') = 0 := by
    rw [← w969425]
    have : ((C.eval₂ incl θ' : O) : Ω) = 0 := by rw [← w479055, hC, h0]
    have : C.eval₂ incl θ' = 0 := Subtype.ext this
    rw [this, map_zero]
  have w579870 : (C.map (IsLocalRing.residue T)).derivative.eval₂ ρ (IsLocalRing.residue O θ') ≠ 0 := by
    rw [Polynomial.derivative_map, ← w969425, ← v1, ← w479055, ← Polynomial.derivative_map, hC]
    exact h1
  have hp0 : (P.map (IsLocalRing.residue T)).eval₂ ρ (IsLocalRing.residue O θ') = 0 := by
    rw [← w969425, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff, ← w479055, hP]
    exact hlt
  obtain ⟨s, r, hs, hsr⟩ := w731589 _ _ ρ _ _ _ hc0 w579870 hp0
  obtain ⟨S, rfl⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective s
  obtain ⟨R, rfl⟩ := Polynomial.map_surjective _ IsLocalRing.residue_surjective r
  have hdvd : Polynomial.C π₀ ∣ S * P - R * C := by
    rw [Polynomial.C_dvd_iff_dvd_coeff]
    intro i
    apply w441061
    rw [← IsLocalRing.residue_eq_zero_iff, ← Polynomial.coeff_map]
    rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_mul, hsr, sub_self, Polynomial.coeff_zero]
  obtain ⟨U, hU⟩ := hdvd
  have hQ : S * P = R * C + Polynomial.C π₀ * U := by rw [← hU]; ring
  have co : ∀ Z : Polynomial T, ∀ i, (Z.map T.subtype).coeff i ∈ E ∧ (Z.map T.subtype).coeff i ∈ O := by
    intro Z i
    rw [Polynomial.coeff_map]
    exact w510844.1 (Z.coeff i).2
  refine ⟨S.map T.subtype, U.map T.subtype, co S, co U, ?_, ?_⟩
  · rw [w479055, v1, w969425]
    exact hs
  · have := congrArg (fun Z : Polynomial T => (Z.map T.subtype).eval θ) hQ
    simp only [Polynomial.map_mul, Polynomial.map_add, Polynomial.eval_mul, Polynomial.eval_add, hC, hP, h0,
      mul_zero, zero_add, Polynomial.map_C, Polynomial.eval_C] at this
    exact this

theorem w871617 (O : ValuationSubring Ω) (p : Polynomial Ω) (hp : ∀ i, p.coeff i ∈ O)
    (θ : Ω) (hθ : θ ∈ O) : p.eval θ ∈ O := by
  rw [Polynomial.eval_eq_sum_range]
  exact O.toSubring.sum_mem fun i _ => O.toSubring.mul_mem (hp i) (O.toSubring.pow_mem hθ i)

theorem w211761 [Algebra k Ω] (O : ValuationSubring Ω) (E : IntermediateField k Ω) (π : Ω)
    (w346278 : π ∈ E) (w452736 : π ≠ 0) (w237831 : O.valuation π < 1)
    (w157548 : ∀ a ∈ E, a ∈ O → O.valuation a < 1 → a / π ∈ O) (χ : Polynomial Ω) (hm : χ.Monic)
    (hc : ∀ i, χ.coeff i ∈ E ∧ χ.coeff i ∈ O) (θ : Ω) (hθ : θ ∈ O) (h0 : χ.eval θ = 0)
    (h1 : O.valuation (χ.derivative.eval θ) = 1) (n : ℕ) : ∀ p : Polynomial Ω,
    (∀ i, p.coeff i ∈ E ∧ p.coeff i ∈ O) → O.valuation π ^ (n + 1) < O.valuation (p.eval θ) →
    ∃ m : ℕ, O.valuation (p.eval θ) = O.valuation π ^ m := by
  induction n with
  | zero =>
    intro p hp hlt
    have hle : O.valuation (p.eval θ) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (w871617 O p (fun i => (hp i).2) θ hθ)
    rcases hle.lt_or_eq with h | h
    · obtain ⟨s, t, hs, ht, hs1, hst⟩ := w026917 O E π w346278 w452736 w237831 w157548 χ hm hc θ hθ h0 h1 p hp h
      have w669565 : O.valuation (t.eval θ) ≤ 1 :=
        (O.valuation_le_one_iff _).2 (w871617 O t (fun i => (ht i).2) θ hθ)
      have := congrArg O.valuation hst
      rw [map_mul, map_mul, hs1, one_mul] at this
      rw [this, zero_add, pow_one] at hlt
      exact absurd hlt (not_lt.2 (mul_le_of_le_one_right' w669565))
    · exact ⟨0, by rw [h, pow_zero]⟩
  | succ n ih =>
    intro p hp hlt
    have hle : O.valuation (p.eval θ) ≤ 1 :=
      (O.valuation_le_one_iff _).2 (w871617 O p (fun i => (hp i).2) θ hθ)
    rcases hle.lt_or_eq with h | h
    · obtain ⟨s, t, hs, ht, hs1, hst⟩ := w026917 O E π w346278 w452736 w237831 w157548 χ hm hc θ hθ h0 h1 p hp h
      have := congrArg O.valuation hst
      rw [map_mul, map_mul, hs1, one_mul] at this
      rw [this, pow_succ'] at hlt
      have w026012 : O.valuation π ≠ 0 := by simpa using w452736
      have hlt' : O.valuation π ^ (n + 1) < O.valuation (t.eval θ) := by
        by_contra hc'
        have h2 := not_lt.1 hc'
        exact absurd hlt (not_lt.2 (by gcongr))
      obtain ⟨m, hm'⟩ := ih t ht hlt'
      exact ⟨m + 1, by rw [this, hm', pow_succ']⟩
    · exact ⟨0, by rw [h, pow_zero]⟩

theorem w700868 [Algebra k Ω] (O : ValuationSubring Ω) (E : IntermediateField k Ω) (π : Ω)
    (w346278 : π ∈ E) (w452736 : π ≠ 0) (w237831 : O.valuation π < 1)
    (w157548 : ∀ a ∈ E, a ∈ O → O.valuation a < 1 → a / π ∈ O) (w075085 : ∀ a ∈ E, ∃ j : ℕ, π ^ j * a ∈ O)
    (χ : Polynomial Ω) (hm : χ.Monic)
    (hc : ∀ i, χ.coeff i ∈ E ∧ χ.coeff i ∈ O) (θ : Ω) (hθ : θ ∈ O) (h0 : χ.eval θ = 0)
    (h1 : O.valuation (χ.derivative.eval θ) = 1) (hint : IsIntegral E θ) (r : Polynomial E) :
    Polynomial.aeval θ r = 0 ∨ ∃ b ∈ E, O.valuation (Polynomial.aeval θ r) = O.valuation b := by
  classical
  set q := r.map (algebraMap E Ω) with w072005
  have hq : Polynomial.aeval θ r = q.eval θ := by rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have w880555 : ∀ i, q.coeff i ∈ E := fun i => by rw [w072005, Polynomial.coeff_map]; exact (r.coeff i).2
  choose j hj using fun i => w075085 (q.coeff i) (w880555 i)
  set J := ∑ i ∈ Finset.range (q.natDegree + 1), j i with w094489
  have w997113 : π ∈ O := (O.valuation_le_one_iff π).1 w237831.le
  have w513829 : ∀ i, π ^ J * q.coeff i ∈ O := by
    intro i
    by_cases hi : i ≤ q.natDegree
    · have hji : j i ≤ J := Finset.single_le_sum (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hi))
      rw [← Nat.sub_add_cancel hji, pow_add, mul_assoc]
      exact mul_mem (pow_mem w997113 _) (hj i)
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hi), mul_zero]; exact O.zero_mem
  set p := Polynomial.C (π ^ J) * q with w218842
  have hpc : ∀ i, p.coeff i ∈ E ∧ p.coeff i ∈ O := fun i => by
    rw [w218842, Polynomial.coeff_C_mul]; exact ⟨mul_mem (pow_mem w346278 _) (w880555 i), w513829 i⟩
  have hpe : p.eval θ = π ^ J * q.eval θ := by rw [w218842, Polynomial.eval_mul, Polynomial.eval_C]
  by_cases hz : q.eval θ = 0
  · left; rw [hq, hz]
  right
  have hy : p.eval θ ≠ 0 := by rw [hpe]; exact mul_ne_zero (pow_ne_zero _ w452736) hz
  have halg : IsAlgebraic E (p.eval θ) := by
    have w860464 : Polynomial.aeval θ r ∈ E⟮θ⟯ := (mem_adjoin_simple_iff E _).2 ⟨r, 1, by simp⟩
    have h2' : π ∈ E⟮θ⟯ := by simpa using (E⟮θ⟯).algebraMap_mem (⟨π, w346278⟩ : E)
    have hmem : p.eval θ ∈ E⟮θ⟯ := by rw [hpe, ← hq]; exact mul_mem (pow_mem h2' _) w860464
    have := isAlgebraic_adjoin_simple hint
    exact (IntermediateField.isAlgebraic_iff (x := (⟨_, hmem⟩ : E⟮θ⟯))).1 (Algebra.IsAlgebraic.isAlgebraic _)
  obtain ⟨n, hn⟩ := w973581 O E π w346278 w452736 w237831 w075085 _ hy halg
  obtain ⟨m, hm'⟩ := w211761 O E π w346278 w452736 w237831 w157548 χ hm hc θ hθ h0 h1 n p hpc hn
  refine ⟨π ^ m / π ^ J, div_mem (pow_mem w346278 _) (pow_mem w346278 _), ?_⟩
  have w026012 : O.valuation π ≠ 0 := by simpa using w452736
  rw [hq, map_div₀, map_pow, map_pow, ← hm', hpe, map_mul, map_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ w026012)]

theorem w565147 [Algebra k Ω] (O : ValuationSubring Ω) (E : IntermediateField k Ω) (v : w877358 k E)
    (w573381 : O.comap (algebraMap E Ω) = w770264 v) (χ : Polynomial Ω)
    (hm : χ.Monic) (hc : ∀ i, χ.coeff i ∈ E ∧ χ.coeff i ∈ O) {θ : Ω} (h0 : χ.eval θ = 0)
    (h1 : O.valuation (χ.derivative.eval θ) = 1) : w972657 O (E ⊔ k⟮θ⟯ : IntermediateField k Ω) E := by
  intro a ha
  obtain ⟨π, w346278, w452736, w237831, w157548, w075085⟩ := w557568 O E v w573381
  have hθ : θ ∈ O := w676789 O χ hm (fun i => (hc i).2) θ h0
  have hint : IsIntegral E θ := by
    have hl : χ ∈ Polynomial.lifts (algebraMap E Ω) :=
      (Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, (hc n).1⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_degree_eq_and_monic hl hm
    exact ⟨q, hqm, by rw [Polynomial.eval₂_eq_eval_map, hq, h0]⟩
  have hle : (E ⊔ k⟮θ⟯ : IntermediateField k Ω) ≤ (E⟮θ⟯).restrictScalars k := by
    refine sup_le (fun x hx => ?_) ?_
    · rw [IntermediateField.mem_restrictScalars]; simpa using (E⟮θ⟯).algebraMap_mem (⟨x, hx⟩ : E)
    · rw [adjoin_simple_le_iff, IntermediateField.mem_restrictScalars]; exact mem_adjoin_simple_self E θ
  have ha' : a ∈ E⟮θ⟯ := (IntermediateField.mem_restrictScalars _).1 (hle ha)
  obtain ⟨r, s, rfl⟩ := (mem_adjoin_simple_iff E a).1 ha'
  rcases w700868 O E π w346278 w452736 w237831 w157548 w075085 χ hm hc θ hθ h0 h1 hint r with h | ⟨b₁, hb₁, e₁⟩
  · exact ⟨0, E.zero_mem, by rw [h, zero_div]⟩
  rcases w700868 O E π w346278 w452736 w237831 w157548 w075085 χ hm hc θ hθ h0 h1 hint s with h' | ⟨b₂, hb₂, e₂⟩
  · exact ⟨0, E.zero_mem, by rw [h', div_zero]⟩
  exact ⟨b₁ / b₂, E.div_mem hb₁ hb₂, by rw [map_div₀, map_div₀, e₁, e₂]⟩

theorem w554696 [Infinite k] [Algebra k Ω] {σ : Type} (P : MvPolynomial σ Ω) (hP : P ≠ 0) :
    ∃ c : σ → k, eval (fun a => algebraMap k Ω (c a)) P ≠ 0 := by
  by_contra hc
  push Not at hc
  apply hP
  apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap k Ω))
    (fun _ => Set.infinite_range_of_injective (algebraMap k Ω).injective)
  intro x hx
  choose c hc' using fun i => hx i (Set.mem_univ i)
  have : x = fun a => algebraMap k Ω (c a) := funext fun a => (hc' a).symm
  rw [this, hc c, map_zero]

theorem w281738 {α σ : Type} [Fintype α] [DecidableEq α] (f : α × α → σ) (hf : Function.Injective f) :
    (Matrix.of fun a a' : α => (X (f (a, a')) : MvPolynomial σ Ω)).det ≠ 0 := by
  have h : (Matrix.of fun a a' : α => (X (f (a, a')) : MvPolynomial σ Ω)) =
      (rename f : MvPolynomial (α × α) Ω →ₐ[Ω] MvPolynomial σ Ω).mapMatrix (Matrix.mvPolynomialX α α Ω) := by
    ext a a'
    simp [Matrix.mvPolynomialX]
  rw [h, ← AlgHom.map_det]
  intro h0
  apply Matrix.det_mvPolynomialX_ne_zero α Ω
  apply rename_injective f hf
  rw [h0, map_zero]

theorem w370222 [Algebra K Ω] [Fintype ι] (y : ι → Ω) (m : ℕ) (hm : v159054 K (Set.range y) ≤ m)
    (h : m < Fintype.card ι) : ∃ F : MvPolynomial ι K, F ≠ 0 ∧ aeval y F = 0 := by
  by_contra hc
  push Not at hc
  have hind : AlgebraicIndependent K y := by
    rw [algebraicIndependent_iff]
    intro F hF
    by_contra h0
    exact hc F h0 hF
  let y' : ι → adjoin K (Set.range y) := fun i => ⟨y i, subset_adjoin K _ ⟨i, rfl⟩⟩
  have w105903 : AlgebraicIndependent K y' := by
    apply AlgebraicIndependent.of_comp (adjoin K (Set.range y)).val
    exact hind
  have h1 := w105903.cardinalMk_le_trdeg
  have h2 : (Fintype.card ι : Cardinal) ≤ m := by
    rw [← Cardinal.mk_fintype]
    exact h1.trans hm
  exact absurd (Nat.cast_le.mp h2) (not_le.mpr h)

theorem w146433 [Algebra K Ω] (s t : Set Ω) (h : s ⊆ adjoin K t) : v159054 K s ≤ v159054 K t := by
  have hle : adjoin K s ≤ adjoin K t := adjoin_le_iff.mpr h
  exact trdeg_le_of_injective (IntermediateField.inclusion hle) (IntermediateField.inclusion_injective hle)

theorem w589225 [Algebra K Ω] (s t : Set Ω) (x : Ω) (hs : ∀ a ∈ s, IsIntegral (Algebra.adjoin K t) a)
    (hx : IsIntegral (Algebra.adjoin K s) x) : IsIntegral (Algebra.adjoin K t) x := by
  obtain ⟨p, w527694, hp⟩ := hx
  have hle : ∀ a ∈ Algebra.adjoin K s, a ∈ Algebra.adjoin (Algebra.adjoin K t) s := by
    intro a ha
    exact (Algebra.adjoin_le (R := K) (show s ⊆ ((Algebra.adjoin (Algebra.adjoin K t) s).restrictScalars K : Set Ω)
      from Algebra.subset_adjoin)) ha
  let φ := (algebraMap (Algebra.adjoin K s) Ω).codRestrict (Algebra.adjoin (Algebra.adjoin K t) s)
    (fun a => hle a.1 a.2)
  have hB : IsIntegral (Algebra.adjoin (Algebra.adjoin K t) s) x :=
    ⟨p.map φ, w527694.map φ, by rw [Polynomial.eval₂_map]; exact hp⟩
  have : Algebra.IsIntegral (Algebra.adjoin K t) (Algebra.adjoin (Algebra.adjoin K t) s) :=
    Algebra.IsIntegral.adjoin hs
  exact isIntegral_trans x hB

theorem w785977 [Infinite k] [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] [Fintype ι]
    [DecidableEq ι] (y : ι → Ω) (m : ℕ) (e : ι ↪ Fin m) (P : MvPolynomial (Fin m × ι) Ω) (hP : P ≠ 0) :
    ∃ c : Fin m × ι → k, eval (fun a => algebraMap k Ω (c a)) P ≠ 0 ∧
      ∀ j, IsIntegral (Algebra.adjoin K (Set.range fun a => ∑ i, c (a, i) • y i)) (y j) := by
  set D : MvPolynomial (Fin m × ι) Ω := (Matrix.of fun j j' : ι => (X (e j, j') : MvPolynomial (Fin m × ι) Ω)).det
    with hD
  have hD0 : D ≠ 0 := w281738 (fun p : ι × ι => (e p.1, p.2))
    (fun p q h => by
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (e.injective h.1) h.2)
  obtain ⟨c, hc⟩ := w554696 (k := k) (P * D) (mul_ne_zero hP hD0)
  rw [map_mul] at hc
  refine ⟨c, left_ne_zero_of_mul hc, ?_⟩
  have w058356 := right_ne_zero_of_mul hc
  set M : Matrix ι ι k := Matrix.of fun j j' => c (e j, j') with hM
  have w557112 : M.det ≠ 0 := by
    intro h0
    apply w058356
    rw [hD, RingHom.map_det]
    have : (RingHom.mapMatrix (MvPolynomial.eval fun a => algebraMap k Ω (c a)))
        (Matrix.of fun j j' : ι => (X (e j, j') : MvPolynomial (Fin m × ι) Ω)) = (algebraMap k Ω).mapMatrix M := by
      ext j j'
      simp [hM]
    rw [this, ← RingHom.map_det, h0, map_zero]
  have w218236 : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr w557112)
  intro j
  set A := Algebra.adjoin K (Set.range fun a => ∑ i, c (a, i) • y i) with hA
  have hmem : y j ∈ A := by
    have hy : y j = ∑ j'', M⁻¹ j j'' • ∑ i, c (e j'', i) • y i := by
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_smul]
      have h1 : ∀ i, (∑ j'', M⁻¹ j j'' * c (e j'', i)) = (1 : Matrix ι ι k) j i := by
        intro i
        rw [← w218236, Matrix.mul_apply]
        rfl
      simp_rw [h1, Matrix.one_apply, ite_smul, one_smul, zero_smul]
      simp
    rw [hy]
    refine Subalgebra.sum_mem _ fun j'' _ => ?_
    rw [← IsScalarTower.algebraMap_smul K]
    exact Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := fun a => ∑ i, c (a, i) • y i) (e j''))) _
  exact isIntegral_algebraMap (R := A) (x := (⟨y j, hmem⟩ : A))

theorem w854800 (R σ : Type) [CommRing R] (g : σ → Polynomial R) (hg : ∀ i, (g i).natDegree ≤ 1)
    (α : σ → ℕ) (s : Finset σ) :
    (∏ i ∈ s, g i ^ α i).natDegree ≤ ∑ i ∈ s, α i ∧
      (∏ i ∈ s, g i ^ α i).coeff (∑ i ∈ s, α i) = ∏ i ∈ s, ((g i).coeff 1) ^ α i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hp : (g a ^ α a).natDegree ≤ α a := by
      simpa using Polynomial.natDegree_pow_le_of_le (α a) (hg a)
    rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
    refine ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp ih.1), ?_⟩
    rw [Polynomial.coeff_mul_add_eq_of_natDegree_le hp ih.1, ih.2]
    have := Polynomial.coeff_pow_of_natDegree_le (m := α a) (hg a)
    simp only [mul_one] at this
    rw [this]

theorem w284773 {σ : Type} (F : MvPolynomial σ K) (hF : F ≠ 0) :
    homogeneousComponent F.totalDegree F ≠ 0 := by
  classical
  have w713276 : F.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro h; exact hF (support_eq_empty.mp h)
  obtain ⟨α, hα, hmax⟩ := F.support.exists_max_image (fun s : σ →₀ ℕ => s.sum fun _ e => e) w713276
  have hd : (α.sum fun _ e => e) = F.totalDegree :=
    le_antisymm (le_totalDegree hα) (Finset.sup_le fun s hs => hmax s hs)
  intro h
  have := congrArg (fun p : MvPolynomial σ K => p.coeff α) h
  simp only [coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero] at this
  split_ifs at this with w795580
  · exact (mem_support_iff.mp hα) this
  · exact w795580 (by rw [← hd, Finsupp.degree_apply]; rfl)

theorem w556083 [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] [Fintype ι] [DecidableEq ι]
    (y : ι → Ω) (w271445 : ι) (F : MvPolynomial ι K) (hF : aeval y F = 0) (b : ι → k) (w055743 : b w271445 ≠ 0)
    (hb : eval (fun i => algebraMap k K (b i)) (homogeneousComponent F.totalDegree F) ≠ 0) (j : ι) :
    IsIntegral (Algebra.adjoin K (Set.range fun i : {i // i ≠ w271445} => b w271445 • y i - b i • y w271445)) (y j) := by
  classical
  set A := Algebra.adjoin K (Set.range fun i : {i // i ≠ w271445} => b w271445 • y i - b i • y w271445) with hA
  have hw : ∀ i, b w271445 • y i - b i • y w271445 ∈ A := by
    intro i
    by_cases h : i = w271445
    · subst h; simp
    · exact Algebra.subset_adjoin ⟨⟨i, h⟩, rfl⟩
  have hAK : ∀ c : K, algebraMap A Ω (algebraMap K A c) = algebraMap K Ω c := fun c =>
    (IsScalarTower.algebraMap_apply K A Ω c).symm
  have w966832 : ∀ c : k, algebraMap K Ω (algebraMap k K c) = algebraMap k Ω c := fun c =>
    (IsScalarTower.algebraMap_apply k K Ω c).symm
  have hk : ∀ c : k, IsIntegral A (algebraMap k Ω c) := by
    intro c; rw [← w966832, ← hAK]; exact isIntegral_algebraMap
  set d := F.totalDegree with hd
  set w988597 := algebraMap k K (b w271445) with w194647
  set l := algebraMap k Ω (b w271445) with hl
  let g : ι → Polynomial A := fun i =>
    Polynomial.C ⟨_, hw i⟩ + Polynomial.C (algebraMap K A (algebraMap k K (b i))) * Polynomial.X
  have hg1 : ∀ i, (g i).natDegree ≤ 1 := by
    intro i
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have w783857 : ∀ i, (g i).coeff 1 = algebraMap K A (algebraMap k K (b i)) := by
    intro i; simp [g]
  have w247319 : ∀ i, Polynomial.aeval (y w271445) (g i) = l * y i := by
    intro i
    simp only [g, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, hAK, w966832, hl]
    simp only [Algebra.smul_def]
    change algebraMap k Ω (b w271445) * y i - algebraMap k Ω (b i) * y w271445 + _ = _
    rw [Subalgebra.algebraMap_eq] at *
    ring
  let r : (ι →₀ ℕ) → A := fun α => algebraMap K A (F.coeff α * w988597 ^ (d - ∑ i, α i))
  let G : Polynomial A := ∑ α ∈ F.support, Polynomial.C (r α) * ∏ i, g i ^ α i
  have hle : ∀ α ∈ F.support, ∑ i, α i ≤ d := by
    intro α hα
    have := le_totalDegree hα
    rwa [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
  have w795580 : G.natDegree ≤ d := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun α hα => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    exact (w854800 A ι g hg1 α Finset.univ).1.trans (hle α hα)
  have hcoeff : G.coeff d = algebraMap K A (eval (fun i => algebraMap k K (b i)) (homogeneousComponent d F)) := by
    rw [homogeneousComponent_apply, map_sum, map_sum, Polynomial.finsetSum_coeff, Finset.sum_filter]
    refine Finset.sum_congr rfl fun α hα => ?_
    rw [Polynomial.coeff_C_mul, Finsupp.degree_eq_sum]
    split_ifs with hα'
    · have h2 := (w854800 A ι g hg1 α Finset.univ).2
      rw [hα'] at h2
      rw [h2, eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
      simp only [r, hα', Nat.sub_self, pow_zero, mul_one, w783857, map_mul, map_prod, map_pow]
    · have hlt : ∑ i, α i < d := lt_of_le_of_ne (hle α hα) hα'
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        ((w854800 A ι g hg1 α Finset.univ).1.trans_lt hlt), mul_zero]
  have hF' : ∑ α ∈ F.support, algebraMap K Ω (F.coeff α) * ∏ i, y i ^ α i = 0 := by
    rw [← hF, aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
  have heval : Polynomial.aeval (y w271445) G = 0 := by
    have : Polynomial.aeval (y w271445) G = l ^ d * ∑ α ∈ F.support, algebraMap K Ω (F.coeff α) * ∏ i, y i ^ α i := by
      simp only [G, map_sum, map_mul, map_prod, map_pow, Polynomial.aeval_C, w247319, Finset.mul_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      have w462571 : l ^ d = l ^ (d - ∑ i, α i) * l ^ (∑ i, α i) := by
        rw [← pow_add, Nat.sub_add_cancel (hle α hα)]
      simp only [r, hAK, map_mul, map_pow, w194647, w966832, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, w462571]
      ring
    rw [this, hF', mul_zero]
  set u := eval (fun i => algebraMap k K (b i)) (homogeneousComponent d F) with hu
  have hunit : IsUnit (algebraMap K A u) := (IsUnit.mk0 u hb).map (algebraMap K A)
  have h0 : IsIntegral A (y w271445) := by
    refine ⟨Polynomial.C ((hunit.unit⁻¹ : Aˣ) : A) * G, ?_, ?_⟩
    · refine Polynomial.monic_of_natDegree_le_of_coeff_eq_one d
        ((Polynomial.natDegree_C_mul_le _ _).trans w795580) ?_
      rw [Polynomial.coeff_C_mul, hcoeff]
      exact hunit.val_inv_mul
    · rw [← Polynomial.aeval_def, map_mul, heval, mul_zero]
  have hj : y j = algebraMap k Ω (b w271445)⁻¹ * ((b w271445 • y j - b j • y w271445) + algebraMap k Ω (b j) * y w271445) := by
    rw [Algebra.smul_def, Algebra.smul_def, sub_add_cancel, ← mul_assoc, ← map_mul, inv_mul_cancel₀ w055743, map_one,
      one_mul]
  rw [hj]
  exact (hk _).mul ((isIntegral_algebraMap (x := (⟨_, hw j⟩ : A))).add ((hk _).mul h0))

theorem w666423 [Algebra k Ω] [Fintype ι] [DecidableEq ι] (m : ℕ) (w271445 : ι)
    (P : MvPolynomial (Fin m × ι) Ω) (w : (Fin m × {i // i ≠ w271445}) ⊕ ι → k) :
    eval (fun x => algebraMap k Ω (w x)) (bind₁ (fun v : Fin m × ι =>
      if h : v.2 = w271445 then -∑ i' : {i // i ≠ w271445}, X (Sum.inl (v.1, i')) * X (Sum.inr (i' : ι))
      else (X (Sum.inr w271445) * X (Sum.inl (v.1, ⟨v.2, h⟩)) :
        MvPolynomial ((Fin m × {i // i ≠ w271445}) ⊕ ι) Ω)) P) =
    eval (fun v : Fin m × ι => algebraMap k Ω
        (if h : v.2 = w271445 then -∑ i', w (Sum.inl (v.1, i')) * w (Sum.inr (i' : ι))
          else w (Sum.inr w271445) * w (Sum.inl (v.1, ⟨v.2, h⟩)))) P := by
  rw [eval, eval₂Hom_bind₁, eval]
  congr 2
  funext v
  by_cases h : v.2 = w271445
  · simp [h]
  · simp [h]

theorem w325454 [Infinite k] [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] [Fintype ι]
    [DecidableEq ι] (m : ℕ) (w271445 : ι) (e : Fin m ↪ {i // i ≠ w271445}) (P : MvPolynomial (Fin m × ι) Ω) (hP : P ≠ 0)
    (G : MvPolynomial ι K) (hG : G ≠ 0) : ∃ b : ι → k, b w271445 ≠ 0 ∧ eval (fun i => algebraMap k K (b i)) G ≠ 0 ∧
      ∃ c' : Fin m × {i // i ≠ w271445} → k, eval (fun v : Fin m × ι => algebraMap k Ω
        (if h : v.2 = w271445 then -∑ i', c' (v.1, i') * b i' else b w271445 * c' (v.1, ⟨v.2, h⟩))) P ≠ 0 := by
  classical
  let f : Fin m × Fin m → Fin m × ι := fun p => (p.1, (e p.2).1)
  have hfi : Function.Injective f := by
    rintro ⟨a, a'⟩ ⟨a₁, a₁'⟩ h
    simp only [f, Prod.mk.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    rw [e.injective (Subtype.ext h2)]
  let D : MvPolynomial (Fin m × ι) Ω := (Matrix.of fun a a' : Fin m => (X (f (a, a')) : MvPolynomial (Fin m × ι) Ω)).det
  have hD : D ≠ 0 := w281738 f hfi
  obtain ⟨c, hc⟩ := w554696 (k := k) (P * D) (mul_ne_zero hP hD)
  rw [map_mul] at hc
  have hPc := left_ne_zero_of_mul hc
  have w058356 := right_ne_zero_of_mul hc
  let M : Matrix (Fin m) (Fin m) k := Matrix.of fun a a' => c (a, (e a').1)
  have w696391 : (eval fun a => algebraMap k Ω (c a)) D = algebraMap k Ω M.det := by
    simp only [D]
    rw [RingHom.map_det, RingHom.map_det]
    congr 1
    ext a a'
    simp [M, f]
  have hM : M.det ≠ 0 := by
    intro h0
    apply w058356
    rw [w696391, h0, map_zero]
  let s : Fin m → k := Matrix.mulVec M⁻¹ (fun a => -c (a, w271445))
  have hs : Matrix.mulVec M s = fun a => -c (a, w271445) := by
    simp only [s, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),
      Matrix.one_mulVec]
  let w277002 : ι → k := fun i => if i = w271445 then 1 else ∑ a', if (e a').1 = i then s a' else 0
  have key : ∀ a, ∑ i' : {i // i ≠ w271445}, c (a, ↑i') * w277002 ↑i' = -c (a, w271445) := by
    intro a
    have hb : ∀ i' : {i // i ≠ w271445}, w277002 ↑i' = ∑ a', if (e a').1 = ↑i' then s a' else 0 := by
      intro i'
      simp [w277002, i'.2]
    simp_rw [hb]
    rw [← congrFun hs a]
    simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply]
    simp_rw [Finset.mul_sum, mul_ite, mul_zero]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a' _ => ?_
    simp_rw [← Subtype.ext_iff]
    rw [Finset.sum_ite_eq]
    simp
  let ψ : Fin m × ι → MvPolynomial ((Fin m × {i // i ≠ w271445}) ⊕ ι) Ω := fun v =>
    if h : v.2 = w271445 then -∑ i' : {i // i ≠ w271445}, X (Sum.inl (v.1, i')) * X (Sum.inr (i' : ι))
    else X (Sum.inr w271445) * X (Sum.inl (v.1, ⟨v.2, h⟩))
  let R := bind₁ ψ P
  have hR : R ≠ 0 := by
    intro h0
    have h1 := w666423 m w271445 P (Sum.elim (fun p => c (p.1, p.2.1)) w277002)
    change (eval _) R = _ at h1
    rw [h0, map_zero] at h1
    apply hPc
    rw [h1]
    congr 2
    funext v
    obtain ⟨a, i⟩ := v
    congr 1
    by_cases h : i = w271445
    · subst h
      simp only [↓reduceDIte, Sum.elim_inl, Sum.elim_inr]
      rw [key a, neg_neg]
    · simp [h, w277002]
  let G' : MvPolynomial ((Fin m × {i // i ≠ w271445}) ⊕ ι) Ω := rename Sum.inr (map (algebraMap K Ω) G)
  have hG' : G' ≠ 0 := by
    intro h0
    apply hG
    apply map_injective (algebraMap K Ω) (algebraMap K Ω).injective
    apply rename_injective Sum.inr Sum.inr_injective
    simpa [G'] using h0
  obtain ⟨w, hw⟩ := w554696 (k := k) (R * G' * X (Sum.inr w271445))
    (mul_ne_zero (mul_ne_zero hR hG') (X_ne_zero _))
  rw [map_mul, map_mul] at hw
  have w447218 := left_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have hwG := right_ne_zero_of_mul (left_ne_zero_of_mul hw)
  have w167091 := right_ne_zero_of_mul hw
  refine ⟨fun i => w (Sum.inr i), ?_, ?_, fun p => w (Sum.inl p), ?_⟩
  · intro h0
    apply w167091
    simp [h0]
  · intro h0
    apply hwG
    simp only [G', eval_rename, eval_map]
    have := congrArg (algebraMap K Ω) h0
    rw [map_zero, eval, coe_eval₂Hom, eval₂_comp_left] at this
    rw [← this, RingHom.comp_id]
    congr 1
    funext i
    simp [IsScalarTower.algebraMap_apply k K Ω]
  · have h1 := w666423 m w271445 P w
    rw [← h1]
    exact w447218

theorem w663791 [Infinite k] [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] (n : ℕ) :
    ∀ (κ : Type) [Fintype κ] [DecidableEq κ], Fintype.card κ = n → ∀ (y : κ → Ω) (m : ℕ),
      v159054 K (Set.range y) ≤ m → ∀ P : MvPolynomial (Fin m × κ) Ω, P ≠ 0 →
      ∃ c : Fin m × κ → k, eval (fun a => algebraMap k Ω (c a)) P ≠ 0 ∧
        ∀ j, IsIntegral (Algebra.adjoin K (Set.range fun a => ∑ i, c (a, i) • y i)) (y j) := by
  induction n with
  | zero =>
    intro κ _ _ hκ y m hm P hP
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin m) (by simp [hκ])
    exact w785977 y m e P hP
  | succ n ih =>
    intro κ _ _ hκ y m hm P hP
    by_cases hle : Fintype.card κ ≤ m
    · obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := κ) (β := Fin m) (by simpa using hle)
      exact w785977 y m e P hP
    push Not at hle
    obtain ⟨F, hF0, hF⟩ := w370222 y m hm hle
    have w713276 : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨w271445⟩ := w713276
    have hcard : Fintype.card {i // i ≠ w271445} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    obtain ⟨e'⟩ := Function.Embedding.nonempty_of_card_le (α := Fin m) (β := {i // i ≠ w271445})
      (by rw [hcard, Fintype.card_fin]; omega)
    obtain ⟨b, w055743, hbG, c0, hc0⟩ := w325454 (k := k) (K := K) m w271445 e' P hP _ (w284773 F hF0)
    let y' : {i // i ≠ w271445} → Ω := fun i => b w271445 • y i - b i • y w271445
    have hy' : v159054 K (Set.range y') ≤ m := by
      refine le_trans (w146433 _ _ ?_) hm
      rintro _ ⟨i, rfl⟩
      have h1 : y i ∈ adjoin K (Set.range y) := subset_adjoin K _ ⟨i, rfl⟩
      have h2 : y w271445 ∈ adjoin K (Set.range y) := subset_adjoin K _ ⟨w271445, rfl⟩
      show b w271445 • y i - b i • y w271445 ∈ _
      rw [Algebra.smul_def, Algebra.smul_def, IsScalarTower.algebraMap_apply k K Ω,
        IsScalarTower.algebraMap_apply k K Ω]
      exact sub_mem (mul_mem (IntermediateField.algebraMap_mem _ _) h1) (mul_mem (IntermediateField.algebraMap_mem _ _) h2)
    let w497977 : MvPolynomial (Fin m × {i // i ≠ w271445}) Ω := bind₁ (fun v : Fin m × κ =>
      (if h : v.2 = w271445 then -∑ i' : {i // i ≠ w271445}, C (algebraMap k Ω (b i'.1)) * X (v.1, i')
      else C (algebraMap k Ω (b w271445)) * X (v.1, ⟨v.2, h⟩) : MvPolynomial (Fin m × {i // i ≠ w271445}) Ω)) P
    have w000881 : ∀ c' : Fin m × {i // i ≠ w271445} → k, eval (fun a => algebraMap k Ω (c' a)) w497977 =
        eval (fun v : Fin m × κ => algebraMap k Ω
          (if h : v.2 = w271445 then -∑ i', c' (v.1, i') * b i' else b w271445 * c' (v.1, ⟨v.2, h⟩))) P := by
      intro c'
      simp only [w497977, eval, eval₂Hom_bind₁]
      congr 1
      congr 1
      funext v
      split_ifs with h
      · simp [map_sum, mul_comm]
      · simp [mul_comm]
    have hPb : w497977 ≠ 0 := fun h => hc0 (by rw [← w000881, h, map_zero])
    obtain ⟨c', w981353, w869813⟩ := ih {i // i ≠ w271445} hcard y' m hy' w497977 hPb
    refine ⟨fun v => if h : v.2 = w271445 then -∑ i', c' (v.1, i') * b i' else b w271445 * c' (v.1, ⟨v.2, h⟩),
      by rwa [← w000881], ?_⟩
    have hz : (Set.range fun a => ∑ i, (fun v : Fin m × κ =>
        if h : v.2 = w271445 then -∑ i', c' (v.1, i') * b i' else b w271445 * c' (v.1, ⟨v.2, h⟩)) (a, i) • y i) =
        Set.range fun a => ∑ i', c' (a, i') • y' i' := by
      congr 1
      funext a
      rw [Fintype.sum_eq_add_sum_subtype_ne _ w271445]
      simp only [y']
      simp [smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, smul_smul, mul_comm]
      rw [Finset.sum_congr rfl (fun x _ => ite_eq_right x.2)]
      abel
    intro j
    rw [hz]
    exact w589225 (Set.range y') _ (y j) (by rintro _ ⟨i, rfl⟩; exact w869813 i)
      (w556083 y w271445 F hF b w055743 hbG j)

theorem w265628 [Infinite k] [Algebra k K] [Algebra K Ω] [Algebra k Ω] [IsScalarTower k K Ω] [Fintype ι] (y : ι → Ω)
    (m : ℕ) (hm : v159054 K (Set.range y) = m) (P : MvPolynomial (Fin m × ι) Ω) (hP : P ≠ 0) :
    ∃ c : Fin m × ι → k, eval (fun a => algebraMap k Ω (c a)) P ≠ 0 ∧
      ∀ j, IsIntegral (Algebra.adjoin K (Set.range fun a => ∑ i, c (a, i) • y i)) (y j) := by
  classical
  exact w663791 (k := k) (Fintype.card ι) ι rfl y m (le_of_eq hm) P hP

theorem w338551 (c : ℝ) : Tendsto (fun n : ℕ => c / (n : ℝ)) (hyperfilter ℕ) (nhds 0) :=
  (tendsto_const_div_atTop_nhds_zero_nat c).mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)

theorem w638737 (s s' : Set ℕ) (c : ℕ) (h : w418408 s')
    (hle : ∀ n, (s ∩ Set.Iio n).ncard ≤ (s' ∩ Set.Iio n).ncard + c) : w418408 s := by
  unfold w418408 at *
  have h2 := h.add (w338551 (c : ℝ))
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun n => ?_)
  show _ ≤ _ / _ + _ / _
  rw [← add_div]
  gcongr
  rw [← Nat.cast_add]
  exact (Nat.cast_le (α := ℝ)).mpr (hle n)

theorem w743692 : w418408 (∅ : Set ℕ) := by
  unfold w418408
  simp

theorem w144250 (s : Set ℕ) (b n : ℕ) :
    ({m | m + b ∈ s} ∩ Set.Iio n).ncard ≤ (s ∩ Set.Iio n).ncard + b := by
  have hinj : Function.Injective (fun m : ℕ => m + b) := add_left_injective b
  rw [← Set.ncard_image_of_injective ({m | m + b ∈ s} ∩ Set.Iio n) hinj]
  calc ((fun m : ℕ => m + b) '' ({m | m + b ∈ s} ∩ Set.Iio n)).ncard
      ≤ ((s ∩ Set.Iio n) ∪ ↑(Finset.Ico n (n + b))).ncard := by
        apply Set.ncard_le_ncard
        · rintro _ ⟨m, ⟨hm1, w304552⟩, rfl⟩
          simp only [Set.mem_ofPred_eq, Set.mem_Iio] at hm1 w304552
          by_cases hmn : m + b < n
          · exact Or.inl ⟨hm1, hmn⟩
          · right
            simp only [Finset.coe_Ico, Set.mem_Ico]
            omega
        · exact ((Set.finite_Iio n).inter_of_right s).union (Finset.finite_toSet _)
    _ ≤ (s ∩ Set.Iio n).ncard + (↑(Finset.Ico n (n + b)) : Set ℕ).ncard := Set.ncard_union_le _ _
    _ = (s ∩ Set.Iio n).ncard + b := by rw [Set.ncard_coe_finset, Nat.card_Ico]; omega

theorem w105514 (s : Set ℕ) (b n : ℕ) :
    (s ∩ Set.Iio n).ncard ≤ ({m | m + b ∈ s} ∩ Set.Iio n).ncard + b := by
  have hinj : Function.Injective (fun m : ℕ => m + b) := add_left_injective b
  calc (s ∩ Set.Iio n).ncard
      ≤ ((fun m : ℕ => m + b) '' ({m | m + b ∈ s} ∩ Set.Iio n) ∪ ↑(Finset.range b)).ncard := by
        apply Set.ncard_le_ncard
        · rintro x ⟨hx1, hx2⟩
          simp only [Set.mem_Iio] at hx2
          by_cases hxb : x < b
          · right
            simpa using hxb
          · left
            refine ⟨x - b, ⟨?_, ?_⟩, ?_⟩
            · show x - b + b ∈ s
              rwa [Nat.sub_add_cancel (by omega)]
            · show x - b < n
              omega
            · show x - b + b = x
              omega
        · exact (((Set.finite_Iio n).inter_of_right _).image _).union (Finset.finite_toSet _)
    _ ≤ ((fun m : ℕ => m + b) '' ({m | m + b ∈ s} ∩ Set.Iio n)).ncard
          + (↑(Finset.range b) : Set ℕ).ncard := Set.ncard_union_le _ _
    _ = ({m | m + b ∈ s} ∩ Set.Iio n).ncard + b := by
        rw [Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset, Finset.card_range]

theorem w418408.mono {s s' : Set ℕ} (h : w418408 s') (hs : s ⊆ s') : w418408 s :=
  w638737 s s' 0 h (fun n => by
    simpa using Set.ncard_le_ncard (Set.inter_subset_inter_left _ hs) ((Set.finite_Iio n).inter_of_right s'))
theorem w418408.v005054 {s s' : Set ℕ} (h : w418408 s) (h' : w418408 s') : w418408 (s ∪ s') := by
  unfold w418408 at *
  have h2 := h.add h'
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun n => ?_)
  show _ ≤ _ / _ + _ / _
  rw [← add_div]
  gcongr
  rw [Set.union_inter_distrib_right]
  rw [← Nat.cast_add]
  exact (Nat.cast_le (α := ℝ)).mpr (Set.ncard_union_le _ _)
theorem w418408.v910795 {s : Set ℕ} (h : s.Finite) : w418408 s :=
  w638737 s ∅ s.ncard w743692 (fun n => by
    simpa using Set.ncard_le_ncard Set.inter_subset_left h)
theorem w083039 : ¬ w418408 Set.univ := by
  intro h
  unfold w418408 at h
  have h1 : Tendsto (fun n : ℕ => ((Set.univ ∩ Set.Iio n).ncard : ℝ) / n) (hyperfilter ℕ) (nhds 1) := by
    apply tendsto_const_nhds.congr'
    have w000881 : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), 1 ≤ n :=
      Filter.Eventually.filter_mono (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)
        (eventually_ge_atTop 1)
    filter_upwards [w000881] with n hn
    rw [Set.univ_inter, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
    exact (div_self (Nat.cast_ne_zero.mpr (by omega))).symm
  exact zero_ne_one (tendsto_nhds_unique h h1)
theorem w667994 (s : Set ℕ) (b : ℕ) : w418408 {n | n + b ∈ s} ↔ w418408 s :=
  ⟨fun h => w638737 s _ b h (w105514 s b),
   fun h => w638737 _ s b h (w144250 s b)⟩
open Classical in
theorem w486600 (t : Set ℕ) (N : ℕ) :
    (t ∩ Set.Iio N).ncard = ∑ n ∈ Finset.range N, if n ∈ t then 1 else 0 := by
  have e : t ∩ Set.Iio N = ↑((Finset.range N).filter (· ∈ t)) := by
    ext n; simp [and_comm]
  rw [e, Set.ncard_coe_finset, Finset.card_filter]

open Classical in
theorem w993070 (s : Set ℕ) (M n : ℕ) :
    (∑ i ∈ Finset.range M, if n + i ∈ s then 1 else 0) ≤
      1 + ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j, if n + i ∈ s ∧ n + j ∈ s then 1 else 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    by_cases hM : n + M ∈ s
    · have e : (∑ i ∈ Finset.range M, if n + i ∈ s ∧ n + M ∈ s then 1 else 0) =
          ∑ i ∈ Finset.range M, if n + i ∈ s then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [hM]
      rw [e, if_pos hM]
      omega
    · have e : (∑ i ∈ Finset.range M, if n + i ∈ s ∧ n + M ∈ s then 1 else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        simp [hM]
      rw [e, if_neg hM]
      omega

open Classical in
theorem w876864 (s : Set ℕ) (i N : ℕ) :
    (∑ n ∈ Finset.range N, if n ∈ s then 1 else 0) ≤ i + ∑ n ∈ Finset.range N, if n + i ∈ s then 1 else 0 := by
  calc (∑ n ∈ Finset.range N, if n ∈ s then 1 else 0)
      ≤ ∑ n ∈ Finset.range (i + N), if n ∈ s then 1 else 0 :=
        Finset.sum_le_sum_of_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega)
    _ = (∑ n ∈ Finset.range i, if n ∈ s then 1 else 0) + ∑ n ∈ Finset.range N, if i + n ∈ s then 1 else 0 :=
        Finset.sum_range_add _ _ _
    _ ≤ i + ∑ n ∈ Finset.range N, if n + i ∈ s then 1 else 0 := by
        gcongr
        · calc (∑ n ∈ Finset.range i, if n ∈ s then 1 else 0) ≤ ∑ n ∈ Finset.range i, 1 :=
                Finset.sum_le_sum fun _ _ => by split_ifs <;> simp
            _ = i := by simp
        · simp [add_comm]

theorem w546392 (s : Set ℕ) (M N : ℕ) :
    M * (s ∩ Set.Iio N).ncard ≤ M * M + N +
      ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j, ({n | n + i ∈ s ∧ n + j ∈ s} ∩ Set.Iio N).ncard := by
  classical
  simp only [w486600, Set.mem_setOf_eq]
  have h2 : (∑ i ∈ Finset.range M, ∑ n ∈ Finset.range N, if n + i ∈ s then 1 else 0) ≤ N +
      ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j, ∑ n ∈ Finset.range N,
        if n + i ∈ s ∧ n + j ∈ s then 1 else 0 := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ n ∈ Finset.range N, (1 + ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j,
          if n + i ∈ s ∧ n + j ∈ s then 1 else 0) := Finset.sum_le_sum fun n _ => w993070 s M n
      _ = _ := by
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have h3 : ∑ i ∈ Finset.range M, i ≤ M * M :=
    (Finset.sum_le_sum fun i hi => (Finset.mem_range.1 hi).le).trans (by simp)
  calc M * (∑ n ∈ Finset.range N, if n ∈ s then 1 else 0)
      = ∑ i ∈ Finset.range M, (∑ n ∈ Finset.range N, if n ∈ s then 1 else 0) := by simp
    _ ≤ ∑ i ∈ Finset.range M, (i + ∑ n ∈ Finset.range N, if n + i ∈ s then 1 else 0) :=
        Finset.sum_le_sum fun i _ => w876864 s i N
    _ = (∑ i ∈ Finset.range M, i) + ∑ i ∈ Finset.range M, ∑ n ∈ Finset.range N, if n + i ∈ s then 1 else 0 :=
        Finset.sum_add_distrib
    _ ≤ M * M + (N + ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j, ∑ n ∈ Finset.range N,
          if n + i ∈ s ∧ n + j ∈ s then 1 else 0) := add_le_add h3 h2
    _ = _ := by ring

theorem w838750 {s : Set ℕ} (h : ¬ w418408 s) : ∃ b, 0 < b ∧ ¬ w418408 {n | n ∈ s ∧ n + b ∈ s} := by
  by_contra w713276
  simp only [not_exists, not_and, not_not] at w713276
  unfold w418408 at h
  rw [Metric.tendsto_nhds] at h
  obtain ⟨ε, hε, hε'⟩ : ∃ ε > 0, ¬ ∀ᶠ N in (hyperfilter ℕ : Filter ℕ),
      dist (((s ∩ Set.Iio N).ncard : ℝ) / N) 0 < ε := by
    simpa only [not_forall, exists_prop] using h
  have hs : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ε ≤ ((s ∩ Set.Iio N).ncard : ℝ) / N := by
    rw [← Ultrafilter.eventually_not] at hε'
    refine hε'.mono fun N hN => ?_
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN
    exact not_lt.1 hN
  obtain ⟨M, hM⟩ := exists_nat_gt (3 / ε)
  have w172710 : 3 ≤ (M : ℝ) * ε := by
    rw [div_lt_iff₀ hε] at hM; linarith
  have w432643 : (0 : ℝ) < (M : ℝ) * M + 1 := by positivity
  set δ : ℝ := 1 / ((M : ℝ) * M + 1) with w930953
  have hδ : 0 < δ := by positivity
  have w571141 : (M : ℝ) * M * δ ≤ 1 := by
    have e : ((M : ℝ) * M + 1) * δ = 1 := by rw [w930953]; field_simp
    nlinarith
  have w286148 : ∀ i j, i < j → w418408 {n | n + i ∈ s ∧ n + j ∈ s} := fun i j hij => by
    have := (w667994 {n | n ∈ s ∧ n + (j - i) ∈ s} i).2 (w713276 (j - i) (by omega))
    have e : {n | n + i ∈ {n | n ∈ s ∧ n + (j - i) ∈ s}} = {n | n + i ∈ s ∧ n + j ∈ s} := by
      ext n
      simp only [Set.mem_setOf_eq]
      rw [show n + i + (j - i) = n + j by omega]
    rwa [e] at this
  have hP : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), ∀ j ∈ Finset.range M, ∀ i ∈ Finset.range j,
      (({n | n + i ∈ s ∧ n + j ∈ s} ∩ Set.Iio N).ncard : ℝ) / N < δ := by
    rw [Filter.eventually_all_finset]
    intro j _
    rw [Filter.eventually_all_finset]
    intro i hi
    refine ((Metric.tendsto_nhds.1 (w286148 i j (Finset.mem_range.1 hi))) δ hδ).mono fun N hN => ?_
    rw [Real.dist_eq, sub_zero] at hN
    exact (abs_lt.1 hN).2
  have w619423 : ∀ᶠ N in (hyperfilter ℕ : Filter ℕ), M * M < N :=
    hyperfilter_le_cofinite (by rw [Nat.cofinite_eq_atTop]; exact eventually_gt_atTop _)
  obtain ⟨N, hsN, hPN, w333697⟩ := (hs.and (hP.and w619423)).exists
  have hN : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have w285842 : (M : ℝ) * M < N := by exact_mod_cast w333697
  have key : (M : ℝ) * (s ∩ Set.Iio N).ncard ≤ M * M + N + ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j,
      (({n | n + i ∈ s ∧ n + j ∈ s} ∩ Set.Iio N).ncard : ℝ) := by
    exact_mod_cast w546392 s M N
  have hsum : (∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j,
      (({n | n + i ∈ s ∧ n + j ∈ s} ∩ Set.Iio N).ncard : ℝ)) ≤ N := by
    calc _ ≤ ∑ j ∈ Finset.range M, ∑ i ∈ Finset.range j, δ * N :=
          Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => by
            have := hPN j hj i hi
            rw [div_lt_iff₀ hN] at this
            linarith
      _ ≤ ∑ j ∈ Finset.range M, (M : ℝ) * (δ * N) := Finset.sum_le_sum fun j hj => by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          gcongr
          exact_mod_cast (Finset.mem_range.1 hj).le
      _ = (M : ℝ) * M * δ * N := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ 1 * N := by gcongr
      _ = N := one_mul _
  have hc : ε * N ≤ ((s ∩ Set.Iio N).ncard : ℝ) := by rwa [le_div_iff₀ hN] at hsN
  have h1 : 3 * (N : ℝ) ≤ M * ε * N := by nlinarith
  have h2 : (M : ℝ) * ε * N ≤ M * (s ∩ Set.Iio N).ncard := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg M)
  linarith
theorem w544664 {s : Set ℕ} (h : ¬ w418408 s) : ∃ W : Ultrafilter ℕ, s ∈ W ∧ ∀ s', w418408 s' → s' ∉ W := by
  let G : Filter ℕ :=
    { sets := {t | w418408 (s \ t)}
      univ_sets := by
        show w418408 (s \ Set.univ)
        rw [Set.sdiff_univ]
        exact w418408.v910795 Set.finite_empty
      sets_of_superset := by
        intro a b ha hab
        exact w418408.mono ha (Set.sdiff_subset_sdiff_right hab)
      inter_sets := by
        intro a b ha hb
        show w418408 (s \ (a ∩ b))
        rw [Set.sdiff_inter]
        exact w418408.v005054 ha hb }
  have hG : G.NeBot := by
    rw [Filter.neBot_iff]
    intro he
    have : (∅ : Set ℕ) ∈ G := Filter.empty_mem_iff_bot.mpr he
    apply h
    have h2 : w418408 (s \ ∅) := this
    rwa [Set.sdiff_empty] at h2
  refine ⟨Ultrafilter.of G, ?_, ?_⟩
  · apply Ultrafilter.of_le G
    show w418408 (s \ s)
    rw [Set.sdiff_self]
    exact w418408.v910795 Set.finite_empty
  · intro s' hs' hW
    have hc : s'ᶜ ∉ Ultrafilter.of G := fun hc => (Ultrafilter.compl_mem_iff_notMem.mp hc) hW
    apply hc
    apply Ultrafilter.of_le G
    show w418408 (s \ s'ᶜ)
    rw [Set.sdiff_compl]
    exact w418408.mono hs' Set.inter_subset_right
theorem w376587 {R : Type} [CommRing R] [IsNoetherianRing R] (p : ℕ → Ideal R) (hp : ∀ u, (p u).IsPrime)
    (s : Set ℕ) (hs : ¬ w418408 s) : ∃ Y : Ideal R, Y.IsPrime ∧ ¬ w418408 {u | u ∈ s ∧ Y ≤ p u} ∧
      ∀ g ∉ Y, w418408 {u | u ∈ s ∧ Y ≤ p u ∧ g ∈ p u} := by
  classical
  obtain ⟨Y, hY, hmax⟩ := set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R)
    {I : Ideal R | ¬ w418408 {u | u ∈ s ∧ I ≤ p u}} ⟨⊥, fun h => hs (h.mono fun u hu => ⟨hu, bot_le⟩)⟩
  have hY' : ¬ w418408 {u | u ∈ s ∧ Y ≤ p u} := hY
  have key : ∀ g ∉ Y, w418408 {u | u ∈ s ∧ Y ≤ p u ∧ g ∈ p u} := by
    intro g hg
    by_contra hn
    have hmem : Y ⊔ Ideal.span {g} ∈ {I : Ideal R | ¬ w418408 {u | u ∈ s ∧ I ≤ p u}} := by
      intro h
      apply hn
      refine h.mono ?_
      rintro u ⟨hu, w388665, hgu⟩
      exact ⟨hu, sup_le w388665 ((Ideal.span_singleton_le_iff_mem _).mpr hgu)⟩
    have hlt : Y < Y ⊔ Ideal.span {g} := by
      refine lt_of_le_of_ne le_sup_left fun h => hg ?_
      rw [h]
      exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self g)
    exact hmax _ hmem hlt
  refine ⟨Y, ⟨?_, ?_⟩, hY', key⟩
  · rintro rfl
    apply hY'
    apply w418408.v910795
    convert Set.finite_empty
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, top_le_iff, not_and]
    intro _ h
    exact (hp u).ne_top h
  · intro a b hab
    by_contra hn
    obtain ⟨ha, hb⟩ := not_or.mp hn
    apply hY'
    refine (w418408.v005054 (key a ha) (key b hb)).mono ?_
    rintro u ⟨hu, w388665⟩
    rcases (hp u).mem_or_mem (w388665 hab) with h | h
    · exact Or.inl ⟨hu, w388665, h⟩
    · exact Or.inr ⟨hu, w388665, h⟩
theorem w873005 {R : Type} [CommRing R] (φ : R →+* R) (p : ℕ → Ideal R)
    (hφ : ∀ u, (p (u + 1)).comap φ = p u) (g : R) (u b : ℕ) (hg : g ∈ p u) : φ^[b] g ∈ p (u + b) := by
  induction b with
  | zero => simpa using hg
  | succ b ih =>
    rw [Function.iterate_succ_apply', ← add_assoc]
    have h : φ^[b] g ∈ (p (u + b + 1)).comap φ := by rw [hφ]; exact ih
    exact Ideal.mem_comap.mp h
theorem w873933 {R : Type} [CommRing R] [IsNoetherianRing R] (φ : R →+* R) (p : ℕ → Ideal R)
    (hp : ∀ u, (p u).IsPrime) (hφ : ∀ u, (p (u + 1)).comap φ = p u) : ∃ (Y : Ideal R) (b : ℕ), Y.IsPrime ∧ 0 < b ∧
      (∀ g ∈ Y, φ^[b] g ∈ Y) ∧ ¬ w418408 {u | Y ≤ p u} ∧ ∀ g ∉ Y, w418408 {u | Y ≤ p u ∧ g ∈ p u} := by
  obtain ⟨Y, hY, w657095, w740289⟩ := w376587 p hp Set.univ w083039
  have w016117 : ¬ w418408 {u | Y ≤ p u} := by simpa using w657095
  have w395151 : ∀ g ∉ Y, w418408 {u | Y ≤ p u ∧ g ∈ p u} := fun g hg => by simpa using w740289 g hg
  obtain ⟨b, hb, hrec⟩ := w838750 w016117
  refine ⟨Y, b, hY, hb, ?_, w016117, w395151⟩
  intro g hg
  by_contra hng
  apply hrec
  have hT := (w667994 {v | Y ≤ p v ∧ φ^[b] g ∈ p v} b).mpr (w395151 _ hng)
  refine w418408.mono hT ?_
  rintro u ⟨hu, w108786⟩
  exact ⟨w108786, w873005 φ p hφ g u b (hu hg)⟩

end
end w955610
