module

public import P.M00868
public import Mathlib.RingTheory.Valuation.LocalSubring
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

noncomputable section
namespace w439130.w843312
namespace w601592
open Polynomial IntermediateField Module

variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem w096408 {G q : F[X][X]} {t y : K} (hG : w387988.w897473.w887255 G t y)
    (hprim : G.IsPrimitive) (hq : q.eval₂ (aeval t).toRingHom y = 0) : G ∣ q := by
  classical
  let ι : F[X] →+* F⟮t⟯ := (aeval (AdjoinSimple.gen F t)).toRingHom
  let _ : Algebra F[X] F⟮t⟯ := ι.toAlgebra
  have hι : ∀ p : F[X], ((ι p : F⟮t⟯) : K) = aeval t p := fun p => by
    simp [ι]
  have hinj : Function.Injective ι := by
    intro p p' h
    exact (transcendental_iff_injective.1 hG.transcendental) (by
      simpa [hι] using congrArg Subtype.val h)
  have : FaithfulSMul F[X] F⟮t⟯ := (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  have : IsFractionRing F[X] F⟮t⟯ := IsFractionRing.of_field _ _ fun z => by
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff (F := F) (α := t) z.1).1 z.2
    exact ⟨r, s, Subtype.ext (by simp [RingHom.algebraMap_toAlgebra, hι, hrs])⟩
  have hcomp : (algebraMap F⟮t⟯ K).comp ι = (aeval t).toRingHom := RingHom.ext fun p => hι p
  have heval : ∀ p : F[X][X], aeval y (p.map ι) = p.eval₂ (aeval t).toRingHom y := fun p => by
    rw [aeval_def, eval₂_map, hcomp]
  have hfin : finrank F⟮t⟯ K = G.natDegree := hG.natDegree_eq.symm
  have : FiniteDimensional F⟮t⟯ K := Module.finite_of_finrank_pos (hfin ▸ hG.natDegree_pos)
  have hint : IsIntegral F⟮t⟯ y := .of_finite F⟮t⟯ y
  have htop : F⟮t⟯⟮y⟯ = ⊤ := by
    apply restrictScalars_injective F
    rw [adjoin_simple_adjoin_simple, restrictScalars_top]
    exact hG.adjoin_eq
  have w795580 : (minpoly F⟮t⟯ y).natDegree = (G.map ι).natDegree := by
    rw [← adjoin.finrank hint, htop, finrank_top', natDegree_map_eq_of_injective hinj, hfin]
  have w159613 : minpoly F⟮t⟯ y ∣ G.map ι := minpoly.dvd F⟮t⟯ y (by rw [heval]; exact hG.root)
  have hG' : G.map ι = C (G.map ι).leadingCoeff * minpoly F⟮t⟯ y :=
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) w159613 w795580.ge
  have hlc : (G.map ι).leadingCoeff ≠ 0 := by
    rw [Ne, leadingCoeff_eq_zero]
    intro h
    have := hG.natDegree_pos
    rw [← natDegree_map_eq_of_injective hinj, h, natDegree_zero] at this
    exact lt_irrefl 0 this
  apply hprim.dvd_of_fraction_map_dvd_fraction_map (K := F⟮t⟯)
  set c := (G.map ι).leadingCoeff
  obtain ⟨r, hr⟩ := minpoly.dvd F⟮t⟯ y (p := q.map ι) (by rw [heval]; exact hq)
  refine ⟨C c⁻¹ * r, ?_⟩
  change q.map ι = G.map ι * _
  rw [hr, hG']
  have : C c * C c⁻¹ = 1 := by
    rw [← C_mul, mul_inv_cancel₀ hlc, C_1]
  linear_combination (minpoly F⟮t⟯ y * r) * this.symm

theorem w713245 (q : F[X][X]) (a b : F) : ∃ (s : F[X]) (w : F[X][X]),
    q = C (C (q.evalEval a b)) + C ((X - C a) * s) + (X - C (C b)) * w ∧
      w.evalEval a b = (derivative q).evalEval a b := by
  obtain ⟨w, hw⟩ := X_sub_C_dvd_sub_C_eval (p := q) (a := C b)
  obtain ⟨s, hs⟩ := X_sub_C_dvd_sub_C_eval (p := q.eval (C b)) (a := a)
  refine ⟨s, w, ?_, ?_⟩
  · have h1 : q.eval (C b) = C (q.evalEval a b) + (X - C a) * s := by
      rw [← hs, evalEval]; ring
    have h2 : q = C (q.eval (C b)) + (X - C (C b)) * w := by rw [← hw]; ring
    conv_lhs => rw [h2, h1]
    rw [C_add]
  · have hd := congrArg derivative hw
    rw [derivative_sub, derivative_C, sub_zero, derivative_mul, derivative_sub, derivative_X,
      derivative_C, sub_zero, one_mul] at hd
    rw [hd, evalEval, evalEval]
    simp

end w601592

open Polynomial IntermediateField w601592

theorem w702968 : w601592 := by
  intro F K _ _ _ _ G t y _ hG hprim a b hab w197245
  classical
  let ψ : F[X][X] →+* K := eval₂RingHom (aeval t).toRingHom y
  have hψ : ∀ q, ψ q = q.eval₂ (aeval t).toRingHom y := fun _ => rfl
  let ε : F[X][X] →+* F := evalEvalRingHom a b
  have w441061 : RingHom.ker ψ ≤ RingHom.ker ε := fun q hq => by
    obtain ⟨s, rfl⟩ := w096408 hG hprim hq
    rw [RingHom.mem_ker, map_mul]
    simp [ε, hab]
  let A : Subring K := ψ.range
  let r : F[X][X] →+* A := ψ.rangeRestrict
  let φ : A →+* F :=
    (Ideal.Quotient.lift _ ε w441061).comp (RingHom.quotientKerEquivRange ψ).symm.toRingHom
  have hφ : ∀ q, φ (r q) = ε q := fun q => by
    have : (RingHom.quotientKerEquivRange ψ).symm (r q) = Ideal.Quotient.mk _ q :=
      (RingHom.quotientKerEquivRange ψ).symm_apply_eq.2 rfl
    change Ideal.Quotient.lift _ ε w441061 ((RingHom.quotientKerEquivRange ψ).symm (r q)) = ε q
    rw [this]
    rfl
  have w354342 : ∀ (q : F[X][X]) (e : F) (s : F[X]) (w : F[X][X]),
      q = C (C e) + C ((X - C a) * s) + (X - C (C b)) * w →
        ψ q = algebraMap F K e + (t - algebraMap F K a) * aeval t s + (y - algebraMap F K b) * ψ w := by
    rintro q e s w rfl
    simp [hψ, eval₂_add, eval₂_mul]
  let P : Ideal A := RingHom.ker φ
  have : P.IsPrime := RingHom.ker_isPrime φ
  have hAN : IsNoetherianRing A := isNoetherianRing_of_surjective _ _ r ψ.rangeRestrict_surjective
  let L : LocalSubring K := LocalSubring.ofPrime A P
  let ι : A →+* L.toSubring := algebraMap A L.toSubring
  have w854536 : IsNoetherianRing L.toSubring := IsLocalization.isNoetherianRing P.primeCompl _ hAN
  have hmax : P.map ι = IsLocalRing.maximalIdeal L.toSubring :=
    IsLocalization.AtPrime.map_eq_maximalIdeal P _
  have hP : ∀ q, r q ∈ P ↔ q.evalEval a b = 0 := fun q => by
    rw [RingHom.mem_ker, hφ]
    rfl
  have w141082 : ∀ z ∈ P, ι z ∈ IsLocalRing.maximalIdeal L.toSubring := fun z hz =>
    hmax ▸ Ideal.mem_map_of_mem ι hz
  have hunit : ∀ z ∉ P, IsUnit (ι z) := fun z hz =>
    IsLocalization.map_units L.toSubring (⟨z, hz⟩ : P.primeCompl)
  let π : A := r (C X - C (C a))
  let σ : A := r (X - C (C b))
  have hπ : ((ι π : L.toSubring) : K) = t - algebraMap F K a := by
    change ψ (C X - C (C a)) = _
    simp [hψ]
  have hσ : ((ι σ : L.toSubring) : K) = y - algebraMap F K b := by
    change ψ (X - C (C b)) = _
    simp [hψ]
  have w635700 : π ∈ P := (hP _).2 (by simp [evalEval_C])
  have w775050 : σ ∈ P := (hP _).2 (by simp)
  have w207997 : ι π ∣ ι σ := by
    obtain ⟨s₀, w₀, hG₀, hw₀⟩ := w713245 G a b
    rw [hab] at hG₀
    have hK := w354342 G 0 s₀ w₀ hG₀
    rw [hψ, hG.root, map_zero, zero_add] at hK
    have h1 : ι σ * ι (r w₀) = ι π * (-ι (r (C s₀))) := by
      apply Subtype.ext
      simp only [Subring.coe_mul, Subring.coe_neg]
      rw [hπ, hσ]
      change _ * ψ w₀ = _ * -ψ (C s₀)
      rw [hψ (C s₀), eval₂_C]
      linear_combination -hK
    have hw : ¬ r w₀ ∈ P := by rw [hP, hw₀]; exact w197245
    exact ((hunit _ hw).dvd_mul_right).1 (h1 ▸ dvd_mul_right _ _)
  have hprinc : IsLocalRing.maximalIdeal L.toSubring = Ideal.span {ι π} := by
    apply le_antisymm
    · rw [← hmax, Ideal.map_le_iff_le_comap]
      intro z hz
      obtain ⟨q, rfl⟩ := ψ.rangeRestrict_surjective z
      obtain ⟨s, w, hq, -⟩ := w713245 q a b
      have hε : q.evalEval a b = 0 := (hP q).1 hz
      have hK := w354342 q _ s w hq
      rw [hε, map_zero, zero_add] at hK
      have : ι (r q) = ι π * ι (r (C s)) + ι σ * ι (r w) := by
        apply Subtype.ext
        simp only [Subring.coe_mul, Subring.coe_add]
        rw [hπ, hσ]
        change ψ q = _ * ψ (C s) + _ * ψ w
        rw [hK, hψ (C s), eval₂_C]
        rfl
      rw [Ideal.mem_comap, this, Ideal.mem_span_singleton]
      exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left w207997 _)
    · rw [Ideal.span_le, Set.singleton_subset_iff]
      exact w141082 π w635700
  have w452736 : ι π ≠ 0 := by
    intro h
    have h' : t - algebraMap F K a = 0 := by rw [← hπ, h]; rfl
    exact hG.transcendental (by rw [sub_eq_zero.1 h']; exact isAlgebraic_algebraMap a)
  have w581550 : ¬ IsField L.toSubring := by
    rw [IsLocalRing.isField_iff_maximalIdeal_eq, hprinc, Ideal.span_singleton_eq_bot]
    exact w452736
  have : ValuationRing L.toSubring :=
    ((IsDiscreteValuationRing.TFAE L.toSubring w581550).out 5 2).mp
      (show Submodule.IsPrincipal (IsLocalRing.maximalIdeal L.toSubring) from ⟨⟨ι π, hprinc⟩⟩)
  obtain ⟨O, hle, hloc⟩ := L.exists_le_valuationSubring
  have w748681 : ∀ z : A, (z : K) ∈ O := fun z => hle (LocalSubring.le_ofPrime A P z.2)
  have w600033 : ∀ q, ψ q ∈ O := fun q => w748681 (r q)
  have w740289 : ∀ x : L.toSubring, x ∈ IsLocalRing.maximalIdeal L.toSubring → O.valuation (x : K) < 1 := by
    intro x hx
    have w538510 : (x : K) ∈ O := hle x.2
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 w538510) fun h1 => hx ?_
    have hu : IsUnit (⟨x, w538510⟩ : O) := (O.valuation_eq_one_iff ⟨x, w538510⟩).2 h1
    exact (isUnit_map_iff (Subring.inclusion hle) x).1 hu
  have hinv : ∀ c : L.toSubring, ((c : K))⁻¹ ∈ O → ((c : K))⁻¹ ∈ L.toSubring := by
    intro c hc
    by_cases hc0 : (c : K) = 0
    · rw [hc0, inv_zero]
      exact zero_mem _
    have hu : IsUnit (Subring.inclusion hle c) :=
      IsUnit.of_mul_eq_one (⟨(c : K)⁻¹, hc⟩ : O.toLocalSubring.toSubring)
        (Subtype.ext (mul_inv_cancel₀ hc0))
    obtain ⟨u, hu'⟩ := (isUnit_map_iff (Subring.inclusion hle) c).1 hu
    have : ((c : K))⁻¹ = ((u⁻¹ : (L.toSubring)ˣ) : L.toSubring) := by
      rw [← hu']
      refine inv_eq_of_mul_eq_one_right ?_
      rw [← Subring.coe_mul, Units.mul_inv]
      rfl
    rw [this]
    exact Subtype.coe_prop _
  have hadj : ∀ z ∈ Algebra.adjoin F {t, y}, z ∈ A := by
    intro z hz
    let S : Subalgebra F K :=
      { A.toSubsemiring with algebraMap_mem' := fun c => show _ ∈ ψ.range from ⟨C (C c), by simp [hψ]⟩ }
    have hS : Algebra.adjoin F {t, y} ≤ S := Algebra.adjoin_le (by
      rintro _ (rfl | rfl)
      · exact show _ ∈ ψ.range from ⟨C X, by simp [hψ]⟩
      · exact show _ ∈ ψ.range from ⟨X, by simp [hψ]⟩)
    exact hS hz
  have w764786 : ∀ x ∈ O, x ∈ L.toSubring := by
    intro x hx
    have hmem : x ∈ F⟮t, y⟯ := by
      rw [hG.adjoin_eq]
      trivial
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_adjoin_iff_div.1 hmem
    let p' : L.toSubring := ι ⟨p, hadj p hp⟩
    let q' : L.toSubring := ι ⟨q, hadj q hq⟩
    by_cases w190203 : q = 0
    · rw [w190203, div_zero]
      exact zero_mem _
    obtain ⟨c, hc | hc⟩ := ValuationRing.cond p' q'
    · have hc' : p * (c : K) = q := congrArg Subtype.val hc
      have hp0 : p ≠ 0 := by
        rintro rfl
        rw [zero_mul] at hc'
        exact w190203 hc'.symm
      have : p / q = ((c : K))⁻¹ := by rw [← hc', div_mul_cancel_left₀ hp0]
      rw [this] at hx ⊢
      exact hinv c hx
    · have hc' : q * (c : K) = p := congrArg Subtype.val hc
      rw [← hc', mul_div_cancel_left₀ _ w190203]
      exact c.2
  refine ⟨O, ⟨fun c => ?_, fun z hz => ?_⟩, ?_, ?_, ?_, ?_⟩
  · simpa [hψ] using w600033 (C (C c))
  · obtain ⟨⟨n, d⟩, hnd⟩ := IsLocalization.surj P.primeCompl (⟨z, w764786 z hz⟩ : L.toSubring)
    have w005494 : (⟨z, w764786 z hz⟩ : L.toSubring) * ι d = ι n := hnd
    have hd : φ d ≠ 0 := d.2
    refine ⟨φ n / φ d, ?_⟩
    let κ : A := r (C (C (φ n / φ d)))
    have w429160 : ((ι κ : L.toSubring) : K) = algebraMap F K (φ n / φ d) := by
      change ψ (C (C (φ n / φ d))) = _
      simp [hψ]
    have he : n - κ * d ∈ P := by
      change φ (n - κ * d) = 0
      rw [map_sub, map_mul, hφ, show ε (C (C (φ n / φ d))) = φ n / φ d from evalEval_CC _ _ _,
        div_mul_cancel₀ _ hd, sub_self]
    obtain ⟨u, hu⟩ := hunit d d.2
    have heq : (⟨z, w764786 z hz⟩ : L.toSubring) - ι κ = ι (n - κ * d) * ↑u⁻¹ := by
      calc (⟨z, w764786 z hz⟩ : L.toSubring) - ι κ
          = ((⟨z, w764786 z hz⟩ : L.toSubring) - ι κ) * (ι d * ↑u⁻¹) := by
            rw [← hu, Units.mul_inv, mul_one]
        _ = ι (n - κ * d) * ↑u⁻¹ := by
            rw [map_sub, map_mul, ← w005494]
            ring
    have hm : (⟨z, w764786 z hz⟩ : L.toSubring) - ι κ ∈ IsLocalRing.maximalIdeal L.toSubring := by
      rw [heq]
      exact Ideal.mul_mem_right _ _ (w141082 _ he)
    rw [← w429160]
    exact w740289 _ hm
  · simpa [hψ] using w600033 (C X)
  · simpa [hψ] using w600033 X
  · rw [← hπ]
    exact w740289 _ (w141082 π w635700)
  · rw [← hσ]
    exact w740289 _ (w141082 σ w775050)

end w439130.w843312
