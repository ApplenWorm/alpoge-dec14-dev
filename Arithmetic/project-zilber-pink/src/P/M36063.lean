import Mathlib
import P.M25747
set_option autoImplicit false
noncomputable section
namespace w581521.w260135

section
variable {l : ℕ} [hl : Fact l.Prime]

theorem w139118 {a b : PadicAlgCl l} (h : ‖a‖ < 1) (h' : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt h h')

def w742432 {R : Type} [CommRing R] (f : R →+* PadicAlgCl l) (h : ∀ a, ‖f a‖ ≤ 1) : Ideal R where
  carrier := {a | ‖f a‖ < 1}
  add_mem' ha hb := (congrArg norm (map_add f _ _)).trans_lt (w139118 ha hb)
  zero_mem' := (congrArg norm (map_zero f)).trans_lt (norm_zero.trans_lt one_pos)
  smul_mem' c a ha := ((congrArg norm (map_mul f c a)).trans (norm_mul _ _)).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) (h c)).trans_lt ha)

theorem w966253 {R : Type} [CommRing R] (f : R →+* PadicAlgCl l) (h : ∀ a, ‖f a‖ ≤ 1) :
    (w742432 f h).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun e => ?_, fun {a b} e => by_contra fun e' => ?_⟩
  · exact (show ‖f 1‖ < 1 from e).ne (by rw [map_one, norm_one])
  · refine (show ‖f (a * b)‖ < 1 from e).not_ge ?_
    rw [map_mul, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (not_lt.1 (not_or.1 e').1) (not_lt.1 (not_or.1 e').2)

variable (l) in
abbrev w557094 : Subring (PadicAlgCl l) := (NormedField.valuation (K := PadicAlgCl l)).integer

theorem w387903 (m : ℤ) : ‖(m : PadicAlgCl l)‖ < 1 ↔ (l : ℤ) ∣ m := by
  rw [← map_intCast (algebraMap ℚ_[l] (PadicAlgCl l)), norm_algebraMap', Padic.norm_intCast_lt_one_iff]

theorem w938309 : ‖(l : PadicAlgCl l)‖ = (l : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgCl l)), norm_algebraMap', Padic.norm_p]

variable (l) in
theorem w067435 : ∃ φ : Gal(PadicAlgCl l/ℚ_[l]), ∀ a, ‖a‖ ≤ 1 → ‖φ a - a ^ l‖ < 1 := by
  have h0 : ‖(l : PadicAlgCl l)‖ < 1 := by simpa using (w387903 (l := l) l).2 dvd_rfl
  have hn : ∀ (g : Gal(PadicAlgCl l/ℚ_[l])) a, ‖g a‖ = ‖a‖ := fun g a => (spectralNorm_eq_of_equiv g a).symm
  have hr : ∀ y, ‖algebraMap ℚ_[l] (PadicAlgCl l) y‖ ≤ 1 → ∃ n : ℕ, ‖algebraMap ℚ_[l] (PadicAlgCl l) y - n‖ < 1 :=
    fun y hy => by
      obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range (p := l) ⟨y, (norm_algebraMap' (PadicAlgCl l) y).symm.trans_le hy⟩
      refine ⟨n, ?_⟩
      rw [← map_natCast (algebraMap ℚ_[l] (PadicAlgCl l)), ← map_sub, norm_algebraMap']
      exact PadicInt.mem_nonunits.1 hn
  let G := Gal(PadicAlgCl l/ℚ_[l])
  let B := w557094 l
  haveI : IsInvariantSubring G B := ⟨fun g a ha => (hn g a).trans_le ha⟩
  letI : TopologicalSpace B := ⊥
  haveI : DiscreteTopology B := ⟨rfl⟩
  haveI : ContinuousSMul G B := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := ℚ_[l]) x.1 using 1
    exact Set.ext fun g => Subtype.ext_iff
  let A := FixedPoints.subring B G
  haveI : Algebra.IsInvariant A B G := ⟨fun b h => ⟨⟨b, h⟩, rfl⟩⟩
  let Q : Ideal B := w742432 B.subtype fun a => a.2
  haveI : Q.IsPrime := w966253 _ _
  haveI : CharP (B ⧸ Q) l := (CharP.charP_iff_prime_eq_zero hl.out).2 ((map_natCast (Ideal.Quotient.mk Q) l).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 h0))
  have h1 : Function.Surjective (frobenius (B ⧸ Q) l) := fun x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq b.1 hl.out.pos
    have : ‖c‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg c) hl.out.ne_zero).1 (by rw [← norm_pow, hc]; exact b.2)
    exact ⟨Ideal.Quotient.mk Q ⟨c, this⟩, (map_pow _ _ _).symm.trans (congrArg _ (Subtype.ext hc))⟩
  have h2 : ∀ x, frobenius (B ⧸ Q) l (algebraMap (A ⧸ Q.under A) _ x) = algebraMap (A ⧸ Q.under A) _ x := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[l]) a.1.1).2
      fun g => congrArg Subtype.val (a.2 g)
    obtain ⟨n, hn⟩ := hr y (hy ▸ a.1.2)
    have : Ideal.Quotient.mk Q a.1 = n :=
      (Ideal.Quotient.eq.2 (show ‖a.1.1 - n‖ < 1 from hy ▸ hn)).trans (map_natCast _ n)
    show frobenius _ l (Ideal.Quotient.mk Q a.1) = Ideal.Quotient.mk Q a.1
    rw [this, map_natCast]
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) (Q.under A) Q
    (AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective _ ⟨frobenius_inj _ l, h1⟩) h2)
  refine ⟨g.1, fun a ha => ?_⟩
  have h3 : Ideal.Quotient.mk Q (g.1 • ⟨a, ha⟩) = Ideal.Quotient.mk Q (⟨a, ha⟩ ^ l) := by
    rw [map_pow, ← frobenius_def]
    exact DFunLike.congr_fun hg (Ideal.Quotient.mk Q ⟨a, ha⟩)
  exact Ideal.Quotient.eq.1 h3

variable (l) in
open Cardinal in
theorem w283595 : Nonempty (ℂ ≃+* PadicAlgCl l) := by
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_eq mk_complex.symm)
    (Cardinal.eq.1 (mk_complex.trans (le_antisymm ?_ ?_)))
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[l]).trans
      (mk_le_of_injective (algebraMap ℚ_[l] _).injective)
  · refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[l] _).trans (max_le ?_ aleph0_le_continuum)
    exact mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))

theorem w666777 (j : ℚ_[l] →+* ℂ) (h : ∀ z : ℂ, IsAlgebraic j.fieldRange z) :
    @Algebra.IsAlgebraic ℚ_[l] ℂ _ _ j.toAlgebra := by
  letI := j.toAlgebra
  letI : Algebra ℚ_[l] j.fieldRange := j.rangeRestrictField.toAlgebra
  haveI : IsScalarTower ℚ_[l] j.fieldRange ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : Algebra.IsAlgebraic ℚ_[l] j.fieldRange := ⟨fun z => by
    obtain ⟨a, ha⟩ := RingHom.mem_fieldRange.1 z.2
    have e : z = algebraMap ℚ_[l] j.fieldRange a := Subtype.ext ha.symm
    rw [e]; exact isAlgebraic_algebraMap a⟩
  exact ⟨fun z => (h z).restrictScalars ℚ_[l]⟩

theorem w427598 (P : v921748 l) (τ : ℂ ≃+* ℂ) : ∃ v : w692049.w793557 l, ∀ a, v.ν (τ (P.j a)) = ‖a‖ := by
  letI := P.j.toAlgebra
  haveI : Algebra.IsAlgebraic ℚ_[l] ℂ := w666777 P.j P.alg
  haveI : IsAlgClosure ℚ_[l] ℂ := ⟨inferInstance, inferInstance⟩
  let e : ℂ ≃ₐ[ℚ_[l]] PadicAlgCl l := IsAlgClosure.equiv ℚ_[l] ℂ (PadicAlgCl l)
  obtain ⟨φ, hφ⟩ := w067435 l
  let f : ℂ ≃+* PadicAlgCl l := τ.symm.trans e.toRingEquiv
  have hf : ∀ a, f (τ (P.j a)) = algebraMap ℚ_[l] (PadicAlgCl l) a := fun a => by
    show e (τ.symm (τ (P.j a))) = _
    rw [τ.symm_apply_apply]; exact e.commutes a
  let ν : AbsoluteValue ℂ ℝ :=
    { toFun := fun z => ‖f z‖
      map_mul' := fun x y => by simp only [map_mul, norm_mul]
      nonneg' := fun _ => norm_nonneg _
      eq_zero' := fun z => by simp only [norm_eq_zero, map_eq_zero_iff f f.injective]
      add_le' := fun x y => by simp only [map_add]; exact norm_add_le _ _ }
  have hν : ∀ z, ν z = ‖f z‖ := fun _ => rfl
  let σ : ℂ ≃+* ℂ := f.trans (φ.toRingEquiv.trans f.symm)
  have h1 : ∀ a, f (σ a) = φ (f a) := fun a => f.apply_symm_apply _
  refine ⟨⟨ν, σ, fun x y => ?_, ⟨hl.out, ?_⟩, fun a => ⟨?_, fun ha => ?_⟩⟩, fun a => ?_⟩
  · simp only [hν, map_add]; exact IsUltrametricDist.norm_add_le_max _ _
  · rw [hν, map_natCast, w938309]
  · rw [hν, hν, h1]; exact (spectralNorm_eq_of_equiv φ (f a)).symm
  · rw [hν] at ha ⊢; rw [map_sub, map_pow, h1]; exact hφ _ ha
  · rw [hν, hf, norm_algebraMap']

variable (l) in
theorem w154523 : Nonempty (v921748 l) := by
  obtain ⟨i⟩ := w283595 l
  let j : ℚ_[l] →+* ℂ := i.symm.toRingHom.comp (algebraMap ℚ_[l] (PadicAlgCl l))
  let O : ValuationSubring ℂ :=
    (NormedField.valuation (K := PadicAlgCl l)).valuationSubring.comap i.toRingHom
  have hO : ∀ z, z ∈ O ↔ ‖i z‖ ≤ 1 := fun z => by
    rw [ValuationSubring.mem_comap, Valuation.mem_valuationSubring_iff, NormedField.valuation_apply,
      ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]; rfl
  letI := j.toAlgebra
  let e : PadicAlgCl l ≃ₐ[ℚ_[l]] ℂ := AlgEquiv.ofRingEquiv (f := i.symm) fun _ => rfl
  letI : Algebra ℚ_[l] j.fieldRange := j.rangeRestrictField.toAlgebra
  haveI : IsScalarTower ℚ_[l] j.fieldRange ℂ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ⟨⟨j, O, fun a => ?_, fun z => ?_⟩⟩
  · rw [hO]; show ‖i (i.symm _)‖ ≤ 1 ↔ _; rw [i.apply_symm_apply, norm_algebraMap']
  · have := (Algebra.IsAlgebraic.isAlgebraic (R := ℚ_[l]) (i z)).algHom e.toAlgHom
    have hz : e.toAlgHom (i z) = z := i.symm_apply_apply z
    rw [hz] at this
    exact this.tower_top j.fieldRange
end

theorem w016464 : w435401 := fun l _ => ⟨w154523 l, fun P τ => w427598 P τ⟩

end w581521.w260135
