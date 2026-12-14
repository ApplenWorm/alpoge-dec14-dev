import P.M55917
import P.M91952

set_option autoImplicit false
noncomputable section
namespace w581521.E
open NumberField

def w435401 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L]
  (τ : L →+* ℂ) (σ : L ≃ₐ[K] L) (p : ℕ) (Q : Ideal (𝓞 L)), p.Prime → ¬ (p : ℤ) ∣ discr L → Q.IsMaximal →
  Ideal.absNorm (Q.under (𝓞 K)) = p → IsArithFrobAt (𝓞 K) σ Q → ∃ v : w692049.w793557 p, (∀ a, v.σ (τ a) = τ (σ a)) ∧
    (∀ a : 𝓞 L, v.ν (τ a) < 1 ↔ a ∈ Q) ∧ ∀ (a : K) (ε : ℝ), 0 < ε → ∃ q : ℚ, v.ν (τ (algebraMap K L a) - q) < ε

namespace w628956
section
variable {Ω : Type} [NormedField Ω] [IsUltrametricDist Ω]
theorem w781144 {a b : Ω} (h : ‖a‖ < 1) (h' : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt h h')
theorem w881442 {a b c : Ω} (h : ‖a - c‖ < 1) (h' : ‖b - c‖ < 1) : ‖a - b‖ < 1 := by
  simpa using w781144 h ((norm_sub_rev c b).trans_lt h')
def v269580 {R : Type} [CommRing R] (f : R →+* Ω) (h : ∀ a, ‖f a‖ ≤ 1) : Ideal R where
  carrier := {a | ‖f a‖ < 1}
  add_mem' ha hb := (congrArg norm (map_add f _ _)).trans_lt (w781144 ha hb)
  zero_mem' := (congrArg norm (map_zero f)).trans_lt (norm_zero.trans_lt one_pos)
  smul_mem' c a ha := ((congrArg norm (map_mul f c a)).trans (norm_mul _ _)).trans_lt
    ((mul_le_of_le_one_left (norm_nonneg _) (h c)).trans_lt ha)
theorem w676215 {R : Type} [CommRing R] (f : R →+* Ω) (h : ∀ a, ‖f a‖ ≤ 1) : (v269580 f h).IsPrime := by
  refine ⟨(Ideal.ne_top_iff_one _).2 fun e => ?_, fun {a b} e => by_contra fun e' => ?_⟩
  · exact (show ‖f 1‖ < 1 from e).ne (by rw [map_one, norm_one])
  · refine (show ‖f (a * b)‖ < 1 from e).not_ge ?_
    rw [map_mul, norm_mul]
    exact one_le_mul_of_one_le_of_one_le (not_lt.1 (not_or.1 e').1) (not_lt.1 (not_or.1 e').2)
abbrev w311962 (Ω : Type) [NormedField Ω] [IsUltrametricDist Ω] : Subring Ω := (NormedField.valuation (K := Ω)).integer
theorem w265827 {a : Ω} (h : IsIntegral ℤ a) : ‖a‖ ≤ 1 :=
  (Valuation.integer.integers (NormedField.valuation (K := Ω))).isIntegral_iff_v_le_one.1 h.tower_top
theorem w165315 {a b : Ω} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (h : ‖a - b‖ < 1) (n : ℕ) : ‖a ^ n - b ^ n‖ < 1 :=
  (v269580 (w311962 Ω).subtype fun a => a.2).mem_of_dvd (sub_dvd_pow_sub_pow ⟨a, ha⟩ ⟨b, hb⟩ n) h
variable [CharZero Ω] [IsAlgClosed Ω] {K : Type} [Field K] [NumberField K]
theorem w914569 (ι : K →ₐ[ℚ] Ω) (a : 𝓞 K) : ‖ι a‖ ≤ 1 := w265827 (map_isIntegral_int ι a.isIntegral_coe)
theorem w352259 {ι ι' : K →ₐ[ℚ] Ω} (h : ∀ a : 𝓞 K, ‖ι a - ι' a‖ < 1) (hd : ¬ ‖(discr K : Ω)‖ < 1) : ι = ι' := by
  classical
  by_contra e0
  obtain ⟨e⟩ : Nonempty (Module.Free.ChooseBasisIndex ℤ (𝓞 K) ≃ (K →ₐ[ℚ] Ω)) := Fintype.card_eq.1 (by
    rw [AlgHom.card, Module.finrank_eq_card_basis (integralBasis K)])
  let M : Matrix _ _ (w311962 Ω) := .of fun i j => ⟨e j (RingOfIntegers.basis K i), w914569 _ _⟩
  have h1 : M.det ∈ v269580 (w311962 Ω).subtype fun a => a.2 := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, RingHom.map_det]
    refine Matrix.det_zero_of_column_eq (e.symm.injective.ne e0) fun i => Ideal.Quotient.eq.2 ?_
    show ‖e (e.symm ι) _ - e (e.symm ι') _‖ < 1
    rw [e.apply_symm_apply, e.apply_symm_apply]
    exact h _
  have h2 : (discr K : Ω) = (w311962 Ω).subtype M.det ^ 2 := by
    rw [← map_intCast (algebraMap ℚ Ω), coe_discr, Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two _ _ _ e, RingHom.map_det]
    exact congrArg (fun A => Matrix.det A ^ 2) (Matrix.ext fun i j => congrArg (e j) (integralBasis_apply K i))
  exact hd (by rw [h2, norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h1 two_ne_zero)
theorem w513030 {p : ℕ} (hp : p.Prime) (h0 : ‖(p : Ω)‖ < 1) {Q : Ideal (𝓞 K)} (hQ : Q.IsMaximal) (h1 : (p : 𝓞 K) ∈ Q) :
    ∃ ι : K →ₐ[ℚ] Ω, ∀ a : 𝓞 K, ‖ι a‖ < 1 ↔ a ∈ Q := by
  let f := fun ι : K →ₐ[ℚ] Ω => v269580 (ι.toRingHom.comp (algebraMap (𝓞 K) K)) (w914569 ι)
  have h2 : ∀ a ∈ Q, ∃ ι : K →ₐ[ℚ] Ω, ‖ι a‖ < 1 := fun a ha => by
    by_contra! h
    have h3 : (((Algebra.norm ℤ a).natAbs : ℕ) : 𝓞 K) ∈ Q :=
      Ideal.absNorm_span_singleton a ▸ (Ideal.span_singleton_le_iff_mem Q).2 ha (Ideal.absNorm_mem _)
    obtain ⟨m, hm⟩ : (p : ℤ) ∣ Algebra.norm ℤ a := Int.natCast_dvd.2 (by_contra fun e => by
      obtain ⟨u, v, e'⟩ := Nat.Coprime.cast (R := 𝓞 K) (hp.coprime_iff_not_dvd.2 e)
      exact hQ.ne_top ((Ideal.eq_top_iff_one _).2 (e' ▸ Q.add_mem (Q.mul_mem_left u h1) (Q.mul_mem_left v h3))))
    have h4 := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ Ω (a : K))
    rw [← Algebra.coe_norm_int, map_intCast, hm, Int.cast_mul, Int.cast_natCast, norm_mul, norm_prod,
      Finset.prod_eq_one fun ι _ => (w914569 ι a).antisymm (h ι)] at h4
    exact ((mul_le_of_le_one_right (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one Ω m)).trans_lt h0).ne h4
  obtain ⟨ι₀, -⟩ := h2 0 Q.zero_mem
  obtain ⟨ι, -, h3⟩ := (Ideal.subset_union_prime (s := Finset.univ) (f := f) ι₀ ι₀ fun ι _ _ _ => w676215 _ _).1
    fun a (ha : a ∈ Q) => (h2 a ha).elim fun ι h => Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_univ ι)) h
  exact ⟨ι, fun a => (SetLike.ext_iff.1 (hQ.eq_of_le (w676215 _ _).ne_top h3) a).symm⟩
omit [CharZero Ω] in
theorem w747842 (F : Type) [Field F] [Algebra F Ω] [IsGalois F Ω] {p : ℕ} [hp : Fact p.Prime] (h0 : ‖(p : Ω)‖ < 1)
    (hn : ∀ (g : Gal(Ω/F)) a, ‖g a‖ = ‖a‖) (hr : ∀ y, ‖algebraMap F Ω y‖ ≤ 1 → ∃ n : ℕ, ‖algebraMap F Ω y - n‖ < 1) :
    ∃ φ : Gal(Ω/F), ∀ a, ‖a‖ ≤ 1 → ‖φ a - a ^ p‖ < 1 := by
  let G := Gal(Ω/F)
  let B := w311962 Ω
  haveI : IsInvariantSubring G B := ⟨fun g a ha => (hn g a).trans_le ha⟩
  letI : TopologicalSpace B := ⊥
  haveI : DiscreteTopology B := ⟨rfl⟩
  haveI : ContinuousSMul G B := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := F) x.1 using 1
    exact Set.ext fun g => Subtype.ext_iff
  let A := FixedPoints.subring B G
  haveI : Algebra.IsInvariant A B G := ⟨fun b h => ⟨⟨b, h⟩, rfl⟩⟩
  let Q : Ideal B := v269580 B.subtype fun a => a.2
  haveI : Q.IsPrime := w676215 _ _
  haveI : CharP (B ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp.out).2 ((map_natCast (Ideal.Quotient.mk Q) p).symm.trans
    (Ideal.Quotient.eq_zero_iff_mem.2 h0))
  have h1 : Function.Surjective (frobenius (B ⧸ Q) p) := fun x => by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_pow_nat_eq b.1 hp.out.pos
    have : ‖c‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg c) hp.out.ne_zero).1 (by rw [← norm_pow, hc]; exact b.2)
    exact ⟨Ideal.Quotient.mk Q ⟨c, this⟩, (map_pow _ _ _).symm.trans (congrArg _ (Subtype.ext hc))⟩
  have h2 : ∀ x, frobenius (B ⧸ Q) p (algebraMap (A ⧸ Q.under A) _ x) = algebraMap (A ⧸ Q.under A) _ x := fun x => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) a.1.1).2 fun g => congrArg Subtype.val (a.2 g)
    obtain ⟨n, hn⟩ := hr y (hy ▸ a.1.2)
    have : Ideal.Quotient.mk Q a.1 = n := (Ideal.Quotient.eq.2 (show ‖a.1.1 - n‖ < 1 from hy ▸ hn)).trans (map_natCast _ n)
    show frobenius _ p (Ideal.Quotient.mk Q a.1) = Ideal.Quotient.mk Q a.1
    rw [this, map_natCast]
  obtain ⟨g, hg⟩ := Ideal.Quotient.stabilizerHom_surjective_of_profinite (G := G) (Q.under A) Q
    (AlgEquiv.ofRingEquiv (f := RingEquiv.ofBijective _ ⟨frobenius_inj _ p, h1⟩) h2)
  refine ⟨g.1, fun a ha => ?_⟩
  have h3 : Ideal.Quotient.mk Q (g.1 • ⟨a, ha⟩) = Ideal.Quotient.mk Q (⟨a, ha⟩ ^ p) := by
    rw [map_pow, ← frobenius_def]
    exact DFunLike.congr_fun hg (Ideal.Quotient.mk Q ⟨a, ha⟩)
  exact Ideal.Quotient.eq.1 h3
end

variable (p : ℕ) [hp : Fact p.Prime]
theorem w268076 (m : ℤ) : ‖(m : PadicAlgCl p)‖ < 1 ↔ (p : ℤ) ∣ m := by
  rw [← map_intCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap', Padic.norm_intCast_lt_one_iff]
theorem w440391 (g : Gal(PadicAlgCl p/ℚ_[p])) (a : PadicAlgCl p) : ‖g a‖ = ‖a‖ := (spectralNorm_eq_of_equiv g a).symm
theorem w738226 : ∃ φ : Gal(PadicAlgCl p/ℚ_[p]), ∀ a, ‖a‖ ≤ 1 → ‖φ a - a ^ p‖ < 1 := by
  refine w747842 ℚ_[p] (by simpa using (w268076 p p).2 dvd_rfl) (w440391 p) fun y hy => ?_
  obtain ⟨n, -, hn⟩ := PadicInt.exists_mem_range (p := p) ⟨y, (norm_algebraMap' (PadicAlgCl p) y).symm.trans_le hy⟩
  refine ⟨n, ?_⟩
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), ← map_sub, norm_algebraMap']
  exact PadicInt.mem_nonunits.1 hn
open Cardinal in
theorem w332316 : Nonempty (ℂ ≃+* PadicAlgCl p) := by
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_eq mk_complex.symm)
    (Cardinal.eq.1 (mk_complex.trans (le_antisymm ?_ ?_)))
  · exact (continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans (mk_le_of_injective (algebraMap ℚ_[p] _).injective)
  · refine (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le ?_ aleph0_le_continuum)
    exact mk_quotient_le.trans ((mk_subtype_le _).trans (by simp))
open Cardinal UniformSpace in
theorem w857191 : Nonempty (ℂ ≃+* ℂ_[p]) := by
  obtain ⟨j⟩ := w332316 p
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (aleph0_lt_continuum.trans_eq mk_complex.symm) (Cardinal.eq.1 (le_antisymm
    (mk_le_of_injective ((Completion.coe_injective _).comp j.injective)) ((mk_le_of_surjective
      (f := fun u : ℕ → ℂ => Filter.limUnder Filter.atTop fun n => (j (u n) : ℂ_[p])) fun x => ?_).trans (by simp))))
  obtain ⟨u, u1, w780697⟩ := mem_closure_iff_seq_limit.1 (Completion.denseRange_coe x)
  choose y hy using u1
  exact ⟨fun n => j.symm (y n), by simp only [j.apply_symm_apply, hy]; exact w780697.limUnder_eq⟩
open UniformSpace in
theorem w780713 : ∃ (φ : Gal(PadicAlgCl p/ℚ_[p])) (Φ : ℂ_[p] ≃+* ℂ_[p]), (∀ a : PadicAlgCl p, Φ a = φ a) ∧
    (∀ a, ‖a‖ ≤ 1 → ‖φ a - a ^ p‖ < 1) ∧ ∀ a, ‖Φ a‖ = ‖a‖ ∧ (‖a‖ ≤ 1 → ‖Φ a - a ^ p‖ < 1) := by
  obtain ⟨φ, hφ⟩ := w738226 p
  have c := fun g => (AddMonoidHomClass.isometry_of_norm g (w440391 p g)).continuous
  obtain ⟨Φ, h0, h1⟩ : ∃ Φ : ℂ_[p] ≃+* ℂ_[p], Continuous Φ ∧ ∀ a : PadicAlgCl p, Φ a = φ a :=
    ⟨Completion.mapRingEquiv φ.toRingEquiv (c φ) (c φ.symm), Completion.continuous_map,
      Completion.mapRingHom_coe (f := φ.toRingEquiv.toRingHom) (c φ)⟩
  have h2 : ∀ a, ‖Φ a‖ = ‖a‖ := fun a => Completion.induction_on a (isClosed_eq h0.norm continuous_norm) fun a => by
    rw [h1, PadicComplex.norm_extends, PadicComplex.norm_extends, w440391]
  refine ⟨φ, Φ, h1, hφ, fun a => ⟨h2 a, fun ha => ?_⟩⟩
  obtain ⟨b, hb⟩ := Completion.denseRange_coe.exists_dist_lt a one_pos
  rw [dist_eq_norm] at hb
  have h3 : ‖(b : ℂ_[p])‖ ≤ 1 := by
    simpa using (IsUltrametricDist.norm_add_le_max a (b - a)).trans (max_le ha ((norm_sub_rev _ _).trans_le hb.le))
  have h4 := (PadicComplex.norm_extends p _).trans_lt (hφ b ((PadicComplex.norm_extends p b).ge.trans h3))
  rw [PadicComplex.coe_eq, map_sub, map_pow, ← PadicComplex.coe_eq, ← h1, norm_sub_rev] at h4
  exact w881442 (w881442 ((congrArg norm (map_sub Φ a b).symm).trans_lt ((h2 _).trans_lt hb)) h4) (w165315 ha h3 hb p)

theorem w243455 (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (τ : L →+* ℂ)
    (σ : L ≃ₐ[K] L) (p : ℕ) (Q : Ideal (𝓞 L)) (hp : p.Prime) (hd : ¬ (p : ℤ) ∣ discr L) (hQ : Q.IsMaximal)
    (hn : Ideal.absNorm (Q.under (𝓞 K)) = p) (hf : IsArithFrobAt (𝓞 K) σ Q) : ∃ v : w692049.w793557 p,
      (∃ (_ : Fact p.Prime) (j : ℂ ≃+* ℂ_[p]), ∀ a, v.ν a = ‖j a‖) ∧ (∀ a, v.σ (τ a) = τ (σ a)) ∧
      (∀ a : 𝓞 L, v.ν (τ a) < 1 ↔ a ∈ Q) ∧ ∀ (a : K) (ε : ℝ), 0 < ε → ∃ q : ℚ, v.ν (τ (algebraMap K L a) - q) < ε := by
  haveI := Fact.mk hp
  have h0 : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), norm_algebraMap',
      Padic.norm_p]
  have h1 : (p : 𝓞 L) ∈ Q := map_natCast (algebraMap (𝓞 K) (𝓞 L)) p ▸ Ideal.mem_comap.1 (hn ▸ Ideal.absNorm_mem (Q.under (𝓞 K)))
  have h2 : Nat.card (𝓞 K ⧸ Q.under (𝓞 K)) = p := (Submodule.cardQuot_apply _).symm.trans hn
  obtain ⟨ι, hι⟩ := w513030 (Ω := PadicAlgCl p) hp (by simpa using (w268076 p p).2 dvd_rfl) hQ h1
  obtain ⟨φ, Φ, f1, hφ, f2⟩ := w780713 p
  obtain ⟨j, hj⟩ : ∃ j : ℂ ≃+* ℂ_[p], ∀ a, j (τ a) = ι a := by
    obtain ⟨j⟩ := w857191 p
    haveI : Countable L := (Module.finBasis ℚ L).equivFun.injective.countable
    obtain ⟨s, hs⟩ := (w810138.F.w094303 τ.fieldRange τ.rangeRestrictFieldEquiv.surjective.countable).1
      ((j.symm.toRingHom.comp ((algebraMap _ ℂ_[p]).comp ι.toRingHom)).comp τ.rangeRestrictFieldEquiv.symm.toRingHom)
    exact ⟨s.trans j, fun a => (congrArg j (hs (τ.rangeRestrictFieldEquiv a))).trans ((j.apply_symm_apply _).trans
      (congrArg (fun a => (ι a : ℂ_[p])) (τ.rangeRestrictFieldEquiv.symm_apply_apply a)))⟩
  have h3 : ∀ a, φ (ι a) = ι (σ a) := DFunLike.congr_fun (w352259 (ι := (φ.toRingEquiv.toRingHom.comp ι.toRingHom).toRatAlgHom)
    (ι' := (ι.toRingHom.comp σ.toRingEquiv.toRingHom).toRatAlgHom) (fun a => w881442 (hφ _ (w914569 ι a)) (by
      have := (hι _).2 (hf a)
      rw [h2, RingOfIntegers.coe_eq_algebraMap, map_sub, map_sub, map_pow, map_pow] at this
      exact this)) ((w268076 p _).not.2 hd))
  have h4 : ∀ (g : Gal(PadicAlgCl p/ℚ_[p])) a, g (ι (algebraMap K L a)) = ι (algebraMap K L a) := fun g =>
    DFunLike.congr_fun (w352259 (ι := (g.toRingEquiv.toRingHom.comp (ι.toRingHom.comp (algebraMap K L))).toRatAlgHom)
      (ι' := (ι.toRingHom.comp (algebraMap K L)).toRatAlgHom) (fun a => by
        haveI := Ideal.Quotient.nontrivial_iff.2 (Ideal.comap_ne_top (algebraMap (𝓞 K) (𝓞 L)) hQ.ne_top)
        obtain ⟨m, hm⟩ := mem_zmultiples_of_prime_card h2 (g' := Ideal.Quotient.mk _ a) one_ne_zero
        have := (hι _).2 (Ideal.mem_comap.1 (Ideal.Quotient.eq.1 (hm.symm.trans ((zsmul_one m).trans (map_intCast _ m).symm))))
        rw [RingOfIntegers.coe_eq_algebraMap, map_sub, map_sub, map_sub, map_intCast, map_intCast, map_intCast] at this
        exact w881442 (c := m) (by rw [← map_intCast g m]; exact ((congrArg norm (map_sub g _ _).symm).trans
          (w440391 p g _)).trans_lt this) this)
      ((w268076 p _).not.2 fun e => hd (e.trans (discr_dvd_discr K L))))
  refine ⟨⟨(NormedField.toAbsoluteValue _).comp (f := j.toRingHom) j.injective, j.trans (Φ.trans j.symm),
    fun a b => ?_, ⟨hp, (congrArg norm (map_natCast j p)).trans h0⟩, fun a => ⟨?_, fun h => ?_⟩⟩, ⟨_, j, fun _ => rfl⟩,
    fun a => ?_, fun a => ?_, fun a ε hε => ?_⟩
  · exact (congrArg norm (map_add j a b)).trans_le (IsUltrametricDist.norm_add_le_max _ _)
  · exact (congrArg norm (j.apply_symm_apply _)).trans (f2 _).1
  · show ‖j (j.symm (Φ (j a)) - a ^ p)‖ < 1
    rw [map_sub, map_pow, j.apply_symm_apply]
    exact (f2 _).2 h
  · show j.symm (Φ (j (τ a))) = _
    rw [hj, f1, h3, ← hj, j.symm_apply_apply]
  · show ‖j (τ a)‖ < 1 ↔ _
    rw [hj, PadicComplex.norm_extends, hι]
  · obtain ⟨y, hy⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := ℚ_[p]) _).2 fun g => h4 g a
    obtain ⟨q, hq⟩ := Padic.rat_dense p y hε
    refine ⟨q, show ‖j (_ - q)‖ < ε from ?_⟩
    rwa [← map_ratCast τ, ← map_sub, hj, PadicComplex.norm_extends, map_sub, ← hy, map_ratCast,
      ← map_ratCast (algebraMap ℚ_[p] (PadicAlgCl p)), ← map_sub, norm_algebraMap']
end w628956

theorem w031609 : w435401 := fun K L _ _ _ _ _ _ τ σ p Q a b c d e => (w628956.w243455 K L τ σ p Q a b c d e).imp fun _ h => h.2

end w581521.E
