module
public import P.M97931
public import P.M29730
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

variable {ι : Type}

private def w098304 {m : ℕ} [Fintype ι] (C : Set (ι → ℂ)) (c : Fin m → ι → ℂ) :
    Prop :=
  ∀ v ∈ C, (∀ j, ∑ i, c j i * v i = 0) → v = 0

private lemma w310208 {σ : Type} {φ : MvPolynomial σ ℂ} {n : ℕ}
    (hφ : φ.IsHomogeneous n) (t : ℂ) (x : σ → ℂ) : eval (t • x) φ = t ^ n * eval x φ := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have w795580 : ∑ i ∈ s.support, s i = n := by
    have h := hφ (mem_support_iff.mp hs)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, w795580]
  ring

private lemma w584670 {σ τ : Type} (x : τ → ℂ) (φ : σ → MvPolynomial τ ℂ)
    (q : MvPolynomial σ ℂ) : eval x (aeval φ q) = eval (fun j => eval x (φ j)) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, MvPolynomial.algebraMap_eq, eval_C]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp => simp only [map_mul, aeval_X, eval_X, hp]

private lemma w321573 {σ : Type} {G : MvPolynomial σ ℂ}
    (hG : G ≠ 0) : homogeneousComponent G.totalDegree G ≠ 0 := by
  intro h0
  obtain ⟨s, hs, w126071⟩ := Finset.exists_mem_eq_sup G.support (support_nonempty.mpr hG)
    fun s => s.sum fun _ e => e
  have h := congrArg (fun p : MvPolynomial σ ℂ => p.coeff s) h0
  have w795580 : Finsupp.degree s = G.totalDegree := by
    rw [totalDegree, w126071, Finsupp.degree_apply]; rfl
  simp only [coeff_homogeneousComponent, w795580, ite_true] at h
  exact mem_support_iff.mp hs (by simpa using h)

private lemma w077584 {P : Ideal (MvPolynomial ι ℂ)} {v : ι → ℂ}
    (w573381 : v ∈ w361652 P) (t : ℂ) : t • v ∈ w361652 P := by
  intro f hf
  rw [w310208 (homogeneousComponent_isHomogeneous _ _), w573381 f hf, mul_zero]

private lemma w159256 (P : Ideal (MvPolynomial ι ℂ)) :
    IsClosed (w361652 P) := by
  have : w361652 P =
      ⋂ f ∈ P, {v : ι → ℂ | eval v (homogeneousComponent f.totalDegree f) = 0} := by
    ext v; simp [w361652]
  rw [this]
  exact isClosed_biInter fun f _ => isClosed_eq (continuous_eval _) continuous_const

private lemma w787305 [Fintype ι] {C : Set (ι → ℂ)}
    (hC : IsClosed C) (hcone : ∀ v ∈ C, ∀ t : ℂ, t • v ∈ C) (m : ℕ) :
    IsClosed {c : Fin m → ι → ℂ | ¬ w098304 C c} := by
  set K : Set (ι → ℂ) := Metric.sphere 0 1 ∩ C
  have hK : IsCompact K := (isCompact_sphere 0 1).inter_right hC
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hS : IsClosed {p : (Fin m → ι → ℂ) × K | ∀ j, ∑ i, p.1 j i * (p.2 : ι → ℂ) i = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp ((continuous_apply j).comp continuous_fst)).mul
        ((continuous_apply i).comp (continuous_subtype_val.comp continuous_snd))) continuous_const
  have heq : {c : Fin m → ι → ℂ | ¬ w098304 C c} =
      Prod.fst '' {p : (Fin m → ι → ℂ) × K | ∀ j, ∑ i, p.1 j i * (p.2 : ι → ℂ) i = 0} := by
    ext c
    constructor
    · intro hc
      simp only [Set.mem_ofPred_eq, w098304] at hc
      push Not at hc
      obtain ⟨v, w402475, w961853, w879684⟩ := hc
      have hmem : (‖v‖ : ℂ)⁻¹ • v ∈ K := by
        refine ⟨?_, hcone v w402475 _⟩
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Complex.norm_real, norm_norm]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr w879684)
      refine ⟨(c, ⟨_, hmem⟩), fun j => ?_, rfl⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show (∑ i, c j i * ((‖v‖ : ℂ)⁻¹ * v i)) = (‖v‖ : ℂ)⁻¹ * ∑ i, c j i * v i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring, w961853 j, mul_zero]
    · rintro ⟨⟨c', w⟩, hw, rfl⟩ w926297
      have h0 := w926297 w w.2.2 hw
      have h1 := w.2.1
      rw [h0, mem_sphere_zero_iff_norm, norm_zero] at h1
      exact zero_ne_one h1
  rw [heq]
  exact isClosedMap_fst_of_compactSpace _ hS

private lemma w993302 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) {d : ℕ} (coord : Fin d → MvPolynomial ι ℂ)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, w588340 E (fun j => eval x (coord j)) (x i) = 0) :
    Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range fun j => Ideal.Quotient.mk P (coord j)))
      (MvPolynomial ι ℂ ⧸ P) := by
  set S := Algebra.adjoin ℂ (Set.range fun j => Ideal.Quotient.mk P (coord j))
  let ψ : MvPolynomial (Fin d) ℂ →ₐ[ℂ] S :=
    aeval fun j => ⟨Ideal.Quotient.mk P (coord j), Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hcomp : (algebraMap S (MvPolynomial ι ℂ ⧸ P)).comp ψ.toRingHom =
      (Ideal.Quotient.mk P).comp (aeval coord).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
    · simp [ψ]
      rfl
    · simp [ψ]
  have hX : ∀ i, IsIntegral S (Ideal.Quotient.mk P (X i)) := by
    intro i
    obtain ⟨E, w295639, hE⟩ := hint i
    refine ⟨E.map ψ.toRingHom, w295639.map _, ?_⟩
    rw [Polynomial.eval₂_map, hcomp, ← Polynomial.hom_eval₂, Ideal.Quotient.eq_zero_iff_mem]
    have w062432 : vanishingIdeal ℂ (zeroLocus ℂ P) = P := by
      rw [vanishingIdeal_zeroLocus_eq_radical, hP.radical]
    rw [← w062432, mem_vanishingIdeal_iff]
    intro x hx
    change MvPolynomial.eval x _ = 0
    have hx' := hE x hx
    rw [w588340, Polynomial.eval_map] at hx'
    rw [Polynomial.hom_eval₂, eval_X]
    convert hx' using 2
    refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_)
    · simp
    · simp
  refine ⟨fun a => ?_⟩
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  induction p using MvPolynomial.induction_on with
  | C a =>
    have : Ideal.Quotient.mk P (C a) =
        algebraMap S (MvPolynomial ι ℂ ⧸ P) (algebraMap ℂ S a) := rfl
    rw [this]
    exact isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p i hp => rw [map_mul]; exact hp.mul (hX i)

private lemma w022460 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    (hP : P.IsPrime) {d : ℕ} (coord : Fin d → MvPolynomial ι ℂ)
    (hint : ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, w588340 E (fun j => eval x (coord j)) (x i) = 0)
    {m : ℕ} (hm : d < m) (x : Fin m → MvPolynomial ι ℂ ⧸ P) :
    ¬ AlgebraicIndependent ℂ x := by
  intro hx
  have := hP
  set s : Set (MvPolynomial ι ℂ ⧸ P) := Set.range fun j => Ideal.Quotient.mk P (coord j)
  have : Algebra.IsIntegral (Algebra.adjoin ℂ s) (MvPolynomial ι ℂ ⧸ P) :=
    w993302 hP coord hint
  have : Algebra.IsAlgebraic (Algebra.adjoin ℂ s) (MvPolynomial ι ℂ ⧸ P) := inferInstance
  have h1 := hx.cardinalMk_le_trdeg
  have h2 := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ s
  have h3 : Cardinal.mk s ≤ d := by
    calc Cardinal.mk s ≤ Cardinal.mk (Fin d) := Cardinal.mk_range_le
      _ = d := by simp
  have h4 : (m : Cardinal.{0}) ≤ d := by simpa using h1.trans (h2.trans h3)
  exact absurd (by exact_mod_cast h4) (not_le.mpr hm)

private lemma w806659 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : w969611 ι d} (hP : P.IsPrime)
    (hpres : 𝒢.v381033 P h) {m : ℕ} (hm : d < m) (c : Fin m → ι → ℂ) :
    ∃ (e : ℕ) (f : MvPolynomial (Fin m) ℂ), f ≠ 0 ∧ f.IsHomogeneous e ∧
      ∀ v ∈ w361652 P, eval (fun j => ∑ i, c j i * v i) f = 0 := by
  obtain ⟨G, w282145, w736210⟩ :
      ∃ G : MvPolynomial (Fin m) ℂ, aeval (w316795 c) G ∈ P ∧ G ≠ 0 := by
    have hnot := w022460 hP 𝒢.coord hpres.2.2.2.2.1 hm
      (fun j => Ideal.Quotient.mk P (w316795 c j))
    rw [algebraicIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨G, hG, w736210⟩ := hnot
    refine ⟨G, ?_, w736210⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have w062960 := comp_aeval_apply (f := w316795 c) (Ideal.Quotient.mkₐ ℂ P) G
    simp only [Ideal.Quotient.mkₐ_eq_mk] at w062960
    rw [w062960]
    exact hG
  have hℓ : ∀ j, (w316795 c j).IsHomogeneous 1 := fun j =>
    IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _
  set e := G.totalDegree
  set F := aeval (w316795 c) G
  have w890951 : ∀ k, (aeval (w316795 c) (homogeneousComponent k G)).IsHomogeneous k := by
    intro k
    simpa using (homogeneousComponent_isHomogeneous k G).aeval (w316795 c) hℓ
  have hF :
      F = ∑ k ∈ Finset.range (e + 1), aeval (w316795 c) (homogeneousComponent k G) := by
    simp only [F]
    conv_lhs => rw [← sum_homogeneousComponent G]
    rw [map_sum]
  have hcomp :
      ∀ k, homogeneousComponent k F = aeval (w316795 c) (homogeneousComponent k G) := by
    intro k
    rw [hF, map_sum]
    simp_rw [fun j => homogeneousComponent_of_mem (m := k) (w890951 j)]
    rw [Finset.sum_ite_eq]
    split_ifs with hk
    · rfl
    · rw [homogeneousComponent_eq_zero, map_zero]
      simp only [Finset.mem_range, not_lt] at hk
      omega
  refine ⟨e, homogeneousComponent e G, w321573 w736210,
    homogeneousComponent_isHomogeneous _ _, fun v w573381 => ?_⟩
  have heval : ∀ q : MvPolynomial (Fin m) ℂ,
      eval v (aeval (w316795 c) q) = eval (fun j => ∑ i, c j i * v i) q := by
    intro q
    have w107972 : (fun j => eval v (w316795 c j)) = fun j => ∑ i, c j i * v i := by
      funext j
      simp [w316795]
    rw [w584670, w107972]
  rw [← heval]
  by_cases w579418 : aeval (w316795 c) (homogeneousComponent e G) = 0
  · rw [w579418, map_zero]
  have w795580 : F.totalDegree = e := by
    apply le_antisymm
    · rw [hF]
      refine totalDegree_finsetSum_le fun k hk => ?_
      simp only [Finset.mem_range] at hk
      exact (w890951 k).totalDegree_le.trans (by omega)
    · by_contra hlt
      push Not at hlt
      apply w579418
      rw [← hcomp e]
      exact homogeneousComponent_eq_zero _ _ hlt
  have := w573381 F w282145
  rwa [w795580, hcomp] at this

private lemma w995448 {κ : Type} [Fintype κ] (Q : MvPolynomial κ ℂ) (hQ : Q ≠ 0) :
    volume {z : κ → ℂ | eval z Q = 0} = 0 := by
  set e := Fintype.equivFin κ
  have hQ' : rename e Q ≠ 0 := fun h =>
    hQ (rename_injective _ e.injective (h.trans (map_zero _).symm))
  have hpre : {z : κ → ℂ | eval z Q = 0} =
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card κ) => ℂ) e) ⁻¹'
        {w | eval w (rename e Q) = 0} := by
    ext z
    have hz : (MeasurableEquiv.piCongrLeft (fun _ : Fin (Fintype.card κ) => ℂ) e z) ∘ e = z := by
      funext a
      exact Equiv.piCongrLeft_apply_apply (fun _ : Fin (Fintype.card κ) => ℂ) e z a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, eval_rename, hz]
  rw [hpre, (volume_measurePreserving_piCongrLeft (fun _ => ℂ) e).measure_preimage_equiv]
  exact w168090 _ _ hQ'

private lemma w847822 (m n : Type) [Fintype m] [Fintype n] :
    MeasurePreserving (MeasurableEquiv.curry m n ℂ).symm volume volume := by
  refine ⟨(MeasurableEquiv.curry m n ℂ).symm.measurable, ?_⟩
  refine (Measure.pi_eq fun s _ => ?_).symm
  rw [MeasurableEquiv.map_apply]
  have w046396 : (MeasurableEquiv.curry m n ℂ).symm ⁻¹' Set.univ.pi s =
      Set.univ.pi fun k => Set.univ.pi fun i => s (k, i) := by
    ext c
    simp [MeasurableEquiv.coe_curry_symm]
  rw [w046396, volume_pi_pi]
  simp_rw [volume_pi_pi]
  rw [Fintype.prod_prod_type]

private lemma w740535 {ι : Type} [Fintype ι] :
    ∀ᵐ c : Fin (Fintype.card ι) → ι → ℂ, ∀ v : ι → ℂ, (∀ j, ∑ i, c j i * v i = 0) → v = 0 := by
  classical
  set e := Fintype.equivFin ι
  let Q : MvPolynomial (Fin (Fintype.card ι) × ι) ℂ := (Matrix.of fun k l => X (k, e.symm l)).det
  have heval : ∀ z : Fin (Fintype.card ι) × ι → ℂ,
      eval z Q = (Matrix.of fun k l => z (k, e.symm l)).det := by
    intro z
    rw [RingHom.map_det]
    congr 1
    ext k l
    simp
  have hQ : Q ≠ 0 := by
    intro h
    have h0 := heval (fun p => if e p.2 = p.1 then 1 else 0)
    have h1 : (Matrix.of fun k l => (fun p : Fin (Fintype.card ι) × ι =>
        if e p.2 = p.1 then (1 : ℂ) else 0) (k, e.symm l)) = 1 := by
      ext k l
      simp [Matrix.one_apply, eq_comm]
    rw [h, map_zero, h1, Matrix.det_one] at h0
    exact zero_ne_one h0
  have w532567 : volume {c : Fin (Fintype.card ι) → ι → ℂ | eval (Function.uncurry c) Q = 0} = 0 := by
    have := (w847822 (Fin (Fintype.card ι)) ι).measure_preimage_equiv
      {z | eval z Q = 0}
    rw [w995448 Q hQ] at this
    exact this
  rw [ae_iff]
  refine measure_mono_null (fun c hc => ?_) w532567
  simp only [Set.mem_ofPred_eq] at hc ⊢
  push Not at hc
  obtain ⟨v, w573381, w961853⟩ := hc
  rw [heval, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨v ∘ e.symm, fun h => w961853 (funext fun i => ?_), funext fun k => ?_⟩
  · simpa using congrFun h (e i)
  · simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Function.comp_apply,
      Function.uncurry_apply_pair, Pi.zero_apply]
    rw [Equiv.sum_comp e.symm (fun i => c k i * v i)]
    exact w573381 k


private lemma w217948 {m e : ℕ} {f : MvPolynomial (Fin (m + 1)) ℂ}
    (hf : f ≠ 0) (hfh : f.IsHomogeneous e) :
    volume {β : Fin m → ℂ | eval (Fin.snoc β 1 : Fin (m + 1) → ℂ) f = 0} = 0 := by
  set g : MvPolynomial (Fin m) ℂ :=
    aeval (Fin.snoc (fun j => X j) 1 : Fin (m + 1) → MvPolynomial (Fin m) ℂ) f
  have hg : ∀ β : Fin m → ℂ, eval β g = eval (Fin.snoc β 1 : Fin (m + 1) → ℂ) f := by
    intro β
    have w107972 : (fun j => eval β
        ((Fin.snoc (fun j => X j) 1 : Fin (m + 1) → MvPolynomial (Fin m) ℂ) j)) =
        (Fin.snoc β 1 : Fin (m + 1) → ℂ) := by
      funext j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp
      · simp
    rw [w584670, w107972]
  have hg0 : g ≠ 0 := by
    intro hg0
    apply hf
    have w636690 : (X (Fin.last m) * f : MvPolynomial (Fin (m + 1)) ℂ) = 0 := by
      apply MvPolynomial.funext
      intro y
      rw [map_mul, eval_X, map_zero]
      by_cases ht : y (Fin.last m) = 0
      · rw [ht, zero_mul]
      · have hy : y = y (Fin.last m) •
            (Fin.snoc (fun j => y (Fin.castSucc j) / y (Fin.last m)) 1 : Fin (m + 1) → ℂ) := by
          funext j
          refine Fin.lastCases ?_ (fun j => ?_) j
          · simp
          · simp only [Pi.smul_apply, Fin.snoc_castSucc, smul_eq_mul]
            field_simp
        have hy0 : eval y f = 0 := by
          rw [hy, w310208 hfh, ← hg, hg0, map_zero, mul_zero]
        rw [hy0, mul_zero]
    exact (mul_eq_zero.mp w636690).resolve_left (X_ne_zero _)
  have w181343 : {β : Fin m → ℂ | eval (Fin.snoc β 1 : Fin (m + 1) → ℂ) f = 0} =
      {β | eval β g = 0} := by
    ext β
    simp only [Set.mem_ofPred_eq, hg]
  rw [w181343]
  exact w168090 m g hg0

private lemma w216092 [Fintype ι] {C : Set (ι → ℂ)} (hC : IsClosed C)
    (hcone : ∀ v ∈ C, ∀ t : ℂ, t • v ∈ C) {m : ℕ}
    (w036682 : ∀ c : Fin (m + 1) → ι → ℂ, ∃ (e : ℕ) (f : MvPolynomial (Fin (m + 1)) ℂ), f ≠ 0 ∧
      f.IsHomogeneous e ∧ ∀ v ∈ C, eval (fun j => ∑ i, c j i * v i) f = 0)
    (hae : ∀ᵐ c : Fin (m + 1) → ι → ℂ, w098304 C c) :
    ∀ᵐ c : Fin m → ι → ℂ, w098304 C c := by
  set B := {c : Fin m → ι → ℂ | ¬ w098304 C c}
  have hBc : IsClosed B := w787305 hC hcone m
  let shift : (ι → ℂ) × (Fin m → ℂ) → Fin m → ι → ℂ := fun q j i => -(q.2 j * q.1 i)
  have hshift : Continuous shift := by
    refine continuous_pi fun j => continuous_pi fun i => ?_
    exact (((continuous_apply j).comp continuous_snd).mul
      ((continuous_apply i).comp continuous_fst)).neg
  set T : Set (((ι → ℂ) × (Fin m → ι → ℂ)) × (Fin m → ℂ)) :=
    {p | p.1.2 + shift (p.1.1, p.2) ∈ B}
  have w236722 : IsClosed T := hBc.preimage ((continuous_snd.comp continuous_fst).add
    (hshift.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)))
  set E := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ι → ℂ) (Fin.last m)
  have hE : MeasurePreserving E volume
      ((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ι → ℂ))) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ι → ℂ) (Fin.last m)
  have w047237 : ∀ᵐ x ∂((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ι → ℂ))),
      w098304 C (E.symm x) :=
    (MeasurePreserving.symm E hE).quasiMeasurePreserving.ae hae
  have w404670 : ((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ι → ℂ))).prod
      (volume : Measure (Fin m → ℂ)) T = 0 := by
    rw [Measure.measure_prod_null w236722.measurableSet]
    filter_upwards [w047237] with x hx
    obtain ⟨r, c'⟩ := x
    set w882787 := E.symm (r, c')
    have hlast : w882787 (Fin.last m) = r := by
      simp [w882787, E, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hcast : ∀ k, w882787 (Fin.castSucc k) = c' k := by
      intro k
      simp [w882787, E, MeasurableEquiv.piFinSuccAbove_symm_apply]
    obtain ⟨e, f, w029106, hfh, hfv⟩ := w036682 w882787
    refine measure_mono_null (fun β hβ => ?_) (w217948 w029106 hfh)
    simp only [Set.mem_preimage, T, B, Set.mem_ofPred_eq, w098304] at hβ
    push Not at hβ
    obtain ⟨v, w402475, w961853, w879684⟩ := hβ
    set s := ∑ i, r i * v i
    have hsum : ∀ j, ∑ i, c' j i * v i = β j * s := by
      intro j
      rw [← sub_eq_zero, ← w961853 j, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Pi.add_apply, shift]
      ring
    by_cases hs : s = 0
    · exfalso
      refine w879684 (hx v w402475 fun j => ?_)
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [hlast]; exact hs
      · rw [hcast, hsum, hs, mul_zero]
    · have hw := hcone v w402475 s⁻¹
      have himage :
          (fun j => ∑ i, w882787 j i * (s⁻¹ • v) i) = (Fin.snoc β 1 : Fin (m + 1) → ℂ) := by
        have w269974 : ∀ y : ι → ℂ, ∑ i, y i * (s⁻¹ • v) i = s⁻¹ * ∑ i, y i * v i := by
          intro y
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
        funext j
        refine Fin.lastCases ?_ (fun k => ?_) j
        · rw [w269974, hlast, Fin.snoc_last]
          exact inv_mul_cancel₀ hs
        · rw [w269974, hcast, hsum, Fin.snoc_castSucc]
          field_simp
      have := hfv _ hw
      rw [himage] at this
      exact this
  set T' : Set (((ι → ℂ) × (Fin m → ℂ)) × (Fin m → ι → ℂ)) := {q | q.2 + shift q.1 ∈ B}
  have w237152 : IsClosed T' := hBc.preimage (continuous_snd.add (hshift.comp continuous_fst))
  have hA : MeasurePreserving (MeasurableEquiv.prodAssoc :
      ((ι → ℂ) × (Fin m → ι → ℂ)) × (Fin m → ℂ) ≃ᵐ (ι → ℂ) × (Fin m → ι → ℂ) × (Fin m → ℂ))
      (((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ι → ℂ))).prod volume)
      ((volume : Measure (ι → ℂ)).prod ((volume : Measure (Fin m → ι → ℂ)).prod volume)) :=
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have hA' : MeasurePreserving (MeasurableEquiv.prodAssoc :
      ((ι → ℂ) × (Fin m → ℂ)) × (Fin m → ι → ℂ) ≃ᵐ (ι → ℂ) × (Fin m → ℂ) × (Fin m → ι → ℂ))
      (((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ℂ))).prod volume)
      ((volume : Measure (ι → ℂ)).prod ((volume : Measure (Fin m → ℂ)).prod volume)) :=
    ⟨MeasurableEquiv.prodAssoc.measurable, Measure.prodAssoc_prod⟩
  have hS : MeasurePreserving (Prod.map id Prod.swap :
      (ι → ℂ) × (Fin m → ι → ℂ) × (Fin m → ℂ) → (ι → ℂ) × (Fin m → ℂ) × (Fin m → ι → ℂ))
      ((volume : Measure (ι → ℂ)).prod ((volume : Measure (Fin m → ι → ℂ)).prod volume))
      ((volume : Measure (ι → ℂ)).prod ((volume : Measure (Fin m → ℂ)).prod volume)) :=
    (MeasurePreserving.id _).prod Measure.measurePreserving_swap
  have hφ := (MeasurePreserving.symm _ hA').comp (hS.comp hA)
  have hpre : (⇑MeasurableEquiv.prodAssoc.symm ∘ Prod.map id Prod.swap ∘ ⇑MeasurableEquiv.prodAssoc)
      ⁻¹' T' = T := by
    ext ⟨⟨r, c'⟩, β⟩
    rfl
  have w388132 : ((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ℂ))).prod
      (volume : Measure (Fin m → ι → ℂ)) T' = 0 := by
    rw [← hφ.measure_preimage w237152.measurableSet.nullMeasurableSet, hpre, w404670]
  have w114966 := Measure.measure_ae_null_of_prod_null w388132
  have hB0 : ∀ᵐ x ∂((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ℂ))),
      volume B = 0 := by
    filter_upwards [w114966] with x hx
    have hx' : volume ((fun c' => c' + shift x) ⁻¹' B) = 0 := hx
    rwa [measure_preimage_add_right] at hx'
  have w713276 : ((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ℂ))) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun μ : Measure ((ι → ℂ) × (Fin m → ℂ)) => μ Set.univ) h0
    simp only [Measure.coe_zero, Pi.zero_apply] at h1
    rw [← Set.univ_prod_univ, Measure.prod_prod] at h1
    exact mul_ne_zero (Measure.measure_univ_ne_zero.mpr (NeZero.ne _))
      (Measure.measure_univ_ne_zero.mpr (NeZero.ne _)) h1
  have : (ae ((volume : Measure (ι → ℂ)).prod (volume : Measure (Fin m → ℂ)))).NeBot :=
    ae_neBot.mpr w713276
  obtain ⟨_, hB⟩ := hB0.exists
  rw [ae_iff]
  exact hB

private lemma w281231 [Fintype ι] (C : Set (ι → ℂ)) :
    ∀ᵐ c : Fin (Fintype.card ι) → ι → ℂ, w098304 C c := by
  filter_upwards [w740535] with c hc v _ w573381 using hc v w573381

private lemma w884942 [Fintype ι] {P : Ideal (MvPolynomial ι ℂ)}
    {h : MvPolynomial ι ℂ} {d : ℕ} {𝒢 : w969611 ι d} (hP : P.IsPrime)
    (hpres : 𝒢.v381033 P h) : d ≤ Fintype.card ι := by
  by_contra hlt
  push Not at hlt
  set e := Fintype.equivFin ι
  refine w022460 hP (fun k => X (e.symm k)) (fun i => ?_) hlt
    (fun j => Ideal.Quotient.mk P (𝒢.coord j)) ?_
  · refine ⟨Polynomial.X - Polynomial.C (X (e i)), Polynomial.monic_X_sub_C _, fun x _ => ?_⟩
    simp [w588340]
  · rw [algebraicIndependent_iff]
    intro R hR
    by_contra w221876
    apply hpres.2.2.2.1 R w221876
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have w062960 := comp_aeval_apply (f := 𝒢.coord) (Ideal.Quotient.mkₐ ℂ P) R
    simp only [Ideal.Quotient.mkₐ_eq_mk] at w062960
    rw [w062960]
    exact hR

public theorem w321772 : w618827 := by
  intro ι _ P h d 𝒢 hP hpres
  have hC := w159256 P
  have hcone : ∀ v ∈ w361652 P, ∀ t : ℂ, t • v ∈ w361652 P :=
    fun v w573381 t => w077584 w573381 t
  have hdn := w884942 hP hpres
  have key : ∀ k, k ≤ Fintype.card ι - d →
      ∀ᵐ c : Fin (Fintype.card ι - k) → ι → ℂ, w098304 (w361652 P) c := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Nat.sub_zero]
      exact w281231 _
    | succ k ih =>
      intro hk
      have h1 : Fintype.card ι - k = (Fintype.card ι - (k + 1)) + 1 := by omega
      have h2 := ih (by omega)
      rw [h1] at h2
      exact w216092 hC hcone
        (fun c => w806659 hP hpres (by omega) c) h2
  have h3 := key (Fintype.card ι - d) le_rfl
  rw [show Fintype.card ι - (Fintype.card ι - d) = d by omega] at h3
  exact h3

end w439130.w611278
