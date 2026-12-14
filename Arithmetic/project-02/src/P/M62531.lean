module
public import P.M19839
public import P.M10650

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module Polynomial

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  {R : v760493 k L w091031 w084172}
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra F k] [Algebra K L] [Algebra F L]
  [IsScalarTower F K L] [IsScalarTower F k L]

theorem w503340 {c : F} {u : L} (hc : R.v055553 (algebraMap F L c) ≤ 1) (hu : u ∈ R.W) :
    algebraMap F L c * u ∈ R.W ∧
      R.v711957 (algebraMap F L c * u) = R.w593247 (algebraMap F k c) • R.v711957 u := by
  have w673740 : algebraMap F L c ∈ R.W := w800039.mpr hc
  refine ⟨mul_mem w673740 hu, ?_⟩
  rw [w307955 w673740 hu, IsScalarTower.algebraMap_apply F k L, w976139, Algebra.smul_def]

omit [Algebra F L] [IsScalarTower F k L] in
private theorem w092710 : R.w593247 1 = 1 := by
  apply (algebraMap w091031 w084172).injective
  rw [← w976139, map_one, map_one, w434179]

omit [Algebra F L] [IsScalarTower F k L] in
private theorem w491733 : R.w593247 0 = 0 := by
  apply (algebraMap w091031 w084172).injective
  rw [← w976139, map_zero, map_zero, w466770]

theorem w469246 {κ Q : Type} [Fintype κ] [DecidableEq κ] [Fintype Q] {u : Q → L} (hu : R.w808210 u)
    {w858269 : L} (hB0 : R.v055553 w858269 = 1) {g : κ → L} {w : κ → Q → F}
    (hg : ∀ a, w858269 * g a = ∑ q, algebraMap F L (w a q) * u q)
    (w573381 : ∀ a q, R.v055553 (algebraMap F L (w a q)) ≤ 1) {J : κ → Q}
    (w513829 : ∀ a b, w a (J b) = if a = b then 1 else 0) : R.w808210 g := by
  have w541393 : w858269 ∈ R.W := w800039.mpr hB0.le
  have w011031 : w858269 ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hB0
    exact zero_ne_one hB0
  have w220495 : ∀ a q, algebraMap F L (w a q) * u q ∈ R.W := fun a q =>
    (w503340 (w573381 a q) (hu.mem q)).1
  have w270843 : ∀ a, w858269 * g a ∈ R.W := fun a => by
    rw [hg a]
    exact R.W.sum_mem fun q _ => w220495 a q
  have w198414 : ∀ a, g a ∈ R.W := fun a => by
    have := (w690201 (w270843 a) hB0).1
    rwa [mul_div_cancel_left₀ _ w011031] at this
  refine ⟨w198414, Fintype.linearIndependent_iff.mpr fun l hl b => ?_⟩
  have hres : ∀ a, R.v711957 (w858269 * g a) =
      ∑ q, R.w593247 (algebraMap F k (w a q)) • R.v711957 (u q) := fun a => by
    rw [hg a, w540089 fun q _ => w220495 a q]
    exact Finset.sum_congr rfl fun q _ => (w503340 (w573381 a q) (hu.mem q)).2
  have hsum : ∑ q, (∑ a, l a * R.w593247 (algebraMap F k (w a q))) • R.v711957 (u q) = 0 := by
    have h1 : ∑ a, l a • R.v711957 (w858269 * g a) = R.v711957 w858269 * ∑ a, l a • R.v711957 (g a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [w307955 w541393 (w198414 a), mul_smul_comm]
    rw [hl, mul_zero] at h1
    rw [← h1]
    simp_rw [hres, Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  have hc := Fintype.linearIndependent_iff.mp hu.linearIndependent _ hsum (J b)
  simp_rw [w513829] at hc
  rw [Finset.sum_eq_single b] at hc
  · simpa [w092710] using hc
  · intro a _ hab
    simp [hab, w491733]
  · simp

variable {ι : Type} [Fintype ι] {x : K} {y : ι → K}

omit [Fintype ι] in
theorem w012146.w765690 (h : R.w012146 (algebraMap K L x) fun j => algebraMap K L (y j)) {B : F[X]}
    (hB : B ≠ 0) : aeval x B ≠ 0 := by
  intro h0
  have ht : Transcendental k (algebraMap K L x) := w133170 h.w712338.transcendental
  have h1 : aeval (algebraMap K L x) (B.map (algebraMap F k)) = 0 := by
    rw [aeval_map_algebraMap, aeval_algebraMap_apply, h0, map_zero]
  exact (Polynomial.map_ne_zero hB) ((transcendental_iff_injective.mp ht) (h1.trans (map_zero _).symm))

theorem w616955 {p : F[X]} {N : ℕ} (hN : p.natDegree < N) :
    aeval x p = ∑ i : Fin N, p.coeff i • x ^ (i : ℕ) := by
  rw [aeval_eq_sum_range' hN, Finset.sum_range (fun i => p.coeff i • x ^ i)]

variable [Algebra.IsPushout F K k L]

theorem w012146.w387193 [w523590 k L]
    (h : R.w012146 (algebraMap K L x) fun j => algebraMap K L (y j)) {n : ℕ} (b : Fin n → K) :
    ∃ (B : F[X]) (c : Fin n → ι → F[X]), aeval x B ≠ 0 ∧ R.v055553 (algebraMap K L (aeval x B)) = 1 ∧
      ∀ a, aeval x B * b a = ∑ j, aeval x (c a j) * y j := by
  classical
  choose B c hB hc using fun a => h.v028541 F (b a)
  have hP : (∏ a, B a) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun a _ => hB a
  obtain ⟨d, hd⟩ := h.w159451 F (h.w765690 hP)
  have w579870 : d ≠ 0 := by
    rintro rfl
    rw [zero_smul, map_zero, map_zero] at hd
    exact zero_ne_one hd
  refine ⟨C d * ∏ a, B a, fun a j => C d * ((∏ a' ∈ Finset.univ.erase a, B a') * c a j),
    h.w765690 (mul_ne_zero (C_ne_zero.mpr w579870) hP), ?_, fun a => ?_⟩
  · rwa [map_mul, aeval_C, ← Algebra.smul_def]
  · simp only [map_mul, aeval_C]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a), map_mul, map_prod]
    have e1 : algebraMap F K d * (aeval x (B a) * ∏ a' ∈ Finset.univ.erase a, aeval x (B a')) * b a =
        algebraMap F K d * (∏ a' ∈ Finset.univ.erase a, aeval x (B a')) * (aeval x (B a) * b a) := by ring
    rw [e1, hc a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem w012146.w489723 [w523590 k L] {ι : Type} [Fintype ι] {x : K} {y : ι → K}
    (h : R.w012146 (algebraMap K L x) fun j => algebraMap K L (y j)) (E : Submodule F K) [FiniteDimensional F E] :
    ∃ e : Basis (Fin (finrank F E)) F E, R.w808210 fun a => algebraMap K L (e a) := by
  classical
  let b := Module.finBasis F E
  obtain ⟨B, c, hB0, w500740, hc⟩ := h.w387193 (F := F) fun a => (b a : K)
  let N := (Finset.univ.sup fun q : Fin (finrank F E) × ι => (c q.1 q.2).natDegree) + 1
  have hN : ∀ a j, (c a j).natDegree < N := fun a j =>
    Nat.lt_succ_of_le (Finset.le_sup (f := fun q : Fin (finrank F E) × ι => (c q.1 q.2).natDegree)
      (Finset.mem_univ (a, j)))
  let φ : E →ₗ[F] (Fin N × ι → F) := b.constr F fun a q => (c a q.2).coeff q.1
  have key : ∀ f : E, aeval x B * (f : K) = ∑ q : Fin N × ι, φ f q • (x ^ (q.1 : ℕ) * y q.2) := by
    have w428092 : (LinearMap.mulLeft F (aeval x B)).comp E.subtype =
        ∑ q : Fin N × ι, ((LinearMap.proj q : (Fin N × ι → F) →ₗ[F] F).comp φ).smulRight
          (x ^ (q.1 : ℕ) * y q.2) := by
      refine b.ext fun a => ?_
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Submodule.subtype_apply,
        LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply, φ,
        Basis.constr_basis]
      rw [hc a, Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [w616955 (hN a j), Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => smul_mul_assoc _ _ _
    intro f
    have := LinearMap.congr_fun w428092 f
    simpa using this
  have hinj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h0 := key f
    rw [hf] at h0
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, mul_eq_zero] at h0
    exact Subtype.ext (h0.resolve_left hB0)
  let ψ : E ≃ₗ[F] LinearMap.range φ := LinearEquiv.ofInjective φ hinj
  have hψ : ∀ z : LinearMap.range φ, φ (ψ.symm z) = z := fun z => by
    rw [← LinearEquiv.ofInjective_apply (h := hinj), LinearEquiv.apply_symm_apply]
  have hfin : finrank F (LinearMap.range φ) = finrank F E := ψ.finrank_eq.symm
  obtain ⟨e', J, w513829, w573381⟩ := w834728 (R.v055553.comap (algebraMap F L)) (LinearMap.range φ)
  let e : Basis (Fin (finrank F E)) F E := (e'.map ψ.symm).reindex (finCongr hfin)
  refine ⟨e, ?_⟩
  have hu : R.w808210 fun q : Fin N × ι => (algebraMap K L x) ^ (q.1 : ℕ) * algebraMap K L (y q.2) :=
    h.w988291.comp (e := fun q : Fin N × ι => ((q.1 : ℕ), q.2)) fun q q' hq => by
      simp only [Prod.mk.injEq] at hq
      exact Prod.ext (Fin.ext hq.1) hq.2
  have w118788 : R.w808210 fun a => algebraMap K L (ψ.symm (e' a)) := by
    refine w469246 hu w500740 (w := fun a => (e' a : Fin N × ι → F)) (fun a => ?_) (fun a q => w573381 a q)
      (J := J) (fun a b => w513829 a b)
    rw [← map_mul, key, ← hψ, map_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Algebra.smul_def, map_mul, map_mul, map_pow, ← IsScalarTower.algebraMap_apply]
  convert w118788.comp (finCongr hfin).symm.injective using 1
  funext a
  simp [e, Basis.reindex_apply, Basis.map_apply]

theorem w920838.w489723 [w523590 k L] [w523590 w091031 w084172] (h : R.w920838 K) (E : Submodule F K)
    [FiniteDimensional F E] :
    ∃ e : Basis (Fin (finrank F E)) F E, R.w808210 fun a => algebraMap K L (e a) := by
  obtain ⟨x, n, y, hy⟩ := h.w631965
  exact hy.w489723 E

theorem w595652.w069703 [w523590 k L] [w523590 w091031 w084172] {t : L} (h : R.w595652 t) (E : Submodule k L)
    [FiniteDimensional k E] :
    FiniteDimensional w091031 (R.w389292 E) ∧ finrank w091031 (R.w389292 E) = finrank k E := by
  obtain ⟨n, y, hy⟩ := h.w631965
  have hy' : R.w012146 (algebraMap L L t) fun j => algebraMap L L (y j) := by simpa using hy
  obtain ⟨e, he⟩ := w012146.w489723 (F := k) hy' E
  have w681963 : R.w808210 fun a => (e a : L) := by simpa using he
  have w477261 : Submodule.span k (Set.range fun a => (e a : L)) = E := by
    have hr : (Set.range fun a => (e a : L)) = E.subtype '' Set.range e := by
      rw [← Set.range_comp]
      rfl
    rw [hr, Submodule.span_image, e.span_eq, Submodule.map_top, Submodule.range_subtype]
  have hres : R.w389292 E = Submodule.span w091031 (Set.range fun a => R.v711957 (e a : L)) :=
    (congrArg R.w389292 w477261).symm.trans w681963.w995038
  refine ⟨?_, ?_⟩
  · rw [hres]
    exact FiniteDimensional.span_of_finite w091031 (Set.finite_range _)
  · rw [hres, finrank_span_eq_card w681963.linearIndependent, Fintype.card_fin]

theorem w595652.w135008 [w523590 k L] [w523590 w091031 w084172] {t : L} (h : R.w595652 t)
    {E : Submodule k L} [FiniteDimensional k E] {E' : Submodule w091031 w084172} [FiniteDimensional w091031 E']
    (hE : ∀ f ∈ E, R.v711957 f ∈ E') : finrank k E ≤ finrank w091031 E' := by
  rw [← (h.w069703 E).2]
  exact Submodule.finrank_mono (w192130.mpr hE)

theorem w595652.w265268 [w523590 k L] [w523590 w091031 w084172] {t : L} (h : R.w595652 t)
    {E : Submodule k L} [FiniteDimensional k E] {E' : Submodule w091031 w084172} [FiniteDimensional w091031 E']
    (hE : ∀ f ∈ E, R.v711957 f ∈ E') (hd : finrank w091031 E' ≤ finrank k E) : R.w389292 E = E' :=
  Submodule.eq_of_le_of_finrank_le (w192130.mpr hE) ((h.w069703 E).2 ▸ hd)

end v760493

end w439130.w250134
