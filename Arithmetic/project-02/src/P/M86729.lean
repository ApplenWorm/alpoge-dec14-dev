import P.M69287

noncomputable section

namespace w439130.w705092.w113691

open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
open w439130.w705092.Field w439130.w705092.w541206

namespace w039170

theorem v059528 {K K' : Type} [Field K] [Field K'] [Algebra K K'] {n : ℕ} {f : K} {w : K'}
    (hn : 0 < n) (h : v691215 n f w) : ∃ B : Basis (Fin n) K K', ∀ i, B i = w ^ (i : ℕ) := by
  have hint : IsIntegral K w := ⟨X ^ n - C f, monic_X_pow_sub_C f hn.ne', by simp [h.1]⟩
  let pb := (IntermediateField.adjoin.powerBasis hint).map
    ((IntermediateField.equivOfEq h.2.1).trans IntermediateField.topEquiv)
  have hgen : pb.gen = w := by simp [pb]
  have hdim : pb.dim = n := by rw [← pb.finrank, h.2.2]
  exact ⟨pb.basis.reindex (finCongr hdim), fun i => by simp [hgen]⟩

theorem w287730 {k K K' : Type} [Field k] [Field K] [Field K'] [Algebra k K]
    [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (x : K) :
    finrank k⟮algebraMap K K' x⟯ K' = finrank k⟮x⟯ K * finrank K K' := by
  have w428092 : (k⟮x⟯).map (IsScalarTower.toAlgHom k K K') = k⟮algebraMap K K' x⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]; rfl
  rw [Module.finrank_mul_finrank]
  exact (Algebra.finrank_eq_of_equiv_equiv
    (((k⟮x⟯).equivMap (IsScalarTower.toAlgHom k K K')).trans
      (IntermediateField.equivOfEq w428092)).toRingEquiv
    (RingEquiv.refl K') (by ext; rfl)).symm

theorem w635363 {R F F' : Type} [CommRing R] [Field F] [Field F'] [Algebra F F']
    (f : R) {n : ℕ} (σ : R →+* F) (z : F') (hz : z ^ n = algebraMap F F' (σ f))
    (p : R[X]) : aeval z (p.map σ) = aeval z ((p %ₘ (X ^ n - C f)).map σ) := by
  conv_lhs => rw [← modByMonic_add_div p (X ^ n - C f)]
  simp [Polynomial.map_add, Polynomial.map_mul, hz]

theorem w237206 {R F : Type} [CommRing R] [Nontrivial R] [Field F] (f : R)
    {n : ℕ} (hn : 0 < n) (σ : R →+* F) (p : R[X]) :
    ((p %ₘ (X ^ n - C f)).map σ).natDegree < n := by
  refine lt_of_le_of_lt natDegree_map_le ?_
  by_cases hr : p %ₘ (X ^ n - C f) = 0
  · simp [hr, hn]
  · rw [natDegree_lt_iff_degree_lt hr]
    simpa [degree_X_pow_sub_C hn] using degree_modByMonic_lt p (monic_X_pow_sub_C f hn.ne')

theorem w713373 {F F' : Type} [Field F] [Field F'] [Algebra F F'] {n : ℕ}
    (B : Basis (Fin n) F F') {z : F'} (hB : ∀ i, B i = z ^ (i : ℕ)) (P : F[X])
    (hP : P.natDegree < n) : aeval z P = ∑ i : Fin n, P.coeff i • B i := by
  rw [aeval_eq_sum_range' hP, ← Fin.sum_univ_eq_sum_range (fun i => P.coeff i • z ^ i)]
  simp [hB]

theorem w856780 {F F' : Type} [Field F] [Field F'] [Algebra F F'] {n : ℕ}
    (B : Basis (Fin n) F F') {z : F'} (hB : ∀ i, B i = z ^ (i : ℕ)) (P : F[X])
    (hP : P.natDegree < n) (i : Fin n) : B.repr (aeval z P) i = P.coeff i := by
  rw [w713373 B hB P hP, B.repr_sum_self]

section lattice

variable {K K' L L' : Type} [Field K] [Field K'] [Algebra K K'] [Field L] [Field L'] [Algebra L L']
  {n : ℕ} (V : ValuationSubring K) (B : Basis (Fin n) K K')

def v922057 : Set K' := {x | ∀ i, B.repr x i ∈ V}

theorem w810387 (hn : 0 < n) {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ)) (d : K) (i : Fin n) :
    B.repr (algebraMap K K' d) i = (C d).coeff i := by
  simpa using w856780 B hB (C d) (by simpa using hn) i

theorem w023436 (hn : 0 < n) {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ)) (d : K) :
    algebraMap K K' d ∈ v922057 V B ↔ d ∈ V := by
  constructor
  · intro h
    simpa [w810387 B hn hB] using h ⟨0, hn⟩
  · intro hd i
    rw [w810387 B hn hB, coeff_C]
    split_ifs
    exacts [hd, V.zero_mem]

theorem w293021 (f : V) (hn : 0 < n) {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hw : w ^ n = algebraMap K K' f) (p : V[X]) (i : Fin n) :
    B.repr (aeval w (p.map (algebraMap V K))) i = ((p %ₘ (X ^ n - C f)).coeff i : K) := by
  rw [w635363 f (algebraMap V K) w hw p,
    w856780 B hB _ (w237206 f hn _ p), coeff_map]
  rfl

theorem w059257 (f : V) (hn : 0 < n) {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hw : w ^ n = algebraMap K K' f) (p : V[X]) : aeval w (p.map (algebraMap V K)) ∈ v922057 V B :=
  fun i => by
    rw [w293021 V B f hn hB hw p i]
    exact SetLike.coe_mem _

theorem w260840 {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ)) {x : K'}
    (hx : x ∈ v922057 V B) : ∃ p : V[X], aeval w (p.map (algebraMap V K)) = x := by
  refine ⟨∑ i : Fin n, C (⟨B.repr x i, hx i⟩ : V) * X ^ (i : ℕ), ?_⟩
  conv_rhs => rw [← B.sum_repr x]
  simp [Polynomial.map_sum, hB, Algebra.smul_def]

theorem w388898 (f : V) (hn : 0 < n) {w : K'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hw : w ^ n = algebraMap K K' f) {x y : K'} (hx : x ∈ v922057 V B) (hy : y ∈ v922057 V B) :
    x * y ∈ v922057 V B := by
  obtain ⟨p, rfl⟩ := w260840 V B hB hx
  obtain ⟨q, rfl⟩ := w260840 V B hB hy
  rw [← map_mul, ← Polynomial.map_mul]
  exact w059257 V B f hn hB hw _

variable (ρ : V →+* L) (B' : Basis (Fin n) L L')

def reduce (x : K') (hx : x ∈ v922057 V B) : L' := ∑ i, ρ ⟨B.repr x i, hx i⟩ • B' i

theorem w649502 (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) (p : V[X]) {x : K'} (hx : x ∈ v922057 V B)
    (he : aeval w (p.map (algebraMap V K)) = x) : reduce V B ρ B' x hx = aeval w' (p.map ρ) := by
  subst he
  have hc : ∀ i, (⟨B.repr (aeval w (p.map (algebraMap V K))) i, hx i⟩ : V) =
      (p %ₘ (X ^ n - C f)).coeff i := fun i => Subtype.ext (w293021 V B f hn hB hw p i)
  simp only [reduce, hc]
  rw [w635363 f ρ w' hw' p,
    w713373 B' hB' _ (w237206 f hn ρ p)]
  simp [coeff_map]

theorem w524716 (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) {x y : K'} (hx : x ∈ v922057 V B)
    (hy : y ∈ v922057 V B) (hxy : x * y ∈ v922057 V B) :
    reduce V B ρ B' (x * y) hxy = reduce V B ρ B' x hx * reduce V B ρ B' y hy := by
  obtain ⟨p, hp⟩ := w260840 V B hB hx
  obtain ⟨q, hq⟩ := w260840 V B hB hy
  rw [w649502 V B ρ B' f hn hB hB' hw hw' p hx hp, w649502 V B ρ B' f hn hB hB' hw hw' q hy hq,
    w649502 V B ρ B' f hn hB hB' hw hw' (p * q) hxy (by simp [hp, hq])]
  simp

theorem w962499 (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) {x y : K'} (hx : x ∈ v922057 V B)
    (hy : y ∈ v922057 V B) (hxy : x + y ∈ v922057 V B) :
    reduce V B ρ B' (x + y) hxy = reduce V B ρ B' x hx + reduce V B ρ B' y hy := by
  obtain ⟨p, hp⟩ := w260840 V B hB hx
  obtain ⟨q, hq⟩ := w260840 V B hB hy
  rw [w649502 V B ρ B' f hn hB hB' hw hw' p hx hp, w649502 V B ρ B' f hn hB hB' hw hw' q hy hq,
    w649502 V B ρ B' f hn hB hB' hw hw' (p + q) hxy (by simp [hp, hq])]
  simp

theorem w547251 (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) (d : K) (hd : d ∈ V)
    (h : algebraMap K K' d ∈ v922057 V B) :
    reduce V B ρ B' (algebraMap K K' d) h = algebraMap L L' (ρ ⟨d, hd⟩) := by
  rw [w649502 V B ρ B' f hn hB hB' hw hw' (C ⟨d, hd⟩) h (by simp)]
  simp

theorem w749561 {u : K'} (hu : u ∈ v922057 V B) (i₀ : Fin n) (h1 : B.repr u i₀ = 1) :
    reduce V B ρ B' u hu ≠ 0 := by
  intro h0
  have h2 := congrArg (fun y => B'.repr y i₀) h0
  simp only [reduce, B'.repr_sum_self, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h2
  have h3 : (⟨B.repr u i₀, hu i₀⟩ : V) = 1 := Subtype.ext h1
  rw [h3, map_one] at h2
  exact one_ne_zero h2

theorem w212412 (hn : 0 < n) {x : K'} (hx : x ≠ 0) :
    ∃ c : K, c ≠ 0 ∧ ∃ (u : K') (hu : u ∈ v922057 V B), x = algebraMap K K' c * u ∧
      reduce V B ρ B' u hu ≠ 0 := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i => V.valuation (B.repr x i)) Finset.univ_nonempty
  have hc : B.repr x i₀ ≠ 0 := by
    intro hc0
    apply hx
    have hz : ∀ i, B.repr x i = 0 := fun i => by
      have h := hi₀ i (Finset.mem_univ _)
      rw [hc0, map_zero] at h
      exact (Valuation.zero_iff _).mp (le_antisymm h zero_le)
    rw [← B.sum_repr x]
    simp [hz]
  have w573381 : V.valuation (B.repr x i₀) ≠ 0 := by simpa using hc
  have w430188 : ∀ i, B.repr (algebraMap K K' (B.repr x i₀)⁻¹ * x) i =
      (B.repr x i₀)⁻¹ * B.repr x i := fun i => by
    rw [← Algebra.smul_def, map_smul]
    rfl
  have hmem : algebraMap K K' (B.repr x i₀)⁻¹ * x ∈ v922057 V B := fun i => by
    rw [w430188, ← V.valuation_le_one_iff, map_mul, map_inv₀]
    calc (V.valuation (B.repr x i₀))⁻¹ * V.valuation (B.repr x i)
        ≤ (V.valuation (B.repr x i₀))⁻¹ * V.valuation (B.repr x i₀) := by
          gcongr
          exact hi₀ i (Finset.mem_univ _)
      _ = 1 := inv_mul_cancel₀ w573381
  refine ⟨B.repr x i₀, hc, _, hmem, ?_, w749561 V B ρ B' hmem i₀ ?_⟩
  · rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hc, map_one, one_mul]
  · rw [w430188, inv_mul_cancel₀ hc]

theorem w490083 (hρ : Function.Surjective ρ) {d : K} (hd : d ∈ V)
    (h : ρ ⟨d, hd⟩ ≠ 0) : d⁻¹ ∈ V := by
  have hmax := RingHom.ker_isMaximal_of_surjective ρ hρ
  have hunit : IsUnit (⟨d, hd⟩ : V) := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.eq_maximalIdeal hmax]
    simpa [RingHom.mem_ker] using h
  obtain ⟨z, hz⟩ := hunit.exists_right_inv
  have w441784 : d * (z : K) = 1 := by simpa using congrArg Subtype.val hz
  rw [inv_eq_of_mul_eq_one_right w441784]
  exact z.2

theorem w953395 (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) (hρ : Function.Surjective ρ) {u : K'}
    (hu : u ∈ v922057 V B) (hr : reduce V B ρ B' u hu ≠ 0) : u⁻¹ ∈ v922057 V B := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    apply hr
    have h0 : ∀ h : (0 : K) ∈ V, (⟨0, h⟩ : V) = 0 := fun _ => rfl
    simp [reduce, h0]
  obtain ⟨c, hc, v, w573381, hinv, hrv⟩ := w212412 V B ρ B' hn (inv_ne_zero hu0)
  have huv : u * v = algebraMap K K' c⁻¹ := by
    have hc' : algebraMap K K' c ≠ 0 := by simpa using hc
    rw [map_inv₀]
    field_simp
    calc u * v * algebraMap K K' c = u * (algebraMap K K' c * v) := by ring
      _ = 1 := by rw [← hinv, mul_inv_cancel₀ hu0]
  have hmul := w388898 V B f hn hB hw hu w573381
  have w418967 : reduce V B ρ B' (u * v) hmul ≠ 0 := by
    rw [w524716 V B ρ B' f hn hB hB' hw hw' hu w573381 hmul]
    exact mul_ne_zero hr hrv
  have hd : c⁻¹ ∈ V := (w023436 V B hn hB _).1 (huv ▸ hmul)
  have w093242 : c ∈ V := by
    have h := w490083 V ρ hρ hd ?_
    · simpa using h
    · intro h0
      apply w418967
      have e : reduce V B ρ B' (u * v) hmul = reduce V B ρ B' (algebraMap K K' c⁻¹)
          ((w023436 V B hn hB _).2 hd) := by
        congr 1
      rw [e, w547251 V B ρ B' f hn hB hB' hw hw' _ hd, h0, map_zero]
  rw [hinv]
  exact w388898 V B f hn hB hw ((w023436 V B hn hB c).2 w093242) w573381

theorem w799388 (f : V) (hn : 0 < n) {w : K'} {w' : L'}
    (hB : ∀ i, B i = w ^ (i : ℕ)) (hB' : ∀ i, B' i = w' ^ (i : ℕ))
    (hw : w ^ n = algebraMap K K' f) (hw' : w' ^ n = algebraMap L L' (ρ f))
    (hρ : Function.Surjective ρ) (x : K') : x ∈ v922057 V B ∨ x⁻¹ ∈ v922057 V B := by
  by_cases hx : x = 0
  · left
    intro i
    simp [hx]
  obtain ⟨c, hc, u, hu, rfl, hr⟩ := w212412 V B ρ B' hn hx
  rcases V.mem_or_inv_mem c with h | h
  · exact Or.inl (w388898 V B f hn hB hw ((w023436 V B hn hB c).2 h) hu)
  · right
    rw [mul_inv, ← map_inv₀]
    exact w388898 V B f hn hB hw ((w023436 V B hn hB _).2 h)
      (w953395 V B ρ B' f hn hB hB' hw hw' hρ hu hr)

theorem w591394 (hρ : Function.Surjective ρ) (y : L') :
    ∃ (x : K') (hx : x ∈ v922057 V B), reduce V B ρ B' x hx = y := by
  choose a ha using fun i => hρ (B'.repr y i)
  refine ⟨∑ i, (a i : K) • B i, fun i => ?_, ?_⟩
  · rw [B.repr_sum_self]
    exact (a i).2
  · have h : ∀ i (h : B.repr (∑ j, (a j : K) • B j) i ∈ V),
        (⟨B.repr (∑ j, (a j : K) • B j) i, h⟩ : V) = a i :=
      fun i h => Subtype.ext (by
        show B.repr (∑ j, (a j : K) • B j) i = a i
        rw [B.repr_sum_self])
    simp only [reduce, h, ha]
    exact B'.sum_repr y

def w122141 (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) (hρ : Function.Surjective ρ) : ValuationSubring K' where
  carrier := v922057 V B
  mul_mem' hx hy := w388898 V B f hn hB hw hx hy
  one_mem' := by
    rw [← map_one (algebraMap K K')]
    exact (w023436 V B hn hB 1).2 (one_mem V)
  add_mem' hx hy i := by simpa using add_mem (hx i) (hy i)
  zero_mem' i := by simp
  neg_mem' hx i := by simpa using neg_mem (hx i)
  mem_or_inv_mem' := w799388 V B ρ B' f hn hB hB' hw hw' hρ

def w577498 (f : V) (hn : 0 < n) {w : K'} {w' : L'} (hB : ∀ i, B i = w ^ (i : ℕ))
    (hB' : ∀ i, B' i = w' ^ (i : ℕ)) (hw : w ^ n = algebraMap K K' f)
    (hw' : w' ^ n = algebraMap L L' (ρ f)) (hρ : Function.Surjective ρ) :
    w122141 V B ρ B' f hn hB hB' hw hw' hρ →+* L' where
  toFun x := reduce V B ρ B' x.1 x.2
  map_one' := by
    exact (w649502 V B ρ B' f hn hB hB' hw hw' 1 _ (by simp)).trans (by simp)
  map_mul' x y := w524716 V B ρ B' f hn hB hB' hw hw' x.2 y.2 (x * y).2
  map_zero' := by
    exact (w649502 V B ρ B' f hn hB hB' hw hw' 0 _ (by simp)).trans (by simp)
  map_add' x y := w962499 V B ρ B' f hn hB hB' hw hw' x.2 y.2 (x + y).2

end lattice

end w039170

theorem w039170 : w963565 := by
  intro k K K' _ _ _ _ _ _ _ κ L L' _ _ _ _ _ _ _ v V ρ φ f g n w w' hn w418967 hw hw' hgen
  obtain ⟨B, hB⟩ := w039170.v059528 hn hw
  obtain ⟨B', hB'⟩ := w039170.v059528 hn hw'
  obtain ⟨w573381, hρ, hconst, hφ, hfin⟩ := w418967
  let V' := w039170.w122141 V B ρ B' f hn hB hB' hw.1 hw'.1 hρ
  let ρ' := w039170.w577498 V B ρ B' f hn hB hB' hw.1 hw'.1 hρ
  have hmem : ∀ d : K, algebraMap K K' d ∈ V' ↔ d ∈ V :=
    w039170.w023436 V B hn hB
  have w418967 : ∀ (d : K) (hd : d ∈ V),
      ρ' ⟨algebraMap K K' d, (hmem d).2 hd⟩ = algebraMap L L' (ρ ⟨d, hd⟩) :=
    fun d hd => w039170.w547251 V B ρ B' f hn hB hB' hw.1 hw'.1 d hd _
  refine ⟨V', κ, L', inferInstance, inferInstance, inferInstance, ρ',
    ⟨algebraMap K K' φ.1, (hmem _).2 φ.2⟩, ?_, ?_, ?_, hgen, ?_, ?_⟩
  · intro a
    rw [IsScalarTower.algebraMap_apply k K K', hmem, w573381]
  · intro y
    obtain ⟨x, hx, hxy⟩ := w039170.w591394 V B ρ B' hρ y
    exact ⟨⟨x, hx⟩, hxy⟩
  · ext y
    simp only [SetLike.mem_coe, RingHom.mem_range]
    constructor
    · rintro ⟨x, ⟨a, ha⟩, rfl⟩
      have hd : algebraMap k K a ∈ V := by
        rw [← hmem, ← IsScalarTower.algebraMap_apply, ha]
        exact x.2
      have hx : x = ⟨algebraMap K K' (algebraMap k K a), (hmem _).2 hd⟩ :=
        Subtype.ext (by
          show x.1 = algebraMap K K' (algebraMap k K a)
          rw [← ha]
          exact IsScalarTower.algebraMap_apply k K K' a)
      have hS : ρ ⟨_, hd⟩ ∈ ρ '' {f | f.1 ∈ (algebraMap k K).range} := ⟨⟨_, hd⟩, ⟨a, rfl⟩, rfl⟩
      rw [hconst] at hS
      obtain ⟨c, hc⟩ := hS
      refine ⟨c, ?_⟩
      rw [hx, w418967 _ hd, ← hc, ← IsScalarTower.algebraMap_apply]
    · rintro ⟨c, rfl⟩
      have hS : algebraMap κ L c ∈ ρ '' {f | f.1 ∈ (algebraMap k K).range} := by
        rw [hconst]
        exact ⟨c, rfl⟩
      obtain ⟨z, ⟨a, ha⟩, hz⟩ := hS
      refine ⟨⟨algebraMap K K' z.1, (hmem _).2 z.2⟩, ⟨a, ?_⟩, ?_⟩
      · rw [IsScalarTower.algebraMap_apply k K K', ha]
      · have hz' : ρ ⟨z.1, z.2⟩ = algebraMap κ L c := hz
        rw [w418967 z.1 z.2, hz', ← IsScalarTower.algebraMap_apply]
  · rintro ⟨c, hc⟩
    apply hφ
    refine ⟨c, (algebraMap L L').injective ?_⟩
    rw [← IsScalarTower.algebraMap_apply, hc]
    exact w418967 φ.1 φ.2
  · have hφ' : ρ' ⟨algebraMap K K' φ.1, (hmem _).2 φ.2⟩ = algebraMap L L' (ρ φ) := w418967 φ.1 φ.2
    rw [hφ', w039170.w287730, w039170.w287730,
      hfin, hw.2.2, hw'.2.2]

end w439130.w705092.w113691
