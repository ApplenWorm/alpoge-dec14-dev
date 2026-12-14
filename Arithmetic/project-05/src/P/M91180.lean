import P.M43338
import P.M33800
import P.M62534
import P.M04365

noncomputable section
namespace w439130.D.v697191
open NumberField Polynomial

section Substitution
variable {K : Type} [Field K]

def w702063 (m j : K) : w387038 K →ₐ[K] w387038 K :=
  MvPolynomial.aeval ![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1]

@[simp] theorem w755025 (m j : K) :
    w702063 m j (MvPolynomial.X 0) =
      MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) := by
  simp [w702063]

@[simp] theorem w308712 (m j : K) :
    w702063 m j (MvPolynomial.X 1) = MvPolynomial.C m * MvPolynomial.X 1 := by
  simp [w702063]

@[simp] theorem w618988 (m j c : K) : w702063 m j (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [w702063]

def w407851 (m j : K) : w387038 K →ₐ[K] w387038 K :=
  MvPolynomial.aeval ![MvPolynomial.C m⁻¹ * (MvPolynomial.X 0 + MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m⁻¹ * MvPolynomial.X 1]

def w768383 {m : K} (hm : m ≠ 0) (j : K) : w387038 K ≃ₐ[K] w387038 K :=
  AlgEquiv.ofAlgHom (w702063 m j) (w407851 m j)
    (by
      have h : MvPolynomial.C m * MvPolynomial.C m⁻¹ = (1 : w387038 K) := by
        rw [← map_mul, mul_inv_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [w407851, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.zero_eta, Matrix.cons_val_zero, map_mul, map_add, w618988, w755025,
          w308712]
        linear_combination (MvPolynomial.X 0 : w387038 K) * h
      · simp only [w407851, AlgHom.coe_comp, Function.comp_apply, MvPolynomial.aeval_X,
          AlgHom.coe_id, id_eq]
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, w618988,
          w308712]
        linear_combination (MvPolynomial.X 1 : w387038 K) * h)
    (by
      have h : MvPolynomial.C m⁻¹ * MvPolynomial.C m = (1 : w387038 K) := by
        rw [← map_mul, inv_mul_cancel₀ hm, map_one]
      apply MvPolynomial.algHom_ext
      intro i
      fin_cases i
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.zero_eta, w755025, AlgHom.coe_id, id_eq]
        simp only [w407851, map_mul, map_sub, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_zero, Matrix.cons_val_one]
        linear_combination (MvPolynomial.X 0 : w387038 K) * h
      · simp only [AlgHom.coe_comp, Function.comp_apply, Fin.mk_one, w308712, AlgHom.coe_id, id_eq]
        simp only [w407851, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
          MvPolynomial.algebraMap_eq, Matrix.cons_val_one, Matrix.cons_val_zero]
        linear_combination (MvPolynomial.X 1 : w387038 K) * h)

theorem w507350 {m : K} (hm : m ≠ 0) (j : K) (p : w387038 K) :
    w768383 hm j p = w702063 m j p := rfl

theorem w272608 (m j : K) {p : w387038 K} {n : ℕ} (hp : p.IsHomogeneous n) :
    (w702063 m j p).IsHomogeneous n := by
  have h := hp.aeval (![MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1),
    MvPolynomial.C m * MvPolynomial.X 1] : Fin 2 → w387038 K) (n := 1) (by
      intro i
      fin_cases i
      · have e : MvPolynomial.C m * (MvPolynomial.X 0 - MvPolynomial.C j * MvPolynomial.X 1) =
            MvPolynomial.C m * MvPolynomial.X 0 + MvPolynomial.C (-(m * j)) * MvPolynomial.X (1 : Fin 2) := by
          simp only [map_neg, map_mul]; ring
        simp only [Fin.zero_eta, Matrix.cons_val_zero, e]
        exact (w812212 (MvPolynomial.isHomogeneous_X K 0) m).add
          (w812212 (MvPolynomial.isHomogeneous_X K 1) _)
      · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
        exact w812212 (MvPolynomial.isHomogeneous_X K 1) m)
  rw [one_mul] at h
  exact h

theorem w393570 (m j : K) (x z : K) (p : w387038 K) :
    MvPolynomial.eval ![x, z] (w702063 m j p) = MvPolynomial.eval ![m * (x - j * z), m * z] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, ih]
    fin_cases i <;> simp

theorem w765799 (m j : K) (p : w387038 K) :
    MvPolynomial.pderiv 0 (w702063 m j p) = MvPolynomial.C m * w702063 m j (MvPolynomial.pderiv 0 p) ∧
    MvPolynomial.pderiv 1 (w702063 m j p) = MvPolynomial.C m * w702063 m j (MvPolynomial.pderiv 1 p) -
      MvPolynomial.C (m * j) * w702063 m j (MvPolynomial.pderiv 0 p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    simp only [map_add, hp.1, hp.2, hq.1, hq.2]
    constructor <;> ring
  | mul_X p i ih =>
    obtain ⟨w251104, ih1⟩ := ih
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, w251104, ih1]
    fin_cases i
    · simp only [Fin.zero_eta, w755025, MvPolynomial.pderiv_X, map_sub, map_mul,
        Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_C, w618988]
      simp [Pi.single_apply]
      constructor <;> ring
    · simp only [Fin.mk_one, w308712, MvPolynomial.pderiv_X, map_mul, Derivation.leibniz,
        smul_eq_mul, MvPolynomial.pderiv_C, w618988]
      simp [Pi.single_apply]
      constructor <;> ring

end Substitution

section Transform
variable {K : Type} [Field K]

omit [Field K] in
theorem w119904 {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (μ x z : R) :
    MvPolynomial.eval ![μ * x, μ * z] p = μ ^ n * MvPolynomial.eval ![x, z] p := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have h := hp (MvPolynomial.mem_support_iff.1 he)
  rw [w754740] at h
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_pow]
  rw [← h, pow_add]
  ring

theorem w112984 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) (μ x z y : K) :
    G.eval₂ (MvPolynomial.eval ![μ * x, μ * z]) (μ ^ a * y) =
      μ ^ (a * N) * G.eval₂ (MvPolynomial.eval ![x, z]) y := by
  rw [eval₂_eq_sum_range, eval₂_eq_sum_range, hG.deg, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have w999028 : i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [w119904 (hG.hom i w999028), mul_pow, ← pow_mul]
  have e : a * N = a * (N - i) + a * i := by rw [← mul_add, Nat.sub_add_cancel w999028]
  rw [e, pow_add]
  ring

theorem w315522 (i : Fin 2) (G : (w387038 K)[X]) (n : ℕ) :
    (w269440 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [w269440, finset_sum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' G.support n]
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero]

theorem w654837 (G : (w387038 K)[X]) (α β m j : K) (lam : w387038 K) :
    w900527 (G.map (w702063 m j : w387038 K →+* w387038 K)) (m * (α + j * β)) (m * β)
             (MvPolynomial.C (m ^ 2) * w702063 m j lam) =
      C (MvPolynomial.C (m ^ 2)) * (w900527 G α β lam).map (w702063 m j : w387038 K →+* w387038 K) := by
  ext1 n
  simp only [w900527, coeff_add, coeff_C_mul, w315522, coeff_map, coeff_derivative, RingHom.coe_coe]
  rw [(w765799 m j (G.coeff n)).1, (w765799 m j (G.coeff n)).2]
  simp only [map_mul, map_add, map_pow, w618988, map_natCast, map_one]
  ring

omit [Field K] in
theorem w723359 {R : Type} [CommRing R] {G H : R[X]} {u : R} (hu : IsUnit u) (h : R) :
    h ∣ Algebra.norm R (AdjoinRoot.mk G (C u * H)) ↔ h ∣ Algebra.norm R (AdjoinRoot.mk G H) := by
  rw [map_mul, AdjoinRoot.mk_C, map_mul]
  exact ((hu.map (AdjoinRoot.of G)).map (Algebra.norm R)).dvd_mul_left

theorem w128048 (m j : K) (i : Fin 2) :
    (w702063 m j (MvPolynomial.X i)).IsHomogeneous 1 := by
  have h := w272608 m j (MvPolynomial.isHomogeneous_X K i)
  exact h

theorem w993714 (m j : K) (p : w387038 K) :
    (w702063 m j p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun e he => ?_)
  have hX : ∀ i : Fin 2, (w702063 m j (MvPolynomial.X i)).totalDegree ≤ 1 := fun i =>
    (w128048 m j i).totalDegree_le
  have hmono : w702063 m j (MvPolynomial.monomial e (p.coeff e)) =
      MvPolynomial.C (p.coeff e) * (w702063 m j (MvPolynomial.X 0) ^ e 0 *
        w702063 m j (MvPolynomial.X 1) ^ e 1) := by
    rw [MvPolynomial.monomial_eq, map_mul, w618988, Finsupp.prod_fintype _ _ (by simp),
      Fin.prod_univ_two, map_mul, map_pow, map_pow]
  rw [hmono]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  refine (add_le_add (MvPolynomial.totalDegree_pow _ _) (MvPolynomial.totalDegree_pow _ _)).trans ?_
  have hle := MvPolynomial.le_totalDegree he
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at hle
  calc e 0 * (w702063 m j (MvPolynomial.X 0)).totalDegree + e 1 * (w702063 m j (MvPolynomial.X 1)).totalDegree
      ≤ e 0 * 1 + e 1 * 1 := add_le_add (Nat.mul_le_mul_left _ (hX 0)) (Nat.mul_le_mul_left _ (hX 1))
    _ ≤ p.totalDegree := by omega

theorem w168467 {L : Type} [Field L] (φ : K →+* L) (m j : K) :
    (MvPolynomial.map φ).comp (w702063 m j : w387038 K →+* w387038 K) =
      (w702063 (φ m) (φ j) : w387038 L →+* w387038 L).comp (MvPolynomial.map φ) := by
  refine MvPolynomial.ringHom_ext (fun c => ?_) (fun i => ?_)
  · simp
  · fin_cases i <;> simp

end Transform

section Model
variable {K : Type} [Field K]

theorem w160341 {G : (w387038 K)[X]} (hG : G.Monic) (m j : K) :
    v163401 (G.map (w702063 m j : w387038 K →+* w387038 K)) (derivative (G.map (w702063 m j : w387038 K →+* w387038 K))) =
      w702063 m j (v163401 G (derivative G)) := by
  rw [derivative_map, v163401, v163401]
  exact (w662468 (w702063 m j : w387038 K →+* w387038 K) hG (derivative G)).symm

theorem w761238 {a N : ℕ} {G : (w387038 K)[X]} {α β : K} {lam : w387038 K} (hD : v999155 a N G α β lam)
    {m : K} (hm : m ≠ 0) (j : K) :
    v999155 a N (G.map (w702063 m j : w387038 K →+* w387038 K)) (m * (α + j * β)) (m * β)
      (MvPolynomial.C (m ^ 2) * w702063 m j lam) where
  a1 := hD.a1
  N2 := hD.N2
  form := ⟨hD.form.monic.map _, by rw [hD.form.monic.natDegree_map, hD.form.deg], fun i hi => by
    rw [coeff_map]
    exact w272608 m j (hD.form.hom i hi)⟩
  w605702 := w812212 (w272608 m j hD.w605702) _
  w403806 := by
    have hm' : algebraMap K (AlgebraicClosure K) m ≠ 0 := (_root_.map_ne_zero _).2 hm
    rw [Polynomial.map_map, w168467, ← Polynomial.map_map]
    exact (MulEquiv.irreducible_iff
      (Polynomial.mapEquiv (w768383 hm' (algebraMap K (AlgebraicClosure K) j)).toRingEquiv).toMulEquiv).2
      hD.w403806
  R := by
    intro h h1 h2
    have hu : IsUnit (MvPolynomial.C (m ^ 2) : w387038 K) :=
      (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hm)).map MvPolynomial.C
    rw [w160341 hD.form.monic] at h1
    rw [w654837, v163401, w723359 hu,
      ← w662468 (w702063 m j : w387038 K →+* w387038 K) hD.form.monic] at h2
    have w456038 : (w768383 hm j).symm h ∣ v163401 G (derivative G) := by
      have := map_dvd (w768383 hm j).symm h1
      rwa [← w507350 hm j, AlgEquiv.symm_apply_apply] at this
    have w475049 : (w768383 hm j).symm h ∣ v163401 G (w900527 G α β lam) := by
      have := map_dvd (w768383 hm j).symm h2
      rwa [RingHom.coe_coe, ← w507350 hm j, AlgEquiv.symm_apply_apply] at this
    have hlt := hD.R _ w456038 w475049
    have w795580 : h.totalDegree ≤ ((w768383 hm j).symm h).totalDegree := by
      have := w993714 m j ((w768383 hm j).symm h)
      rwa [← w507350 hm j, AlgEquiv.apply_symm_apply] at this
    omega

theorem w233419 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) (m j s t : K) (w268762 : 1 + j * t ≠ 0) :
    (G.map (w702063 m j : w387038 K →+* w387038 K)).eval₂ (MvPolynomial.eval ![1, t / (1 + j * t)])
        ((m / (1 + j * t)) ^ a * s) =
      (m / (1 + j * t)) ^ (a * N) * G.eval₂ (MvPolynomial.eval ![1, t]) s := by
  have w573381 : ![m * (1 - j * (t / (1 + j * t))), m * (t / (1 + j * t))] =
      ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      field_simp
      ring
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      field_simp
  have hf : (MvPolynomial.eval ![1, t / (1 + j * t)]).comp (w702063 m j : w387038 K →+* w387038 K) =
      MvPolynomial.eval ![m / (1 + j * t) * 1, m / (1 + j * t) * t] := by
    refine RingHom.ext fun c => ?_
    rw [RingHom.comp_apply, RingHom.coe_coe, w393570, w573381]
  rw [eval₂_map, hf, w112984 hG]

end Model

section w738162
variable {R : Type} [CommRing R]

theorem w301819 (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e => e 1 = k), p.coeff e := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finset_sum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, one_mul,
    Polynomial.algebraMap_eq, coeff_C_mul_X_pow]
  by_cases h : e 1 = k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem w042848 (p : MvPolynomial (Fin 2) R) (k : ℕ) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).coeff k =
      ∑ e ∈ p.support.filter (fun e => e 0 = k), p.coeff e := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', finset_sum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, mul_one,
    Polynomial.algebraMap_eq, coeff_C_mul_X_pow]
  by_cases h : e 0 = k
  · rw [if_pos h.symm, if_pos h]
  · rw [if_neg (Ne.symm h), if_neg h]

theorem w393080 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n)
    {e e' : Fin 2 →₀ ℕ} (he : e ∈ p.support) (w681963 : e' ∈ p.support) (i : Fin 2) (h : e i = e' i) : e = e' := by
  have h1 := hp (MvPolynomial.mem_support_iff.1 he)
  have h2 := hp (MvPolynomial.mem_support_iff.1 w681963)
  rw [w754740] at h1 h2
  ext l
  fin_cases i <;> fin_cases l <;> simp only [Fin.zero_eta, Fin.mk_one] at h ⊢ <;> omega

theorem w152062 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) {e : Fin 2 →₀ ℕ}
    (he : e ∈ p.support) (i : Fin 2) :
    ∑ e' ∈ p.support.filter (fun e' => e' i = e i), p.coeff e' = p.coeff e := by
  refine Finset.sum_eq_single_of_mem e (Finset.mem_filter.2 ⟨he, rfl⟩) fun b hb hbe => ?_
  rw [Finset.mem_filter] at hb
  exact absurd (w393080 hp hb.1 he i hb.2) hbe

theorem w314758 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) (k : ℕ) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = 0 ∨
      ∃ e, (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff k = p.coeff e := by
  rw [w301819]
  rcases (p.support.filter (fun e => e 1 = k)).eq_empty_or_nonempty with h | ⟨e, he⟩
  · left
    rw [h, Finset.sum_empty]
  · right
    rw [Finset.mem_filter] at he
    refine ⟨e, ?_⟩
    rw [← he.2]
    exact w152062 hp he.1 1

theorem w744057 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p).coeff n = p.coeff (Finsupp.single 1 n) := by
  rw [w301819, Finset.sum_eq_single (Finsupp.single 1 n)]
  · intro b hb w872332
    rw [Finset.mem_filter] at hb
    have hw := hp (MvPolynomial.mem_support_iff.1 hb.1)
    rw [w754740] at hw
    exact absurd (w724280 (by omega) hw) w872332
  · intro h
    by_contra h'
    exact h (Finset.mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 h', by simp⟩)

theorem w583992 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) (h0 : p ≠ 0) :
    MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p ≠ 0 := by
  obtain ⟨e, he⟩ := MvPolynomial.ne_zero_iff.1 h0
  intro hq
  have h := congrArg (fun q => q.coeff (e 0)) hq
  simp only [coeff_zero] at h
  rw [w042848, w152062 hp (MvPolynomial.mem_support_iff.2 he) 0] at h
  exact he h

theorem w496658 {p : MvPolynomial (Fin 2) R} {n : ℕ} (hp : p.IsHomogeneous n) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → R[X]) p).natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro k hk
  rw [w042848]
  refine Finset.sum_eq_zero fun e he => ?_
  rw [Finset.mem_filter] at he
  have hw := hp (MvPolynomial.mem_support_iff.1 he.1)
  rw [w754740] at hw
  omega

end w738162

section Discriminant
variable {K : Type} [Field K]

omit [Field K] in
theorem w351137 {R : Type} [CommRing R] {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (hp : p.IsHomogeneous n) (i : Fin 2) : (MvPolynomial.pderiv i p).IsHomogeneous (n - 1) := by
  intro e he
  rw [MvPolynomial.coeff_pderiv] at he
  have h2 := hp (left_ne_zero_of_mul he)
  rw [w754740] at h2 ⊢
  fin_cases i <;> simp at h2 <;> omega

omit [Field K] in
theorem w970786 {R : Type} [CommRing R] (G : (MvPolynomial (Fin 2) R)[X]) (i : ℕ) :
    (derivative G).coeff i = MvPolynomial.C ((i : R) + 1) * G.coeff (i + 1) := by
  rw [coeff_derivative, mul_comm]
  congr 1
  simp

omit [Field K] in
theorem w710145 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : w977590 a N G) (i : ℕ) : ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [w970786]
  by_cases hi : i + 1 ≤ N
  · have he : a * (N - 1) - a * i = 0 + a * (N - (i + 1)) := by
      rw [← mul_tsub, zero_add]
      congr 1
      omega
    rw [he]
    exact (MvPolynomial.isHomogeneous_C _ _).mul (hG.hom (i + 1) hi)
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]
    exact MvPolynomial.isHomogeneous_zero _ _ _

omit [Field K] in
theorem w916418 {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : w977590 a N G) (i : ℕ) (hi : N ≤ i) : (derivative G).coeff i = 0 := by
  rw [w970786, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), mul_zero]

theorem w042895.w794376 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) : w977590 a N G := ⟨hG.monic, hG.deg, hG.hom⟩

theorem w104230 (G : (w387038 K)[X]) (α β : K) (lam : w387038 K) (i : ℕ) :
    (w900527 G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (derivative G).coeff i := by
  simp only [w900527, coeff_add, coeff_C_mul, w315522]

theorem w776376 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) (α β : K) (lam : w387038 K) (i : ℕ)
    (hi : N ≤ i) : (w900527 G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | h
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h), map_zero]⟩
    · exact ⟨1, by rw [← h, ← hG.deg, coeff_natDegree, hG.monic.leadingCoeff, map_one]⟩
  rw [w104230, hc, w916418 (w042895.w794376 hG) i hi]
  simp

theorem w544641 {a N : ℕ} {G : (w387038 K)[X]} {α β : K} {lam : w387038 K} (hD : v999155 a N G α β lam)
    (i : ℕ) : ((w900527 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have ha := hD.a1
    have hc := hD.form.hom i hi.le
    have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - 1) = a * N - a := Nat.mul_sub_one a N
    have h3 : a * i + a ≤ a * N := by rw [← mul_add_one]; exact Nat.mul_le_mul_left a hi
    have h1 := w351137 hc 0
    have h2 := w351137 hc 1
    have w795580 : a * (N - i) - 1 = a * N - 1 - a * i := by omega
    rw [w795580] at h1 h2
    have h4 := hD.w605702.mul (w710145 (w042895.w794376 hD.form) i)
    have w237745 : a - 1 + (a * (N - 1) - a * i) = a * N - 1 - a * i := by omega
    rw [w237745] at h4
    rw [w104230]
    exact ((w812212 h1 α).add (w812212 h2 β)).add h4
  · rw [w776376 hD.form α β lam i (not_lt.1 hi)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem w560924 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) :
    (v163401 G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  w125007 hG (w710145 (w042895.w794376 hG)) (fun i hi => w916418 (w042895.w794376 hG) i
    (by
      by_contra h'
      push_neg at h'
      have : a * i ≤ a * (N - 1) := Nat.mul_le_mul_left a (by omega)
      omega))

theorem w253874 {a N : ℕ} {G : (w387038 K)[X]} {α β : K} {lam : w387038 K} (hD : v999155 a N G α β lam) :
    v163401 G (derivative G) ≠ 0 := by
  intro h0
  have ha := hD.a1
  have hN := hD.N2
  have hP : 0 < a * N := Nat.mul_pos (by omega) (by omega)
  have e1 : a * N * (N - 1) = a * N * N - a * N := Nat.mul_sub_one _ _
  have e2 : N * (a * N - 1) = N * (a * N) - N := Nat.mul_sub_one _ _
  have w694113 : N * (a * N) = a * N * N := mul_comm _ _
  have w033666 : N ≤ N * (a * N) := Nat.le_mul_of_pos_right N hP
  by_cases w120671 : v163401 G (w900527 G α β lam) = 0
  · have h := hD.R (MvPolynomial.X 0 ^ (a * N * N)) (by rw [h0]; exact dvd_zero _)
      (by rw [w120671]; exact dvd_zero _)
    rw [MvPolynomial.totalDegree_X_pow] at h
    omega
  · have hΦ := w125007 hD.form (w := a * N - 1) (w544641 hD)
      (fun i hi => w776376 hD.form α β lam i (by
        by_contra h'
        push_neg at h'
        have : a * i + a ≤ a * N := by rw [← mul_add_one]; exact Nat.mul_le_mul_left a h'
        omega))
    have h := hD.R _ (by rw [h0]; exact dvd_zero _) (dvd_refl _)
    rw [hΦ.totalDegree w120671] at h
    omega

end Discriminant

section Transfer

theorem w366945 {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {p : MvPolynomial (Fin 2) R} {n : ℕ}
    (h : (MvPolynomial.map f p).IsHomogeneous n) : p.IsHomogeneous n := by
  intro e he
  apply h
  rw [MvPolynomial.coeff_map]
  exact (map_ne_zero_iff f hf).2 he

theorem w032341 {R S : Type} [CommRing R] [CommRing S] [Nontrivial S] {f : R →+* S}
    (hf : Function.Injective f) {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (h : w977590 a N (G.map (MvPolynomial.map f))) : w977590 a N G where
  monic := by
    have hinj := MvPolynomial.map_injective (σ := Fin 2) f hf
    have h1 : (G.map (MvPolynomial.map f)).leadingCoeff = 1 := h.monic
    rw [leadingCoeff_map_of_injective hinj] at h1
    exact hinj (h1.trans (map_one _).symm)
  deg := by rw [← natDegree_map_eq_of_injective (MvPolynomial.map_injective (σ := Fin 2) f hf), h.deg]
  hom i hi := w366945 hf (by rw [← coeff_map]; exact h.hom i hi)

theorem w450815 {K : Type} [Field K] (p : MvPolynomial (Fin 2) K) (x : K) :
    (MvPolynomial.aeval (![X, 1] : Fin 2 → K[X]) p).eval x = MvPolynomial.eval ![x, 1] p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, eval_mul, ih, MvPolynomial.aeval_X, MvPolynomial.eval_X]
    fin_cases i <;> simp

theorem w313900 {R S : Type} [CommRing R] [CommRing S] [Algebra R S] (p : MvPolynomial (Fin 2) R)
    (x : S) : Polynomial.aeval x (MvPolynomial.aeval (![1, X] : Fin 2 → R[X]) p) =
      MvPolynomial.eval ![1, x] (MvPolynomial.map (algebraMap R S) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i ih =>
    simp only [map_mul, ih, MvPolynomial.aeval_X, MvPolynomial.map_X, MvPolynomial.eval_X]
    fin_cases i <;> simp

end Transfer

end w439130.D.v697191
