module
public import Mathlib.Analysis.Polynomial.MahlerMeasure
public import Mathlib.NumberTheory.MahlerMeasure
public import P.M51105

@[expose] public section

noncomputable section
namespace w387988.w430892.w990336
open MvPolynomial w439130.V.w618655

theorem w039945 {B : ℕ} : ∀ {s : ℕ} (f : Fin s → ℕ), (∀ j, f j < B) → ∑ j, f j * B ^ (j : ℕ) < B ^ s
  | 0, f, _ => by simp
  | s + 1, f, hf => by
    rw [Fin.sum_univ_succ]
    have ih := w039945 (fun j : Fin s => f j.succ) fun j => hf j.succ
    have htail : ∑ j : Fin s, f j.succ * B ^ ((j.succ : Fin (s + 1)) : ℕ) =
        B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [htail, Fin.val_zero, pow_zero, mul_one]
    calc f 0 + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) < B + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) :=
          Nat.add_lt_add_right (hf 0) _
      _ = B * (∑ j : Fin s, f j.succ * B ^ (j : ℕ) + 1) := by ring
      _ ≤ B * B ^ s := Nat.mul_le_mul_left _ ih
      _ = B ^ (s + 1) := by ring

theorem w999208 {B : ℕ} (hB : 0 < B) : ∀ {s : ℕ} (f f' : Fin s → ℕ), (∀ j, f j < B) → (∀ j, f' j < B) →
    ∑ j, f j * B ^ (j : ℕ) = ∑ j, f' j * B ^ (j : ℕ) → f = f'
  | 0, f, f', _, _, _ => funext fun j => j.elim0
  | s + 1, f, f', hf, hf', h => by
    have htail : ∀ f : Fin (s + 1) → ℕ, ∑ j, f j * B ^ (j : ℕ) = f 0 + B * ∑ j : Fin s, f j.succ * B ^ (j : ℕ) :=
      fun f => by
        rw [Fin.sum_univ_succ, Fin.val_zero, pow_zero, mul_one, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by rw [Fin.val_succ, pow_succ]; ring
    rw [htail f, htail f'] at h
    have h0 : f 0 = f' 0 := by
      have := congrArg (· % B) h
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hf' 0)] using this
    rw [h0] at h
    have w220781 := w999208 hB (fun j : Fin s => f j.succ) (fun j : Fin s => f' j.succ) (fun j => hf j.succ)
      (fun j => hf' j.succ) (Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel h))
    funext j
    exact Fin.cases h0 (fun j => congrFun w220781 j) j

variable {σ : Type} [Fintype σ]

def w942078 (B : ℕ) (m : σ →₀ ℕ) : ℕ := ∑ i, m i * B ^ (Fintype.equivFin σ i : ℕ)

def v021698 (A : Type) [CommRing A] (B : ℕ) : MvPolynomial σ A →ₐ[A] Polynomial A :=
  aeval fun i => Polynomial.X ^ B ^ (Fintype.equivFin σ i : ℕ)

theorem w303153 {A : Type} [CommRing A] (B : ℕ) (m : σ →₀ ℕ) (a : A) :
    v021698 A B (monomial m a) = Polynomial.C a * Polynomial.X ^ w942078 B m := by
  rw [v021698, aeval_monomial, Finsupp.prod_fintype _ _ fun i => pow_zero _, w942078]
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum, Polynomial.algebraMap_eq]
  congr 2
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem w982245 (B : ℕ) (m : σ →₀ ℕ) :
    w942078 B m = ∑ j, m ((Fintype.equivFin σ).symm j) * B ^ (j : ℕ) :=
  Fintype.sum_equiv (Fintype.equivFin σ) _ _ fun i => by simp

theorem w467266 {B : ℕ} (hB : 0 < B) {m m' : σ →₀ ℕ} (hm : ∀ i, m i < B) (hm' : ∀ i, m' i < B)
    (h : w942078 B m = w942078 B m') : m = m' := by
  rw [w982245, w982245] at h
  have := w999208 hB _ _ (fun j => hm _) (fun j => hm' _) h
  ext i
  simpa using congrFun this (Fintype.equivFin σ i)

theorem w349607 {B : ℕ} {m : σ →₀ ℕ} (hm : ∀ i, m i < B) : w942078 B m < B ^ Fintype.card σ := by
  rw [w982245]
  exact w039945 _ fun j => hm _

theorem w264566 {A : Type} [CommRing A] {B : ℕ} (hB : 0 < B) (p : MvPolynomial σ A)
    (hp : ∀ m ∈ p.support, ∀ i, m i < B) {m0 : σ →₀ ℕ} (hm0 : ∀ i, m0 i < B) :
    (v021698 A B p).coeff (w942078 B m0) = p.coeff m0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [w303153, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single m0]
  · simp
  · intro m hm w713276
    exact if_neg fun h => w713276 (w467266 hB hm0 (hp m hm) h).symm
  · intro h
    simp [notMem_support_iff.mp h]

theorem w464744 {A : Type} [CommRing A] (B : ℕ) (p : MvPolynomial σ A) {n : ℕ}
    (hn : ∀ m ∈ p.support, w942078 B m ≠ n) : (v021698 A B p).coeff n = 0 := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  simp only [w303153, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow]
  exact Finset.sum_eq_zero fun m hm => if_neg fun h => hn m hm h.symm

theorem w732218 {A : Type} [CommRing A] (B : ℕ) (R : MvPolynomial σ ℤ) :
    v021698 A B (R.map (Int.castRingHom A)) = (v021698 ℤ B R).map (Int.castRingHom A) := by
  induction R using MvPolynomial.induction_on with
  | C a => simp [v021698]
  | add p q hp hq => simp only [map_add, hp, hq, Polynomial.map_add]
  | mul_X p i hp =>
    simp only [map_mul, hp, MvPolynomial.map_X, Polynomial.map_mul]
    simp [v021698]

theorem w254951 {b : ℕ} {R : MvPolynomial σ ℤ} (hR : v992012 b R)
    (w221876 : R ≠ 0) {P : MvPolynomial σ ℚ} (hP : P ∣ R.map (Int.castRingHom ℚ)) :
    ∃ (P' : MvPolynomial σ ℤ) (c : ℚ), c ≠ 0 ∧ P'.map (Int.castRingHom ℚ) = C c * P ∧
      v992012 ((b + 2) ^ (Fintype.card σ + 2)) P' := by
  classical
  set s := Fintype.card σ with hs
  set B := b + 1 with w332491
  have hB : 0 < B := Nat.succ_pos b
  have w513716 : R.map (Int.castRingHom ℚ) ≠ 0 := fun h =>
    w221876 (map_injective _ (RingHom.injective_int (Int.castRingHom ℚ)) (by simpa using h))
  obtain ⟨Q, hQ⟩ := hP
  have hP0 : P ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hQ
    exact w513716 hQ
  have w307765 : Q ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hQ
    exact w513716 hQ
  have hPdeg : P.totalDegree ≤ b := by
    have h1 := totalDegree_mul_of_isDomain hP0 w307765
    rw [← hQ] at h1
    have h2 : (R.map (Int.castRingHom ℚ)).totalDegree ≤ b := (Finset.sup_mono (support_map_subset _ _)).trans hR.1
    omega
  have w729346 : ∀ m ∈ P.support, ∀ i, m i < B := fun m hm i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree P i).trans hPdeg))
  have w939668 : ∀ m ∈ R.support, ∀ i, m i < B := fun m hm i =>
    Nat.lt_succ_of_le ((monomial_le_degreeOf i hm).trans ((degreeOf_le_totalDegree R i).trans hR.1))
  set w060933 := v021698 ℚ B P with w857107
  set w324805 := v021698 ℤ B R with w459738
  have w369031 : w060933 ∣ w324805.map (Int.castRingHom ℚ) := by
    rw [w459738, ← w732218, hQ, map_mul]
    exact dvd_mul_right _ _
  have w713276 : ∀ {A : Type} [CommRing A] (p : MvPolynomial σ A), p ≠ 0 → (∀ m ∈ p.support, ∀ i, m i < B) →
      v021698 A B p ≠ 0 := fun p hp w437664 h => by
    obtain ⟨m, hm⟩ : p.support.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt support_eq_empty.mp hp)
    have hc := w264566 hB p w437664 (w437664 m hm)
    rw [h, Polynomial.coeff_zero] at hc
    exact mem_support_iff.mp hm hc.symm
  have w823961 : w060933 ≠ 0 := w713276 P hP0 w729346
  have w534184 : w324805 ≠ 0 := w713276 R w221876 w939668
  obtain ⟨β, w374835, hβ⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) w060933
  set q0 := IsLocalization.integerNormalization (nonZeroDivisors ℤ) w060933 with w746075
  have w814361 : (β : ℤ) ≠ 0 := nonZeroDivisors.ne_zero w374835
  have w869241 : q0 ≠ 0 := fun h => by
    rw [h, Polynomial.map_zero] at hβ
    exact w823961 ((smul_eq_zero.mp hβ.symm).resolve_left w814361)
  set q := q0.primPart with w072005
  have w510916 : q.IsPrimitive := Polynomial.isPrimitive_primPart q0
  have hcont : q0.content ≠ 0 := mt Polynomial.content_eq_zero_iff.mp w869241
  have w656133 : q0 = Polynomial.C q0.content * q := Polynomial.eq_C_content_mul_primPart q0
  set lam : ℚ := (β : ℚ) / (q0.content : ℚ) with w821520
  have w102328 : (q0.content : ℚ) ≠ 0 := by exact_mod_cast hcont
  have w605702 : lam ≠ 0 := div_ne_zero (by exact_mod_cast w814361) w102328
  have w686118 : ∀ k, (q.coeff k : ℚ) = lam * w060933.coeff k := fun k => by
    have h2 := congrArg (fun p => Polynomial.coeff p k) hβ
    simp only [Polynomial.coeff_map, Polynomial.coeff_smul] at h2
    rw [w656133, Polynomial.coeff_C_mul, algebraMap_int_eq, eq_intCast, Int.cast_mul, zsmul_eq_mul] at h2
    rw [w821520, div_mul_eq_mul_div, eq_div_iff w102328]
    linear_combination h2
  have w157193 : q.map (Int.castRingHom ℚ) = Polynomial.C lam * w060933 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul, eq_intCast, w686118]
  have w032953 : q.map (Int.castRingHom ℚ) ∣ w324805.map (Int.castRingHom ℚ) := by
    rw [w157193]
    exact (Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr w605702)).mul_left_dvd.mpr w369031
  obtain ⟨S, hS⟩ := (Polynomial.IsPrimitive.Int.dvd_iff_map_cast_dvd_map_cast q w324805 w510916).mpr w032953
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact w534184 hS
  set D := q.natDegree with hD
  have w862861 : D < B ^ s := by
    have h1 : D ≤ w324805.natDegree := Polynomial.natDegree_le_of_dvd ⟨S, hS⟩ w534184
    have h2 : w324805.natDegree < B ^ s := by
      by_contra! w112245
      apply Polynomial.leadingCoeff_ne_zero.mpr w534184
      refine w464744 B R fun m hm heq => ?_
      have := w349607 (w939668 m hm)
      rw [← hs] at this
      omega
    omega
  set w145145 : Polynomial ℂ := w324805.map (Int.castRingHom ℂ) with w906346
  have w895164 : w145145.support ⊆ R.support.image (w942078 B) := fun n hn => by
    by_contra hni
    apply Polynomial.mem_support_iff.mp hn
    rw [w906346, Polynomial.coeff_map, w464744 B R fun m hm heq => hni (Finset.mem_image.mpr ⟨m, hm, heq⟩),
      map_zero]
  have w744013 : (∑ m ∈ R.support, |(R.coeff m : ℝ)|) ≤ 2 ^ b := by
    have := hR.2
    have hcast : ((∑ m ∈ R.support, (R.coeff m).natAbs : ℕ) : ℝ) ≤ 2 ^ b := by exact_mod_cast this
    simpa [Nat.cast_sum, Nat.cast_natAbs] using hcast
  have hM : w145145.mahlerMeasure ≤ 2 ^ b := by
    refine (Polynomial.mahlerMeasure_le_sum_norm_coeff w145145).trans ?_
    rw [Polynomial.sum_def]
    refine (Finset.sum_le_sum_of_subset_of_nonneg w895164 fun _ _ _ => norm_nonneg _).trans ?_
    rw [Finset.sum_image fun m hm m' hm' h => w467266 hB (w939668 m hm) (w939668 m' hm') h]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun m hm => ?_)) w744013
    rw [w906346, Polynomial.coeff_map, w459738, w264566 hB R w939668 (w939668 m hm), eq_intCast, Complex.norm_intCast]
  have w789946 : (∑ k ∈ Finset.range (D + 1), |(q.coeff k : ℝ)|) ≤ 2 ^ D * 2 ^ b := by
    calc (∑ k ∈ Finset.range (D + 1), |(q.coeff k : ℝ)|) ≤ ∑ k ∈ Finset.range (D + 1), (D.choose k : ℝ) * 2 ^ b :=
          Finset.sum_le_sum fun k _ => by
            have h := Polynomial.norm_coeff_le_choose_mul_mahlerMeasure_of_one_le_mahlerMeasure k
              (q.map (Int.castRingHom ℂ)) (S.map (Int.castRingHom ℂ)) (Polynomial.one_le_mahlerMeasure_of_ne_zero hS0)
            rw [← Polynomial.map_mul, ← hS, ← w906346,
              Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _), Polynomial.coeff_map, eq_intCast,
              Complex.norm_intCast] at h
            exact h.trans (mul_le_mul_of_nonneg_left hM (by positivity))
      _ = 2 ^ D * 2 ^ b := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose D
  obtain ⟨P', w073430⟩ : ∃ P' : MvPolynomial σ ℤ, P' = ∑ m ∈ P.support, monomial m (q.coeff (w942078 B m)) :=
    ⟨_, rfl⟩
  have w702787 : ∀ m, P'.coeff m = if m ∈ P.support then q.coeff (w942078 B m) else 0 := fun m => by
    simp only [w073430, coeff_sum, coeff_monomial]
    exact Finset.sum_ite_eq' _ _ _
  have w919537 : P'.support ⊆ P.support := fun m hm => by
    by_contra h
    exact mem_support_iff.mp hm (by rw [w702787, if_neg h])
  refine ⟨P', lam, w605702, ?_, ⟨?_, ?_⟩⟩
  · ext m
    rw [coeff_map, w702787, coeff_C_mul]
    split_ifs with hm
    · rw [eq_intCast, w686118, w857107, w264566 hB P w729346 (w729346 m hm)]
    · rw [map_zero, notMem_support_iff.mp hm, mul_zero]
  · refine (Finset.sup_mono w919537).trans (hPdeg.trans ?_)
    exact (Nat.le_add_right b 2).trans (Nat.le_self_pow (by omega) _)
  ·
    have hinj : Set.InjOn (w942078 B) P'.support := fun m hm m' hm' h =>
      w467266 hB (w729346 m (w919537 hm)) (w729346 m' (w919537 hm')) h
    have w102701 : P'.support.image (w942078 B) ⊆ Finset.range (D + 1) := fun k hk => by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hk
      have hc : q.coeff (w942078 B m) ≠ 0 := by
        have := mem_support_iff.mp hm
        rwa [w702787, if_pos (w919537 hm)] at this
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_ne_zero hc))
    have w083233 : ∑ m ∈ P'.support, (P'.coeff m).natAbs ≤ ∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs := by
      calc ∑ m ∈ P'.support, (P'.coeff m).natAbs = ∑ m ∈ P'.support, (q.coeff (w942078 B m)).natAbs :=
            Finset.sum_congr rfl fun m hm => by rw [w702787, if_pos (w919537 hm)]
        _ = ∑ k ∈ P'.support.image (w942078 B), (q.coeff k).natAbs := (Finset.sum_image (f := fun k => (q.coeff k).natAbs) (s := P'.support) (g := w942078 B) hinj).symm
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg w102701 fun _ _ _ => Nat.zero_le _
    have w211832 : ∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs ≤ 2 ^ D * 2 ^ b := by
      have h1 : ((∑ k ∈ Finset.range (D + 1), (q.coeff k).natAbs : ℕ) : ℝ) ≤ ((2 ^ D * 2 ^ b : ℕ) : ℝ) := by
        push_cast
        simpa [Nat.cast_natAbs] using w789946
      exact Nat.cast_le.mp h1
    have w354342 : D + b ≤ (b + 2) ^ (s + 2) := by
      have h3 : B ^ s ≤ (b + 2) ^ s := Nat.pow_le_pow_left (by omega) s
      have h4 : 1 ≤ (b + 2) ^ s := Nat.one_le_pow _ _ (by omega)
      have h5 : (b + 2) ^ (s + 2) = (b + 2) ^ s * (b + 2) ^ 2 := by ring
      rw [h5]
      have w911673 : D + b ≤ (b + 2) ^ s + b := by omega
      refine w911673.trans ?_
      have h7 : b ≤ (b + 2) ^ s * b := Nat.le_mul_of_pos_left b h4
      nlinarith [h7, h4]
    calc ∑ m ∈ P'.support, (P'.coeff m).natAbs ≤ 2 ^ D * 2 ^ b := w083233.trans w211832
      _ = 2 ^ (D + b) := (pow_add 2 D b).symm
      _ ≤ 2 ^ ((b + 2) ^ (s + 2)) := Nat.pow_le_pow_right (by norm_num) w354342

end w387988.w430892.w990336
