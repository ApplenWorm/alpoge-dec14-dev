module
public import P.M57794
public import P.M21259
public import P.M58153
public import P.M62837
public import P.M52419
public import P.M29584

@[expose] public section

noncomputable section
open MeasureTheory Polynomial
open scoped BigOperators NumberField NNReal ENNReal

namespace w920300.v493898.w704916

open w357961 w883580 w883580.Field w903466
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

namespace w397972

variable {h} {k : ℕ}

theorem w023705 (E : h.w555175 k) : (w304344 E).coeff 0 = ∏ v, E.w858857 v 0 1 := by
  simp [w304344, w282760, w904492.w881701, coeff_zero_prod]

theorem w165225 (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) :
    algebraMap (𝓞 L) L ((w304344 E).coeff 0) ≠ 0 := by
  rw [w023705, map_prod]
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ?_
  have w573381 := h₀.2 v
  simp only [w904492.v999155.v957874, mul_zero, mul_one, zero_add] at w573381
  rw [E.cast v] at w573381
  simpa only [toF, Matrix.map_apply] using w573381

theorem w144520 (E : h.w555175 k) (b : ℕ) {r m : Fin (w779527 k b)} (hrm : r < m) : w128421 E b r m = 0 := by
  simp only [w128421, coeff_mul_X_pow']
  rw [if_neg (not_le.mpr (Fin.lt_def.mp hrm))]

theorem w146318 (E : h.w555175 k) (b : ℕ) (m : Fin (w779527 k b)) :
    w128421 E b m m = (w304344 E).coeff 0 ^ ((w779527 k b - 1 - m) / k) := by
  simp only [w128421, coeff_mul_X_pow', le_refl, if_true, Nat.sub_self, coeff_zero_eq_eval_zero, eval_pow]

theorem w461979 (E : h.w555175 k) (b : ℕ) {r m : Fin (w779527 k b)} (hrm : r < m) :
    (toF (w128421 E b) : Matrix (Fin (w779527 k b)) (Fin (w779527 k b)) L) r m = 0 := by
  simp only [toF, Matrix.map_apply, w144520 E b hrm, map_zero]

theorem w291263 (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) (b : ℕ) (m : Fin (w779527 k b)) :
    (toF (w128421 E b) : Matrix (Fin (w779527 k b)) (Fin (w779527 k b)) L) m m ≠ 0 := by
  simp only [toF, Matrix.map_apply, w146318, map_pow]
  exact pow_ne_zero _ (w165225 E h₀)

theorem w379702 {r : ℕ} {B : Matrix (Fin r) (Fin r) L} (hB : ∀ i j : Fin r, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) : B.det ≠ 0 := by
  rw [Matrix.det_of_isLowerTriangular B (by
    unfold Matrix.IsLowerTriangular Matrix.BlockTriangular
    intro i j hij
    exact hB i j hij)]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => hd i

theorem w772043 {r : ℕ} {B : Matrix (Fin r) (Fin r) L} (hB : ∀ i j : Fin r, i < j → B i j = 0)
    {y : Fin r → h.W.M.W} {j : Fin r} (hy : ∀ m : Fin r, m < j → y m = 0) :
    w357961.v089970 h.W.M.W B y j = B j j • y j := by
  rw [w357961.w830422, Finset.sum_eq_single j]
  · intro m _ hm
    rcases lt_or_gt_of_ne hm with hlt | hgt
    · rw [hy m hlt, _root_.smul_zero]
    · rw [hB j m hgt, _root_.zero_smul]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

theorem v916809 {ι κ : Type} [Fintype ι] [Fintype κ] {c : L} (hc : c ≠ 0) (t : Matrix κ ι L)
    (A : h.W.M.Sub ι) : v747052.Sub.map (c • t) A = v747052.Sub.map t A := by
  apply Subtype.ext
  ext y
  rw [v747052.Sub.v501117, v747052.Sub.v501117]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨c • x, A.1.smul_mem c hx, by rw [w357961.w744018, map_smul]⟩
  · rintro ⟨x, hx, rfl⟩
    refine ⟨c⁻¹ • x, A.1.smul_mem _ hx, ?_⟩
    rw [w357961.w744018, map_smul, _root_.smul_smul, mul_inv_cancel₀ hc, _root_.one_smul]

theorem w239872 {r : ℕ} (B : Matrix (Fin r) (Fin r) L) (hB : ∀ i j : Fin r, i < j → B i j = 0)
    (hd : ∀ i, B i i ≠ 0) (G : h.W.M.Sub (Fin r)) (i : ℕ) :
    w569962.w888118 h i (v747052.Sub.v663963 B G) = w569962.w888118 h i G := by
  by_cases hi : i < r
  · apply Subtype.ext
    ext c
    constructor
    · intro hc
      rw [w569962.w043402.w920570 hi] at hc
      obtain ⟨y, hy, h0, hyc⟩ := hc
      have key : (fun _ : Unit => B ⟨i, hi⟩ ⟨i, hi⟩ • c ()) ∈ (w569962.w888118 h i G).1 := by
        rw [w569962.w043402.w920570 hi]
        refine ⟨w357961.v089970 h.W.M.W B y, v747052.Sub.v205885.mp hy, fun j hj => ?_, ?_⟩
        · rw [w772043 hB (fun m hm => h0 m (lt_trans (Fin.lt_def.mp hm) hj)), h0 j hj, _root_.smul_zero]
        · rw [w772043 hB (fun m hm => h0 m (Fin.lt_def.mp hm)), hyc]
      have e : c = (B ⟨i, hi⟩ ⟨i, hi⟩)⁻¹ • (fun _ : Unit => B ⟨i, hi⟩ ⟨i, hi⟩ • c ()) := by
        funext u
        simp [_root_.smul_smul, inv_mul_cancel₀ (hd _)]
      rw [e]
      exact Submodule.smul_mem _ _ key
    · intro hc
      rw [w569962.w043402.w920570 hi] at hc
      obtain ⟨g, hg, h0, w783857⟩ := hc
      have hg' : g ∈ ((v747052.Sub.v663963 B G).map B).1 := by
        rw [w357961.w904492.w042289.w428160 (w379702 hB hd)]
        exact hg
      obtain ⟨y, hy, hyg⟩ := v747052.Sub.v501117.mp hg'
      have hy0 : ∀ n, ∀ j : Fin r, (j : ℕ) = n → n < i → y j = 0 := by
        intro n
        refine Nat.strong_induction_on n ?_
        intro n ih j hjn hn
        have w800715 : ∀ m : Fin r, m < j → y m = 0 := fun m hm =>
          ih m (by rw [← hjn]; exact Fin.lt_def.mp hm) m rfl (by have := Fin.lt_def.mp hm; omega)
        have hj := w772043 hB w800715
        rw [hyg, h0 j (by omega)] at hj
        exact (_root_.smul_eq_zero.mp hj.symm).resolve_left (hd j)
      have key : (fun _ : Unit => y ⟨i, hi⟩) ∈ (w569962.w888118 h i (v747052.Sub.v663963 B G)).1 := by
        rw [w569962.w043402.w920570 hi]
        exact ⟨y, hy, fun j hj => hy0 _ j rfl hj, rfl⟩
      have hi' := w772043 (j := ⟨i, hi⟩) hB (fun m hm => hy0 _ m rfl (Fin.lt_def.mp hm))
      rw [hyg, w783857] at hi'
      have e : c = B ⟨i, hi⟩ ⟨i, hi⟩ • (fun _ : Unit => y ⟨i, hi⟩) := by
        funext u
        simpa using hi'
      rw [e]
      exact Submodule.smul_mem _ _ key
  · have e : w569962.w067366 h i (v747052.Sub.v663963 B G) = w569962.w067366 h i G := by
      apply Subtype.ext
      ext x
      have hx : x = 0 := funext fun j => absurd j.isLt (by omega)
      subst hx
      exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)
    unfold w569962.w888118
    rw [e]

theorem w669188 (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) (b : ℕ) :
    (toF (w128421 E b) : Matrix (Fin (w779527 k b)) (Fin (w779527 k b)) L).det ≠ 0 :=
  w379702 (fun _ _ hij => w461979 E b hij) (w291263 E h₀ b)

theorem w856909 {κ μ ι : Type} [Fintype μ] (A : Matrix κ μ (𝓞 L)) (B : Matrix μ ι (𝓞 L)) (c : 𝓞 L)
    (P : Matrix κ ι (𝓞 L)) (hAB : ∀ i j, ∑ m, A i m * B m j = c * P i j) :
    (toF A * toF B : Matrix κ ι L) = algebraMap (𝓞 L) L c • toF P := by
  ext i j
  show ∑ m, (toF A : Matrix κ μ L) i m * (toF B : Matrix μ ι L) m j = (algebraMap (𝓞 L) L c • toF P) i j
  simp only [toF, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← map_mul, ← hAB i j, map_sum]
  simp only [map_mul]

end w397972

theorem w319268 {k : ℕ} (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) (b : ℕ) :
    Function.Injective (toF (w128421 E b) : Matrix (Fin (w779527 k b)) (Fin (w779527 k b)) L).mulVec := by
  rw [Matrix.mulVec_injective_iff_isUnit, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  exact w397972.w669188 E h₀ b

theorem w408457 {k : ℕ} (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) (z : Fin k → h.W.M.F) (b i : ℕ) :
    w569962.w888118 h i (w528054 h E z b) = w569962.w888118 h i (w868153 h E z b) := by
  unfold w528054
  exact w397972.w239872 _ (fun _ _ hij => w397972.w461979 E b hij)
    (w397972.w291263 E h₀ b) _ i

theorem w162149 (k H : ℕ) : ∃ C : ℝ, 1 ≤ C ∧ ∀ (E : h.w555175 k), E.H ≤ H → E.w932892 (0, 1) → ∀ b : ℕ,
    ∃ Q : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) (𝓞 L),
      (toF (w128421 E b) : Matrix (Fin (w779527 k b)) (Fin (w779527 k b)) L) * toF Q = (((w304344 E).coeff 0 : 𝓞 L) : L) ^ w779527 k b • toF (v024928 E b) ∧
        ∀ r p, NumberField.house ((Q r p : 𝓞 L) : L) ≤ C ^ w779527 k b := by
  obtain ⟨w851664, w091241⟩ : ∃ w851664 : ℝ, w851664 = max 1 (H : ℝ) := ⟨_, rfl⟩
  have w537340 : 1 ≤ w851664 := w091241 ▸ le_max_left _ _
  obtain ⟨K, w423438⟩ : ∃ K : ℝ, K = w960914.w079681 w851664 k := ⟨_, rfl⟩
  have hp : 0 ≤ (2 * w851664) ^ k := pow_nonneg (by linarith) _
  have hK0 : 0 ≤ K := by
    rw [w423438]
    unfold w960914.w079681
    exact mul_nonneg (by linarith) (add_nonneg (add_nonneg (by linarith) zero_le_one)
      (mul_nonneg (Nat.cast_nonneg _) hp))
  refine ⟨max 1 ((2 * w851664) ^ k) * max 1 K,
    one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _), ?_⟩
  intro E w271495 h₀ b
  by_cases w777486 : k = 0 ∨ b = 0
  · have he : w779527 k b = 0 := by
      rcases w777486 with rfl | rfl <;> simp [w779527]
    refine ⟨0, ?_, fun r _ => absurd r.isLt (by omega)⟩
    ext r p
    exact absurd r.isLt (by omega)
  push_neg at w777486
  obtain ⟨w532320, w055743⟩ := w777486
  have hk : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr w532320
  have he1 : 1 ≤ w779527 k b :=
    Nat.mul_pos (Nat.mul_pos two_pos (Nat.pos_of_ne_zero w532320)) (Nat.pos_of_ne_zero w055743)
  have w700477 : ∀ v i j, w960914.v840495 (E.w858857 v i j) ≤ w851664 := fun v i j =>
    (E.bound v i j).trans ((Nat.cast_le.mpr w271495).trans (w091241 ▸ le_max_right _ _))
  have w799076 : w304344 E = ∏ v ∈ Finset.univ, (C (E.w858857 v 0 0) * X + C (E.w858857 v 0 1)) := rfl
  have hcard : (Finset.univ : Finset (Fin k)).card = k := by simp
  have hP : w304344 E = C ((w304344 E).coeff 0) +
      X * ∑ l ∈ Finset.range k, C ((w304344 E).coeff (l + 1)) * X ^ l := by
    refine w960914.w640609 ?_
    have := w960914.w254543 (Finset.univ : Finset (Fin k)) (fun v => E.w858857 v 0 0)
      (fun v => E.w858857 v 0 1)
    rw [hcard] at this
    rw [w799076]
    exact this
  have hK : ∀ a' b' : 𝓞 L, w960914.v840495 a' ≤ w851664 → w960914.v840495 b' ≤ w851664 →
      w960914.v840495 ((w304344 E).coeff 0) * w960914.v840495 a' + w960914.v840495 b' *
        (w960914.v840495 ((w304344 E).coeff 0) + 1 +
          ∑ l ∈ Finset.range k, w960914.v840495 ((w304344 E).coeff (l + 1))) ≤ K := by
    intro a' b' ha hb
    have := w960914.w405602 (Finset.univ : Finset (Fin k)) (fun v => E.w858857 v 0 0) (fun v => E.w858857 v 0 1)
      (by linarith) (fun v _ => w700477 v 0 0) (fun v _ => w700477 v 0 1) ha hb
    rw [hcard, ← w423438] at this
    exact this
  have hπ : w960914.v840495 ((w304344 E).coeff 0) ≤ (2 * w851664) ^ k := by
    have := w960914.w352720 (Finset.univ : Finset (Fin k)) (fun v => E.w858857 v 0 0)
      (fun v => E.w858857 v 0 1) (by linarith) (fun v _ => w700477 v 0 0) (fun v _ => w700477 v 0 1) 0
    rw [hcard] at this
    exact this
  have hrep : ∀ p : Fin k × Fin (2 * b), ∃ q : ℕ → 𝓞 L,
      C ((w304344 E).coeff 0) ^ (w779527 k b - 1) * (w282760 E p.1 ^ (p.2 : ℕ) * w609557 E p.1 ^ (2 * b - 1 - p.2) *
        ∏ v' ∈ Finset.univ.erase p.1, w282760 E v' ^ (2 * b)) =
        ∑ m ∈ Finset.range (w779527 k b - 1 + 1), C (q m) * w960914.v072991 (w304344 E) k (w779527 k b - 1) m ∧
      ∑ m ∈ Finset.range (w779527 k b - 1 + 1), w960914.v840495 (q m) ≤ K ^ (w779527 k b - 1) := by
    rintro ⟨v, i⟩
    have hi : (i : ℕ) < 2 * b := i.isLt
    have r1 := (w960914.w628979 (P := w304344 E) (k := k) ((w304344 E).coeff 0)).w677581 hk hP
      (E.w858857 v 0 0) (E.w858857 v 0 1) (hK _ _ (w700477 v 0 0) (w700477 v 0 1)) (i : ℕ)
    have r2 := r1.w677581 hk hP (E.w858857 v 1 0) (E.w858857 v 1 1) (hK _ _ (w700477 v 1 0) (w700477 v 1 1))
      (2 * b - 1 - i)
    have w080042 := r2.w665855 hk hP (Finset.univ.erase v) (fun v' => E.w858857 v' 0 0) (fun v' => E.w858857 v' 0 1)
      (fun v' _ => hK _ _ (w700477 v' 0 0) (w700477 v' 0 1)) (2 * b)
    have hce : (Finset.univ.erase v).card = k - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ v), hcard]
    rw [hce] at w080042
    have hD : 0 + (i : ℕ) + (2 * b - 1 - i) + (k - 1) * (2 * b) = w779527 k b - 1 := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have e : 2 * (k' + 1) * b = k' * (2 * b) + 2 * b := by ring
      simp only [w779527, Nat.add_sub_cancel, e]
      omega
    rw [hD] at w080042
    obtain ⟨q, hq, hqb⟩ := w080042
    refine ⟨q, ?_, hqb.trans (le_of_eq ?_)⟩
    · rw [← hq]
      simp only [w282760, w609557, w904492.w881701, one_mul]
    · rw [← hD]
      ring
  choose q hq hqb using hrep
  have key : ∀ (r : Fin (w779527 k b)) (p : Fin k × Fin (2 * b)),
      ∑ m : Fin (w779527 k b), w128421 E b r m * ((w304344 E).coeff 0 * q p m) =
        (w304344 E).coeff 0 ^ w779527 k b * v024928 E b r p := by
    intro r p
    have h1 := congrArg (fun F => Polynomial.coeff F (r : ℕ)) (hq p)
    simp only [finset_sum_coeff, coeff_C_mul, ← C_pow] at h1
    rw [Nat.sub_add_cancel he1] at h1
    have h2 : ∑ m : Fin (w779527 k b), w128421 E b r m * ((w304344 E).coeff 0 * q p m) =
        (w304344 E).coeff 0 * ∑ m ∈ Finset.range (w779527 k b),
          q p m * (w960914.v072991 (w304344 E) k (w779527 k b - 1) m).coeff r := by
      rw [Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun m => (w304344 E).coeff 0 *
        (q p m * (w960914.v072991 (w304344 E) k (w779527 k b - 1) m).coeff r))]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [w128421, w960914.v072991]
      ring
    have h3 : (w304344 E).coeff 0 ^ w779527 k b = (w304344 E).coeff 0 * (w304344 E).coeff 0 ^ (w779527 k b - 1) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [h2, ← h1, h3]
    simp only [v024928]
    ring
  refine ⟨fun r p => (w304344 E).coeff 0 * q p r, ?_, ?_⟩
  · have M := w397972.w856909 (w128421 E b) (fun r p => (w304344 E).coeff 0 * q p r) _ (v024928 E b) key
    rw [map_pow] at M
    exact M
  · intro r p
    have w094685 : w960914.v840495 (q p r) ≤ K ^ (w779527 k b - 1) :=
      (Finset.single_le_sum (fun m _ => w960914.w515328 (q p m))
        (Finset.mem_range.mpr (by have := r.isLt; omega))).trans (hqb p)
    have hA : (2 * w851664) ^ k ≤ max 1 ((2 * w851664) ^ k) := le_max_right _ _
    have hM : K ^ (w779527 k b - 1) ≤ max 1 K ^ (w779527 k b - 1) := pow_le_pow_left₀ hK0 (le_max_right _ _) _
    have hA1 : max 1 ((2 * w851664) ^ k) ≤ max 1 ((2 * w851664) ^ k) ^ w779527 k b :=
      le_self_pow₀ (le_max_left _ _) (by omega)
    have hM1 : max 1 K ^ (w779527 k b - 1) ≤ max 1 K ^ w779527 k b := pow_le_pow_right₀ (le_max_left _ _) (by omega)
    have w671926 : 0 ≤ max 1 ((2 * w851664) ^ k) ^ w779527 k b := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    have w646646 : 0 ≤ max 1 K ^ w779527 k b := pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
    calc NumberField.house ((((w304344 E).coeff 0 * q p r : 𝓞 L)) : L)
        ≤ w960914.v840495 ((w304344 E).coeff 0) * w960914.v840495 (q p r) := w960914.w620528 _ _
      _ ≤ (2 * w851664) ^ k * K ^ (w779527 k b - 1) := mul_le_mul hπ w094685 (w960914.w515328 _) hp
      _ ≤ max 1 ((2 * w851664) ^ k) ^ w779527 k b * max 1 K ^ w779527 k b :=
          mul_le_mul (hA.trans hA1) (hM.trans hM1) (pow_nonneg hK0 _) w671926
      _ = (max 1 ((2 * w851664) ^ k) * max 1 K) ^ w779527 k b := (mul_pow _ _ _).symm

theorem w225366 {k : ℕ} (E : h.w555175 k) (h₀ : E.w932892 (0, 1)) (z : Fin k → h.W.M.F) (b : ℕ)
    (Q : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) (𝓞 L)) {c : L} (hc : c ≠ 0)
    (hQ : (toF (w128421 E b) : Matrix (Fin (w779527 k b)) (Fin (w779527 k b)) L) * toF Q = c • toF (v024928 E b)) :
    v747052.Sub.map (toF Q) (v515891 h z b) = w528054 h E z b := by
  have w557112 := w397972.w669188 E h₀ b
  replace hQ : (toF (w128421 E b) * toF Q : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L) = c • toF (v024928 E b) := hQ
  unfold w528054
  rw [w194251, w357961.w904492.w042289.w081187 w557112, v747052.Sub.v708928]
  have hPb : (toF (v024928 E b) : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L) =
      c⁻¹ • (toF (w128421 E b) * toF Q : Matrix (Fin (w779527 k b)) (Fin k × Fin (2 * b)) L) := by
    have := congrArg (fun M => c⁻¹ • M) hQ
    simp only [_root_.smul_smul, inv_mul_cancel₀ hc, _root_.one_smul] at this
    exact this.symm
  rw [hPb, Matrix.mul_smul, w397972.v916809 (inv_ne_zero hc)]
  congr 1
  exact (Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr w557112)).symm

end w920300.v493898.w704916
