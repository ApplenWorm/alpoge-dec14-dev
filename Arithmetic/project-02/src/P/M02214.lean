import P.M82316

noncomputable section

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w928960 {K : Type} [Field K] (R : ValuationSubring K) {n : ℕ} (c : Fin n → K)
    (hc : ∀ j, c j ∈ R) {y : K} (h : y ^ n + ∑ j, c j * y ^ (j : ℕ) = 0) : y ∈ R := by
  rcases R.mem_or_inv_mem y with hy | hy
  · exact hy
  by_cases hy0 : y = 0
  · rw [hy0]; exact R.zero_mem
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
    rcases n with _ | m
    · simp at h
    · exact ⟨m, rfl⟩
  have key : y = -∑ j : Fin (m + 1), c j * y⁻¹ ^ (m - (j : ℕ)) := by
    have e1 : y = y ^ (m + 1) * y⁻¹ ^ m := by
      rw [pow_succ, mul_comm (y ^ m) y, mul_assoc, ← mul_pow, mul_inv_cancel₀ hy0, one_pow, mul_one]
    have e2 : ∀ j : Fin (m + 1), c j * y ^ (j : ℕ) * y⁻¹ ^ m = c j * y⁻¹ ^ (m - (j : ℕ)) := by
      intro j
      have hj : (j : ℕ) ≤ m := Nat.lt_succ_iff.mp j.2
      have w694113 : y⁻¹ ^ m = y⁻¹ ^ (m - (j : ℕ)) * y⁻¹ ^ (j : ℕ) := by rw [← pow_add, Nat.sub_add_cancel hj]
      have w033666 : y ^ (j : ℕ) * y⁻¹ ^ (j : ℕ) = 1 := by rw [← mul_pow, mul_inv_cancel₀ hy0, one_pow]
      rw [w694113]
      linear_combination (c j * y⁻¹ ^ (m - (j : ℕ))) * w033666
    rw [eq_neg_of_add_eq_zero_left h] at e1
    refine e1.trans ?_
    rw [neg_mul, Finset.sum_mul]
    simp only [e2]
  rw [key]
  exact neg_mem (sum_mem fun j _ => mul_mem (hc j) (pow_mem hy _))

theorem w403109 {k K : Type} [Field k] [Field K] [Algebra k K] (R : ValuationSubring K)
    (hk : ∀ c : k, algebraMap k K c ∈ R) {x : K} (hx : x ∈ R) (p : Polynomial k) : aeval x p ∈ R := by
  rw [aeval_eq_sum_range]
  exact sum_mem fun j _ => by
    rw [Algebra.smul_def]; exact mul_mem (hk _) (pow_mem hx _)

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] {b : Valuation Ω ℝ≥0}

theorem w374324 (hK : w184750 L b) (w : Valuation F ℝ≥0) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    {x : F} (hx : w x ≤ 1) {p : Polynomial Ω} (hp : w902116 b p ≤ 1) : w (aeval x p) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine w.map_sum_le fun j _ => ?_
  rw [Algebra.smul_def, map_mul, map_pow, hw]
  exact mul_le_one' ((hK.coeff p j).trans hp) (pow_le_one' hx _)

theorem w266098 (hK : w184750 L b) (w : Valuation F ℝ≥0) (hw : ∀ c, w (algebraMap Ω F c) = b c)
    {x y : F} (hx : w x ≤ 1) (hy : w y ≤ 1) (hxy : w (x - y) < 1) {p : Polynomial Ω} (hp : w902116 b p ≤ 1) :
    w (aeval x p - aeval y p) < 1 := by
  have w462571 : ∀ k : ℕ, w (x ^ k - y ^ k) < 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : x ^ (k + 1) - y ^ (k + 1) = x ^ k * (x - y) + (x ^ k - y ^ k) * y := by ring
      rw [e]
      refine w.map_add_lt ?_ ?_
      · rw [map_mul, map_pow]
        exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le (pow_le_one' hx _)) hxy
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le hy) ih
  rw [aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree) x, aeval_eq_sum_range' (Nat.lt_succ_self p.natDegree) y,
    ← Finset.sum_sub_distrib]
  refine w.map_sum_lt one_ne_zero fun j _ => ?_
  rw [Algebra.smul_def, Algebra.smul_def, ← mul_sub, map_mul, hw]
  exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((hK.coeff p j).trans hp)) (w462571 j)

theorem w718793 [w030724 Ω F] (hC : w325526) (x : w877358 Ω F) {J : Type} (s : Finset J) (g : J → F)
    (hg : ∀ j ∈ s, x.v494659 0 (g j)) :
    x.v494659 0 (∑ j ∈ s, g j) ∧ x.val (∑ j ∈ s, g j) = ∑ j ∈ s, x.val (g j) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨x.w919951 0, ?_⟩
    simpa using x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526 0
  | insert j s hj ih =>
    obtain ⟨h1, h2⟩ := ih fun i hi => hg i (Finset.mem_insert_of_mem hi)
    have h0 := hg j (Finset.mem_insert_self j s)
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact ⟨hC.w252861 Ω F x 0 _ _ h0 h1,
      by rw [x.v854966 hC.w633397 hC.w252861 hC.w041664 hC.w701526 h0 h1, h2]⟩

theorem w698367 [w030724 Ω F] (hC : w325526) (x : w877358 Ω F) {f : F} (hf : x.v494659 0 f)
    (p : Polynomial Ω) : x.v494659 0 (aeval f p) ∧ x.val (aeval f p) = p.eval (x.val f) := by
  have ht : ∀ j ∈ Finset.range (p.natDegree + 1), x.v494659 0 (p.coeff j • f ^ j) := fun j _ => by
    rw [Algebra.smul_def]
    simpa using x.w058150 hC.w633397 (x.w133803 hC.w041664 (p.coeff j)) (x.w433400 hC hf j)
  obtain ⟨h1, h2⟩ := w718793 hC x _ _ ht
  rw [aeval_eq_sum_range, eval_eq_sum_range]
  refine ⟨h1, h2.trans (Finset.sum_congr rfl fun j _ => ?_)⟩
  rw [x.v210575 hC _ (x.w433400 hC hf j), x.v855644 hC hf]

theorem w343907 [w030724 Ω F] (hC : w325526) (hK : w184750 L b) {S : w753444 L} {V : w815563 F S}
    (hV : w398337 b V) (hk : V.w032377 b) {f a : F} (hf : ∀ i, V.v i f ≤ 1) (ha : ∀ i, V.v i a ≤ 1)
    {n : ℕ} {p : Fin n → Polynomial Ω} (hp : ∀ j, w902116 b (p j) ≤ 1)
    (heq : a ^ n + ∑ j, aeval f (p j) * a ^ (j : ℕ) = 0) (β : S.w931005) (hβ : V.w799124 f β) : V.w799124 a β := by
  obtain ⟨i, P⟩ := β
  have hM := hC.w130204 L (S.K i) P
  choose p' hp' using fun j => hK.red (p j) (hp j)
  have hpj : ∀ j, V.v i (aeval f (p j)) ≤ 1 := fun j => w374324 hK (V.v i) (hV.ext i) (hf i) (hp j)
  have w462571 : ∀ k : ℕ, V.v i (a ^ k) ≤ 1 := fun k => by rw [map_pow]; exact pow_le_one' (ha i) _
  have w220495 : ∀ j : Fin n, V.v i (aeval f (p j) * a ^ (j : ℕ)) ≤ 1 := fun j => by
    rw [map_mul]; exact mul_le_one' (hpj j) (w462571 _)
  have hsum : V.v i (∑ j, aeval f (p j) * a ^ (j : ℕ)) ≤ 1 := (V.v i).map_sum_le fun j _ => w220495 j
  have e : ∀ j : Fin n, V.red i (aeval f (p j) * a ^ (j : ℕ)) =
      aeval (V.red i f) (p' j) * V.red i a ^ (j : ℕ) := fun j => by
    rw [hV.w574632 i _ _ (hpj j) (w462571 _), hk.poly i f (p j) (p' j) (hf i) (hp' j), hk.pow i a j (ha i)]
  have w418967 := congrArg (V.red i) heq
  rw [hV.w315292 i _ _ (w462571 n) hsum, hk.pow i a n (ha i),
    hk.sum i (Fin n) Finset.univ _ fun j _ => w220495 j, hk.zero i, Finset.sum_congr rfl fun j _ => e j] at w418967
  have hfP : V.red i f ∈ P.R := (hM _).2 hβ
  exact (hM _).1 (w928960 P.R _ (fun j => w403109 P.R P.w329091 hfP (p' j)) w418967)

theorem w933072 [w030724 Ω F] (hC : w325526) (hK : w184750 L b) {f a : F} (x : w877358 Ω F)
    (hx : x.v494659 0 f) (hxa : x.v494659 0 a) (hxf : b (x.val f) ≤ 1) {n : ℕ} {p : Fin n → Polynomial Ω}
    (hp : ∀ j, w902116 b (p j) ≤ 1) (heq : a ^ n + ∑ j, aeval f (p j) * a ^ (j : ℕ) = 0) : b (x.val a) ≤ 1 := by
  have hM := hC.w633397
  have hA := hC.w252861
  have hO := hC.w041664
  have hV := hC.w701526
  have hpj := fun j => w698367 hC x hx (p j)
  have ht : ∀ j ∈ (Finset.univ : Finset (Fin n)), x.v494659 0 (aeval f (p j) * a ^ (j : ℕ)) := fun j _ => by
    simpa using x.w058150 hM (hpj j).1 (x.w433400 hC hxa j)
  obtain ⟨hs1, w344415⟩ := w718793 hC x _ _ ht
  have e : ∀ j : Fin n, x.val (aeval f (p j) * a ^ (j : ℕ)) = (p j).eval (x.val f) * x.val a ^ (j : ℕ) :=
    fun j => by rw [x.v939105 hM hA hO hV (hpj j).1 (x.w433400 hC hxa j), (hpj j).2, x.v855644 hC hxa]
  have h0 : x.val (0 : F) = 0 := by simpa using x.w154774 hM hA hO hV (0 : Ω)
  have w573381 := congrArg x.val heq
  rw [x.v854966 hM hA hO hV (x.w433400 hC hxa n) hs1, x.v855644 hC hxa, w344415,
    Finset.sum_congr rfl fun j _ => e j, h0] at w573381
  exact w928960 b.valuationSubring _ (fun j => (hK.eval (p j) _ hxf).trans (hp j)) w573381

theorem w941338 (hb : w338792 L b) (hK : w184750 L b) (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) {f : F} (hwf : w f ≤ 1) {l : L} (hl : w (f - w220534 Ω l) < 1)
    {p : Polynomial Ω} (hp : w902116 b p ≤ 1) {p' : Polynomial L} (hp' : w781595 b p p') :
    w (w220534 Ω (p'.eval l) - aeval f p) < 1 := by
  have hc : b (algebraMap L Ω l) ≤ 1 := hb.v159485 l
  have hcst : w (w220534 Ω l : F) ≤ 1 := by
    show w (algebraMap Ω F _) ≤ 1
    rw [hw]; exact hc
  have hr : w781595 b (p - p'.map (algebraMap L Ω)) (0 : Polynomial L) := fun k => by
    simpa [coeff_sub, coeff_map] using hp' k
  have hd : w902116 b (p - p'.map (algebraMap L Ω)) < 1 := (hK.size _ (0 : Polynomial L) hr).2.1 rfl
  have h1 := lt_of_le_of_lt (hK.eval _ _ hc) hd
  rw [eval_sub, eval_map, eval₂_at_apply, Valuation.map_sub_swap] at h1
  have h2 := w266098 hK w hw hcst hwf (by rw [Valuation.map_sub_swap]; exact hl) hp
  have w694113 : aeval (w220534 Ω l : F) p = algebraMap Ω F (p.eval (algebraMap L Ω l)) :=
    aeval_algebraMap_apply_eq_algebraMap_eval _ _
  have e : (w220534 Ω (p'.eval l) : F) - aeval f p =
      algebraMap Ω F (algebraMap L Ω (p'.eval l) - p.eval (algebraMap L Ω l)) +
        (aeval (w220534 Ω l : F) p - aeval f p) := by
    rw [w694113, map_sub]; ring
  rw [e]
  refine w.map_add_lt ?_ h2
  rw [hw]; exact h1

theorem w339294 (hb : w338792 L b) (hK : w184750 L b) {f a : F} (w : Valuation F ℝ≥0)
    (hw : ∀ c, w (algebraMap Ω F c) = b c) (hwf : w f ≤ 1) {n : ℕ} {p : Fin n → Polynomial Ω}
    (hp : ∀ j, w902116 b (p j) ≤ 1) (heq : a ^ n + ∑ j, aeval f (p j) * a ^ (j : ℕ) = 0) :
    w a ≤ 1 ∧ ∀ l : L, w (f - w220534 Ω l) < 1 → ∃ l' : L, w (a - w220534 Ω l') < 1 := by
  have hpj : ∀ j, w (aeval f (p j)) ≤ 1 := fun j => w374324 hK w hw hwf (hp j)
  have hwa : w a ≤ 1 := w928960 w.valuationSubring _ hpj heq
  refine ⟨hwa, fun l hl => ?_⟩
  have := hb.w861047
  choose p' hp' using fun j => hK.red (p j) (hp j)
  let φ : L →+* F := (algebraMap Ω F).comp (algebraMap L Ω)
  let Q : Polynomial L := X ^ n + ∑ j : Fin n, C ((p' j).eval l) * X ^ (j : ℕ)
  have w544475 : Q.Monic := monic_X_pow_add (degree_sum_fin_lt _)
  have hsplit := prod_multiset_X_sub_C_of_monic_of_roots_card_eq w544475 IsAlgClosed.card_roots_eq_natDegree
  have w000881 : Q.eval₂ φ a = (Q.roots.map fun r => a - φ r).prod := by
    conv_lhs => rw [← hsplit]
    rw [eval₂_multiset_prod, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun r _ => by simp
  have e : Q.eval₂ φ a = ∑ j : Fin n, (φ ((p' j).eval l) - aeval f (p j)) * a ^ (j : ℕ) := by
    simp only [Q, eval₂_add, eval₂_X_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, sub_mul,
      Finset.sum_sub_distrib]
    linear_combination heq
  have hlt : w (Q.eval₂ φ a) < 1 := by
    rw [e]
    refine w.map_sum_lt one_ne_zero fun j _ => ?_
    rw [map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (pow_le_one' hwa _))
      (w941338 hb hK w hw hwf hl (hp j) (hp' j))
  rw [w000881, map_multiset_prod, Multiset.map_map] at hlt
  by_contra! w713276
  refine absurd hlt (not_lt.2 (Multiset.one_le_prod_of_one_le fun y hy => ?_))
  obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hy
  exact w713276 r

theorem w003161 : w192069 := by
  intro hC hP hR hE L Ω F _ _ _ _ _ _ b S V hb hV f hf a ha
  have hK : w184750 L b := hP L Ω b hb
  have hk : V.w032377 b := hR L Ω F b S V hb hV
  obtain ⟨n, p, hp, heq⟩ := hE L Ω F b S V hb hV f hf a ha
  have hfi : ∀ i, V.v i f ≤ 1 := fun i => by
    have h := (((hf (V.v i)).2 ⟨i, rfl⟩) 0).2
    simp at h
    exact h.le
  refine ⟨w343907 hC hK hV hk hfi ha.2 hp heq, fun x hx hxf => ?_, fun w hw hwf => ?_⟩
  · exact w933072 hC hK x hx (ha.1 x hx) hxf hp heq
  · exact w339294 hb hK w hw hwf hp heq

end w439130.w902588.w984841
