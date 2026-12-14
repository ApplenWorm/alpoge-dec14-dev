module

public import P.M46639

@[expose] public section

open Finset

namespace w357961

open w043413

set_option linter.unusedSectionVars false

variable {V : Type} {X Y : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] {O : w724855}

omit [∀ v, Fintype (X v)] in
theorem w451035.v500185 {S : (∀ v, X v) → ℚ} (h : w451035 O S (0 : (∀ v, Y v) → ℚ)) : S = 0 := by
  by_contra hS
  obtain ⟨x, hx⟩ := Function.ne_iff.mp hS
  obtain ⟨n₀, -, hn⟩ := h 1 one_pos
  obtain ⟨J, -, A, e, Z, w512847⟩ := hn 1 le_rfl (⌈n₀ 1⌉₊ + 1)
    (by push_cast; linarith [Nat.le_ceil (n₀ 1)]) (1 / (2 * (S x : ℝ) ^ (⌈n₀ 1⌉₊ + 1)))
  have key := w512847 fun v _ => x v
  simp [w780338, w488702, w857491] at key
  rw [mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hx))] at key
  have h1 : Real.exp (-1 + -⌈n₀ 1⌉₊) < 2⁻¹ :=
    (Real.exp_le_exp.2 (by linarith [Nat.cast_nonneg (α := ℝ) ⌈n₀ 1⌉₊])).trans_lt
      (Real.exp_neg_one_lt_d9.trans (by norm_num))
  obtain ⟨h2, h3⟩ := abs_sub_lt_iff.1 (key.trans_lt h1)
  have : (0 : ℝ) < Z (fun v _ => x v) := by linarith
  have : (Z (fun v _ => x v) : ℝ) < 1 := by linarith
  norm_cast at *
  omega

namespace OrderDual

variable [Nonempty V]

theorem w352419 {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (h : w451035 O S T) :
    ∃ r : ℝ, ∀ η : ℝ, 0 < η → ∀ L : ℝ, 1 ≤ L → O.w855058 fun C n => ∀ k ≤ n, ∀ θ : ℝ,
      w118812 θ (Real.exp (-(L * C) * n)) (Real.exp (η * n)) (Real.exp (r * n)) (w857491 k S)
        (w857491 k T) := by
  obtain ⟨r, hr, hA⟩ := h.approx
  refine ⟨r + v596482 T, fun η hη L hL => ?_⟩
  set c : ℝ := (Fintype.card (∀ v, X v) : ℝ)
  have hc : 0 ≤ c / η := by positivity
  have hl := w271042 T
  refine (w724855.w855058.v563462 (hA η hη) (one_le_mul_of_one_le_of_one_le (by linarith : 1 ≤ 1 + c / η)
    hL)).mono fun C hC n ⟨_, hn⟩ k hk θ => ?_
  have hk' : (k : ℝ) ≤ n := by exact_mod_cast hk
  have w532320 := Nat.cast_nonneg (α := ℝ) k
  by_cases w999132 : (n : ℝ) ≤ (1 + c / η) * k
  · refine (hn k (by nlinarith) θ).mono (Real.exp_le_exp.2 ?_) (Real.exp_le_exp.2 (by nlinarith))
      (Real.exp_le_exp.2 (by nlinarith))
    nlinarith [mul_le_mul_of_nonneg_left w999132 (by positivity : 0 ≤ L * C)]
  · refine (w323875 (w857491 k S) hT h0 k θ).mono (Real.exp_pos _).le ?_
      ((w205747 hl k).trans (Real.exp_le_exp.2 (by nlinarith)))
    rw [w038163, Nat.cast_pow]
    have e : c * k = η * (c / η * k) := by field_simp
    exact (w205747 (Nat.cast_nonneg _) k).trans (Real.exp_le_exp.2 (by nlinarith))

theorem w355524.w260364 {S T R : (∀ v, X v) → ℚ} (hA : w355524 T R) (hT : Integral T) (h0 : T ≠ 0)
    (hR : Integral R) (hTR : Integral (T + R)) (h : w451035 O S T) : w451035 O (S + R) (T + R) := by
  obtain ⟨r, hr⟩ := w352419 hT h0 h
  refine w451035.w520727 hTR (r + v596482 R) fun η hη => ?_
  have hl := w271042 R
  refine (((hr (η / 2) (by positivity) (2 + v596482 R) (by linarith)).v873474
    (O.w826954 (2 * 2 / (η / 2) ^ 2))).v873474 (O.w826954 1)).mono
    fun C hC n ⟨⟨hF, hn⟩, hn1⟩ θ => ?_
  have hb := w118812.v011456 (θ := θ) (S := w857491 n (S + R)) (κ := Fin (n + 1)) (acc := 0) (W := 0)
    (fun x => by rw [w182302, Rat.cast_sum, mul_sum]; simp)
    fun k => hA.w603904 hR (Nat.lt_succ_iff.1 k.2) (hF k (Nat.lt_succ_iff.1 k.2) θ)
  have w143865 := Nat.cast_nonneg (α := ℝ) n
  refine hb.mono ?_ ?_ (le_of_eq (by rw [← Real.exp_add]; ring_nf))
  · rw [Fintype.card_fin, zero_add, ← Real.exp_add]
    refine (mul_le_mul_of_nonneg_right (by simpa using Real.add_one_le_exp n)
      (Real.exp_pos _).le).trans ?_
    have := mul_nonneg (sub_nonneg.2 hC) w143865
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith [mul_nonneg hl this])
  · rw [Fintype.card_fin]
    have h2 := w703408 (by positivity : 0 < η / 2) hn
    calc ((n + 1 : ℕ) : ℝ) * Real.exp (η / 2 * n)
        ≤ Real.exp (η / 2 * n) * Real.exp (η / 2 * n) := by
          push_cast; exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (η * n) := by rw [← Real.exp_add]; ring_nf

theorem w961801 {ι : Type} (s : Finset ι) {F : ι → (∀ v, X v) → ℚ} (h : ∀ i, Integral (F i)) :
    Integral (∑ i ∈ s, F i) := by
  choose f hf using h
  exact fun x => ⟨∑ i ∈ s, f i x, by simp [Finset.sum_apply, hf]⟩

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w663905 {S T : ι → (∀ v, X v) → ℚ} (μ : ∀ v, X v → Option ι)
    (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (w542968 : ∀ i x, S i x ≠ 0 → ∀ v, μ v (x v) = none)
    (w377402 : ∀ i x, T i x ≠ 0 → ∀ v, μ v (x v) = some i) (h : ∀ i, w451035 O (S i) (T i)) :
    w451035 O (∑ i, S i) (∑ i, T i) := by
  have hP : ∀ (s : Finset ι) i, Integral (s.piecewise T S i) := fun s i => by
    by_cases hi : i ∈ s <;> simp [hi, hS, (hT i).1]
  suffices ∀ s : Finset ι, w451035 O (∑ i, S i) (∑ i, s.piecewise T S i) by simpa using this univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using w451035.w725465 (w961801 _ hS) (v949032.v419109 _)
  | insert j s hj ih =>
    have hE := w961801 univ (hP (insert j s))
    refine ih.trans hE ?_
    have e : ∑ i ∈ univ.erase j, (insert j s).piecewise T S i =
        ∑ i ∈ univ.erase j, s.piecewise T S i :=
      sum_congr rfl fun i hi => piecewise_insert_of_ne _ _ _ (ne_of_mem_erase hi)
    rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j), e,
      piecewise_insert_self, piecewise_eq_of_notMem _ _ _ hj]
    rw [← add_sum_erase _ _ (mem_univ j), e, piecewise_insert_self] at hE
    have hR := w961801 (univ.erase j) (hP s)
    refine w355524.w260364 ⟨fun v a => μ v a = some j, w377402 j, fun x hx v => ?_⟩ (hT j).1 (hT j).2 hR hE
      (h j)
    rw [Finset.sum_apply] at hx
    obtain ⟨i, hi, hx⟩ := exists_ne_zero_of_sum_ne_zero hx
    by_cases his : i ∈ s
    · rw [piecewise_eq_of_mem _ _ _ his] at hx
      simpa [w377402 i x hx v] using ne_of_mem_erase hi
    · rw [piecewise_eq_of_notMem _ _ _ his] at hx
      simp [w542968 i x hx v]

def w921824 {A : V → Type} (o : Option ι) (g : ∀ v, A v → X v) (S : (∀ v, X v) → ℚ)
    (z : ∀ v, Option ι × A v) : ℚ :=
  if ∀ v, (z v).1 = o then S fun v => g v (z v).2 else 0

section
variable {A : V → Type} [∀ v, Fintype (A v)] {o : Option ι} {g : ∀ v, A v → X v}
  {S : (∀ v, X v) → ℚ}

private theorem w434268 (h : Integral S) : Integral (w921824 o g S) := fun z => by
  unfold w921824
  split_ifs
  exacts [h _, ⟨0, by simp⟩]

theorem w774117 : w356815 (w921824 o g S) S :=
  w356815.v121055 (fun _ z => if z.1 = o then 1 else 0) (fun v z => g v z.2) fun z => by
    simp only [w921824, apply_ite Int.cast, Int.cast_one, Int.cast_zero, Fintype.prod_boole]
    split_ifs <;> simp

theorem w544776 {z : ∀ v, Option ι × A v} (h : w921824 o g S z ≠ 0) (v : V) : (z v).1 = o := by
  by_contra w573381
  exact h (if_neg fun h' => w573381 (h' v))

theorem w712076 (a : ∀ v, A v) : w921824 o g S (fun v => (o, a v)) = S fun v => g v (a v) :=
  if_pos fun _ => rfl
end

theorem w909931 {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hS : ∀ i, Integral (S i)) (hT : ∀ i, Integral (T i) ∧ T i ≠ 0)
    (h : ∀ i, w451035 O (S i) (T i)) : w451035 O (∑ i, S i) (w264436 T) := by
  have hD := Integral.w264436 fun i => (hT i).1
  by_cases hX : IsEmpty (∀ v, X v)
  · rw [show ∑ i, S i = 0 from funext fun x => isEmptyElim x]
    exact w451035.w725465 hD (w206111 _).v163401
  obtain ⟨x₀⟩ := not_isEmpty_iff.1 hX
  choose y hy using fun i => Function.ne_iff.1 (hT i).2
  let w₀ : ∀ v i, W i v := fun v i => y i v
  have key := w663905 (fun v (z : Option ι × X v × ∀ i, W i v) => z.1)
    (S := fun i => w921824 none (fun v a => a.1) (S i))
    (T := fun i => w921824 (some i) (fun v a => a.2 i) (T i))
    (fun i => w434268 (hS i))
    (fun i => ⟨w434268 (hT i).1,
      Function.ne_iff.2 ⟨fun v => (some i, x₀ v, w₀ v), by rw [w712076]; exact hy i⟩⟩)
    (fun i x hx v => w544776 hx v) (fun i x hx v => w544776 hx v) fun i =>
      w451035.w448415 (w434268 (hT i).1) w774117.v163401
        ((h i).w551437 (w434268 (hT i).1)
        (v949032.sub' (fun v b => (some i, x₀ v, Function.update (w₀ v) i b)) fun z => by
          simp [w921824]))
  exact w451035.w448415 hD
    (v949032.sub' (fun v x => (none, x, w₀ v)) fun x => by simp [Finset.sum_apply, w921824])
    (key.w551437 hD (v949032.w482530 fun i => w774117.v163401))

theorem w624244 {W : ι → V → Type} [∀ i v, Fintype (W i v)] {S : ι → (∀ v, X v) → ℚ}
    {T : ∀ i, (∀ v, W i v) → ℚ} (hT : ∀ i, Integral (T i) ∧ T i ≠ 0) (h : ∀ i, w451035 O (S i) (T i)) :
    w451035 O (∑ i, S i) (w264436 T) := by
  obtain ⟨q, hq, w569101⟩ := w078311 (w795022 (Classical.arbitrary V) S)
  have := (w909931 (fun i x => by
    obtain ⟨m, hm⟩ := w569101 fun v => (x v, i)
    exact ⟨m, by simpa [w795022] using hm⟩) hT fun i => (h i).v391426 q).v391426 (q : ℚ)⁻¹
  rwa [← smul_sum, inv_smul_smul₀ (by positivity)] at this

theorem w260364 {S S' : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {J J' : ℕ} (hT : Integral T)
    (h0 : T ≠ 0) (h : w451035 O S (w595371 (w472680 (A := Fin J) univ) T))
    (h' : w451035 O S' (w595371 (w472680 (A := Fin J') univ) T)) :
    w451035 O (S + S') (w595371 (w472680 (A := Fin (J + J')) univ) T) := by
  have w512847 : ∀ {S : (∀ v, X v) → ℚ}, w451035 O S (w595371 (w472680 (A := Fin 0) univ) T) → S = 0 := fun h =>
    w451035.v500185 (by rwa [show w595371 (w472680 (A := Fin 0) univ) T = 0 from
      funext fun z =>    isEmptyElim (z (Classical.arbitrary V)).1] at h)
  rcases Nat.eq_zero_or_pos J with rfl | w513829
  · rwa [w512847 h, zero_add S', Nat.zero_add]
  rcases Nat.eq_zero_or_pos J' with rfl | hJ'
  · rwa [w512847 h', add_zero S, Nat.add_zero]
  obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
  have w713276 : ∀ K, 0 < K → w595371 (w472680 (A := Fin K) univ) T ≠ 0 := fun K hK =>
    Function.ne_iff.2 ⟨fun v => (⟨0, hK⟩, y v), by simpa [w595371, w472680] using hy⟩
  have hs := w624244 (S := fun b => cond b S S')
    (T := fun b => w595371 (w472680 (A := Fin (cond b J J')) univ) T)
    (fun b => ⟨(w376850 _).w595371 hT, w713276 _ (by cases b <;> assumption)⟩) fun b => by
      cases b <;> assumption
  rw [Fintype.sum_bool] at hs
  obtain ⟨R, hR, w184270⟩ := w397512 fun b => w595371 (w472680 (A := Fin (cond b J J')) univ) T
  choose R' hR' w913026 using fun b => w356815.v378646 (w184270 b)
  haveI : Nonempty (Fin (J + J')) := ⟨⟨0, by omega⟩⟩
  have e : ∑ b, R b = ∑ p : (Σ b, Fin (cond b J J')), R' p.1 p.2 := by
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun b _ => hR' b
  refine hs.w551437 ((w376850 _).w595371 hT) ?_
  rw [hR, e]
  exact ((w356815.v078602 fun p : (Σ b, Fin (cond b J J')) => w913026 p.1 p.2).trans
    ((w314150 univ (by simp [Fintype.card_sigma])).w595371 (w356815.v419109 T))).v163401

end OrderDual

end w357961
