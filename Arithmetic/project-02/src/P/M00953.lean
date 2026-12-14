import P.M05499

noncomputable section

namespace w439130.w893729.w303889

open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

namespace w567786

variable {K : Type} [Field K] [Algebra w687479 K]

theorem w341456 (P : w877358 w687479 K) : P.v121985 0 = 0 := by
  have h : {n : ℕ | ∃ h : (0 : K) ∈ P.R,
      (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} = Set.univ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Ideal.zero_mem _⟩
  have h0 : P.w600707 0 = 0 := by
    unfold w877358.w600707
    rw [h]
    exact Nat.sSup_of_not_bddAbove not_bddAbove_univ
  simp [w877358.v121985, P.R.zero_mem, h0]

variable [w030724 w687479 K]

theorem w300063 (L : w325526) (P : w877358 w687479 K) : P.v121985 1 = 0 := by
  have := L.w633397 w687479 K P 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at this
  omega

theorem w058150 (L : w325526) {P : w877358 w687479 K} {m n : ℤ} {a c : K} (ha : P.v494659 m a)
    (hc : P.v494659 n c) : P.v494659 (m + n) (a * c) := by
  by_cases a0 : a = 0
  · left; simp [a0]
  by_cases c0 : c = 0
  · left; simp [c0]
  rcases ha with h | h
  · exact absurd h a0
  rcases hc with h' | h'
  · exact absurd h' c0
  right
  rw [L.w633397 w687479 K P a c a0 c0]
  omega

theorem w649155 (L : w325526) {P : w877358 w687479 K} {a : K} (h : a ∈ P.R) : P.v494659 0 a :=
  (L.w130204 w687479 K P a).mp h

theorem w282188 (L : w325526) {P : w877358 w687479 K} {a : K} (h : P.v494659 0 a) : a ∈ P.R :=
  (L.w130204 w687479 K P a).mpr h

theorem w830022 (L : w325526) {P : w877358 w687479 K} {n : ℤ} {a : K} (ha : P.v494659 n a) (m : ℕ) :
    P.v494659 (m * n) (a ^ m) := by
  induction m with
  | zero => right; simp [w300063 L P]
  | succ m ih =>
    rw [pow_succ]
    have e : ((m + 1 : ℕ) : ℤ) * n = m * n + n := by push_cast; ring
    rw [e]
    exact w058150 L ih ha

theorem w621548 (L : w325526) {P : w877358 w687479 K} {n : ℤ} {a : K} (ha : P.v494659 n a) :
    P.v494659 n (-a) := by
  have h1 : P.v494659 0 (-1 : K) := w649155 L (P.R.neg_mem _ P.R.one_mem)
  have := w058150 L h1 ha
  rwa [zero_add, neg_one_mul] at this

theorem w305260 (L : w325526) {P : w877358 w687479 K} {n : ℤ} {a c : K} (ha : P.v494659 n a)
    (hc : P.v494659 n c) : P.v494659 n (a - c) := by
  rw [sub_eq_add_neg]
  exact L.w252861 w687479 K P n a (-c) ha (w621548 L hc)

theorem v994837 (L : w325526) {P : w877358 w687479 K} {a : K} {c : w687479}
    (h : P.v494659 1 (a - algebraMap w687479 K c)) : P.val a = c := by
  have hex : ∃ c : w687479, P.v494659 1 (a - algebraMap w687479 K c) := ⟨c, h⟩
  have w573381 : P.val a = Classical.choose hex := by
    unfold w877358.val
    rw [dif_pos hex]
  have hs := Classical.choose_spec hex
  rw [w573381]
  by_contra w713276
  have hd := w305260 L hs h
  have e : a - algebraMap w687479 K (Classical.choose hex) - (a - algebraMap w687479 K c) =
      algebraMap w687479 K (c - Classical.choose hex) := by
    rw [map_sub]; ring
  rw [e] at hd
  have hne' : c - Classical.choose hex ≠ 0 := sub_ne_zero.mpr (Ne.symm w713276)
  rcases hd with h0 | h1
  · exact hne' ((map_eq_zero_iff _ (algebraMap w687479 K).injective).mp h0)
  · rw [L.w041664 w687479 K P _ hne'] at h1
    omega

theorem w154774 (L : w325526) (P : w877358 w687479 K) (c : w687479) :
    P.val (algebraMap w687479 K c) = c :=
  v994837 L (by left; simp)

theorem v939105 (L : w325526) {P : w877358 w687479 K} {a c : K} (ha : P.v494659 0 a) (hc : P.v494659 0 c) :
    P.val (a * c) = P.val a * P.val c := by
  apply v994837 L
  have h1 := L.w701526 w687479 K P a ha
  have h2 := L.w701526 w687479 K P c hc
  have hk : P.v494659 0 (algebraMap w687479 K (P.val a)) := w649155 L (P.w329091 _)
  have e : a * c - algebraMap w687479 K (P.val a * P.val c) =
      (a - algebraMap w687479 K (P.val a)) * c +
        algebraMap w687479 K (P.val a) * (c - algebraMap w687479 K (P.val c)) := by
    rw [map_mul]; ring
  rw [e]
  apply L.w252861 w687479 K P 1
  · have := w058150 L h1 hc
    rwa [add_zero] at this
  · have := w058150 L hk h2
    rwa [zero_add] at this

theorem w433400 (L : w325526) {P : w877358 w687479 K} {a : K} (ha : P.v494659 0 a) (m : ℕ) :
    P.v494659 0 (a ^ m) :=
  w649155 L (pow_mem (w282188 L ha) m)

theorem v855644 (L : w325526) {P : w877358 w687479 K} {a : K} (ha : P.v494659 0 a) (m : ℕ) :
    P.val (a ^ m) = P.val a ^ m := by
  induction m with
  | zero => simpa using w154774 L P 1
  | succ m ih => rw [pow_succ, v939105 L (w433400 L ha m) ha, ih, pow_succ]

theorem w427006 (L : w325526) {P : w877358 w687479 K} {ι : Type} (S : Finset ι) (f : ι → K)
    (hf : ∀ i, P.v494659 0 (f i)) : P.val (∏ i ∈ S, f i) = ∏ i ∈ S, P.val (f i) := by
  induction S using Finset.induction_on with
  | empty => simpa using w154774 L P 1
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      v939105 L (hf a) (w649155 L (prod_mem fun i _ => w282188 L (hf i))), ih]

theorem w178053 (L : w325526) (hV : Val.v602443) {X : Frame w687479 K} {s : ℕ} {b : Fin s → w687479}
    (hB : v782116 X b) (y : w877358 w687479 K) (hy : y.v494659 0 X.x) : y.v494659 (X.K y) (v809484 X b) := by
  obtain ⟨-, -, -, -, hO⟩ := hV.w308158 w687479 K X s b hB
  have hc := L.w701526 w687479 K y X.x hy
  obtain ⟨-, -, hK, hK0, -⟩ := (hO y).2 _ hc
  have hmem : ∀ l, X.x - algebraMap w687479 K (b l) ∈ y.R := fun l =>
    y.R.sub_mem (w282188 L hy) (y.w329091 _)
  have w220781 : ∀ S : Finset (Fin s), y.v494659 0 (∏ l ∈ S, (X.x - algebraMap w687479 K (b l))) :=
    fun S => w649155 L (prod_mem fun l _ => hmem l)
  by_cases hcb : y.val X.x ∈ Set.range b
  · obtain ⟨i0, w802658⟩ := hcb
    unfold v809484
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    have h1 : y.v494659 (X.K y) (X.x - algebraMap w687479 K (b i0)) := by
      rw [w802658]
      by_cases h0 : X.x - algebraMap w687479 K (y.val X.x) = 0
      · left; exact h0
      · right; rw [hK]; omega
    have h2 := w058150 L h1 (w220781 (Finset.univ.erase i0))
    rwa [add_zero] at h2
  · rw [hK0 hcb]
    exact w220781 Finset.univ

theorem w473412 (L : w325526) (hV : Val.v602443) {X : Frame w687479 K} {s : ℕ} {b : Fin s → w687479}
    (hB : v782116 X b) {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (y : w877358 w687479 K)
    (hy : y.v494659 0 X.x) : y.v494659 0 (φ * v809484 X b ^ w) := by
  have h1 : y.v494659 (-((w : ℤ) * X.K y)) φ := by
    have := (L.w335429 w687479 K (((w : ℤ)) • X.K + 0) φ).mp hφ y
    simpa using this
  have h2 := w830022 L (w178053 L hV hB y hy) w
  have := w058150 L h1 h2
  rwa [neg_add_cancel] at this

theorem v728609 (L : w325526) {X : Frame w687479 K} (hx : Transcendental w687479 X.x) (x0 : w687479)
    (T : Finset (w877358 w687479 K)) (hT : ∀ y ∈ T, y.v494659 1 (X.x - algebraMap w687479 K x0)) :
    T.card ≤ v957260 X := by
  have hu0 : X.x - algebraMap w687479 K x0 ≠ 0 := by
    intro h
    apply hx
    rw [sub_eq_zero] at h
    rw [h]
    exact isAlgebraic_algebraMap x0
  have w029106 : (X.x - algebraMap w687479 K x0)⁻¹ ≠ 0 := inv_ne_zero hu0
  have hxe : X.x = ((X.x - algebraMap w687479 K x0)⁻¹)⁻¹ + algebraMap w687479 K x0 := by
    rw [inv_inv]; ring
  have hnc : ∀ c : w687479, (X.x - algebraMap w687479 K x0)⁻¹ ≠ algebraMap w687479 K c := by
    intro c hc
    apply hx
    rw [hxe, hc, ← map_inv₀, ← map_add]
    exact isAlgebraic_algebraMap _
  obtain ⟨-, w883164⟩ := L.w438562 w687479 K _ hnc
  have hadj : w687479⟮(X.x - algebraMap w687479 K x0)⁻¹⟯ = w687479⟮X.x⟯ := by
    apply le_antisymm
    · rw [adjoin_simple_le_iff]
      exact inv_mem (sub_mem (mem_adjoin_simple_self w687479 X.x)
        (IntermediateField.algebraMap_mem _ x0))
    · rw [adjoin_simple_le_iff]
      have h := add_mem (inv_mem (mem_adjoin_simple_self w687479 ((X.x - algebraMap w687479 K x0)⁻¹)))
        (IntermediateField.algebraMap_mem w687479⟮(X.x - algebraMap w687479 K x0)⁻¹⟯ x0)
      rwa [← hxe] at h
  have hfin := L.w907986 w687479 K _ w029106
  have w157548 : ∀ P : w877358 w687479 K, (w902588.v964276 w687479 (X.x - algebraMap w687479 K x0)⁻¹) P =
      P.v121985 (X.x - algebraMap w687479 K x0)⁻¹ := by
    intro P
    unfold w902588.v964276 v211053.v588356
    rw [dif_pos (show (Function.support fun P : w877358 w687479 K =>
      P.v121985 (X.x - algebraMap w687479 K x0)⁻¹).Finite from hfin)]
    rfl
  have w472461 : ∀ y ∈ T, y.v121985 (X.x - algebraMap w687479 K x0)⁻¹ ≤ -1 := by
    intro y hy
    have h1 := L.w633397 w687479 K y _ _ w029106 hu0
    rw [inv_mul_cancel₀ hu0, w300063 L] at h1
    rcases hT y hy with h | h
    · exact absurd h hu0
    · omega
  have hsub : T ⊆ (w902588.v964276 w687479 (X.x - algebraMap w687479 K x0)⁻¹).support := by
    intro y hy
    rw [Finsupp.mem_support_iff, w157548]
    have := w472461 y hy
    omega
  have key : (T.card : ℤ) ≤ (w902588.v964276 w687479 (X.x - algebraMap w687479 K x0)⁻¹).w438562 := by
    unfold v211053.w438562 Finsupp.sum
    calc (T.card : ℤ) = ∑ y ∈ T, (1 : ℤ) := by simp
      _ ≤ ∑ y ∈ T, max 0 (-((w902588.v964276 w687479 (X.x - algebraMap w687479 K x0)⁻¹) y)) :=
          Finset.sum_le_sum fun y hy => by
            rw [w157548]
            have := w472461 y hy
            omega
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => le_max_left _ _)
  rw [w883164] at key
  unfold v957260
  rw [← hadj]
  exact_mod_cast key

theorem v279246 {s : ℕ} (d M : Fin s → ℝ) (a C : ℝ) (w : ℕ) (i : Fin s) (ha : 0 ≤ a)
    (w579870 : ∀ l, 0 ≤ d l) (hC : 0 ≤ C) (w944241 : ∀ l, d l ≤ C * M l) (w483325 : ∀ l, M i ≤ M l)
    (w646646 : ∀ l, 0 ≤ M l) (w462405 : a * (⨅ l, d l) ^ w ≤ 1) :
    a * (∏ l, d l) ^ w ≤ (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w := by
  have w713276 : Nonempty (Fin s) := ⟨i⟩
  obtain ⟨m, hm⟩ := exists_eq_ciInf_of_finite (f := d)
  rw [← hm] at w462405
  have w307765 : 0 ≤ C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l :=
    mul_nonneg (pow_nonneg hC _) (Finset.prod_nonneg fun l _ => w646646 l)
  have hD : ∏ l, d l ≤ d m * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) := by
    rw [← Finset.mul_prod_erase Finset.univ d (Finset.mem_univ m)]
    apply mul_le_mul_of_nonneg_left _ (w579870 m)
    calc ∏ l ∈ Finset.univ.erase m, d l ≤ ∏ l ∈ Finset.univ.erase m, (C * M l) :=
          Finset.prod_le_prod₀ (fun l _ => w579870 l) (fun l _ => w944241 l)
      _ = C ^ (s - 1) * ∏ l ∈ Finset.univ.erase m, M l := by
          rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem
            (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
      _ ≤ C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hC _)
          by_cases hmi : m = i
          · rw [hmi]
          · rw [← Finset.mul_prod_erase (Finset.univ.erase m) M
              (Finset.mem_erase.mpr ⟨Ne.symm hmi, Finset.mem_univ i⟩),
              ← Finset.mul_prod_erase (Finset.univ.erase i) M
              (Finset.mem_erase.mpr ⟨hmi, Finset.mem_univ m⟩), Finset.erase_right_comm]
            exact mul_le_mul_of_nonneg_right (w483325 m) (Finset.prod_nonneg fun l _ => w646646 l)
  calc a * (∏ l, d l) ^ w
      ≤ a * (d m * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l)) ^ w :=
        mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.prod_nonneg fun l _ => w579870 l) hD w) ha
    _ = (a * d m ^ w) * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w := by
        rw [mul_pow]; ring
    _ ≤ 1 * (C ^ (s - 1) * ∏ l ∈ Finset.univ.erase i, M l) ^ w :=
        mul_le_mul_of_nonneg_right w462405 (pow_nonneg w307765 w)
    _ = _ := one_mul _

theorem w632768 {s : ℕ} (b : Fin s → w687479) (c e : w687479) (he : e ≠ 0) (N : ℕ) :
    ((Finset.range (N + 1)).filter (fun l : ℕ => c + (l : w687479) * e ∈ Set.range b)).card ≤ s := by
  calc _ ≤ (Finset.univ.image b).card := by
        apply Finset.card_le_card_of_injOn (fun l : ℕ => c + (l : w687479) * e)
        · intro l hl
          rw [Finset.mem_coe, Finset.mem_filter] at hl
          obtain ⟨-, k, hk⟩ := hl
          rw [Finset.mem_coe, Finset.mem_image]
          exact ⟨k, Finset.mem_univ _, hk⟩
        · intro l _ l' _ h
          have h' : (l : w687479) * e = (l' : w687479) * e := add_left_cancel h
          have : (l : w687479) = l' := mul_right_cancel₀ he h'
          exact_mod_cast this
    _ ≤ Finset.univ.card := Finset.card_image_le
    _ = s := Finset.card_fin s

theorem w003415 {ι : Type} (v : AbsoluteValue w687479 ℝ) (hna : IsNonarchimedean v) (T : Finset ι)
    (g : ι → w687479) (t : ℝ) (ht : 0 ≤ t) (h : ∀ y ∈ T, v (g y) ≤ t) : v (∑ y ∈ T, g y) ≤ t := by
  induction T using Finset.induction_on with
  | empty => simpa using ht
  | @insert a T ha ih =>
    rw [Finset.sum_insert ha]
    exact (hna _ _).trans (max_le (h a (Finset.mem_insert_self a T))
      (ih fun y hy => h y (Finset.mem_insert_of_mem hy)))

theorem v779970 (L : w325526) (hV : Val.v602443) {X : Frame w687479 K} {s : ℕ} {b : Fin s → w687479}
    (hB : v782116 X b) {w : ℕ} {φ : K} (hφ : φ ∈ X.R w 0) (N : ℕ) (v : AbsoluteValue w687479 ℝ)
    (w462405 : w300491 v X b N w φ) (n : ℕ) (i j : Fin s) (l : ℕ) (hl : l ≤ N)
    (hx0 : b i + l * (b j - b i) ∉ Set.range b) (C : ℝ) (hC : 0 ≤ C)
    (hd : ∀ l', v (b i + l * (b j - b i) - b l') ≤ C * max (v (b i - b j)) (v (b i - b l'))) :
    ∃ T : Finset (w877358 w687479 K), T.card ≤ v957260 X ∧
      (v159054 X ((φ * v809484 X b ^ w) ^ n)).eval (b i + l * (b j - b i)) =
        ∑ y ∈ T, y.val ((φ * v809484 X b ^ w) ^ n) ∧
      ∀ y ∈ T, v (y.val ((φ * v809484 X b ^ w) ^ n)) ≤
        ((C ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ w) ^
          n := by
  obtain ⟨w592256, -, -, hfinite, hO⟩ := hV.w308158 w687479 K X s b hB
  have hreg : ∀ y : w877358 w687479 K, y.v494659 0 X.x → y.v494659 0 ((φ * v809484 X b ^ w) ^ n) := fun y hy =>
    w433400 L (w473412 L hV hB hφ y hy) n
  have htv := hV.w801561 w687479 K X s b hB _ hreg _ hx0
  have hfin := hfinite (b i + l * (b j - b i))
  refine ⟨hfin.toFinset, ?_, ?_, ?_⟩
  · exact v728609 L w592256 _ _ (fun y hy => hfin.mem_toFinset.mp hy)
  · rw [htv]
    exact finsum_mem_eq_finite_toFinset_sum _ hfin
  · intro y hy
    have hy1 := hfin.mem_toFinset.mp hy
    obtain ⟨hy0, hyv, -, hK0, -⟩ := (hO y).2 _ hy1
    have w162481 : y.v494659 0 φ := by
      have := (L.w335429 w687479 K (((w : ℤ)) • X.K + 0) φ).mp hφ y
      simpa [hK0 hx0] using this
    have hmem : ∀ l', y.v494659 0 (X.x - algebraMap w687479 K (b l')) := fun l' =>
      w649155 L (y.R.sub_mem (w282188 L hy0) (y.w329091 _))
    have w896462 : y.v494659 0 (v809484 X b) :=
      w649155 L (prod_mem fun l' _ => w282188 L (hmem l'))
    have hψ : y.v494659 0 (φ * v809484 X b ^ w) := by
      have := w058150 L w162481 (w433400 L w896462 w)
      rwa [add_zero] at this
    have w013595 : ∀ l', y.val (X.x - algebraMap w687479 K (b l')) = b i + l * (b j - b i) - b l' := by
      intro l'
      apply v994837 L
      have e : X.x - algebraMap w687479 K (b l') - algebraMap w687479 K (b i + l * (b j - b i) - b l') =
          X.x - algebraMap w687479 K (b i + l * (b j - b i)) := by
        rw [map_sub (algebraMap w687479 K) (b i + l * (b j - b i))]; ring
      rw [e]
      exact hy1
    have w624778 : y.val (v809484 X b) = ∏ l', (b i + l * (b j - b i) - b l') := by
      unfold v809484
      rw [w427006 L _ _ hmem]
      exact Finset.prod_congr rfl (fun l' _ => w013595 l')
    rw [v855644 L hψ, v939105 L w162481 (w433400 L w896462 w), v855644 L w896462, w624778, map_pow]
    apply pow_le_pow_left₀ (v.nonneg _) _ n
    rw [map_mul, map_pow, map_prod]
    have w276842 := w462405 y ⟨hy0, i, j, l, hl, hyv⟩
    rw [hyv] at w276842
    refine v279246 (fun l' => v (b i + l * (b j - b i) - b l'))
      (fun l' => max (v (b i - b j)) (v (b i - b l'))) _ C w i (v.nonneg _) (fun _ => v.nonneg _)
      hC hd ?_ (fun _ => (v.nonneg _).trans (le_max_left _ _)) w276842
    intro l'
    rw [sub_self, map_zero]
    exact max_le (le_max_left _ _) ((v.nonneg _).trans (le_max_left _ _))

end w567786

theorem w567786 : w909620 := by
  intro L hV _ hI N₀ N w
  refine ⟨(N₀ : ℝ) * (((N : ℝ) + 1) ^ N₀) ^ (w * N₀) * ((N : ℝ) + 1) ^ (N + 1), ?_⟩
  intro K _ _ _ X s b hB w795580 hN hw v φ hφ w462405 n w143865 hnN
  have hfp := (hV.w110439 w687479 K X s b hB w φ hφ n).2
  have hsN : s ≤ N₀ := by omega
  have w490760 : v957260 X ≤ N₀ := by omega
  have hlt : ∀ (i j : Fin s), j ≠ i → (v159054 X ((φ * v809484 X b ^ w) ^ n)).natDegree <
      ((Finset.range (N + 1)).filter
        (fun l : ℕ => b i + (l : w687479) * (b j - b i) ∉ Set.range b)).card := by
    intro i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have h1 := w567786.w632768 b (b i) (b j - b i) he N
    have h2 := Finset.card_filter_add_card_filter_not (s := Finset.range (N + 1))
      (fun l : ℕ => b i + (l : w687479) * (b j - b i) ∈ Set.range b)
    rw [Finset.card_range] at h2
    have h3 : (s - 2) * w * n ≤ w * N₀ ^ 2 := by
      calc (s - 2) * w * n ≤ N₀ * w * N₀ :=
            Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) hnN
        _ = w * N₀ ^ 2 := by ring
    generalize (s - 2) * w * n = A at hfp h3
    generalize w * N₀ ^ 2 = B at h3 hN
    omega
  have hΛ : ∀ (i j : Fin s), ∀ l ∈ (Finset.range (N + 1)).filter
      (fun l : ℕ => b i + (l : w687479) * (b j - b i) ∉ Set.range b),
      l ≤ N ∧ b i + (l : w687479) * (b j - b i) ∉ Set.range b := by
    intro i j l hl
    rw [Finset.mem_filter, Finset.mem_range] at hl
    exact ⟨by omega, hl.2⟩
  constructor
  · intro hna i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have hg := (hI v _ (b i) (b j - b i) N _
      ((∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n)) he
      (fun l hl => ⟨(hΛ i j l hl).1, ?_⟩) (hlt i j hji)).1 hna
    · rw [AbsoluteValue.map_sub v (b j) (b i)] at hg
      rw [one_mul]
      exact hg
    · obtain ⟨w160814, hx0⟩ := hΛ i j l hl
      obtain ⟨T, -, heq, w700477⟩ := w567786.v779970 L hV hB hφ N v w462405 n i j l w160814 hx0 1 zero_le_one
        (fun l' => by
          have e : b i + l * (b j - b i) - b l' = (b i - b l') + l * (b j - b i) := by ring
          rw [e, one_mul]
          refine (hna _ _).trans (max_le (le_max_right _ _) ?_)
          rw [map_mul, AbsoluteValue.map_sub v (b j) (b i)]
          have w239942 : v (l : w687479) ≤ 1 :=
            IsNonarchimedean.apply_natCast_le_one (n := l) (by simp) (by simp) hna
          calc v (l : w687479) * v (b i - b j) ≤ 1 * v (b i - b j) :=
                mul_le_mul_of_nonneg_right w239942 (v.nonneg _)
            _ ≤ _ := by rw [one_mul]; exact le_max_left _ _)
      rw [heq]
      have hP0 : 0 ≤ ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l')) :=
        Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _)
      refine w567786.w003415 v hna T _ _ (pow_nonneg hP0 _) (fun y hy => ?_)
      have := w700477 y hy
      rwa [one_pow, one_mul, ← pow_mul] at this
  · intro w075085 i j hji
    have he : b j - b i ≠ 0 := sub_ne_zero.mpr (fun h => hji (hB.inj h))
    have hP0 : 0 ≤ ∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l')) :=
      Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _)
    have hg := (hI v _ (b i) (b j - b i) N _
      ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i,
        max (v (b i - b j)) (v (b i - b l'))) ^ w) ^ n) he
      (fun l hl => ⟨(hΛ i j l hl).1, ?_⟩) (hlt i j hji)).2 w075085
    · rw [AbsoluteValue.map_sub v (b j) (b i)] at hg
      have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      have w462571 : ((((N : ℝ) + 1) ^ (s - 1) * ∏ l' ∈ Finset.univ.erase i,
          max (v (b i - b j)) (v (b i - b l'))) ^ w) ^ n =
          (((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n) := by
        rw [← pow_mul, mul_pow]
      have hx : (((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) ≤ (((N : ℝ) + 1) ^ N₀) ^ (w * N₀) := by
        rw [← pow_mul, ← pow_mul]
        exact pow_le_pow_right₀ hN1 (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hnN))
      rw [w462571] at hg
      have w595136 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
      have w291740 : (0 : ℝ) ≤ ((N : ℝ) + 1) ^ (N + 1) := pow_nonneg (by linarith) _
      calc 1 * w290733 (⇑v) (v159054 X ((φ * v809484 X b ^ w) ^ n)) (b i) (v (b i - b j))
          ≤ ((N : ℝ) + 1) ^ (N + 1) * ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ (s - 1)) ^ (w * n) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n))) := by
            rw [one_mul]; exact hg
        _ ≤ ((N : ℝ) + 1) ^ (N + 1) * ((N₀ : ℝ) * ((((N : ℝ) + 1) ^ N₀) ^ (w * N₀) *
            (∏ l' ∈ Finset.univ.erase i, max (v (b i - b j)) (v (b i - b l'))) ^ (w * n))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hx (pow_nonneg hP0 _)) w595136) w291740
        _ = _ := by ring
    · obtain ⟨w160814, hx0⟩ := hΛ i j l hl
      have hN1 : (0 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
      obtain ⟨T, hT, heq, w700477⟩ := w567786.v779970 L hV hB hφ N v w462405 n i j l w160814 hx0 _ hN1
        (fun l' => by
          have e : b i + l * (b j - b i) - b l' = (b i - b l') + l * (b j - b i) := by ring
          rw [e]
          refine (v.add_le _ _).trans ?_
          rw [map_mul, AbsoluteValue.map_sub v (b j) (b i), w075085 l]
          have h1 : v (b i - b l') ≤ max (v (b i - b j)) (v (b i - b l')) := le_max_right _ _
          have h2 : v (b i - b j) ≤ max (v (b i - b j)) (v (b i - b l')) := le_max_left _ _
          have h3 : (l : ℝ) ≤ N := by exact_mod_cast w160814
          have h4 : (0 : ℝ) ≤ v (b i - b j) := v.nonneg _
          have h5 : (0 : ℝ) ≤ l := Nat.cast_nonneg _
          nlinarith)
      rw [heq]
      refine (AbsoluteValue.sum_le v _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ _ w700477).trans ?_
      rw [nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (pow_nonneg (mul_nonneg (pow_nonneg hN1 _)
        (Finset.prod_nonneg fun l' _ => (v.nonneg _).trans (le_max_left _ _))) _) _)
      exact_mod_cast hT.trans w490760

end w439130.w893729.w303889
