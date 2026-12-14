module

public import P.M80458
public import P.M27845
public import P.M42479

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w481474
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.w541013.w098739

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (E : w541013 L)

open Classical in
def w273061 (f : w263970 L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) : w263970 L :=
  fun τ j => if j < E.w646443 ∧ E.w889942 (τ, j) ∈ A then f τ j else 0

def w219555 (f : w263970 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : w263970 L := w273061 E f {V}

open Classical in
def w418194 (v : w556548 L) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) : w556548 L :=
  fun τ j k => if E.w889942 (τ, j) ∈ A then v τ j k else 0

theorem w648636 (v : w556548 L) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    w418194 E v {V} = E.w336639 v V := by
  funext τ j k
  simp only [w418194, w541013.w336639]
  by_cases hV : E.w889942 (τ, j) = V
  · rw [if_pos (Finset.mem_singleton.2 hV), if_pos hV]
  · rw [if_neg (fun h => hV (Finset.mem_singleton.1 h)), if_neg hV]

theorem w751006 (v : w556548 L) : E.w740982 (w418194 E v E.v908082) = E.w740982 v := by
  funext τ k μ
  unfold w541013.w740982
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [w418194]
  rw [if_pos (w637108 E τ (Finset.mem_range.1 hj))]

open Classical in
theorem w757709 (v : w556548 L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.w740982 (w418194 E v (insert V A)) = E.w740982 (w418194 E v A) + E.w740982 (E.w336639 v V) := by
  funext τ k μ
  simp only [Pi.add_apply, w541013.w740982]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [w418194, w541013.w336639, Finset.mem_insert]
  by_cases h1 : E.w889942 (τ, j) = V
  · have h2 : E.w889942 (τ, j) ∉ A := h1 ▸ hV
    rw [if_pos (Or.inl h1), if_neg h2, if_pos h1, zero_mul, zero_add]
  · by_cases h2 : E.w889942 (τ, j) ∈ A
    · rw [if_pos (Or.inr h2), if_pos h2, if_neg h1, zero_mul, add_zero]
    · rw [if_neg (not_or.2 ⟨h1, h2⟩), if_neg h2, if_neg h1, zero_mul, zero_add]

theorem w416485 (v : w556548 L) : E.w740982 v = ∑ V ∈ E.v908082, E.w740982 (E.w336639 v V) := by
  classical
  funext τ k μ
  simp only [Finset.sum_apply, w541013.w740982, w541013.w336639]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_ite_eq, if_pos (w637108 E τ (Finset.mem_range.1 hj))]

theorem w072593 {v : w556548 L} {f : w263970 L} (h : ∀ τ k μ, E.w740982 v τ k μ ≤ E.v500975 f τ k μ)
    (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.w740982 (w418194 E v A) τ k μ ≤ E.v500975 (w273061 E f A) τ k μ := by
  by_cases hμ : ∃ w271445 < E.w646443, μ ∈ E.w317654 w271445
  · obtain ⟨w271445, hj0, h0⟩ := hμ
    have w573381 := h τ k μ
    rw [w705608 E _ hj0 h0, w088656 E _ hj0 h0] at w573381
    rw [w705608 E _ hj0 h0, w088656 E _ hj0 h0]
    simp only [w418194]
    by_cases hA : E.w889942 (τ, w271445) ∈ A
    · have hc : w273061 E f A τ w271445 = f τ w271445 := by
        simp only [w273061]
        exact if_pos ⟨hj0, hA⟩
      rw [if_pos hA, hc]
      exact w573381
    · rw [if_neg hA]
      exact zero_le
  · push_neg at hμ
    rw [w306738 E _ hμ]
    exact zero_le

theorem w457022 {m : ℕ} {v : w556548 L} (h : w354910.w662836 E.g m (E.w740982 v)) (A : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :
    w354910.w662836 E.g m (E.w740982 (w418194 E v A)) := by
  intro τ
  obtain ⟨⟨hm, ⟨B, hB⟩, ha, hz⟩, ⟨hc, ho⟩, h1⟩ := h τ
  classical
  set S : Set ℝ := ⋃ j ∈ (Finset.range E.w646443).filter (fun j => E.w889942 (τ, j) ∈ A), E.w317654 j with hS
  have w898539 : MeasurableSet S := Finset.measurableSet_biUnion _ fun j _ => w147858 E j
  have w092814 : ∀ {w271445 : ℕ} {μ : ℝ}, w271445 < E.w646443 → μ ∈ E.w317654 w271445 → (μ ∈ S ↔ E.w889942 (τ, w271445) ∈ A) := by
    intro w271445 μ hj0 h0
    rw [hS, Set.mem_iUnion₂]
    constructor
    · rintro ⟨j, hj, w257032⟩
      have w257781 := (Finset.mem_filter.1 hj).2
      by_cases w610183 : j = w271445
      · exact w610183 ▸ w257781
      · exact (w489913 E w610183 w257032 h0).elim
    · intro hA
      exact ⟨w271445, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj0, hA⟩, h0⟩
  have key : ∀ k, E.w740982 (w418194 E v A) τ k = S.indicator (E.w740982 v τ k) := by
    intro k
    funext μ
    by_cases hμ : ∃ w271445 < E.w646443, μ ∈ E.w317654 w271445
    · obtain ⟨w271445, hj0, h0⟩ := hμ
      rw [w705608 E _ hj0 h0]
      simp only [w418194]
      by_cases hA : E.w889942 (τ, w271445) ∈ A
      · rw [if_pos hA, Set.indicator_of_mem ((w092814 hj0 h0).2 hA), w705608 E _ hj0 h0]
      · rw [if_neg hA, Set.indicator_of_notMem (fun hm' => hA ((w092814 hj0 h0).1 hm'))]
    · push_neg at hμ
      rw [w306738 E _ hμ]
      by_cases hS' : μ ∈ S
      · rw [Set.indicator_of_mem hS', w306738 E _ hμ]
      · rw [Set.indicator_of_notMem hS']
  have hle : ∀ k μ, E.w740982 (w418194 E v A) τ k μ ≤ E.w740982 v τ k μ := by
    intro k μ
    rw [key]
    exact Set.indicator_le_self S _ μ
  refine ⟨⟨fun k => ?_, ⟨B, fun k μ => (hle k μ).trans (hB k μ)⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨?_, ?_⟩,
    fun k μ => (hle k μ).trans (h1 k μ)⟩
  · rw [key]
    exact (hm k).indicator w898539
  · rw [key, key]
    exact Set.indicator_le_indicator (ha k μ)
  · rw [key, hz k hk, Set.indicator_zero']
  · intro k i hi μ hμ μ' hμ'
    rw [key]
    have hiff : μ ∈ S ↔ μ' ∈ S := by
      rw [hS, Set.mem_iUnion₂, Set.mem_iUnion₂]
      simp only [w362046 E hμ, w362046 E hμ']
    by_cases w351207 : μ ∈ S
    · rw [Set.indicator_of_mem w351207, Set.indicator_of_mem (hiff.1 w351207)]
      exact hc k i hi μ hμ μ' hμ'
    · rw [Set.indicator_of_notMem w351207, Set.indicator_of_notMem (fun h' => w351207 (hiff.2 h'))]
  · intro k μ hμ
    have h0 := ho k μ hμ
    rw [key]
    by_cases w351207 : μ ∈ S
    · rw [Set.indicator_of_mem w351207, h0]
    · rw [Set.indicator_of_notMem w351207]

theorem w680212 {m : ℕ} {f : w263970 L} (h : ∀ τ j, f τ j ≤ m) : w354910.w662836 E.g m (E.v500975 f) := by
  intro τ
  have hle : ∀ k μ, E.v500975 f τ k μ ≤ 1 := by
    intro k μ
    by_cases hμ : ∃ w271445 < E.w646443, μ ∈ E.w317654 w271445
    · obtain ⟨w271445, hj0, h0⟩ := hμ
      rw [w088656 E _ hj0 h0]
      split_ifs
      · exact le_refl _
      · exact zero_le
    · push_neg at hμ
      rw [w123567 E _ hμ]
      exact zero_le
  refine ⟨⟨fun k => ?_, ⟨1, hle⟩, fun k μ => ?_, fun k hk => ?_⟩, ⟨?_, ?_⟩, hle⟩
  · show Measurable (fun μ => ∑ j ∈ Finset.range E.w646443, if k < f τ j then (E.w317654 j).indicator 1 μ else 0)
    refine Finset.measurable_sum _ fun j _ => ?_
    by_cases hk : k < f τ j
    · simp only [hk, if_true]
      exact measurable_const.indicator (w147858 E j)
    · simp only [hk, if_false]
      exact measurable_const
  · simp only [w541013.v500975]
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h1 : k + 1 < f τ j
    · rw [if_pos h1, if_pos (by omega)]
    · rw [if_neg h1]
      exact zero_le
  · funext μ
    simp only [w541013.v500975, Pi.zero_apply]
    refine Finset.sum_eq_zero fun j _ => ?_
    have := h τ j
    rw [if_neg (by omega)]
  · intro k i hi μ hμ μ' hμ'
    simp only [w541013.v500975]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i ∈ E.v205952 j
    · rw [Set.indicator_of_mem ((w362046 E hμ).2 hij),
        Set.indicator_of_mem ((w362046 E hμ').2 hij), Pi.one_apply, Pi.one_apply]
    · rw [Set.indicator_of_notMem (fun h' => hij ((w362046 E hμ).1 h')),
        Set.indicator_of_notMem (fun h' => hij ((w362046 E hμ').1 h'))]
  · intro k μ hμ
    refine w123567 E _ fun j hj hmem => ?_
    simp only [w541013.w317654, Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨t, ht, hμt⟩ := hmem
    exact hμ t (w750106 E ht hj) hμt

open Classical in
theorem w095615 {m : ℕ} {f : w263970 L} (h : ∀ τ j, f τ j ≤ m) (h0 : ∀ τ j, E.w646443 ≤ j → f τ j = 0) :
    E.v887503 m (E.v333875 f) f := by
  suffices H : ∀ (n : ℕ) (f : w263970 L), (∀ τ j, f τ j ≤ m) → (∀ τ j, E.w646443 ≤ j → f τ j = 0) →
      E.v333875 f = n → E.v887503 m n f from H _ f h h0 rfl
  intro n
  induction n with
  | zero =>
    intro f hm hz ht
    have hf : f = 0 := by
      funext τ j
      by_cases hj : j < E.w646443
      · have h1 := (Finset.sum_eq_zero_iff.1 ht) τ (Finset.mem_univ _)
        exact (Finset.sum_eq_zero_iff.1 h1) j (Finset.mem_range.2 hj)
      · exact hz τ j (not_lt.1 hj)
    exact ⟨fun _ => 0, ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _), fun i _ τ j => Nat.zero_le _⟩, hf.symm⟩
  | succ n ih =>
    intro f hm hz ht
    obtain ⟨τ, j, hj, hpos⟩ : ∃ τ j, j < E.w646443 ∧ 0 < f τ j := by
      by_contra w713276
      push_neg at w713276
      have : E.v333875 f = 0 := Finset.sum_eq_zero fun τ _ =>
        Finset.sum_eq_zero fun j hj => Nat.le_zero.1 (w713276 τ j (Finset.mem_range.1 hj))
      omega
    have w754901 := w544661 E f τ hj (f τ j - 1)
    set f' : w263970 L := Function.update f τ (Function.update (f τ) j (f τ j - 1)) with hf'
    have hle : ∀ τ' j', f' τ' j' ≤ f τ' j' := by
      intro τ' j'
      by_cases h1 : τ' = τ
      · subst h1
        by_cases h2 : j' = j
        · subst h2
          simp [hf']
        · simp [hf', Function.update_of_ne h2]
      · simp [hf', Function.update_of_ne h1]
    have w446516 : E.v333875 f' = n := by omega
    obtain ⟨F', hF', w257873⟩ := ih f' (fun τ' j' => (hle τ' j').trans (hm τ' j'))
      (fun τ' j' hj' => Nat.eq_zero_of_le_zero ((hle τ' j').trans (hz τ' j' hj').le)) w446516
    refine ⟨fun i => if i = n + 1 then f else F' i, ⟨?_, fun i hi => ?_, fun i hi τ' j' => ?_⟩, if_pos rfl⟩
    · show (if (0 : ℕ) = n + 1 then f else F' 0) = 0
      rw [if_neg (show ¬ (0 : ℕ) = n + 1 by omega)]
      exact hF'.1
    · by_cases w660186 : i = n
      · refine ⟨τ, j, hj, ?_⟩
        dsimp only
        rw [if_pos (show i + 1 = n + 1 by omega), if_neg (show ¬ i = n + 1 by omega), w660186, w257873]
        simp [hf', Nat.sub_add_cancel hpos]
      · dsimp only
        rw [if_neg (show ¬ i + 1 = n + 1 by omega), if_neg (show ¬ i = n + 1 by omega)]
        exact hF'.2.1 i (by omega)
    · dsimp only
      by_cases w660186 : i = n + 1
      · rw [if_pos w660186]
        exact hm τ' j'
      · rw [if_neg w660186]
        exact hF'.2.2 i (by omega) τ' j'

theorem w050380 (f : w263970 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.v333875 (w219555 E f V) = E.w454603 f V := by
  unfold w541013.v333875 w541013.w454603 w219555 w273061
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j hj => ?_
  by_cases hV : E.w889942 (τ, j) = V
  · rw [if_pos ⟨Finset.mem_range.1 hj, Finset.mem_singleton.2 hV⟩, if_pos hV]
  · rw [if_neg (fun hc => hV (Finset.mem_singleton.1 hc.2)), if_neg hV]

theorem w338441 (f f' : w263970 L) {A : Finset ((L ≃ₐ[ℚ] L) × ℕ)} {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∉ A) :
    E.w431501 (w273061 E f A) (w219555 E f' V) := by
  intro x y _ _ hfx hfy hxy
  simp only [w219555, w273061] at hfx hfy
  have hA : E.w889942 (x.1, x.2) ∈ A := by
    by_contra hn
    exact hfx (by rw [if_neg (fun hc => hn hc.2)])
  have hV' : E.w889942 (y.1, y.2) = V := by
    by_contra hn
    exact hfy (by rw [if_neg (fun hc => hn (Finset.mem_singleton.1 hc.2))])
  simp only [Prod.mk.eta] at hA hV'
  rw [hxy, hV'] at hA
  exact hV hA

theorem w754256 {m : ℕ} {f : w263970 L} (hm : (m : ℝ) ≤ E.Z) (h : ∀ τ j, f τ j ≤ m) :
    (E.v333875 f : ℝ) ≤ E.Z ^ 3 / 4 := by
  have w019127 : (0 : ℝ) ≤ E.Z := by linarith [E.w472339]
  have h1 : E.v333875 f ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.w646443 * m) := by
    unfold w541013.v333875
    calc ∑ τ, ∑ j ∈ Finset.range E.w646443, f τ j ≤ ∑ w354584 : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.w646443, m :=
          Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => h τ j
      _ = _ := by simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
  have h2 : (E.v333875 f : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.w646443 : ℝ) * m) := by exact_mod_cast h1
  have hd := w260679 E
  have hK := w341248 E
  calc (E.v333875 f : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * ((E.w646443 : ℝ) * m) := h2
    _ ≤ (E.Z / 4) * ((E.Z / 2) * E.Z) := by gcongr
    _ ≤ E.Z ^ 3 / 4 := by
      rw [show E.Z / 4 * (E.Z / 2 * E.Z) = E.Z ^ 3 / 8 by ring]
      linarith [pow_nonneg w019127 3]

theorem w461517 : (E.v908082.card : ℝ) ≤ E.Z ^ 2 := by
  have w019127 : (0 : ℝ) ≤ E.Z := by linarith [E.w472339]
  have h1 : E.v908082.card ≤ Fintype.card (L ≃ₐ[ℚ] L) * E.w646443 := by
    classical
    unfold w541013.v908082
    exact Finset.card_image_le.trans (le_of_eq (by simp [Finset.card_product]))
  have h2 : (E.v908082.card : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.w646443 := by exact_mod_cast h1
  have hd := w260679 E
  have hK := w341248 E
  calc (E.v908082.card : ℝ) ≤ (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * E.w646443 := h2
    _ ≤ (E.Z / 4) * (E.Z / 2) := by gcongr
    _ ≤ E.Z ^ 2 := by nlinarith

theorem w602048 {m r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (hY : E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ E.top) :
    E.v886155 m r E.top := by
  refine ⟨hY, ?_, Or.inr rfl⟩
  have w202142 := w329311 E
  have w512847 := E.w472339
  have w019127 : (0 : ℝ) ≤ E.Z := by linarith
  have hc : r + 2 * E.υ ≤ ⌈E.Z ^ 5⌉₊ := by
    have a2 : (10000 : ℝ) ≤ E.Z ^ 2 := by nlinarith
    have a3 : E.Z * 10000 ≤ E.Z ^ 3 := by nlinarith
    have w531508 := mul_le_mul_of_nonneg_left a2 (pow_nonneg w019127 3)
    have : ((r + 2 * E.υ : ℕ) : ℝ) ≤ E.Z ^ 5 := by
      push_cast
      nlinarith
    exact Nat.cast_le.1 (this.trans (Nat.le_ceil _))
  show E.P ^ r * E.Υ ^ 2 ≤ E.top
  unfold w541013.Υ w541013.top
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right E.p.1.P.prop.pos (by omega)

theorem w945020 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : w131897 → w778835 E.w.D E.top)
    (H : w131897 → w778835 E.w.D (E.w430760 r)) : E.v163401 r (E.w815037 r X H) = E.v163401 r X := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have hdvd : E.P ^ r ∣ E.top := pow_dvd_pow _ (w639632 E hr)
  have e : ∀ n : ℕ, ((n % E.top : ℕ) : ZMod (E.P ^ r)) = (n : ZMod (E.P ^ r)) :=
    fun n => (ZMod.natCast_eq_natCast_iff' _ _ _).2 (Nat.mod_mod_of_dvd _ hdvd)
  funext o j
  rw [w662881 E r (E.w815037 r X H)]
  simp only [w541013.w815037]
  rw [ZMod.val_natCast, e, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

theorem w932677 {r : ℕ} (hr : (r : ℝ) ≤ E.Z ^ 3) (X : w131897 → w778835 E.w.D E.top)
    (H : w131897 → w778835 E.w.D (E.w430760 r)) (h : w369767 (fun o => (X o, H o))) : w369767 (E.w815037 r X H) := by
  haveI : NeZero (E.P ^ r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩
  have htop := v385934 E hr
  have w315701 := w162601 E hr X H h
  obtain ⟨hu, -⟩ := w920300.v476373.w815037 (E.v163401 r X) H w315701
  have key : ∀ (N : ℕ) [NeZero N], N = E.P ^ r * E.w430760 r →
      w369767 (fun o (j : E.w.D) => ((((E.v163401 r X o j).val + E.P ^ r * (H o j).val : ℕ)) : ZMod N)) := by
    intro N _ hN
    subst hN
    convert hu
  exact key E.top htop

end w920300.w541013.w481474

end

