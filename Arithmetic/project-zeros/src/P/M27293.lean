module

public import P.M95856
public import P.M09036
public import P.M71765
public import P.M56326
public import P.M11702
public import P.M77517
public import P.M43692
public import P.M88122

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w777362
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w396958

open Classical in
def w603930 (E : w541013 L) (r : ℕ) : w263970 L := fun τ j => if j < E.w646443 ∧ E.w889942 (τ, j) = (τ, j) then r else 0

open Classical in
def w517155 (W : (L ≃ₐ[ℚ] L) × ℕ) (r : ℕ) : w263970 L := fun τ j => if (τ, j) = W then r else 0

theorem w249488 (E : w541013 L) (τ : L ≃ₐ[ℚ] L) {j : ℕ} (h : E.w646443 - E.m₁ ≤ j) (hj : j < E.w646443) :
    E.w889942 (τ, j) = (τ, j) := by
  have hk : (E.w646443 - 1 - j) / E.m₁ = 0 := Nat.div_eq_of_lt (by have := E.w132638; omega)
  show (E.w196953⁻¹ ^ ((E.w646443 - 1 - j) / E.m₁) * τ, j + (E.w646443 - 1 - j) / E.m₁ * E.m₁) = (τ, j)
  rw [hk, pow_zero, one_mul, zero_mul, add_zero]

theorem w299395 (E : w541013 L) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.v908082) :
    V.2 < E.w646443 ∧ E.w646443 - E.m₁ ≤ V.2 ∧ E.w889942 V = V := by
  classical
  have hm := E.w132638
  simp only [w541013.v908082, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
    Finset.mem_range] at hV
  obtain ⟨⟨τ', j'⟩, hj', rfl⟩ := hV
  simp only at hj'
  have h1 := Nat.mod_add_div (E.w646443 - 1 - j') E.m₁
  have h3 := Nat.mod_lt (E.w646443 - 1 - j') (show 0 < E.m₁ by omega)
  rw [mul_comm] at h1
  have hlt : (E.w889942 (τ', j')).2 < E.w646443 := by
    show j' + (E.w646443 - 1 - j') / E.m₁ * E.m₁ < E.w646443
    omega
  have w112245 : E.w646443 - E.m₁ ≤ (E.w889942 (τ', j')).2 := by
    show E.w646443 - E.m₁ ≤ j' + (E.w646443 - 1 - j') / E.m₁ * E.m₁
    omega
  exact ⟨hlt, w112245, w249488 E _ w112245 hlt⟩

theorem w849238 (E : w541013 L) {a b : ℕ} (h : a ≤ b) : E.w368455 a ≤ E.w368455 b := by
  unfold w541013.w368455
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) E.g.w751549.le
  have hab : (a : ℝ) ≤ b := by exact_mod_cast h
  have hN : (0 : ℝ) ≤ E.N₁ := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hN) E.g.w890138.le

open Classical in
theorem v523710 (E : w541013 L) (σ : ℕ → ℝ) (r : ℕ) {V : (L ≃ₐ[ℚ] L) × ℕ} (hV : V ∈ E.v908082)
    (τ : L ≃ₐ[ℚ] L) (j k : ℕ) :
    E.w336639 (E.w409180 (fun _ => σ) r) V τ j k =
      if (τ, j) = V ∧ k < r then (σ k / (E.A : ℝ)).toNNReal else 0 := by
  obtain ⟨h1, -, h3⟩ := w299395 E hV
  simp only [w541013.w336639, w541013.w409180]
  by_cases hx : (τ, j) = V
  · subst hx
    have w860464 : j < E.w646443 := h1
    by_cases hk : k < r
    · rw [if_pos h3, if_pos ⟨w860464, h3, hk⟩, if_pos ⟨rfl, hk⟩]
    · rw [if_pos h3, if_neg (fun h => hk h.2.2), if_neg (fun h => hk h.2)]
  · rw [if_neg (show ¬((τ, j) = V ∧ k < r) from fun h => hx h.1)]
    split_ifs with ha hb
    · exact (hx (hb.2.1.symm.trans ha)).elim
    · rfl
    · rfl

theorem w962296 (E : w541013 L) {v : w556548 L} {f : w263970 L} (w573381 : ∀ τ j k, v τ j k ≤ 1)
    (hf : ∀ τ j k, v τ j k ≠ 0 → k < f τ j) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    E.w740982 v τ k μ ≤ E.v500975 f τ k μ := by
  simp only [w541013.w740982, w541013.v500975]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hk : k < f τ j
  · rw [if_pos hk]
    exact mul_le_of_le_one_left zero_le (w573381 τ j k)
  · have h0 : v τ j k = 0 := by
      by_contra h
      exact hk (hf τ j k h)
    rw [if_neg hk, h0, zero_mul]

theorem w989695 (E : w541013 L) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.w454603 (w603930 E r) V ≤ r := by
  classical
  unfold w541013.w454603
  rw [Finset.sum_eq_single V]
  · simp only [w603930]
    split_ifs <;> omega
  · intro b hb w632953
    simp only [Finset.mem_filter] at hb
    simp only [w603930]
    rw [if_neg]
    rintro ⟨_, hfix⟩
    exact w632953 (hfix.symm.trans hb.2)
  · intro hV
    simp only [w603930]
    rw [if_neg]
    rintro ⟨h1, h2⟩
    exact hV (Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr h1⟩, h2⟩)

theorem w067882 (E : w541013 L) (W : (L ≃ₐ[ℚ] L) × ℕ) (r : ℕ) (V : (L ≃ₐ[ℚ] L) × ℕ) :
    E.w454603 (w517155 W r) V ≤ r := by
  unfold w541013.w454603
  simp only [w517155, Prod.mk.eta, Finset.sum_ite_eq', Finset.sum_ite_eq]
  split_ifs <;> omega

theorem w028904 (E : w541013 L) {m r q : ℕ} (h : E.w450967 m (2 * r) q) : E.v886155 m r q := by
  obtain ⟨h1, h2, h3⟩ := h
  have w747623 : 1 ≤ E.Υ := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hP1 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have w907708 : E.Υ ^ 2 ≤ E.Υ ^ 4 := Nat.pow_le_pow_right w747623 (by norm_num)
  refine ⟨?_, ?_, h3⟩
  · have w965393 : (E.Υ : ℝ) ^ 2 ≤ (E.Υ : ℝ) ^ 4 := by exact_mod_cast w907708
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    by_cases hY : 0 ≤ E.sc.Y ^ m
    · exact (mul_le_mul_of_nonneg_left w965393 hY).trans h1
    · push_neg at hY
      nlinarith [mul_nonneg (neg_nonneg.mpr hY.le) (sq_nonneg (E.Υ : ℝ))]
  · calc E.P ^ r * E.Υ ^ 2 ≤ E.P ^ (2 * r) * E.Υ ^ 4 :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hP1 (by omega)) w907708
      _ ≤ q := h2

end w396958

open w396958 in
theorem v388482 (hH : v690086.w416668 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (X : w131897 → w778835 E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) →
      (∀ j, σ j - σ (j + 1) ≤ E.w368455 (E.w646443 - E.m₁)) →
      w668408 E.w E.sc m q → E.w450967 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → w369767 X →
      E.w348346 * (E.v908082.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 - E.g.β ^ 2 * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.A • E.ℛ.w293067 (E.w740982 (E.w409180 (fun _ => σ) r)) q X) (E.S.v885041 (E.v911147 σ r X)) := by
  intro k
  obtain ⟨k', c₁, hC⟩ := w161648 hH (k + 4)
  obtain ⟨c₂, hR⟩ := w219536 hH k'
  obtain ⟨c₃, hU⟩ := w825291 hH (k + 2)
  obtain ⟨c₄, hN⟩ := w091319 (L := L) 0
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun E hE m r q _ σ X hm hrm w677183 hmn hanti w492202 w732630 w424931 w800715 w223311
    w224482 w077494 hX => ?_⟩
  have w371426 : E.v364617 c₁ := hE.mono (by omega)
  have w463963 : E.v364617 c₂ := hE.mono (by omega)
  have w530396 : E.v364617 c₃ := hE.mono (by omega)
  have w486294 : E.v364617 c₄ := hE.mono (by omega)
  have hβ := E.g.w751549
  have w512847 : (100 : ℝ) ≤ E.Z := E.w472339
  have w019127 : 0 < E.Z := by linarith
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    show ((E.g.β * E.Z).toNNReal : ℝ) = _
    exact Real.coe_toNNReal _ (mul_pos hβ w019127).le
  have w921895 : (0 : ℝ) < E.A := by rw [hA]; exact mul_pos hβ w019127
  have w671926 : (E.A : ℝ) ≠ 0 := w921895.ne'
  have w311766 : ∀ j, 0 ≤ σ j := by
    intro j
    by_cases hj : j < r
    · have := hanti hj.le
      rw [w732630 r le_rfl] at this
      exact this
    · rw [w732630 j (by omega)]
  have w449104 : (r : ℝ) ≤ E.Z := le_trans (by exact_mod_cast hrm) w677183
  have w774565 : (r : ℝ) ≤ E.Z ^ 3 := w449104.trans (by nlinarith)
  have w930558 : E.v886155 m r q := w028904 E w224482
  have w668293 : ∀ V ∈ E.v908082, E.w348346 * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) - E.g.β * (E.Z ^ (k + 4))⁻¹ ≤
      E.S.b (E.ℛ.w293067 (E.w740982 (E.w336639 (E.w409180 (fun _ => σ) r) V)) q X) (E.S.v885041 (E.v911147 σ r X)) := by
    intro V hV
    obtain ⟨τ, i⟩ := V
    obtain ⟨hi, hlo, -⟩ := w299395 E hV
    have hi' : i < E.w646443 := hi
    have w888618 : E.w646443 - E.m₁ ≤ i := hlo
    have hv1 : ∀ τ' j k, E.w336639 (E.w409180 (fun _ => σ) r) (τ, i) τ' j k ≤ 1 := by
      intro τ' j k
      rw [v523710 E σ r hV]
      split_ifs
      · rw [← Real.toNNReal_one]
        exact Real.toNNReal_le_toNNReal ((div_le_one w921895).mpr (w492202 k))
      · exact zero_le_one
    have w486197 : ∀ τ' j k, E.w336639 (E.w409180 (fun _ => σ) r) (τ, i) τ' j (k + 1) ≤
        E.w336639 (E.w409180 (fun _ => σ) r) (τ, i) τ' j k := by
      intro τ' j k
      rw [v523710 E σ r hV, v523710 E σ r hV]
      split_ifs with h1 h2 h2
      · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (hanti (Nat.le_succ k)) w921895.le)
      · exact (h2 ⟨h1.1, Nat.lt_of_succ_lt h1.2⟩).elim
      · exact zero_le
      · exact le_rfl
    have hvm : ∀ τ' j k, m ≤ k → E.w336639 (E.w409180 (fun _ => σ) r) (τ, i) τ' j k = 0 := by
      intro τ' j k hk
      rw [v523710 E σ r hV, if_neg]
      rintro ⟨_, hk'⟩
      omega
    have w469077 := w528179.w958108 E hv1 w486197 hvm
    have hvf : ∀ τ' j k, E.w336639 (E.w409180 (fun _ => σ) r) (τ, i) τ' j k ≠ 0 →
        k < w517155 (τ, i) r τ' j := by
      intro τ' j k h
      rw [v523710 E σ r hV] at h
      split_ifs at h with hc
      · simp only [w517155]
        rw [if_pos hc.1]
        exact hc.2
      · exact (h rfl).elim
    have w918993 := hR E w463963 m r _ (w517155 (τ, i) r) hm w677183 hmn w774565
      (fun τ' j => by simp only [w517155]; split_ifs <;> omega) w469077
      (fun τ' j μ => w962296 E hv1 hvf τ' j μ) (fun V' => w067882 E (τ, i) r V')
    have hst : ∀ j, σ j - σ (j + 1) = 0 ∨
        (E.g.β / E.sc.T ≤ σ j - σ (j + 1) ∧ σ j - σ (j + 1) ≤ E.w368455 i) := by
      intro j
      by_cases hj : j < r
      · rcases w424931 j hj with h | h
        · exact Or.inl h
        · exact Or.inr ⟨h, (w800715 j).trans (w849238 E w888618)⟩
      · left
        rw [w732630 j (by omega), w732630 (j + 1) (by omega), sub_zero]
    have hc := hC E w371426 m m r q σ σ τ i _ X hm le_rfl hrm w677183 hmn hi' hanti
      (fun j => (w492202 j).trans_eq hA) w732630 w732630 (fun _ => le_rfl) hst ⟨hm, hmn, w677183, w469077, w223311⟩ w918993 w930558
      w077494 hX
    have hs : ∑ j ∈ Finset.range r,
        σ j * ((E.w336639 (E.w409180 (fun _ => σ) r) (τ, i) τ i j : ℝ≥0) : ℝ) =
        (∑ j ∈ Finset.range r, σ j ^ 2) / E.A := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [v523710 E σ r hV, if_pos ⟨rfl, Finset.mem_range.mp hj⟩,
        Real.coe_toNNReal _ (div_nonneg (w311766 j) w921895.le)]
      ring
    rw [hs] at hc
    exact hc
  have hvol : E.S.w907786 (E.S.v885041 (E.v911147 σ r X)) = 0 := (E.S.v485645.w453492 (E.v911147 σ r X) (E.v911147 σ r X)).2.1
  have w198819 := hN E w486294 m r q σ X hanti w492202 w732630 w223311 w224482 hX
  have hd : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ E.Z := by
    have hP : (0 : ℝ) < (E.P : ℝ) := by exact_mod_cast (show 0 < E.P from E.p.1.P.prop.pos)
    have h1 : Real.log ((E.P : ℝ) ^ Fintype.card E.w.D) ≤ Real.log E.Z :=
      Real.log_le_log (by positivity) E.pow_le
    rw [Real.log_pow] at h1
    have h2 := Real.log_le_sub_one_of_pos w019127
    linarith
  have w011886 : 0 ≤ Real.log (E.P : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ E.P from E.p.1.P.prop.one_lt.le))
  have w249263 : ∑ j ∈ Finset.range r, σ j ^ 2 ≤ E.Z * (E.A : ℝ) ^ 2 := by
    calc ∑ j ∈ Finset.range r, σ j ^ 2 ≤ ∑ j ∈ Finset.range r, (E.A : ℝ) ^ 2 :=
          Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (w311766 j) (w492202 j) 2
      _ = r * (E.A : ℝ) ^ 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ E.Z * (E.A : ℝ) ^ 2 := mul_le_mul_of_nonneg_right w449104 (by positivity)
  have hs0 : 0 ≤ ∑ j ∈ Finset.range r, σ j ^ 2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  have w254702 : w225675 (E.v911147 σ r X) ≤ E.A * E.Z ^ 2 := by
    rw [pow_zero, inv_one, mul_one] at w198819
    have hD0 : 0 ≤ (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) := by positivity
    have h1 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 ≤
        E.Z * (E.Z * (E.A : ℝ) ^ 2) :=
      mul_le_mul hd w249263 hs0 w019127.le
    have w393177 : E.g.β ≤ E.A := by rw [hA]; nlinarith
    have w117257 : E.g.β ^ 2 ≤ (E.A : ℝ) ^ 2 := pow_le_pow_left₀ hβ.le w393177 2
    have hZ2 : 2 * E.Z ^ 2 ≤ E.Z ^ 4 := by nlinarith
    have w142865 : (E.A : ℝ) ^ 2 * (2 * E.Z ^ 2) ≤ (E.A : ℝ) ^ 2 * E.Z ^ 4 :=
      mul_le_mul_of_nonneg_left hZ2 (sq_nonneg _)
    have hA1 : (E.A : ℝ) ^ 2 ≤ (E.A : ℝ) ^ 2 * E.Z ^ 2 :=
      le_mul_of_one_le_right (sq_nonneg _) (by nlinarith)
    have w143865 : 0 ≤ w225675 (E.v911147 σ r X) := w603083 _
    by_contra hcon
    push_neg at hcon
    have := mul_self_lt_mul_self (by positivity) hcon
    nlinarith
  have hdist : dist (E.S.v885041 (E.v911147 σ r X)) v887503.o ≤ E.A * E.Z ^ 2 := by
    have h0 := E.S.v485645.w128974 (E.v911147 σ r X)
    calc dist (E.S.v885041 (E.v911147 σ r X)) v887503.o = w225675 (E.v911147 σ r X).w219048 := h0
      _ ≤ w225675 (E.v911147 σ r X) := w560912.w257955 E.S.v485645.w136977 _
      _ ≤ E.A * E.Z ^ 2 := w254702
  have w663229 : ∀ τ j k, E.w409180 (fun _ => σ) r τ j k ≤ 1 :=
    fun τ j k => w528179.w282824 E (σ := fun _ => σ) r (fun _ _ k => w492202 k) τ j k
  have w929020 : ∀ τ j k, E.w409180 (fun _ => σ) r τ j (k + 1) ≤ E.w409180 (fun _ => σ) r τ j k :=
    fun τ j k => w528179.w221432 E (σ := fun _ => σ) r (fun _ _ => hanti) τ j k
  have w070237 : ∀ τ j k, m ≤ k → E.w409180 (fun _ => σ) r τ j k = 0 :=
    fun τ j k hk => w528179.w153292 E _ (by omega : r ≤ k) τ j
  have w029845 := w528179.w958108 E w663229 w929020 w070237
  have w468780 : ∀ τ j k, E.w409180 (fun _ => σ) r τ j k ≠ 0 → k < w603930 E r τ j := by
    intro τ j k h
    simp only [w541013.w409180] at h
    split_ifs at h with hc
    · simp only [w603930]
      rw [if_pos ⟨hc.1, hc.2.1⟩]
      exact hc.2.2
    · exact (h rfl).elim
  have w623420 := hU E w530396 m r q (E.w409180 (fun _ => σ) r) (w603930 E r) X (E.S.v885041 (E.v911147 σ r X)) hm w677183 hmn w774565
    (fun τ j => by simp only [w603930]; split_ifs <;> omega) w029845
    (fun τ j μ => w962296 E w663229 w468780 τ j μ) (fun V => w989695 E r V) w223311 w930558 hX hvol hdist
  have w738232 := Finset.sum_le_sum w668293
  rw [Finset.sum_const, nsmul_eq_mul] at w738232
  have hsum : (E.v908082.card : ℝ) * (E.w348346 * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) -
      E.g.β * (E.Z ^ (k + 4))⁻¹) - E.g.β * (E.Z ^ (k + 2))⁻¹ ≤
      E.S.b (E.ℛ.w293067 (E.w740982 (E.w409180 (fun _ => σ) r)) q X) (E.S.v885041 (E.v911147 σ r X)) := by
    linarith
  clear hC hR hU hN w668293
  have w239453 : E.S.b (E.A • E.ℛ.w293067 (E.w740982 (E.w409180 (fun _ => σ) r)) q X) (E.S.v885041 (E.v911147 σ r X)) =
      (E.A : ℝ) * E.S.b (E.ℛ.w293067 (E.w740982 (E.w409180 (fun _ => σ) r)) q X) (E.S.v885041 (E.v911147 σ r X)) := by
    have h := E.S.v485645.w110835 E.A 0 (E.ℛ.w293067 (E.w740982 (E.w409180 (fun _ => σ) r)) q X) (E.S.v885041 (E.v911147 σ r X))
    rw [w560912.w352774] at h
    exact h
  have ht : (E.v908082.card : ℝ) ≤ E.Z ^ 2 := w481474.w461517 E
  have key : E.Z * ((E.v908082.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) ≤ (E.Z ^ k)⁻¹ := by
    have w964064 : E.Z * ((E.v908082.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) =
        (E.Z ^ k)⁻¹ * (((E.v908082.card : ℝ) + E.Z ^ 2) / E.Z ^ 3) := by
      have w806963 : E.Z ^ k ≠ 0 := pow_ne_zero _ w019127.ne'
      rw [pow_add, pow_add]
      field_simp
    rw [w964064]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (by positivity)]
    have h2 : E.Z ^ 2 * 2 ≤ E.Z ^ 2 * E.Z := mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)
    nlinarith
  have w610600 : (E.A : ℝ) * E.g.β = E.g.β ^ 2 * E.Z := by rw [hA]; ring
  have w032394 : (E.A : ℝ) * E.g.β * ((E.v908082.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) ≤
      E.g.β ^ 2 * (E.Z ^ k)⁻¹ := by
    rw [w610600, mul_assoc]
    exact mul_le_mul_of_nonneg_left key (sq_nonneg _)
  have hAs : (E.A : ℝ) * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) = ∑ j ∈ Finset.range r, σ j ^ 2 := by
    field_simp
  have w180622 : (E.A : ℝ) * ((E.v908082.card : ℝ) * (E.w348346 * ((∑ j ∈ Finset.range r, σ j ^ 2) / E.A) -
      E.g.β * (E.Z ^ (k + 4))⁻¹) - E.g.β * (E.Z ^ (k + 2))⁻¹) =
      E.w348346 * (E.v908082.card : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 -
        (E.A : ℝ) * E.g.β * ((E.v908082.card : ℝ) * (E.Z ^ (k + 4))⁻¹ + (E.Z ^ (k + 2))⁻¹) := by
    linear_combination (E.w348346 * (E.v908082.card : ℝ)) * hAs
  have hfin := mul_le_mul_of_nonneg_left hsum w921895.le
  rw [w239453]
  linarith

end w920300.w541013.w777362

end
