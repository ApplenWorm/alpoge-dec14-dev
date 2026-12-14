module

public import P.M33619

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w305454
open v747052 v747052.Sub

theorem w076769 {h g : ℝ → ℝ} (hh : Integrable h) (hg : Antitone g) (w586492 : ∀ a, 0 ≤ g a)
    {c δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ∀ a, a ≤ c → h a ≤ 0) (h₂ : ∀ a, c < a → h a ≤ g (a - δ) - g a) :
    ∫ a, h a ≤ δ * g (c - δ) := by
  have hi : ∀ a b, IntervalIntegrable g volume a b := fun a b => hg.intervalIntegrable
  have hi' : ∀ a b, IntervalIntegrable (fun t => g (t - δ)) volume a b := fun a b =>
    Antitone.intervalIntegrable fun s t hst => hg (sub_le_sub_right hst δ)
  have left : ∫ a in Set.Iic c, h a ≤ 0 := setIntegral_nonpos measurableSet_Iic h₁
  have right : ∫ a in Set.Ioi c, h a ≤ δ * g (c - δ) := by
    refine le_of_tendsto (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id) ?_
    filter_upwards [eventually_ge_atTop c] with r hr
    have e₁ : ∫ a in c..r, h a ≤ ∫ a in c..r, (g (a - δ) - g a) :=
      intervalIntegral.integral_mono_on_of_le_Ioo hr hh.intervalIntegrable ((hi' c r).sub (hi c r))
        fun a ha => h₂ a ha.1
    rw [intervalIntegral.integral_sub (hi' c r) (hi c r), intervalIntegral.integral_comp_sub_right] at e₁
    have e₂ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) c) (hi c r)
    have e₃ := intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) (r - δ)) (hi (r - δ) r)
    have e₄ : 0 ≤ ∫ a in (r - δ)..r, g a := intervalIntegral.integral_nonneg (by linarith) fun a _ => w586492 a
    have e₅ : ∫ a in (c - δ)..c, g a ≤ ∫ _ in (c - δ)..c, g (c - δ) :=
      intervalIntegral.integral_mono_on (by linarith) (hi _ _) intervalIntegrable_const fun a ha => hg ha.1
    rw [intervalIntegral.integral_const, sub_sub_cancel, smul_eq_mul] at e₅
    change ∫ a in c..r, h a ≤ _
    linarith
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := c) hh.integrableOn hh.integrableOn]
  linarith

variable {K : Type} [Field K] {M : w322504.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def w752587 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  v814383 (w837720 K v) fun i => (y i).step (a - β i)

theorem w619263 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    w704412 v y β a = w322504.w553964 (w752587 v y β a) - if a < 0 then (Fintype.card ρ : ℝ) else 0 := by
  rw [w704412, w828466, w752587]

theorem w836522 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (w752587 v y β) :=
  fun _ _ h => v199028 _ fun i => (y i).anti (sub_le_sub_right h _)

theorem w128012 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).v345744 (fun j => (v j i : K)) ≤ w752587 v y β a :=
  w603152 (w837720 K v) (fun i => (y i).step (a - β i)) i

theorem w745615 [DecidableEq ρ] (hm : M.v296260 = 1) {v : Matrix ρ κ ℤ} (w573381 : w803745 v) {y : κ → M.F}
    {β sh : κ → ℝ} (w800729 : ∀ β', w083718 v y β + ∑ i, sh i * (β' i - β i) ≤ w083718 v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (w586492 : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).v345744 (fun j => (v j k : K)) ≤ w752587 v y β a)
    (h₂ : ∀ a, c < a → w322504.w553964 (M := M) (w752587 v y β a ⊔ ((y k).step (a - δ - β k)).v345744 fun j => (v j k : K)) -
      w322504.w553964 (w752587 v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  set β' := Function.update β k (β k + δ) with hβ'
  have hsum : ∑ i, sh i * (β' i - β i) = sh k * δ := by
    rw [Finset.sum_eq_single k (fun i _ hi => by simp [hβ', hi]) (by simp)]
    simp [hβ']
  have hle : ∀ a, w752587 v y β' a ≤ w752587 v y β a ⊔ ((y k).step (a - δ - β k)).v345744 fun j => (v j k : K) :=
    fun a => v011502 fun i => by
      by_cases hi : i = k
      · subst hi
        rw [show a - β' i = a - δ - β i by simp [hβ']; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (w128012 v y β a i).trans le_sup_left
  have hint := w356496 hm w573381 y
  have key := w076769 ((hint β').sub (hint β)) hg w586492 hδ.le (c := c) (fun a ha => ?_) fun a ha => ?_
  · have h := w800729 β'
    simp only [Pi.sub_apply] at key
    rw [integral_sub (hint β') (hint β)] at key
    rw [hsum, w083718, w083718] at h
    exact le_of_mul_le_mul_right (by linarith) hδ
  · have := w322504.w168669 ((hle a).trans (sup_le le_rfl (h₁ a ha)))
    simp only [Pi.sub_apply, w619263]
    linarith
  · have := w322504.w168669 (hle a)
    have := h₂ a ha
    simp only [Pi.sub_apply, w619263]
    linarith

structure w527235 [DecidableEq ρ] {n : ℕ} (y : ρ → M.F) (b : ρ → ℝ) (v : Matrix ρ (Fin n) ℤ)
    (S : ℕ → M.Sub ρ) : Prop where
  zero : S 0 = v814383 1 fun j => (y j).step (b j)
  succ : ∀ i : Fin n, S (i + 1) = S i ⊔ v345744 (fun j => (v j i : K)) ⊤
  last : S n = ⊤

def w855197 (n : ℕ) (y : ρ → M.F) (ξ : ℝ≥0) : ρ ⊕ Fin n → M.F := Sum.elim (fun j => ξ • y j) fun _ => 0

def w580392 (n : ℕ) (b : ρ → ℝ) (ξ ϑ : ℝ) : ρ ⊕ Fin n → ℝ :=
  Sum.elim (fun j => -(ξ * b j)) fun i => -(ϑ * ((i : ℕ) + 1))

omit [Fintype ρ] [Fintype κ] in
theorem w060065 [DecidableEq ρ] (v : Matrix ρ κ ℤ) :
    w803745 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) := fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩

omit [Fintype ρ] [Fintype κ] in
theorem w142857 [DecidableEq ρ] (v : Matrix ρ κ ℤ) (j : ρ) :
    (fun j' => ((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j' (.inl j) : ℤ) : K)) =
      fun j' => (1 : Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]

namespace w527235
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ} {S : ℕ → M.Sub ρ}
  (h : w527235 y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (w370961 : 0 < ϑ)
include h

theorem v330263 (i : Fin n) : S i ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_left

theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (by omega)).trans (h.v330263 ⟨k, hk⟩)

theorem w417406 (i : Fin n) : v345744 (fun j => (v j i : K)) ⊤ ≤ S (i + 1) := (h.succ i).symm ▸ le_sup_right

theorem w418248 (hm : M.v296260 = 1) :
    ∑ k, Sum.elim (fun j => w322504.w553964 ((y j).step (b j)))
      (fun i : Fin n => w322504.w553964 (S (i + 1)) - w322504.w553964 (S i)) k = Fintype.card ρ := by
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [Fin.sum_univ_eq_sum_range (fun i => w322504.w553964 (S (i + 1)) - w322504.w553964 (S i)),
    Finset.sum_range_sub (fun i => w322504.w553964 (S i)), h.zero, h.last, w249581, w322504.w038050, hm]
  ring

include hξ w370961

theorem w227406 {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ w752587 (Matrix.fromCols 1 v) (w855197 n y ξ) (w580392 n b ξ ϑ) a := by
  have w474137 : (0 : ℝ) < ξ := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hξ)
  induction k with
  | zero =>
    rw [h.zero]
    refine v011502 fun j => le_trans ?_ (w128012 _ _ _ a (.inl j))
    rw [w142857]
    refine w766337 _ ?_
    simp only [w855197, w580392, Sum.elim_inl, w560912.w927538 hξ]
    refine (y j).anti ?_
    rw [div_le_iff₀ w474137]
    simp only [Nat.cast_zero, mul_zero, neg_zero] at ha
    linarith
  | succ k ih =>
    push_cast at ha
    rw [h.succ ⟨k, hk⟩]
    refine sup_le (ih (by omega) (by linarith)) (le_trans ?_ (w128012 _ _ _ a (.inr ⟨k, hk⟩)))
    refine w766337 _ ?_
    simp only [w855197, w580392, Sum.elim_inr, w560912.w767154]
    rw [ite_eq_left (by linarith)]

variable (hm : M.v296260 = 1) {sh : ρ ⊕ Fin n → ℝ}
  (w800729 : ∀ β', w083718 (Matrix.fromCols 1 v) (w855197 n y ξ) (w580392 n b ξ ϑ) + ∑ i, sh i * (β' i - w580392 n b ξ ϑ i) ≤
    w083718 (Matrix.fromCols 1 v) (w855197 n y ξ) β')
include hm w800729

theorem w900691 (i : Fin n) : sh (.inr i) ≤ w322504.w553964 (S (i + 1)) - w322504.w553964 (S i) := by
  have hC : 0 ≤ w322504.w553964 (S (i + 1)) - w322504.w553964 (S i) := sub_nonneg.2 (w322504.w168669 (h.v330263 i))
  set C := w322504.w553964 (S (i + 1)) - w322504.w553964 (S i) with w517777
  set c : ℝ := -(ϑ * ((i : ℕ) + 1)) with hc
  have hg : Antitone fun a : ℝ => if a ≤ c then C else 0 := fun a a' w824370 => by
    by_cases h' : a' ≤ c
    · simp [h', w824370.trans h']
    · simp only [h', ite_false]
      split_ifs
      exacts [hC, le_rfl]
  have key := w745615 hm (w060065 v) w800729 (.inr i) hg (fun a => by split_ifs; exacts [hC, le_rfl])
    (c := c) w370961 (fun a ha => ?_) fun a ha => ?_
  · rwa [ite_eq_left (by linarith)] at key
  · exact (w766337 _ le_top).trans ((h.w417406 i).trans (h.w227406 hξ w370961 i.2 (by push_cast; exact ha)))
  · rw [ite_eq_right ha.not_ge, sub_zero]
    simp only [w855197, Sum.elim_inr, w560912.w767154, show w580392 n b ξ ϑ (.inr i) = c from rfl, sub_nonpos]
    split_ifs with ha'
    · refine (w498955 (h.w227406 hξ w370961 i.2.le (by linarith)) _).trans ?_
      rw [w517777, h.succ i]
      exact le_rfl
    · rw [v345744, v747052.Sub.v985778, sup_bot_eq, sub_self]

theorem w399574 (j : ρ) : sh (.inl j) ≤ w322504.w553964 ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  have w474137 : (ξ : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hξ
  have hanti : Antitone fun a => (w855197 n y ξ (.inl j)).step (a - w580392 n b ξ ϑ (.inl j)) :=
    fun _ _ w824370 => (w855197 n y ξ (.inl j)).anti (sub_le_sub_right w824370 _)
  have key := w745615 hm (w060065 v) w800729 (.inl j)
    (g := fun a => w322504.w553964 ((w855197 n y ξ (.inl j)).step (a - w580392 n b ξ ϑ (.inl j))))
    (fun _ _ w824370 => w322504.w168669 (hanti w824370)) (fun _ => w322504.w847496 _) (c := -(ϑ * n)) one_pos
    (fun a ha => le_top.trans (h.last ▸ h.w227406 hξ w370961 le_rfl ha))
    fun a _ => w457705 _ (hanti (sub_le_self a zero_le_one)) (w128012 _ _ _ a _)
  simp only [w855197, w580392, Sum.elim_inl, w560912.w927538 hξ] at key
  convert key using 3
  field_simp
  ring
end w527235

theorem w941091 (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => w322504.w553964 (y.step (b - c / Real.exp t))) atTop (𝓝 (w322504.w553964 (y.step b))) := by
  have hanti : Antitone fun t : ℝ => y.step (b - c / Real.exp t) := fun s t hst =>
    y.anti (sub_le_sub_left (div_le_div_of_nonneg_left hc.le (Real.exp_pos s) (Real.exp_le_exp.2 hst)) b)
  have e : ⨅ t : ℝ, y.step (b - c / Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (sub_le_self b (by positivity)))
    rw [y.left b]
    refine le_iInf₂ fun a ha => iInf_le_of_le (Real.log (c / (b - a))) (le_of_eq ?_)
    have hab : 0 < b - a := sub_pos.2 ha
    rw [Real.exp_log (by positivity)]
    congr 1
    field_simp
    ring
  exact e ▸ w694147.w630051 hanti

end w305454
end w357961
