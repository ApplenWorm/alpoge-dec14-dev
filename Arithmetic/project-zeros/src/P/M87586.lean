module

public import P.M33619

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w305454
open v747052 v747052.Sub

theorem w076769 {h g : ℝ → ℝ} (hh : Integrable h) (hg : Antitone g)
    (w586492 : ∀ a, 0 ≤ g a)
    {c δ : ℝ} (hδ : 0 ≤ δ) (h₁ : ∀ a, a ≤ c → h a ≤ 0) (h₂ : ∀ a, c < a → h a ≤ g (a - δ) - g a) :
    ∫ a, h a ≤ δ * g (c - δ) := by
  have w700477 : ∀ T, c ≤ T → ∫ a in c..T, h a ≤ δ * g (c - δ) := fun T hT => by
    have hgs : IntervalIntegrable (fun a => g (a - δ)) volume c T :=
      (hg.comp_monotone fun _ _ hab => sub_le_sub_right hab δ).intervalIntegrable
    refine (intervalIntegral.integral_mono_on_of_le_Ioo hT hh.intervalIntegrable
      (hgs.sub hg.intervalIntegrable) fun a ha => h₂ a ha.1).trans ?_
    rw [intervalIntegral.integral_sub hgs hg.intervalIntegrable,
      intervalIntegral.integral_comp_sub_right g δ,
      intervalIntegral.integral_interval_sub_interval_comm hg.intervalIntegrable
        hg.intervalIntegrable hg.intervalIntegrable]
    have h1 := intervalIntegral.integral_mono_on (μ := volume) (sub_le_self c hδ)
      hg.intervalIntegrable intervalIntegrable_const fun a (ha : a ∈ Set.Icc (c - δ) c) => hg ha.1
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel] at h1
    linarith [intervalIntegral.integral_nonneg (μ := volume) (sub_le_self T hδ) fun a _ => w586492 a]
  rw [← integral_add_compl (s := Set.Iic c) measurableSet_Iic hh, Set.compl_Iic]
  linarith [setIntegral_nonpos (μ := volume) measurableSet_Iic h₁, le_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi c hh.integrableOn tendsto_id)
    (Filter.eventually_atTop.2 ⟨c, w700477⟩)]
variable {K : Type} [Field K] {M : w322504.{0} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def w752587 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) : M.Sub ρ :=
  v814383 (w837720 K v) fun i => (y i).step (a - β i)

theorem w619263 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) :
    w704412 v y β a = w322504.w553964 (w752587 v y β a) - if a < 0 then (Fintype.card ρ : ℝ) else 0 := by
  unfold w704412 w752587
  rw [w828466]
theorem w836522 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : Antitone (w752587 v y β) := by
  exact fun a a' w824370 => v199028 _ fun i => (y i).anti (by linarith)
theorem w128012 (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (a : ℝ) (i : κ) :
    ((y i).step (a - β i)).v345744 (fun j => (v j i : K)) ≤ w752587 v y β a := by
  exact w603152 (M := M.tov747052) (w837720 K v) (fun i => (y i).step (a - β i)) i
theorem w745615 [DecidableEq ρ] (hm : M.v296260 = 1) {v : Matrix ρ κ ℤ} (w573381 : w803745 v)
    {y : κ → M.F}
    {β sh : κ → ℝ} (w800729 : ∀ β', w083718 v y β + ∑ i, sh i * (β' i - β i) ≤ w083718 v y β') (k : κ) {g : ℝ → ℝ}
    (hg : Antitone g) (w586492 : ∀ a, 0 ≤ g a) {c δ : ℝ} (hδ : 0 < δ)
    (h₁ : ∀ a, a ≤ c → ((y k).step (a - δ - β k)).v345744 (fun j => (v j k : K)) ≤ w752587 v y β a)
    (h₂ : ∀ a, c < a → w322504.w553964 (M := M)
      (w752587 v y β a ⊔ ((y k).step (a - δ - β k)).v345744 fun j => (v j k : K)) -
      w322504.w553964 (w752587 v y β a) ≤ g (a - δ) - g a) : sh k ≤ g (c - δ) := by
  classical
  obtain ⟨β', hβ'⟩ : ∃ β' : κ → ℝ, β' = β + Pi.single k δ := ⟨_, rfl⟩
  have hs : ∀ a, w322504.w553964 (w752587 v y β' a) ≤
      w322504.w553964 (w752587 v y β a ⊔ ((y k).step (a - δ - β k)).v345744 fun j => (v j k : K)) := fun a =>
    w322504.w367611.monotone <| v011502 fun i => by
      by_cases hi : i = k
      · rw [hi, show a - β' k = a - δ - β k by rw [hβ', Pi.add_apply, Pi.single_eq_same]; ring]
        exact le_sup_right
      · rw [show β' i = β i by simp [hβ', hi]]
        exact (w128012 v y β a i).trans le_sup_left
  have hi := w076769
    ((w356496 hm w573381 y β').sub (w356496 hm w573381 y β)) hg w586492 hδ.le
    (fun a ha => by
      have := hs a
      rw [sup_eq_left.2 (h₁ a ha)] at this
      simp only [Pi.sub_apply, w619263]; linarith)
    (fun a ha => by simp only [Pi.sub_apply, w619263]; linarith [hs a, h₂ a ha])
  rw [integral_sub' (w356496 hm w573381 y β') (w356496 hm w573381 y β)] at hi
  have := w800729 β'
  rw [show ∑ i, sh i * (β' i - β i) = sh k * δ by simp [hβ', Pi.single_apply, mul_ite]] at this
  unfold w083718 at this
  exact le_of_mul_le_mul_right (by linarith) hδ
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
    w803745 (Matrix.fromCols (1 : Matrix ρ ρ ℤ) v) := by
  exact fun j => ⟨.inl j, fun j' => by simp [Matrix.one_apply]⟩
omit [Fintype ρ] [Fintype κ] in
theorem w142857 [DecidableEq ρ] (v : Matrix ρ κ ℤ) (j : ρ) :
    (fun j' => ((Matrix.fromCols (1 : Matrix ρ ρ ℤ) v j' (.inl j) : ℤ) : K)) =
      fun j' => (1 : Matrix ρ ρ K) j' j := by
  funext j'
  simp [Matrix.one_apply]
namespace w527235
variable [DecidableEq ρ] {n : ℕ} {y : ρ → M.F} {b : ρ → ℝ} {v : Matrix ρ (Fin n) ℤ}
  {S : ℕ → M.Sub ρ}
  (h : w527235 y b v S) {ξ : ℝ≥0} (hξ : ξ ≠ 0) {ϑ : ℝ} (w370961 : 0 < ϑ)
include h

theorem v330263 (i : Fin n) : S i ≤ S (i + 1) := by
  rw [h.succ i]; exact le_sup_left
theorem mono {i k : ℕ} (hik : i ≤ k) (hk : k ≤ n) : S i ≤ S k := by
  induction k, hik using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact (ih (by omega)).trans (h.v330263 ⟨m, by omega⟩)
theorem w417406 (i : Fin n) : v345744 (fun j => (v j i : K)) ⊤ ≤ S (i + 1) := by
  rw [h.succ i]; exact le_sup_right
theorem w418248 (hm : M.v296260 = 1) :
    ∑ k, Sum.elim (fun j => w322504.w553964 ((y j).step (b j)))
      (fun i : Fin n => w322504.w553964 (S (i + 1)) - w322504.w553964 (S i)) k = Fintype.card ρ := by
  have e := Finset.sum_range_sub (fun i => w322504.w553964 (S i)) n
  rw [h.last, w322504.w038050, hm, mul_one, h.zero, w249581, ← Fin.sum_univ_eq_sum_range] at e
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  linarith
include hξ w370961

theorem w227406 {k : ℕ} (hk : k ≤ n) {a : ℝ} (ha : a ≤ -(ϑ * k)) :
    S k ≤ w752587 (Matrix.fromCols 1 v) (w855197 n y ξ) (w580392 n b ξ ϑ) a := by
  induction k with
  | zero =>
    refine h.zero.le.trans (v011502 fun j => ?_)
    have hj := w128012 (Matrix.fromCols 1 v) (w855197 n y ξ) (w580392 n b ξ ϑ) a (.inl j)
    rw [w142857] at hj
    simp only [w855197, w580392, Sum.elim_inl, w560912.w927538 hξ] at hj
    refine (w766337 _ ((y j).anti ?_)).trans hj
    rw [div_le_iff₀ (mod_cast pos_iff_ne_zero.2 hξ)]
    linarith [show a ≤ 0 by simpa using ha]
  | succ m ih =>
    have hm' : m < n := by omega
    refine (h.succ ⟨m, hm'⟩).le.trans
      (sup_le (ih (by omega) (ha.trans (by push_cast; linarith))) ?_)
    have hc := w128012 (Matrix.fromCols 1 v) (w855197 n y ξ) (w580392 n b ξ ϑ) a (.inr ⟨m, hm'⟩)
    have hz : a - w580392 n b ξ ϑ (.inr ⟨m, hm'⟩) ≤ 0 := by
      simp only [w580392, Sum.elim_inr, Fin.val_mk]; push_cast at ha; linarith
    rwa [show w855197 n y ξ (.inr ⟨m, hm'⟩) = 0 from rfl, w560912.w767154, if_pos hz] at hc
variable (hm : M.v296260 = 1) {sh : ρ ⊕ Fin n → ℝ}
  (w800729 : ∀ β', w083718 (Matrix.fromCols 1 v) (w855197 n y ξ) (w580392 n b ξ ϑ) +
      ∑ i, sh i * (β' i - w580392 n b ξ ϑ i) ≤
    w083718 (Matrix.fromCols 1 v) (w855197 n y ξ) β')
include hm w800729

theorem w900691 (i : Fin n) : sh (.inr i) ≤ w322504.w553964 (S (i + 1)) - w322504.w553964 (S i) := by
  have hD0 : 0 ≤ w322504.w553964 (S (i + 1)) - w322504.w553964 (S i) :=
    sub_nonneg.2 (w322504.w367611.monotone (h.v330263 i))
  refine (w745615
    (g := fun a => if a ≤ -(ϑ * ((i : ℕ) + 1)) then w322504.w553964 (S (i + 1)) - w322504.w553964 (S i) else 0)
    (c := -(ϑ * ((i : ℕ) + 1))) hm (w060065 v) w800729 (.inr i)
    (fun a a' _ => by beta_reduce; split_ifs <;> linarith)
    (fun a => by beta_reduce; split_ifs <;> linarith)
    w370961 (fun a ha => (w766337 _ le_top).trans ((h.w417406 i).trans
      (h.w227406 hξ w370961 (k := (i : ℕ) + 1) i.isLt (by push_cast; linarith)))) fun a ha => ?_).trans
    (by rw [if_pos (by linarith)])
  beta_reduce
  by_cases ha' : a ≤ -(ϑ * (i : ℕ))
  · rw [if_pos (by linarith), if_neg (not_le.2 ha)]
    exact (sub_le_sub_right
      (w322504.w367611.monotone (sup_le_sup_left (w766337 _ le_top) _)) _).trans
      ((w498955 (h.w227406 hξ w370961 i.isLt.le ha') (v345744 (fun j => (v j i : K)) ⊤)).trans_eq
        (by rw [← h.succ i, sub_zero]))
  · push_neg at ha'
    have hz : ¬ (a - ϑ - w580392 n b ξ ϑ (.inr i) ≤ 0) := by
      simp only [w580392, Sum.elim_inr]; push_neg; linarith
    rw [if_neg (not_le.2 (by linarith)), if_neg (not_le.2 ha),
      show w855197 n y ξ (.inr i) = 0 from rfl, w560912.w767154, if_neg hz,
      sup_eq_left.2 ((w766337 _ bot_le).trans
        (w128012 (Matrix.fromCols 1 v) (w855197 n y ξ) (w580392 n b ξ ϑ) a (.inr i)))]
    simp
theorem w399574 (j : ρ) : sh (.inl j) ≤ w322504.w553964 ((y j).step (b j - (ϑ * n + 1) / ξ)) := by
  refine (w745615 (g := fun a => w322504.w553964 ((y j).step ((a - w580392 n b ξ ϑ (.inl j)) / ξ)))
    (c := -(ϑ * n)) (δ := 1) hm (w060065 v) w800729 (.inl j)
    (fun a a' w824370 => w322504.w367611.monotone ((y j).anti (by gcongr)))
    (fun a => w322504.w847496 _) one_pos
    (fun a ha => le_top.trans (h.last.symm.le.trans (h.w227406 hξ w370961 le_rfl ha)))
    fun a _ => ?_).trans
    (le_of_eq ?_)
  · have hb := w128012 (Matrix.fromCols 1 v) (w855197 n y ξ) (w580392 n b ξ ϑ) a (.inl j)
    simp only [w855197, Sum.elim_inl, w560912.w927538 hξ] at hb ⊢
    exact w457705 _ ((y j).anti (by gcongr; linarith)) hb
  · congr 2
    simp only [w580392, Sum.elim_inl]
    field_simp
    ring
end w527235

theorem w941091 (y : M.F) (b : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ => w322504.w553964 (y.step (b - c / Real.exp t))) atTop
      (𝓝 (w322504.w553964 (y.step b))) := by
  have hanti : Antitone fun t : ℝ => y.step (b - c / Real.exp t) := fun s t hst =>
    y.anti (by gcongr)
  have e : ⨅ t : ℝ, y.step (b - c / Real.exp t) = y.step b := by
    refine le_antisymm ?_ (le_iInf fun t => y.anti (by linarith [div_pos hc (Real.exp_pos t)]))
    rw [y.left b]
    refine le_iInf₂ fun b' hb' => iInf_le_of_le (Real.log (c / (b - b'))) (y.anti ?_)
    rw [Real.exp_log (div_pos hc (sub_pos.2 hb')), div_div_cancel₀ hc.ne']
    linarith
  have := w694147.w630051 hanti
  rwa [e] at this
end w305454
end w357961
