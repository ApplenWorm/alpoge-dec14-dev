module

public import P.M85829
public import P.M80717

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961
open w903466 w081155
universe u

variable {K : Type} [Field K] {M : w322504.{u} K} {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ]
  {v : Matrix ρ κ ℤ}

theorem w792011 (w573381 : w803745 v) (y : κ → M.F) (β : κ → ℝ) :
    w023178 fun b => w104239 v fun i => (y i).step (b - β i) :=
  w560912.w022878 (w646740 v) (w581486 w573381) (w160644 v) (w225972 v)
    fun i => (y i).v933416 (β i)

def w830773 (w573381 : w803745 v) (y : κ → M.F) (β : κ → ℝ) : w560912 (M.Sub ρ) :=
  w560912.v376620 (fun b => w104239 v fun i => (y i).step (b - β i)) (w792011 w573381 y β)

theorem w051043 (w573381 : w803745 v) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) :
    (w830773 w573381 y β).step b = w104239 v fun i => (y i).step (b - β i) := rfl

theorem w239925 (w573381 : w803745 v) {y : κ → M.F} {β : κ → ℝ} {b : ℝ} {S : M.Sub ρ} :
    (w830773 w573381 y β).step b ≤ S ↔ ∀ i, v747052.Sub.v345744 (fun j => (v j i : K)) ((y i).step (b - β i)) ≤ S :=
  iSup_le_iff

omit [DecidableEq ρ] in
theorem w414012 (hm : M.v296260 = 1) : v296260 (M.Sub ρ) = Fintype.card ρ := by
  rw [← mul_one (Fintype.card ρ : ℝ), ← hm]
  exact w322504.w038050

theorem w619263 (hm : M.v296260 = 1) (w573381 : w803745 v) (y : κ → M.F) (β : κ → ℝ) :
    w704412 v y β = fun b => val ((w830773 w573381 y β).step b) - if b < 0 then v296260 (M.Sub ρ) else 0 := by
  rw [w414012 hm]
  rfl

theorem w076941 (hm : M.v296260 = 1) (w573381 : w803745 v) (y : κ → M.F) (β : κ → ℝ) :
    w083718 v y β = (w830773 w573381 y β).v463997 := by
  rw [w083718, w619263 hm w573381, w560912.w740753]

theorem w432903 (w573381 : w803745 v) (y : κ → M.F) (β : κ → ℝ) (c : ℝ) :
    w830773 w573381 y (fun i => β i + c) = (w830773 w573381 y β).v933416 c := by
  ext1
  funext b
  simp only [w051043, w560912.w328518, sub_sub, add_comm c]

theorem w509397 (w573381 : w803745 v) (ξ : ℝ≥0) (y : κ → M.F) (β : κ → ℝ) :
    w830773 w573381 (fun i => ξ • y i) (fun i => ξ * β i) = ξ • w830773 w573381 y β := by
  ext1
  funext b
  rcases eq_or_ne ξ 0 with rfl | h
  · simp only [w051043, w903466.v720974, NNReal.coe_zero, zero_mul, sub_zero, w560912.w767154]
    split_ifs
    exacts [w581486 w573381, w160644 v]
  · simp only [w051043, w560912.w927538 h, sub_div, mul_div_cancel_left₀ _ (NNReal.coe_ne_zero.2 h)]

theorem w337123 (w573381 : w803745 v) (y : κ → M.F) (β β' : κ → ℝ) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : (s : ℝ) + t = 1) (c : ℝ) : (w830773 w573381 y fun i => s * β i + t * β' i).step c ≤
      (s • w830773 w573381 y β ⊞₂ t • w830773 w573381 y β').step c := by
  have hs' : (0 : ℝ) < s := NNReal.coe_pos.2 hs.bot_lt
  have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 ht.bot_lt
  rw [w560912.w823686]
  refine le_iInf₂ fun c' hc' => (w239925 w573381).2 fun i => ?_
  obtain ⟨a, ha⟩ : ∃ a, a = c - (s * β i + t * β' i) := ⟨_, rfl⟩
  rw [← ha]
  refine le_iSup_of_le (s * (a + β i)) (le_inf ?_ ?_)
  · rw [w560912.w927538 hs, mul_div_cancel_left₀ _ hs'.ne']
    simpa only [add_sub_cancel_right] using (w239925 w573381 (y := y) (β := β) (b := a + β i)).1 le_rfl i
  · rw [w560912.w927538 ht]
    refine le_trans (v747052.Sub.w766337 _ ((y i).anti ?_)) ((w239925 w573381).1 le_rfl i)
    have e : c = s * (a + β i) + t * (a + β' i) := by linear_combination -ha - a * hst
    rw [sub_le_iff_le_add, div_le_iff₀ ht']
    linarith [Set.mem_Iio.1 hc']

end w357961
