module
public import P.M92064
import P.M70893
import P.M74183
import P.M67268
import P.M30227

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v477383.w182047

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}
variable {σ' : Type} [Fintype σ'] [DecidableEq σ'] {q : σ' → ℕ} [∀ α, NeZero (q α)]

theorem w028835 (q' : σ' → ℕ) [∀ α, NeZero (q' α)] :
    v527728 fun a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => w961946 a.1 a.2 := by
  intro c
  have e : {a : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) // w961946 a.1 a.2 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.2
      invFun := fun d => ⟨(fun α => c α - ((d α).val : ZMod (q α)), d), by
        funext α; simp only [w961946]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨x, d⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, and_true]
        funext α
        have h' := congrFun h α
        simp only [w961946] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod, mul_comm]

theorem w330835 (q' : σ' → ℕ) [∀ α, NeZero (q' α)] :
    v527728 fun a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) => w961946 a.2 a.1 := by
  intro c
  have e : {a : (∀ α, ZMod (q' α)) × (∀ α, ZMod (q α)) // w961946 a.2 a.1 = c} ≃ (∀ α, ZMod (q' α)) :=
    { toFun := fun a => a.1.1
      invFun := fun d => ⟨(d, fun α => c α - ((d α).val : ZMod (q α))), by
        funext α; simp only [w961946]; ring⟩
      left_inv := fun a => by
        obtain ⟨⟨d, x⟩, h⟩ := a
        apply Subtype.ext
        simp only [Prod.mk.injEq, true_and]
        funext α
        have h' := congrFun h α
        simp only [w961946] at h'
        rw [← h']
        ring
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]

theorem w614575 (q : σ' → ℕ) [∀ α, NeZero (q α)] :
    (Fintype.card (∀ α, ZMod (q α)) : ℝ) = ∏ α, (q α : ℝ) := by
  rw [Fintype.card_pi]
  push_cast
  simp [ZMod.card]

omit [DecidableEq σ'] in
theorem w349826 (q : σ' → ℕ) [∀ α, NeZero (q α)] : (1 : ℝ) ≤ ∏ α, (q α : ℝ) := by
  have h : 0 < ∏ α, q α := Finset.prod_pos fun α _ => Nat.pos_of_ne_zero (NeZero.ne (q α))
  have : (1 : ℝ) ≤ ((∏ α, q α : ℕ) : ℝ) := by exact_mod_cast h
  simpa using this

namespace w111917

variable {S S₁ δ : ℝ}

theorem w353342 (hr : w111917 S S₁ δ) : 2 * 10 ^ 9 * (2 * 10 ^ 6 * S₁ ^ 4 * Real.log S) ≤ S₁ ^ 6 * Real.log S := by
  obtain ⟨h1, -, -, -, -, w239942, -⟩ := hr.v487102
  have hS₁ := hr.w890057
  have h2 : 2 * 10 ^ 9 * (2 * 10 ^ 6) * S₁ ^ 4 ≤ S₁ ^ 6 := by
    have : (2 * 10 ^ 9 * (2 * 10 ^ 6) : ℝ) ≤ S₁ ^ 2 := by nlinarith
    have := mul_le_mul_of_nonneg_right this (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 4)
    calc 2 * 10 ^ 9 * (2 * 10 ^ 6) * S₁ ^ 4 ≤ S₁ ^ 2 * S₁ ^ 4 := this
      _ = S₁ ^ 6 := by ring
  have := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ Real.log S by linarith)
  linarith

theorem w014400 (hr : w111917 S S₁ δ) : 2 * 10 ^ 8 * S₁ ^ 5 * Real.log S ≤ S₁ ^ 6 * Real.log S := by
  obtain ⟨h1, -, -, -, -, w239942, -⟩ := hr.v487102
  have hS₁ := hr.w890057
  have h2 : 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ ^ 6 := by
    have := mul_le_mul_of_nonneg_right (show (2 * 10 ^ 8 : ℝ) ≤ S₁ by linarith)
      (pow_nonneg (show (0 : ℝ) ≤ S₁ by linarith) 5)
    calc 2 * 10 ^ 8 * S₁ ^ 5 ≤ S₁ * S₁ ^ 5 := this
      _ = S₁ ^ 6 := by ring
  exact mul_le_mul_of_nonneg_right h2 (by linarith)

end w111917

theorem w956805 {S S₁ δ : ℝ} (hr : w111917 S S₁ δ) (hδ : 1 / S₁ ≤ δ) (ρ : ℝ≥0) (hρ : (ρ : ℝ) ≤ S₁)
    (q' : σ' → ℕ) [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (w249129 : σ ≤ S₁)
    (hH : Real.log (∏ α, (q α : ℝ)) ≤ σ ^ 2) {y : w889322 w (∀ α, ZMod (q α))} {R D o : ℝ} (hR : R ≤ S₁)
    (hR' : R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2 ≤ S₁) (hD : D ≤ S / 10 ^ 9) (h : v542217 y R D o) :
    v542217 (v243971 ρ q' y) (R + 20 * ρ * σ * (1 + Real.log (σ / δ)) + 2) (D + 2 * S₁ ^ 6 * Real.log S)
      (o + (2 * ρ + 3) * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := w264918 (∀ α, ZMod (q α)) hX.1
  have w651203 : w369767 (v908891 X U) := w250976.2 ⟨hX, hU, hind.symm⟩
  rw [show v243971 ρ q' y = push (w690944 ρ q' y) from rfl, w870069 _ X U w651203]
  obtain ⟨h1, w017203, hS, w522544, hinv, w239942, -⟩ := hr.v487102
  have hδ1 := hr.w922889
  have w463900 := hr.w115411
  have h4 := hr.w353342
  have h5 := hr.w014400
  have hS₁ := hr.w890057
  have w800729 := w723595 (w330835 (q := q) q') (v908891 X U) w651203
  have w512847 : Loc fun o => (v908891 X U o).2 := w651203.1.comp Prod.snd
  have w107961 : H (fun o => (v908891 X U o).2) ≤ σ ^ 2 := by
    show H U ≤ σ ^ 2
    rw [w369767.H hU, w614575]
    exact hH
  have hη : 1 / (8 * S₁) ≤ δ := le_trans (one_div_le_one_div_of_le (by positivity) (by linarith)) hδ
  have hA := w478178 hr (h _ w800729) hR (by linarith) ρ hρ w512847 hσ w249129 w107961 hinv hδ1
  have w355694 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ w522544]; linarith)
  have w401770 : (0 : ℝ) ≤ ρ := NNReal.coe_nonneg ρ
  have w339470 : 0 ≤ (ρ : ℝ) * σ := mul_nonneg w401770 (by linarith)
  have w693642 : 0 ≤ (ρ : ℝ) * σ * Real.log (σ / δ) := mul_nonneg w339470 w355694
  have w013169 : 0 ≤ (ρ : ℝ) * δ := mul_nonneg w401770 w522544.le
  have w911673 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have hP := w981866 hr hA (by linarith) (by linarith) hX.1 hη hδ1
  exact w178017.v090508.mono _ hP (by linarith) (by linarith) (by linarith)

theorem w199306 {S S₁ δ : ℝ} (hr : w111917 S S₁ δ) (hδ : 1 / S₁ ≤ δ) (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ S₁)
    (q' : σ' → ℕ) [∀ α, NeZero (q' α)] {σ : ℝ} (hσ : 1 ≤ σ) (w249129 : σ ≤ S₁)
    (hH : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) ≤ σ ^ 2) {y : w889322 w (∀ α, ZMod (q α))}
    {R D o : ℝ} (hR : R ≤ S₁) (hR' : R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10 ≤ S₁)
    (hD : D ≤ S / 10 ^ 9) (h : v542217 y R D o) :
    v542217 (w792382 θ q' y) (R + 100 * (θ + 2) * σ * (1 + Real.log (σ / δ)) + 10)
      (D + 10 * S₁ ^ 6 * Real.log S) (o + (10 + 2 * θ) * δ) := by
  intro X hX
  obtain ⟨U, hU, hind⟩ := w264918 (∀ α, ZMod (q' α)) hX.1
  have w651203 : w369767 (v908891 X U) := w250976.2 ⟨hX, hU, hind.symm⟩
  rw [show w792382 θ q' y = push (v815277 2 Prod.fst Prod.snd (w607383 θ q' y)) from rfl, w870069 _ X U w651203]
  obtain ⟨h1, w017203, hS, w522544, hinv, w239942, -⟩ := hr.v487102
  have hδ1 := hr.w922889
  have w463900 := hr.w115411
  have h4 := hr.w353342
  have h5 := hr.w014400
  have hS₁ := hr.w890057
  have w800729 := w723595 (w028835 (q := q) q') (v908891 X U) w651203
  have w094685 := w349826 q
  have w651868 := w349826 q'
  have hlq : Real.log ((∏ α, (q α : ℝ)) * ∏ α, (q' α : ℝ)) =
      Real.log (∏ α, (q α : ℝ)) + Real.log (∏ α, (q' α : ℝ)) := Real.log_mul (by positivity) (by positivity)
  have w591485 : 0 ≤ Real.log (∏ α, (q α : ℝ)) := Real.log_nonneg w094685
  have w437485 : 0 ≤ Real.log (∏ α, (q' α : ℝ)) := Real.log_nonneg w651868
  have w081952 : Loc fun o => (v908891 X U o).1 := w651203.1.comp Prod.fst
  have hZ2 : Loc fun o => (v908891 X U o).2 := w651203.1.comp Prod.snd
  have w674471 : H (fun o => (v908891 X U o).1) ≤ σ ^ 2 := by
    show H X ≤ σ ^ 2
    rw [w369767.H hX, w614575]
    linarith
  have w107961 : H (fun o => (v908891 X U o).2) ≤ σ ^ 2 := by
    show H U ≤ σ ^ 2
    rw [w369767.H hU, w614575]
    linarith
  have w760078 : Real.log (Fintype.card ((∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)))) ≤ σ ^ 2 := by
    rw [Fintype.card_prod, Nat.cast_mul, w614575, w614575]
    exact hH
  have w355694 : 0 ≤ Real.log (σ / δ) := Real.log_nonneg (by rw [le_div_iff₀ w522544]; linarith)
  have w965683 : (0 : ℝ) ≤ θ := NNReal.coe_nonneg θ
  have w956896 : 0 ≤ (θ : ℝ) * σ := mul_nonneg w965683 (by linarith)
  have w225841 : 0 ≤ (θ : ℝ) * σ * Real.log (σ / δ) := mul_nonneg w956896 w355694
  have w644470 : 0 ≤ σ * Real.log (σ / δ) := mul_nonneg (by linarith) w355694
  have w801081 : 0 ≤ (θ : ℝ) * δ := mul_nonneg w965683 w522544.le
  have h2 : ((2 : ℝ≥0) : ℝ) = 2 := by norm_num
  have hη : 1 / (8 * S₁) ≤ δ / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := hδ
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have w387727 : δ / 8 ≤ 1 := by linarith
  have w982261 : 1 / S ≤ δ / 8 := le_trans (one_div_le_one_div_of_le (by positivity) w017203) hη
  have w911673 : 0 ≤ S₁ ^ 6 * Real.log S := by positivity
  have w109726 : ((2 : ℝ≥0) : ℝ) ≤ S₁ := by rw [h2]; linarith
  have hA1 := w478178 hr (h _ w800729) hR (by linarith) θ hθ hZ2 hσ w249129 w107961 w982261 w387727
  have hA2 := w478178 hr hA1 (by linarith) (by linarith) 2 w109726 w081952 hσ w249129 w674471 w982261 w387727
  rw [h2] at hA2
  have w427030 := w478178 hr hA2 (by linarith) (by linarith) 2 w109726 hZ2 hσ w249129 w107961 w982261 w387727
  rw [h2] at w427030
  have hfix := (w062687 2 Prod.snd (w062687 2 Prod.fst (w607383 θ q' y))).fix (v908891 X U) w651203
  have w848249 := w081097 hr hη w387727 w651203 hfix 2 w109726 hσ w249129 w760078 w427030 (by rw [h2]; linarith) (by linarith)
  rw [h2] at w848249
  have w133273 := w981866 hr w848249 (by linarith) (by linarith) hX.1 hη w387727
  exact w178017.v090508.mono _ w133273 (by linarith) (by linarith) (by linarith)

end w920300.v477383.w182047
