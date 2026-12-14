module

public import P.M26387
public import P.M35835
public import P.M83263
public import P.M27881
public import P.M65867
public import P.M22305
public import P.M24690
public import P.M39365
public import P.M94311

@[expose] public section

open Filter
noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

private theorem w512853 (c s : v608917 p) (v : w844553 p) (a : ℕ) :
    (c • v).update a (s * (c • v) a) = c • v.update a (s * v a) := by
  ext l
  rcases eq_or_ne l a with rfl | h
  · simp [mul_left_comm]
  · simp [Finsupp.update_apply, h]

private theorem w600150 {a : ℕ} (ha : a ≠ 0) {N : w943200 p m} (hN : N.FG) (h : N ≤ v657442 (v663444 0)) :
    (X.w110838 a).w746031 (X.ζ N) := by
  have w475112 := w354077.w272689 (N := N) (N' := ⊥) (a := a)
    (h.trans (w354077.w113902 1 (Ne.symm ha))) bot_le 1
  rw [sup_bot_eq] at w475112
  exact X.w834862 (.inl hN) w475112

private theorem w479025 {a : ℕ} (ha : a ≠ 0) (D : ℕ) (r : (w702044 p)ˣ) {y : Ω.F} (hy : X.Over {N | w858603 1 0 N} y) :
    X.Over {N | w858603 1 0 N} (w287216 ((X.w110838 a).tor p D r) • y) := by
  refine w248723.Over.v791575 ?_ hy
  rw [w816164.w808315]
  refine w248723.w791260.v688623 ?_ ?_ _
  · rw [X.w778701]
    exact w248723.Over.zeta (w354077.w411773 ha).1
  · rw [X.w198644]
    exact w248723.Over.zeta (w354077.w411773 ha).2

theorem w779377 : w460633 := by
  intro lim cancel w122210 p _ m Ω κ X O a t v j y ha w961853 hj ⟨hy, w245098⟩
  have hk : m + 1 - j ≤ m + 1 := Nat.sub_le _ _
  have w915716 : ∀ D, w287216 ((X.w110838 a).tor p D (w717125 D t)) • X.ζ (v642264 (v663444 0) (m + 1 - j)) =
      X.ζ (v642264 (v663444 0) (m + 1 - j)) := fun D =>
    w364233.w003958 (w600150 ha (w616680 _ _) (w354077.w803625 _ _)) D _
  have w612381 : ∀ D, w287216 ((X.w110838 a).tor p D (w717125 D t)) • X.ζ (v657442 (v663444 0)) = X.ζ (v657442 (v663444 0)) := fun D =>
    w364233.w003958 (w600150 ha (Submodule.fg_span_singleton _) le_rfl) D _
  have w043798 : ∀ D, (w287216 ((X.w110838 a).tor p D (w717125 D t)) • y ⊞₂ X.ζ (v642264 (v663444 0) (m + 1 - j))) ⊞₂ X.ζ (v657442 (v663444 0)) =
      w287216 ((X.w110838 a).tor p D (w717125 D t)) • O.pt ((p : v608917 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (v657442 (v663444 0)) := by
    intro D
    calc _ = w287216 ((X.w110838 a).tor p D (w717125 D t)) •
          ((y ⊞₂ X.ζ (v642264 (v663444 0) (m + 1 - j))) ⊞₂ X.ζ (v657442 (v663444 0))) := by
          rw [w033884.w658576, w033884.w658576, w915716, w612381]
      _ = _ := by rw [w245098, w033884.w658576, w612381]
  have h0 : ((p : v608917 p) ^ (m + 1 - j) • v) 0 = 0 := by simp [w961853]
  obtain ⟨c, hc⟩ := O.w208618 a t _ ha h0
  rw [w512853] at hc
  have w755041 : ∀ᶠ D in atTop, w623087 ((w287216 ((X.w110838 a).tor p D (w717125 D t)) • y ⊞₂ X.ζ (v642264 (v663444 0) (m + 1 - j))) ⊞₂
      X.ζ (v657442 (v663444 0))) (O.pt ((p : v608917 p) ^ (m + 1 - j) • v.update a (WittVector.teichmuller p (t : w702044 p) * v a)) ⊞₂
      X.ζ (v657442 (v663444 0))) (|c| / (p : ℝ) ^ D) := hc.mono fun D hD => by
    rw [w043798]
    refine (hD.box (w623087.v419109 _ le_rfl)).mono ?_
    rw [add_zero]
    exact div_le_div_of_nonneg_right (le_abs_self c) (pow_nonneg (Nat.cast_nonneg p) D)
  obtain ⟨D₀, w341762⟩ := eventually_atTop.1 w755041
  have w257306 : ∃ c : ℝ, ∀ᶠ D in atTop, ∀ D' ≥ D, w623087 (w287216 ((X.w110838 a).tor p D (w717125 D t)) • y)
      (w287216 ((X.w110838 a).tor p D' (w717125 D' t)) • y) (c / (p : ℝ) ^ D) := by
    refine ⟨2 * |c|, eventually_atTop.2 ⟨D₀, fun D hD D' hD' => ?_⟩⟩
    refine cancel p m Ω κ X _ _ (m + 1 - j) _ hk (w479025 ha D _ hy) (w479025 ha D' _ hy) ?_
    refine ((w341762 D hD).trans (w341762 D' (hD.trans hD')).symm).mono ?_
    have one : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
    have le : |c| / (p : ℝ) ^ D' ≤ |c| / (p : ℝ) ^ D :=
      div_le_div_of_nonneg_left (abs_nonneg c) (pow_pos (by linarith) D) (pow_le_pow_right₀ one hD')
    rw [mul_div_assoc]
    linarith
  obtain ⟨y', hy'⟩ := (lim p Ω _).1 w257306
  refine ⟨y', ⟨w122210 p m Ω κ X _ _ y' (fun D => w479025 ha D _ hy) hy', ?_⟩, hy'⟩
  obtain ⟨c', hc'⟩ := hy'
  refine (lim p Ω _).2.1 _ _ ⟨c', hc'.mono fun D hD => ?_⟩ ⟨|c|, w755041⟩
  simpa using (hD.box (w623087.v419109 (X.ζ (v642264 (v663444 0) (m + 1 - j))) le_rfl)).box (w623087.v419109 (X.ζ (v657442 (v663444 0))) le_rfl)

end w920300.w296662.w565755.v084879
