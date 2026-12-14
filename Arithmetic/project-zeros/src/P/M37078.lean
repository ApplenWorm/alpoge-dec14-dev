module

public import P.M95519
public import P.M19577
public import P.M23373

@[expose] public section

open MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w080701

open w903466 w322504 v747052 v747052.Sub

variable {R : Type} [CommRing R] {M : w322504.{0} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w814998 (X : M.Sub Unit) : w553964 (M := M) (X.pow ι) = Fintype.card ι * w553964 X := by
  simpa [w553964, w263093, ENNReal.toReal_mul] using
    congrArg ENNReal.toReal (M.tow924590.w961527 ι X ⊥)

theorem w892424 (X : M.Sub Unit) (t : Matrix κ ι R) (A : M.Sub ι) :
    w553964 (M := M) (A ⊓ X.pow ι) ≤
      w553964 (M := M) (A ⊓ v663963 t ⊥ ⊓ X.pow ι) + w553964 (M := M) (A.map t ⊓ X.pow κ) := by
  rw [inf_right_comm]
  have h := w919496.w472769 (le_inf (v146988 t (@inf_le_left _ _ A _))
    ((v146988 t inf_le_right).trans (w458927 t X)))
  rw [w230914, w230914] at h
  linarith [w361357 t (A ⊓ X.pow ι)]

theorem w114372 (t : Matrix κ ι R) (B : M.Sub κ) :
    w553964 (M := M) (⊤ : M.Sub ι) + w553964 (M := M) (B ⊓ map t ⊤) =
      w553964 (M := M) (B.v663963 t) + w553964 (M := M) (map t ⊤) := by
  have h₁ := w361357 t (⊤ : M.Sub ι)
  have h₂ := w361357 t (v663963 t B)
  rw [← top_inf_eq (v663963 t B), w394889, inf_assoc, ← v584414, inf_bot_eq] at h₂
  simp only [top_inf_eq, inf_comm _ B] at h₁ h₂
  linarith

theorem w804126 (X : M.Sub Unit) (t : Matrix κ ι R) (B : M.Sub κ) :
    w553964 (M := M) (⊤ ⊓ X.pow ι) + w553964 (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      w553964 (M := M) (B.v663963 t ⊓ X.pow ι) + w553964 (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have h₂ := w361357 t (X.pow ι ⊓ v663963 t B)
  rw [w394889, inf_assoc, ← v584414, inf_bot_eq, inf_comm _ B] at h₂
  have h₃ := w919496.w181751 B (le_inf (v146988 t le_top) (w458927 t X))
  simp only [w230914] at h₃
  rw [top_inf_eq, inf_comm (v663963 t B), inf_assoc B]
  linarith [w361357 t (X.pow ι)]

def w454197 (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  w553964 (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then w553964 S else 0

def w600593 (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, w454197 x S a

theorem w511144 (x : M.F) (S : M.Sub Unit) : w600593 x S = w530770 (w560912.v777704 S) x := by
  rw [w560912.w881173, w600593]
  congr 1 with a
  rw [w454197, w972527, w230914, w230914]

theorem w940207 [IsEmpty ι] (x : M.F) (S : M.Sub ι) : w454197 x S = 0 := by
  funext a
  simp [w454197, w791961 S ⊥, w629957]

section Power

variable (M ι) [Nonempty ι]

theorem w333783 : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp

abbrev w224764 : Type := (M.v746314 _ (w333783 ι)).Sub ι

variable {M ι}

def w323627 (S : M.Sub ι) : w224764 M ι := S

theorem w056297 (S : M.Sub ι) : val (w323627 S) = w553964 S / Fintype.card ι :=
  (w744236 M _ (w333783 ι) S).trans (by rw [div_eq_inv_mul]; simp)

variable (ι)

def w343441 : M.Sub Unit →o w224764 M ι := ⟨fun U => U.pow ι, fun _ _ h => w671133 h⟩

theorem w141013 (U : M.Sub Unit) : val (w343441 ι U) = val U := by
  change w919496.val (w323627 (v747052.Sub.pow ι U)) = _
  rw [w056297, w814998, w322504.w230914, mul_div_cancel_left₀ _ (by positivity)]

theorem w066744 : w343441 ι (⊤ : M.Sub Unit) = ⊤ := v747052.Sub.w594939

def w860461 (x : M.F) : w560912 (w224764 M ι) := w560912.v470658 (w343441 ι) (w141013 ι) (w066744 ι) x

theorem w620792 (x y : M.F) : dist (w860461 ι x) (w860461 ι y) = dist x y :=
  w560912.w269363 _ (w141013 ι) (w066744 ι) (fun U V => v747052.Sub.w620820 U V) x y

theorem w899375 (x : M.F) : w225675 (w860461 ι x) = w225675 x := by
  have h0 : w860461 ι (0 : M.F) = 0 := w560912.w200962 _ (w141013 ι) (w066744 ι)
  rw [w903466.w225675, w903466.w225675, ← h0, w620792]

theorem w806421 (x y : M.F) : w860461 ι (x ⊞₂ y) = w860461 ι x ⊞₂ w860461 ι y :=
  w560912.w464533 _ (w141013 ι) (w066744 ι) (fun U V => v747052.Sub.w620820 U V) x y

variable {ι}

theorem w327818 (x : M.F) (S : M.Sub ι) (a : ℝ) : w454197 x S a = Fintype.card ι *
    (val (w323627 S ⊓ (w860461 ι x).step a) - if a ≤ 0 then val (w323627 S) else 0) := by
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [show (w860461 ι x).step a = v747052.Sub.pow ι (x.step a) from
    w560912.w040377 _ (w141013 ι) (w066744 ι) x a, w454197]
  change _ = _ * (w919496.val (w323627 (S ⊓ v747052.Sub.pow ι (x.step a))) - _)
  rw [w056297, w056297, mul_sub, mul_div_cancel₀ _ hc]
  split_ifs <;> simp [mul_div_cancel₀ _ hc]

theorem w800084 (x : M.F) (S : M.Sub ι) :
    w600593 x S = Fintype.card ι * w530770 (w560912.v777704 (w323627 S)) (w860461 ι x) := by
  rw [w600593, w560912.w881173, ← integral_const_mul]
  exact integral_congr_ae (.of_forall (w327818 x S))

end Power

theorem w918928 (x : M.F) (S : M.Sub ι) : Integrable (w454197 x S) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact w940207 x S ▸ integrable_zero _ _ _
  · exact funext (w327818 x S) ▸ (w560912.w164374 (w323627 S) (w860461 ι x)).const_mul _

private theorem w569741 [IsEmpty ι] (x : M.F) (S : M.Sub ι) : w600593 x S = 0 := by
  simp [w600593, w940207 x S]

theorem w663292 (x y : M.F) (S : M.Sub ι) : w600593 x S + w600593 y S ≤ w600593 (x ⊞₂ y) S := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [w569741]
  · rw [w800084, w800084, w800084, w806421, ← mul_add]
    exact mul_le_mul_of_nonneg_left (w903466.w828581 _ _ _) (Nat.cast_nonneg _)

theorem w737147 (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, w600593 x S ≤ C * w225675 x := by
  rcases isEmpty_or_nonempty ι with _ | _
  · exact ⟨0, le_rfl, fun x => by simp [w569741]⟩
  refine ⟨Fintype.card ι * w903466.w225675 (w560912.v777704 (w323627 S)),
    mul_nonneg (Nat.cast_nonneg _) dist_nonneg, fun x => ?_⟩
  rw [w800084, mul_assoc, ← w899375 ι x]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (w903466.w248048 _ _)) (by positivity)

theorem w961462 (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    w600593 ((w560912.v777704 U).v933416 c) S = w553964 (M := M) (S ⊓ U.pow ι) + c * w553964 S := by
  rcases isEmpty_or_nonempty ι with _ | _
  · simp [w569741, w791961 S ⊥, w791961 (S ⊓ U.pow ι) ⊥, w322504.w629957]
  have hP : w860461 ι ((w560912.v777704 U).v933416 c) = (w860461 ι (w560912.v777704 U)).v933416 c := rfl
  have hV : val (w323627 S ⊓ w343441 ι U) = w322504.w553964 (S ⊓ v747052.Sub.pow ι U) / Fintype.card ι :=
    w056297 (S ⊓ v747052.Sub.pow ι U)
  rw [w800084, hP, w560912.w744319, show w860461 ι (w560912.v777704 U) = w560912.v777704 (w343441 ι U)
    from w560912.w051598 _ _ _ _, w560912.w229852, w560912.w489059, hV, w056297]
  field_simp

theorem w471941 (x : M.F) : w600593 x (⊤ : M.Sub ι) = Fintype.card ι * x.v463997 := by
  rw [← w560912.w259590, ← w511144, w600593, w600593, ← integral_const_mul]
  congr 1 with a
  simp only [w454197, top_inf_eq, w814998, w322504.w038050]; split_ifs <;> simp [mul_sub]

theorem w699714 (x : M.F) : w600593 x (⊥ : M.Sub ι) = 0 := by
  simp [w600593, w454197, w322504.w629957]

theorem w188294 {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {x : M.F} {A : M.Sub ι₁} {B : M.Sub ι₂} {C : M.Sub ι₃} {D : M.Sub ι₄}
    (h : ∀ X : M.Sub Unit, w553964 (M := M) (A ⊓ X.pow _) + w553964 (M := M) (B ⊓ X.pow _) ≤
      w553964 (M := M) (C ⊓ X.pow _) + w553964 (M := M) (D ⊓ X.pow _)) (e : w553964 A + w553964 B = w553964 C + w553964 D) :
    w600593 x A + w600593 x B ≤ w600593 x C + w600593 x D := by
  have hI {ι : Type} [Fintype ι] (T : M.Sub ι) := w918928 x T
  rw [w600593, w600593, w600593, w600593, ← integral_add (hI A) (hI B), ← integral_add (hI C) (hI D)]
  refine integral_mono ((hI A).add (hI B)) ((hI C).add (hI D)) fun a => ?_
  simp only [w454197]; split_ifs <;> linarith [h (x.step a)]

theorem w148767 (x : M.F) (A B : M.Sub ι) :
    w600593 x A + w600593 x B ≤ w600593 x (A ⊔ B) + w600593 x (A ⊓ B) := by
  refine w188294 (fun X => ?_) (by rw [w322504.w863387])
  have h1 := w322504.w863387 (A ⊓ v747052.Sub.pow ι X) (B ⊓ v747052.Sub.pow ι X)
  rw [inf_inf_inf_comm, inf_idem] at h1
  linarith [w322504.w168669 (sup_le (inf_le_inf_right (v747052.Sub.pow ι X) (le_sup_left (b := B)))
    (inf_le_inf_right (v747052.Sub.pow ι X) (le_sup_right (a := A))))]

theorem w483359 (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) :
    w600593 x A ≤ w600593 x (A ⊓ v663963 t ⊥ : M.Sub ι) + w600593 x (A.map t : M.Sub κ) := by
  simpa [w699714] using w188294 (x := x) (B := (⊥ : M.Sub ι))
    (fun X => by simpa [w322504.w629957] using w892424 X t A)
    (by rw [w322504.w629957, w322504.w361357 t A]; ring)

theorem w161125 (x : M.F) (t : Matrix κ ι R) (B : M.Sub κ) :
    w600593 x (⊤ : M.Sub ι) + w600593 x (B ⊓ map t ⊤ : M.Sub κ) ≤
      w600593 x (B.v663963 t : M.Sub ι) + w600593 x (map t ⊤ : M.Sub κ) :=
  w188294 (fun X => w804126 X t B) (w114372 t B)

theorem w741735 {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.v463997 = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), v968609 𝒰 ι S → w600593 x S ≤ 0)
    (gen : ∀ U ∈ 𝒰, w600593 x U = 0) {S : M.Sub ι} (hS : v968609 𝒰 ι S) : w600593 x S = 0 := by
  induction hS with
  | gen hU => exact gen _ hU
  | bot ι => exact w699714 x
  | @inf ι _ A B hA hB w615803 w941401 | @sup ι _ A B hA hB w615803 w941401 =>
    linarith [w148767 x A B, le _ _ (hA.sup hB), le _ _ (hA.inf hB)]
  | @map ι κ _ _ t A hA w615803 =>
    linarith [w483359 x t A, le _ _ (v747052.v968609.map t hA),
      le _ _ (hA.inf (v747052.v968609.comap t (v747052.v968609.bot _)))]
  | @comap ι κ _ _ t B hB w941401 =>
    have htop := w471941 (ι := ι) x
    have hT : v747052.v968609 𝒰 κ (v747052.Sub.map t ⊤) := v747052.v968609.map t (v747052.v968609.top ι)
    rw [hm, mul_zero] at htop
    linarith [w161125 x t B, w148767 x B (v747052.Sub.map t ⊤),
      le _ _ hT, le _ _ (hB.sup hT), le _ _ (v747052.v968609.comap t hB)]

private theorem w594783 {𝒰 : Set (M.Sub Unit)} {x : M.F}
    (h : ∀ S, v968609 𝒰 Unit S → w600593 x S = 0) {T : M.Sub Unit} (hT : T ∈ M.w056596 𝒰 Unit) :
    w530770 (w560912.v777704 T) x = 0 := by
  by_contra w713276
  have hp : 0 < |w530770 (w560912.v777704 T) x| := abs_pos.2 w713276
  have hn : 0 ≤ w225675 x := dist_nonneg
  obtain ⟨B, hB, hd⟩ := hT ((|w530770 (w560912.v777704 T) x| / (w225675 x + 1)) ^ 2) (by positivity)
  have h1 := w560912.w335166 T B x
  rw [← w511144 x B, h B hB, sub_zero] at h1
  have hs : √(w919496.v560712 T B) < |w530770 (w560912.v777704 T) x| / (w225675 x + 1) :=
    (Real.sqrt_lt' (by positivity)).2 hd
  have h2 : w225675 x * (|w530770 (w560912.v777704 T) x| / (w225675 x + 1)) < |w530770 (w560912.v777704 T) x| := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  nlinarith [mul_le_mul_of_nonneg_left hs.le hn]

theorem w598640 {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.v463997 = 0)
    (h : ∀ S, v968609 𝒰 Unit S → w600593 x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.w056596 𝒰 Unit) :
    w530770 x y = 0 := by
  rw [w903466.w044525, w560912.w447700 y x]
  simp [w594783 h (hy _), hm]

end w357961.w080701
