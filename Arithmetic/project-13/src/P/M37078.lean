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
  rw [w553964, ← w263093 (ι := ι), M.w961527, ENNReal.toReal_mul, ENNReal.toReal_natCast, w553964]

theorem w892424 (X : M.Sub Unit) (t : Matrix κ ι R) (A : M.Sub ι) :
    w553964 (M := M) (A ⊓ X.pow ι) ≤ w553964 (M := M) (A ⊓ v663963 t ⊥ ⊓ X.pow ι) + w553964 (M := M) (A.map t ⊓ X.pow κ) := by
  have h : w553964 (M := M) ((A ⊓ X.pow ι).map t) ≤ w553964 (M := M) (A.map t ⊓ X.pow κ) :=
    w168669 ((v101918 t _ _).trans (inf_le_inf_left _ (w458927 t X)))
  rw [w361357 t, inf_right_comm]
  linarith

theorem w114372 (t : Matrix κ ι R) (B : M.Sub κ) :
    w553964 (M := M) (⊤ : M.Sub ι) + w553964 (M := M) (B ⊓ map t ⊤) = w553964 (M := M) (B.v663963 t) + w553964 (M := M) (map t ⊤) := by
  rw [w361357 t (B.v663963 t), w361357 t ⊤, v116500, ← v584414, inf_bot_eq, top_inf_eq, inf_comm B]
  ring

theorem w804126 (X : M.Sub Unit) (t : Matrix κ ι R) (B : M.Sub κ) :
    w553964 (M := M) (⊤ ⊓ X.pow ι) + w553964 (M := M) (B ⊓ map t ⊤ ⊓ X.pow κ) ≤
      w553964 (M := M) (B.v663963 t ⊓ X.pow ι) + w553964 (M := M) (map t ⊤ ⊓ X.pow κ) := by
  have le : (X.pow ι).map t ≤ map t ⊤ ⊓ X.pow κ := le_inf (v146988 t le_top) (w458927 t X)
  have h₁ := w919496.w181751 (L := M.Sub κ) B le
  have h₂ := w361357 (M := M) t (X.pow ι)
  have h₃ := w361357 (M := M) t (X.pow ι ⊓ B.v663963 t)
  rw [w394889, inf_assoc, ← v584414, inf_bot_eq, inf_comm _ B] at h₃
  simp only [w230914] at h₁
  rw [top_inf_eq, inf_assoc, inf_comm (B.v663963 t)]
  linarith

def w454197 (x : M.F) (S : M.Sub ι) (a : ℝ) : ℝ :=
  w553964 (M := M) (S ⊓ (x.step a).pow ι) - if a ≤ 0 then w553964 S else 0
def w600593 (x : M.F) (S : M.Sub ι) : ℝ := ∫ a, w454197 x S a

theorem w511144 (x : M.F) (S : M.Sub Unit) : w600593 x S = w530770 (w560912.v777704 S) x := by
  simp only [w600593, w454197, w972527, w560912.w881173, w230914]

theorem w940207 [IsEmpty ι] (x : M.F) (S : M.Sub ι) : w454197 x S = 0 := by
  funext a
  simp [w454197, w791961 S ⊥, w629957]

section Power
variable (M ι) [Nonempty ι]
theorem w333783 : (Fintype.card ι : ℝ≥0)⁻¹ ≠ 0 := by simp
abbrev w224764 : Type := (M.v746314 _ (w333783 ι)).Sub ι
variable {M ι}
def w323627 (S : M.Sub ι) : w224764 M ι := S
theorem w056297 (S : M.Sub ι) : val (w323627 S) = w553964 S / Fintype.card ι := by
  change ((((Fintype.card ι : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) * M.rel S ⊥).toReal = _
  rw [ENNReal.toReal_mul, w553964, div_eq_inv_mul]
  simp
variable (ι)
def w343441 : M.Sub Unit →o w224764 M ι := ⟨fun U => U.pow ι, fun _ _ h => w671133 h⟩
theorem w141013 (U : M.Sub Unit) : val (w343441 ι U) = val U := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  rw [w230914 U, ← mul_div_cancel_left₀ (w553964 U) this, ← w814998, ← w056297]
  rfl
theorem w066744 : w343441 ι (⊤ : M.Sub Unit) = ⊤ := w594939
def w860461 (x : M.F) : w560912 (w224764 M ι) := w560912.v470658 (w343441 ι) (w141013 ι) (w066744 ι) x
theorem w620792 (x y : M.F) : dist (w860461 ι x) (w860461 ι y) = dist x y :=
  w560912.w269363 _ _ _ (fun U V => w620820 U V) x y
theorem w899375 (x : M.F) : w225675 (w860461 ι x) = w225675 x := (w560912.w023146 _ _ _ x x).2
theorem w806421 (x y : M.F) : w860461 ι (x ⊞₂ y) = w860461 ι x ⊞₂ w860461 ι y :=
  w560912.w749858 _ _ _ x y (by
    rw [w530770, w530770, ← w899375 ι x, ← w899375 ι y, ← w620792 ι x y]; rfl)
variable {ι}
theorem w327818 (x : M.F) (S : M.Sub ι) (a : ℝ) : w454197 x S a = Fintype.card ι *
    (val (w323627 S ⊓ (w860461 ι x).step a) - if a ≤ 0 then val (w323627 S) else 0) := by
  have : (Fintype.card ι : ℝ) ≠ 0 := by simp
  have e : val (w323627 S ⊓ (w860461 ι x).step a) = w553964 (M := M) (S ⊓ (x.step a).pow ι) / Fintype.card ι :=
    w056297 (M := M) (S ⊓ (x.step a).pow ι)
  rw [e, w056297, w454197, mul_sub, mul_ite, mul_div_cancel₀ _ this, mul_div_cancel₀ _ this, mul_zero]
theorem w800084 (x : M.F) (S : M.Sub ι) : w600593 x S = Fintype.card ι * w530770 (w560912.v777704 (w323627 S)) (w860461 ι x) := by
  simp only [w600593, w327818, integral_const_mul, w560912.w881173]
end Power

theorem w918928 (x : M.F) (S : M.Sub ι) : Integrable (w454197 x S) := by
  cases isEmpty_or_nonempty ι
  · rw [w940207]; exact integrable_zero _ _ _
  · exact funext (w327818 x S) ▸ (w560912.w164374 _ _).const_mul _

theorem w663292 (x y : M.F) (S : M.Sub ι) : w600593 x S + w600593 y S ≤ w600593 (x ⊞₂ y) S := by
  cases isEmpty_or_nonempty ι
  · simp [w600593, w940207]
  · rw [w800084, w800084, w800084, w806421, ← mul_add]
    exact mul_le_mul_of_nonneg_left (w828581 _ _ _) (Nat.cast_nonneg _)

theorem w737147 (S : M.Sub ι) : ∃ C, 0 ≤ C ∧ ∀ x : M.F, w600593 x S ≤ C * w225675 x := by
  cases isEmpty_or_nonempty ι
  · exact ⟨0, le_rfl, fun x => by simp [w600593, w940207]⟩
  · refine ⟨Fintype.card ι * w225675 (w560912.v777704 (w323627 S)), mul_nonneg (Nat.cast_nonneg _) (w603083 _),
      fun x => ?_⟩
    rw [w800084, mul_assoc, ← w899375 ι x]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (w248048 _ _)) (Nat.cast_nonneg _)

theorem w961462 (U : M.Sub Unit) (c : ℝ) (S : M.Sub ι) :
    w600593 ((w560912.v777704 U).v933416 c) S = w553964 (M := M) (S ⊓ U.pow ι) + c * w553964 S := by
  cases isEmpty_or_nonempty ι
  · simp [w600593, w940207, w791961 S ⊥, w629957]
  · have : (Fintype.card ι : ℝ) ≠ 0 := by simp
    have e : w860461 ι ((w560912.v777704 U).v933416 c) = (w560912.v777704 (w343441 ι U)).v933416 c := by
      rw [← w560912.w051598 _ (w141013 ι)  (w066744 ι)]; rfl
    have e' : val (w323627 S ⊓ w343441 ι U) = w553964 (M := M) (S ⊓ U.pow ι) / Fintype.card ι :=
      w056297 (M := M) (S ⊓ U.pow ι)
    rw [w800084, e, w560912.w744319, w560912.w229852, w560912.w489059, e', w056297]
    field_simp

theorem w471941 (x : M.F) : w600593 x (⊤ : M.Sub ι) = Fintype.card ι * x.v463997 := by
  have e : ∀ a, w454197 x (⊤ : M.Sub ι) a = Fintype.card ι * w454197 x (⊤ : M.Sub Unit) a := fun a => by
    simp only [w454197, top_inf_eq, w814998, w038050, Fintype.card_unit]
    split_ifs <;> ring
  rw [w600593, funext e, integral_const_mul, ← w600593, w511144, w560912.w226703, w560912.w120078, one_mul]

theorem w699714 (x : M.F) : w600593 x (⊥ : M.Sub ι) = 0 := by simp [w600593, w454197, w629957]

theorem w188294 {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄] {x : M.F}
    {A : M.Sub ι₁} {B : M.Sub ι₂} {C : M.Sub ι₃} {D : M.Sub ι₄}
    (h : ∀ X : M.Sub Unit, w553964 (M := M) (A ⊓ X.pow _) + w553964 (M := M) (B ⊓ X.pow _) ≤
      w553964 (M := M) (C ⊓ X.pow _) + w553964 (M := M) (D ⊓ X.pow _)) (e : w553964 A + w553964 B = w553964 C + w553964 D) :
    w600593 x A + w600593 x B ≤ w600593 x C + w600593 x D := by
  rw [w600593, w600593, w600593, w600593, ← integral_add (w918928 _ _) (w918928 _ _),
    ← integral_add (w918928 _ _) (w918928 _ _)]
  refine integral_mono ((w918928 _ _).add (w918928 _ _))
    ((w918928 _ _).add (w918928 _ _)) fun a => ?_
  have := h (x.step a)
  simp only [w454197]
  split_ifs <;> linarith

theorem w148767 (x : M.F) (A B : M.Sub ι) : w600593 x A + w600593 x B ≤ w600593 x (A ⊔ B) + w600593 x (A ⊓ B) :=
  w188294 (fun X => by
    simpa only [inf_comm (X.pow ι), w230914] using w919496.w982858 (L := M.Sub ι) (X.pow ι) A B)
    (w863387 A B).symm

theorem w483359 (x : M.F) (t : Matrix κ ι R) (A : M.Sub ι) :
    w600593 x A ≤ w600593 x (A ⊓ v663963 t ⊥ : M.Sub ι) + w600593 x (A.map t : M.Sub κ) := by
  have := w188294 (x := x) (A := A) (B := (⊥ : M.Sub ι)) (C := A ⊓ v663963 t ⊥) (D := A.map t)
    (fun X => by simpa [w629957] using w892424 X t A) (by rw [w629957, w361357 t A]; ring)
  rwa [w699714, add_zero] at this

theorem w161125 (x : M.F) (t : Matrix κ ι R) (B : M.Sub κ) : w600593 x (⊤ : M.Sub ι) + w600593 x (B ⊓ map t ⊤ : M.Sub κ) ≤
    w600593 x (B.v663963 t : M.Sub ι) + w600593 x (map t ⊤ : M.Sub κ) :=
  w188294 (fun X => w804126 X t B) (w114372 t B)

theorem w741735 {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.v463997 = 0)
    (le : ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), v968609 𝒰 ι S → w600593 x S ≤ 0) (gen : ∀ U ∈ 𝒰, w600593 x U = 0)
    {S : M.Sub ι} (hS : v968609 𝒰 ι S) : w600593 x S = 0 := by
  have top : ∀ (ι : Type) [Fintype ι], w600593 x (⊤ : M.Sub ι) = 0 := fun ι _ => by rw [w471941, hm, mul_zero]
  have w502884 : ∀ (ι : Type) [Fintype ι] (A B : M.Sub ι), v968609 𝒰 ι A → v968609 𝒰 ι B → w600593 x A = 0 → w600593 x B = 0 →
      w600593 x (A ⊔ B) = 0 ∧ w600593 x (A ⊓ B) = 0 := fun ι _ A B a b ha hb => by
    have h₁ := w148767 x A B
    have h₂ := le _ _ (a.sup b)
    have h₃ := le _ _ (a.inf b)
    constructor <;> linarith
  have w373349 : ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι R) (A : M.Sub ι), v968609 𝒰 ι A → w600593 x A = 0 →
      w600593 x (A.map t : M.Sub κ) = 0 := fun ι κ _ _ t A a ha => by
    have h₁ := w483359 x t A
    have h₂ := le _ _ (a.inf ((v968609.bot κ).comap t))
    have h₃ := le _ _ (a.map t)
    linarith
  induction hS with
  | gen h => exact gen _ h
  | bot => exact w699714 x
  | inf a b ha hb => exact (w502884 _ _ _ a b ha hb).2
  | sup a b ha hb => exact (w502884 _ _ _ a b ha hb).1
  | map t a ha => exact w373349 _ _ t _ a ha
  | @comap ι κ _ _ t B b hb =>
    have h₀ := w373349 _ _ t ⊤ (.top ι) (top ι)
    have h₁ := w161125 x t B
    have h₂ := (w502884 _ _ _ b ((v968609.top ι).map t) hb h₀).2
    have h₃ := le _ _ (b.comap t)
    have h₄ := top ι
    linarith

theorem w598640 {𝒰 : Set (M.Sub Unit)} {x : M.F} (hm : x.v463997 = 0)
    (h : ∀ S, v968609 𝒰 Unit S → w600593 x S = 0) {y : M.F} (hy : ∀ a, y.step a ∈ M.w056596 𝒰 Unit) : w530770 x y = 0 := by
  have step : ∀ a, w530770 (w560912.v777704 (y.step a)) x = 0 := fun a => by
    refine abs_nonpos_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
    have hn : 0 < w225675 x + 1 := by linarith [w603083 x]
    obtain ⟨S, hS, w305471⟩ := hy a ((ε / (w225675 x + 1)) ^ 2) (by positivity)
    have h₁ := w366186 x (w560912.v777704 (y.step a)) (w560912.v777704 S)
    rw [w044525 x (w560912.v777704 S), ← w511144, h S hS, sub_zero, w044525] at h₁
    rw [← w560912.w403311] at w305471
    have h₂ := (lt_div_iff₀ hn).1 (lt_of_pow_lt_pow_left₀ 2 (by positivity) w305471)
    nlinarith [dist_nonneg (x := w560912.v777704 (y.step a)) (y := w560912.v777704 S)]
  simp [w044525 x, w560912.w447700 y, step, hm]

end w357961.w080701
