module

public import P.M61046
public import P.M42304
public import P.M79874
public import P.M36297

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w644876.w439725.w418820
open w357961 w357961.w080701 w357961.w560388 w903466 w357961.w904492 Matrix w920300.w296662 w920300.w047857 w920300.w047857.w365845

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} (ι : ℕ ↪ ℕ) {Ω : w322504.{0} (w702044 p)} {X : w248723 m Ω (w025060 p (w868153 U) (w868153 U))}
  {φ : Ω.tov747052.Hom W.M.tov747052} (hφ : w322504.w289513 φ)

namespace w214121

theorem w557952 : w369767 (fun ω α => w223371 (p := p) (m := m) ι r α ω) := by
  have h := w536483 (p := p) (m := m) (ι := ι) (1 : w234091 p m) (r + 1)
  simpa [w223371, w080701.v099498] using h

theorem w068519 (k : Fin (r + 1) → ℕ) (n : ℕ) (U : Set ℝ) :
    (fun i => k i • w883580.Cone.w398937 n (w868153 U)) =
      w908345 (fun i j => if j < n then (k i : ℝ≥0) else 0) U := by
  funext i j μ
  simp only [w908345, w883580.Cone.w398937, Pi.smul_apply]
  split_ifs <;> simp [nsmul_eq_mul]

theorem w383242 (k : Fin (r + 1) → ℕ) (n : ℕ) :
    w228431 n (fun i j => if j < n then (k i : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => ?_, fun i j hj => by simp [not_lt.2 hj]⟩
  by_cases hb : b < n
  · have ha : a < n := lt_of_le_of_lt hab hb
    simp [ha, hb]
  · simp [hb]

theorem w763795 (k : Fin (r + 1) → ℕ) (n : ℕ) (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) :
    w192414 n (fun i => k i • w883580.Cone.w398937 n (w868153 U)) := by
  rw [w068519 k n U]
  exact w925054.w786595 (w383242 _ _) hU hUI

theorem w867345 (y : Fin (r + 1) → ℕ → ℝ≥0) (n : ℕ) (U : Set ℝ) :
    w908345 y U + v993865 r n (w868153 U) ∘ Fin.rev = w908345 (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) U := by
  funext i j μ
  have e : r - ((Fin.rev i : Fin (r + 1)) : ℕ) = (i : ℕ) := by
    rw [Fin.val_rev]
    have := i.isLt
    omega
  simp only [w908345, v993865, Pi.add_apply, Function.comp_apply, Pi.smul_apply, w883580.Cone.w398937, e]
  split_ifs <;> simp [add_smul, nsmul_eq_mul, smul_eq_mul, add_mul]

theorem w408260 {y : Fin (r + 1) → ℕ → ℝ≥0} {n : ℕ} (hy : w228431 n y) :
    w228431 n (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) := by
  refine ⟨fun i a b hab => add_le_add (hy.1 i hab) ?_, fun i j hj => by simp [hy.2 i j hj, not_lt.2 hj]⟩
  by_cases hb : b < n
  · simp [lt_of_le_of_lt hab hb, hb]
  · simp [hb]

theorem w593956 {y : Fin (r + 1) → ℕ → ℝ≥0} {n : ℕ} (hy : w228431 n y) (hgy : w118923 p (w868153 U) (w908345 y U)) :
    w768741 p (w908345 (fun i j => y i j + if j < n then ((i : ℕ) : ℝ≥0) else 0) U) := by
  intro i j μ hμ
  have h := hgy i j μ hμ
  simp only [w908345, Pi.smul_apply, smul_eq_mul] at h ⊢
  by_cases hj : j < n
  · simp only [hj, if_true, Fin.val_succ, Fin.coe_castSucc, Nat.cast_add, Nat.cast_one]
    calc (y i.castSucc j + ((i : ℕ) : ℝ≥0)) * w868153 U μ
          = y i.castSucc j * w868153 U μ + ((i : ℕ) : ℝ≥0) * w868153 U μ := by ring
      _ ≤ (y i.succ j * w868153 U μ + w868153 U μ) + ((i : ℕ) : ℝ≥0) * w868153 U μ := by gcongr
      _ = (y i.succ j + (((i : ℕ) : ℝ≥0) + 1)) * w868153 U μ := by ring
  · have h1 := hy.2 i.castSucc j (not_lt.1 hj)
    have h2 := hy.2 i.succ j (not_lt.1 hj)
    simp [hj, h1, h2]

end w214121

theorem w651236 (hU : IsOpen U) (hUI : U ⊆ v383305 p) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : w228431 (m + 1) y)
    (hfy : w518834 p (w908345 y U)) (hgy : w118923 p (w868153 U) (w908345 y U)) :
    w541456 S (m + 1) (w908345 y U) (fun ω α => w223371 (m := m) ι r α ω) ⊞₂
        w085783 S (m + 1) (v993865 r (m + 1) (w868153 U)) (fun ω α => w223371 (m := m) ι r α ω) 0 =
      w085783 S (m + 1) (w908345 y U) (fun ω α => w223371 (m := m) ι r α ω) 1 ⊞₂
        w085783 S (m + 1) (v993865 r (m + 1) (w868153 U)) (fun ω α => w223371 (m := m) ι r α ω) 0 := by
  classical
  set Z : w131897 → Fin (r + 1) → ZMod (p ^ (m + 1)) := fun ω α => w223371 (m := m) ι r α ω with w508491
  have w512847 : w369767 Z := w214121.w557952 ι
  have w262958 : MeasurableSet U := hU.measurableSet
  have w083031 : w192414 (m + 1) (w908345 y U) := w925054.w786595 hy w262958 hUI
  have hUT : w192414 (m + 1) (v993865 r (m + 1) (w868153 U)) :=
    w214121.w763795 (fun i : Fin (r + 1) => r - (i : ℕ)) (m + 1) w262958 hUI
  have hfU : w518834 p (v993865 r (m + 1) (w868153 U)) := by
    intro i j μ _
    simp only [v993865, Pi.smul_apply, Fin.val_succ, Fin.coe_castSucc]
    exact nsmul_le_nsmul_left zero_le (Nat.sub_le_sub_left (Nat.le_succ _) r)
  have w481688 : w192414 (m + 1) (v993865 r (m + 1) (w868153 U) ∘ Fin.rev) := fun i => hUT (Fin.rev i)
  have w904986 : w192414 (m + 1) (w908345 y U ∘ Fin.rev) := fun i => w083031 (Fin.rev i)
  have w155652 := w214121.w867345 y (m + 1) U
  have w789912 := w925054.w786595 (w214121.w408260 hy) w262958 hUI
  have w877478 : w768741 p _ := w214121.w593956 hy hgy
  obtain ⟨C, T₁, T₂, hC, h1, h2, hT₁, w292444, hT₂, w616197⟩ :=
    w823518.w939777 (R := ZMod (p ^ (m + 1))) r 0 1 (by rw [zero_sub]; exact isUnit_one.neg)
  have w858106 : w369767 fun ω => C *ᵥ Z ω := w137077.w714461 w512847 hC
  have w913463 : (fun ω => Z ω ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
    funext ω
    rw [Matrix.mulVec_mulVec, ← h2, w582252]
    funext i
    simp [Matrix.mulVec, dotProduct, Matrix.submatrix, Matrix.one_apply]
  have w005055 : (fun ω => w786356 ((1 : ℤ) : ZMod (p ^ (m + 1))) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
    funext ω
    rw [Matrix.mulVec_mulVec, ← h1]
    simp [w786356]
  have w275582 : (fun ω => w786356 ((0 : ℤ) : ZMod (p ^ (m + 1))) (Z ω)) = Z := by
    funext ω
    simp [w786356, w582252]
  have hL : w541456 S (m + 1) (w908345 y U) Z ⊞₂ w085783 S (m + 1) (v993865 r (m + 1) (w868153 U)) Z 0 =
      w883580.Cone.v896483 S (m + 1) (w908345 (fun i j => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U)
        (fun ω => C *ᵥ Z ω) := by
    unfold w541456 w085783
    rw [w275582, w137077.w380045 (S := S) w904986 w512847, w137077.w380045 (S := S) hUT w512847,
      show (w908345 y U ∘ Fin.rev) ∘ Fin.rev = w908345 y U by funext i; simp,
      ← w883580.Cone.w422331 (S := S) w083031 w481688 (w137077.w416134 w512847), w155652, w913463]
    exact w732523 (S := S) w789912 w877478 hT₂ w616197 w858106
  have hR : w085783 S (m + 1) (w908345 y U) Z 1 ⊞₂ w085783 S (m + 1) (v993865 r (m + 1) (w868153 U)) Z 0 =
      w883580.Cone.v896483 S (m + 1) (w908345 (fun i j => y i j + if j < m + 1 then ((i : ℕ) : ℝ≥0) else 0) U)
        (fun ω => C *ᵥ Z ω) := by
    unfold w085783
    rw [w275582, w137077.w380045 (S := S) hUT w512847, w913463,
      w732523 (S := S) w481688 (w137077.w180297 hfU) hT₂ w616197 w858106, w005055,
      w734561 (S := S) w083031 hfy hT₁ w292444 w858106, ← w883580.Cone.w422331 (S := S) w083031 w481688 w858106, w155652]
  rw [hL, hR]

end w920300.w047857.w644876.w439725.w418820
