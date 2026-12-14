module
public import P.M27275
public import P.M05742
public import P.M44948
public import P.M13273

@[expose] public section

open MeasureTheory Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w508392
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w296662 w920300.w047857

variable {p : ℕ} [Fact p.Prime]

namespace w086192

variable {m : ℕ} {Ω : w322504.{0} (w702044 p)} {κ : ℝ}

theorem w338743 {ι : Type} {x x' y y' : ℕ → ι → Ω.F} (h : w249114 p x y) (hx : ∀ D i, x D i = x' D i)
    (hy : ∀ D i, y D i = y' D i) : w249114 p x' y' :=
  ((w249114.v712382 fun D i => (hx D i).symm).trans h).trans (w249114.v712382 hy)

theorem w614612 {N : w816164 Ω} {y : Ω.F} (h : w509634 N p fun _ (_ : Unit) => y) (ι : Type) :
    w509634 N p fun _ (_ : ι) => y := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun D hD _ => hD ()⟩

theorem w097942 (X : w248723 m Ω κ) (k k' : ℕ →₀ ℤ) (D : ℕ) (s t : (w702044 p)ˣ) :
    Commute ((X.v945348 k).tor p D s) ((X.v945348 k').tor p D t) := by
  apply Units.ext
  rw [Units.val_mul, Units.val_mul, w816164.w808315, w816164.w808315]
  exact ((X.w533742 k' k _) _).symm.eq

theorem w025483 (X : w248723 m Ω κ) {ι : Type} {y : Ω.F} (h : w509634 (X.v945348 0) p fun _ (_ : ι) => y)
    (t : ι → (w702044 p)ˣ) : w249114 p (fun D i => w287216 ((X.v945348 0).tor p D (t i)) • y) fun _ _ => y := by
  have ha := w248723.w932938 h h t
  have hn := w584902 X h t
  simp only [add_zero, neg_zero] at ha hn
  have hs := hn.smul fun D i => w287216 ((X.v945348 0).tor p D (t i))
  refine ha.trans (w338743 hs.symm ?_ ?_)
  · intro D i
    rw [map_mul, mul_smul]
  · intro D i
    simp

theorem w108573 (X : w248723 m Ω κ) {ι : Type} {y : Ω.F} (hy : ∀ k, w509634 (X.v945348 k) p fun _ (_ : ι) => y)
    (t : ι → (w702044 p)ˣ) (k : ℕ →₀ ℤ) (n : ℕ) :
    w249114 p (fun D i => w287216 ((X.v945348 (n • k)).tor p D (t i)) • y)
      fun D i => w287216 ((X.v945348 k).tor p D (t i) ^ n) • y := by
  induction n with
  | zero => simpa using w025483 X (hy 0) t
  | succ n ih =>
    rw [show (n + 1) • k = k + n • k by rw [add_nsmul, one_nsmul, add_comm]]
    have ha := w248723.w932938 (hy k) (hy (n • k)) t
    have hs := ih.smul fun D i => w287216 ((X.v945348 k).tor p D (t i))
    refine ha.trans (w338743 hs ?_ ?_)
    · intro D i
      rw [map_mul, mul_smul]
    · intro D i
      rw [pow_succ', map_mul, mul_smul]

theorem w423451 (X : w248723 m Ω κ) {ι : Type} {y : Ω.F} (hy : ∀ k, w509634 (X.v945348 k) p fun _ (_ : ι) => y)
    (t : ι → (w702044 p)ˣ) (j : ℕ) :
    w249114 p (fun D i => w287216 ((X.v945348 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) • y)
      fun D i => w287216 (w390967 (fun l => X.w110838 l) p D (t i) j) • y := by
  induction j with
  | zero => simpa [w390967] using w025483 X (hy 0) t
  | succ j ih =>
    have hW : ∑ l ∈ Finset.range (j + 1), Finsupp.single l (l : ℤ) =
        j • Finsupp.single j (1 : ℤ) + ∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ) := by
      rw [Finset.sum_range_succ, add_comm, Finsupp.smul_single, nsmul_eq_mul, mul_one]
    have hnl : X.w110838 j = X.v945348 (Finsupp.single j 1) := rfl
    rw [hW]
    simp only [w390967, hnl]
    have ha := w248723.w932938 (hy (j • Finsupp.single j (1 : ℤ)))
      (hy (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))) t
    have hn := (w108573 X hy t (Finsupp.single j 1) j).smul fun D i =>
      w287216 ((X.v945348 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i))
    have hi := ih.smul fun D i => w287216 ((X.v945348 (Finsupp.single j 1)).tor p D (t i) ^ j)
    have e1 : w249114 p (fun D i => w287216 ((X.v945348 (j • Finsupp.single j (1 : ℤ))).tor p D (t i) *
          (X.v945348 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) • y)
        fun D i => w287216 ((X.v945348 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) •
          w287216 ((X.v945348 (Finsupp.single j 1)).tor p D (t i) ^ j) • y := by
      refine w338743 hn (fun D i => ?_) fun D i => rfl
      rw [← mul_smul, ← map_mul, (w097942 X _ _ D (t i) (t i)).eq]
    have e2 : w249114 p (fun D i => w287216 ((X.v945348 (∑ l ∈ Finset.range j, Finsupp.single l (l : ℤ))).tor p D (t i)) •
          w287216 ((X.v945348 (Finsupp.single j 1)).tor p D (t i) ^ j) • y)
        fun D i => w287216 ((X.v945348 (Finsupp.single j 1)).tor p D (t i) ^ j *
          w390967 (fun l => X.w110838 l) p D (t i) j) • y := by
      refine w338743 hi (fun D i => ?_) fun D i => ?_
      · rw [← mul_smul, ← mul_smul, ← map_mul, ← map_mul, ((w097942 X _ _ D (t i) (t i)).pow_right j).eq]
      · rw [map_mul, mul_smul]
    exact ha.trans (e1.trans e2)

end w086192

open w086192 in
theorem w940442 {m : ℕ} {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) (r : ℕ) {y : Ω.F}
    (hy : ∀ k, w509634 (X.v945348 k) p fun _ (_ : Unit) => y) (t : ℕ → (w702044 p)ˣ) :
    w249114 p (fun D (_ : Unit) =>
            w287216 ((X.v945348 (-∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ))).tor p D (t D))⁻¹ • y)
      (fun D _ => w287216 (w390967 (fun l => X.w110838 l) p D (t D) (r + 1)) • y) := by
  have hs : ∑ l : Fin (r + 1), Finsupp.single (l : ℕ) (l : ℤ) =
      ∑ l ∈ Finset.range (r + 1), Finsupp.single l (l : ℤ) :=
    Fin.sum_univ_eq_sum_range (fun l => Finsupp.single l (l : ℤ)) (r + 1)
  have hy' : ∀ k, w509634 (X.v945348 k) p fun _ (_ : ℕ) => y := fun k => w614612 (hy k) ℕ
  rw [hs]
  have h1 := w584902 X (hy' (∑ l ∈ Finset.range (r + 1), Finsupp.single l (l : ℤ))) t
  have h2 := w423451 X hy' t (r + 1)
  exact (h1.trans h2).comp fun D (_ : Unit) => D

end w920300.w047857.w508392
