module

public import P.M19127
public import P.M50951

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961
open w903466 v747052 v747052.Sub
namespace w904492.w455130
variable {K : Type} [Field K] {M : w322504.{0} K} {z z' : M.F} {R : ℕ}

theorem w431374 (hz : w327685 z R) {m : ℤ} (hm : m ≤ -R) : z.step m = ⊤ :=
  top_le_iff.1 (hz.2.1.ge.trans (z.anti (by exact_mod_cast hm)))

theorem w576601 (hz : w327685 z R) {m : ℤ} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  le_bot_iff.1 ((z.anti (by exact_mod_cast hm)).trans hz.2.2.le)

theorem w657836 (hz : w327685 z R) (a : ℝ) : ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    refine z.anti (Int.cast_le.2 ?_)
    have : -⌈a⌉ < ⌈b⌉ := Int.lt_ceil.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])
    omega
  · rw [Set.mem_Ioi]
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem w124431 (hz : w327685 z R) (m : ℤ) : z.v008408 {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have ceil : ⌈(m : ℝ) - 1 / 2⌉ = m := Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  have step : z.step (m - 1 / 2) = z.step m := by rw [hz.1, ceil]
  refine ⟨measure_mono_null (t := Set.Ici ((m : ℝ) - 1 / 2) \ Set.Ici m) ?_ ?_, step⟩
  · rintro _ rfl
    exact ⟨le_rfl, by simp⟩
  · rw [← measureReal_eq_zero_iff, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      w560912.w212221, w560912.w212221, step, sub_self]

variable (h : w560912.w880964 z z') (hz : w327685 z R)
include h hz

theorem w347271 (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) :=
  w657836 hz a ▸ h.symm.w497637 a

theorem w352986 : w327685 z' R := by
  refine ⟨fun a => ?_, ?_, ?_⟩
  · have h₁ := w322504.w472516 (w347271 h hz a)
    have h₂ := w322504.w472516 (w347271 h hz (⌈a⌉ : ℤ))
    rw [Int.ceil_intCast] at h₂
    exact (w919496.w088851 (z'.anti (Int.le_ceil a)) (by rw [w322504.w230914, w322504.w230914]; linarith)).symm
  · have := w347271 h hz (-R : ℤ)
    rw [Int.ceil_intCast, w576601 hz (by omega)] at this
    simpa using eq_top_of_isCompl_bot this
  · have := w347271 h hz (R + 1 : ℤ)
    rw [Int.ceil_intCast, w431374 hz (by omega)] at this
    simpa using eq_bot_of_isCompl_top this

theorem w696363 (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := w347271 h hz (1 - m : ℤ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

omit h hz in
structure v916798 (z z' : M.F) (R : ℕ) (e : ℤ → M.tov747052.w775052) : Prop where
  w224517 : w560912.w880964 z z'
  int : w327685 z R
  idem : ∀ m, e m * e m = e m
  w373349 : ∀ m : ℤ, v945542 (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, v945542 (1 - e m) ⊤ = z'.step (1 - m : ℤ)

theorem w394997 : ∃ e, v916798 z z' R e := by
  choose e idem w373349 ker using fun m => w009068 (w696363 h hz m)
  exact ⟨e, h, hz, idem, w373349, ker⟩

omit h hz
def v382616 (e : ℤ → M.tov747052.w775052) (m : ℤ) : M.tov747052.w775052 := e m - e (m + 1)

namespace v916798
variable {e : ℤ → M.tov747052.w775052} (c : v916798 z z' R e)
include c

theorem w576380 (m : ℤ) : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem w129160 (m : ℤ) : v945542 (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem w010403 {l m : ℤ} (hl : l ≤ m) : e l * e m = e m :=
  (w827412 (c.idem l)).1 (by rw [c.w373349, c.w373349]; exact z.anti (Int.cast_le.2 hl))

theorem w306505 {l m : ℤ} (hl : l ≤ m) : e m * e l = e m := by
  have := (w827412 (f := 1 - e l) (c.w576380 m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  rw [sub_mul, one_mul, sub_eq_self, mul_sub, mul_one, sub_eq_zero] at this
  exact this.symm

theorem v500185 {m : ℤ} (hm : (R : ℤ) < m) : e m = 0 :=
  w924329.1 ((c.w373349 m).trans (w576601 c.int hm))

theorem v157865 {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (w924329.1 ((c.ker m).trans (w576601 (w352986 c.w224517 c.int) (by omega))))).symm

theorem w162642 {l m : ℤ} (hl : l ≤ m) : e l * v382616 e m = v382616 e m := by
  rw [v382616, mul_sub, c.w010403 hl, c.w010403 (by omega)]

theorem w990583 {l m : ℤ} (hl : m < l) : e l * v382616 e m = 0 := by
  rw [v382616, mul_sub, c.w306505 hl.le, c.w306505 (by omega), sub_self]

theorem w861863 {l m : ℤ} (hl : l ≤ m) : v382616 e m * e l = v382616 e m := by
  rw [v382616, sub_mul, c.w306505 hl, c.w306505 (by omega)]

theorem w614130 {l m : ℤ} (hl : m < l) : v382616 e m * e l = 0 := by
  rw [v382616, sub_mul, c.w010403 hl.le, c.w010403 (by omega), sub_self]

theorem w479097 (m : ℤ) : v382616 e m * v382616 e m = v382616 e m := by
  rw [v382616.eq_1 e m, sub_mul, ← v382616, c.w162642 le_rfl, c.w990583 (by omega), sub_zero]

theorem w982100 {l m : ℤ} (hl : l ≠ m) : v382616 e l * v382616 e m = 0 := by
  rw [v382616.eq_1 e l, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.w162642 hl.le, c.w162642 (by omega), sub_self]
  · rw [c.w990583 hl, c.w990583 (by omega), sub_self]

theorem w456722 : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, v382616 e m = 1 := by
  have w033192 : ∀ n : ℤ, -(R : ℤ) - 1 ≤ n → ∑ m ∈ Finset.Icc (-(R : ℤ)) n, v382616 e m = 1 - e (n + 1) := by
    intro n hn
    induction n, hn using Int.leInduction with
    | base => rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, c.v157865 (by omega), sub_self]
    | succ n hn ih =>
      rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.sum_insert (by simp), ih, v382616]
      abel
  rw [w033192 R (by omega), c.v500185 (by omega), sub_zero]

theorem w552211 (m : ℤ) : v945542 (v382616 e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have w689948 : e m * (1 - e (m + 1)) = v382616 e m := by rw [mul_sub, mul_one, c.w010403 (by omega), v382616]
  rw [← c.w373349, ← c.w129160, w111516 (c.idem m) (c.w576380 _), w689948]
  rw [w689948, sub_mul, one_mul, c.w306505 (by omega), v382616]

theorem w940152 {f : M.tov747052.w775052} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → v382616 e i * f = 0) :
    v945542 f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (v945542 (v382616 e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.w456722, Finset.sum_mul]
  refine w962122 fun i _ => ?_
  by_cases hi : p i
  · exact (w571547 _ _).trans (le_iSup₂_of_le i hi le_rfl)
  · rw [hf i hi, w661116]
    exact bot_le

theorem w750297 (m : ℤ) : z.step m = ⨆ i ≥ m, (v945542 (v382616 e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.w373349]
    exact c.w940152 fun i hi => c.w614130 (not_le.1 hi)
  · rw [c.w552211]
    exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem w389788 (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (v945542 (v382616 e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.w129160]
    exact c.w940152 fun i hi => by rw [mul_sub, mul_one, c.w861863 (by omega), sub_self]
  · rw [c.w552211]
    exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem w305748 (S : M.Sub Unit) : w560912.w911999 z z' S ↔ ∀ m, S.v945542 (e m) ≤ S := by
  simp only [c.w224517.w023243, w388351 (c.idem _), c.w373349, c.ker]
  refine ⟨fun hS m => ?_, fun hS a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · have := hS _ (w124431 c.int m).1
    have w755921 := (w124431 (w352986 c.w224517 c.int) (1 - m)).2
    rwa [(w124431 c.int m).2, show -((m : ℝ) - 1 / 2) = (1 - m : ℤ) - 1 / 2 by push_cast; ring, w755921] at this
  · refine (hS ⌈a⌉).le.trans (sup_le_sup (c.int.1 a ▸ le_rfl) (inf_le_inf_left S (z'.anti ?_)))
    push_cast
    linarith [Int.ceil_lt_add_one a]

theorem w023243 (S : M.Sub Unit) : w560912.w911999 z z' S ↔ ∀ m, S.v945542 (v382616 e m) ≤ S := by
  rw [c.w305748]
  refine ⟨fun hS m => (w712659 _ _ S).trans (sup_le (hS _) (hS _)), fun hS m => ?_⟩
  rw [← mul_one (e m), ← c.w456722, Finset.mul_sum]
  refine w962122 fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.w162642 hi]
    exact hS i
  · rw [c.w990583 hi, w661116]
    exact bot_le
end v916798

end w904492.w455130
end w357961
