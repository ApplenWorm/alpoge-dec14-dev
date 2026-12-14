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
  top_unique (by rw [← hz.2.1]; exact z.anti (by exact_mod_cast hm))

theorem w576601 (hz : w327685 z R) {m : ℤ} (hm : (R : ℤ) < m) : z.step m = ⊥ :=
  eq_bot_iff.2 (by rw [← hz.2.2]; exact z.anti (by exact_mod_cast Int.add_one_le_iff.2 hm))

theorem w657836 (hz : w327685 z R) (a : ℝ) : ⨆ b ∈ Set.Ioi (-a), z.step b = z.step (1 - ⌈a⌉ : ℤ) := by
  refine le_antisymm (iSup₂_le fun b hb => ?_) (le_iSup₂_of_le ((1 - ⌈a⌉ : ℤ) : ℝ) ?_ le_rfl)
  · rw [hz.1 b]
    exact z.anti (Int.cast_le.2 (Int.le_ceil_iff.2 (by push_cast; linarith [Int.le_ceil a, Set.mem_Ioi.1 hb])))
  · exact Set.mem_Ioi.2 (by push_cast; linarith [Int.ceil_lt_add_one a])

theorem w124431 (hz : w327685 z R) (m : ℤ) : z.v008408 {(m : ℝ) - 1 / 2} = 0 ∧ z.step (m - 1 / 2) = z.step m := by
  have hs : z.step (m - 1 / 2) = z.step m := by
    rw [hz.1]; congr 2; exact Int.ceil_eq_iff.2 ⟨by linarith, by linarith⟩
  refine ⟨?_, hs⟩
  have h0 : z.v008408.real (Set.Ico ((m : ℝ) - 1 / 2) m) = 0 := by
    rw [← Set.Ici_sdiff_Ici, measureReal_sdiff (Set.Ici_subset_Ici.2 (by linarith)) measurableSet_Ici,
      w560912.w212221, w560912.w212221, hs, sub_self]
  rw [measureReal_eq_zero_iff] at h0
  exact measure_mono_null (Set.singleton_subset_iff.2
    (show (m : ℝ) - 1 / 2 ∈ Set.Ico ((m : ℝ) - 1 / 2) m from ⟨le_rfl, by linarith⟩)) h0

private theorem w896790 {x y c : M.Sub Unit} (hxy : x ≤ y) (hx : IsCompl x c) (hy : IsCompl y c) : x = y := by
  have v := w919496.w391512 x c
  have w := w919496.w391512 y c
  rw [hx.sup_eq_top, hx.inf_eq_bot] at v
  rw [hy.sup_eq_top, hy.inf_eq_bot] at w
  exact hxy.eq_of_not_lt fun hlt => (w919496.strict hlt).ne (by linarith)

variable (h : w560912.w880964 z z') (hz : w327685 z R)
include h hz

theorem w347271 (a : ℝ) : IsCompl (z'.step a) (z.step (1 - ⌈a⌉ : ℤ)) := by
  rw [← w657836 hz a]; exact h.symm.w497637 a

theorem w696363 (m : ℤ) : IsCompl (z.step m) (z'.step (1 - m : ℤ)) := by
  have := w347271 h hz ((1 - m : ℤ) : ℝ)
  rw [Int.ceil_intCast, sub_sub_cancel] at this
  exact this.symm

theorem w352986 : w327685 z' R := by
  refine ⟨fun a => (w896790 (z'.anti (Int.le_ceil a))
    (by simpa using w347271 h hz (⌈a⌉ : ℤ)) (w347271 h hz a)).symm, ?_, ?_⟩
  · simpa [hz.2.2] using (w696363 h hz (R + 1)).sup_eq_top
  · simpa [hz.2.1, add_comm] using (w696363 h hz (-R)).inf_eq_bot

omit h hz in
structure v916798 (z z' : M.F) (R : ℕ) (e : ℤ → M.tov747052.w775052) : Prop where
  w224517 : w560912.w880964 z z'
  int : w327685 z R
  idem : ∀ m, e m * e m = e m
  w373349 : ∀ m : ℤ, v945542 (e m) ⊤ = z.step m
  ker : ∀ m : ℤ, v945542 (1 - e m) ⊤ = z'.step (1 - m : ℤ)

theorem w394997 : ∃ e, v916798 z z' R e := by
  choose e he using fun m : ℤ => v747052.w009068 (w696363 h hz m)
  exact ⟨e, h, hz, fun m => (he m).1, fun m => (he m).2.1, fun m => (he m).2.2⟩

omit h hz
def v382616 (e : ℤ → M.tov747052.w775052) (m : ℤ) : M.tov747052.w775052 := e m - e (m + 1)

private theorem w807723 (e : ℤ → M.tov747052.w775052) (a : ℤ) :
    ∀ n : ℕ, ∑ m ∈ Finset.Icc a (a + n), v382616 e m = e a - e (a + n + 1)
  | 0 => by simp [v382616]
  | n + 1 => by
    rw [Nat.cast_succ, ← add_assoc, ← Finset.insert_Icc_right_eq_Icc_add_one (by omega),
      Finset.sum_insert (by simp), w807723 e a n, v382616]
    abel

namespace v916798
variable {e : ℤ → M.tov747052.w775052} (c : v916798 z z' R e)
include c

theorem w576380 (m : ℤ) : (1 - e m) * (1 - e m) = 1 - e m := IsIdempotentElem.one_sub (c.idem m)

theorem w129160 (m : ℤ) : v945542 (1 - e (m + 1)) ⊤ = z'.step (-m) := by
  rw [c.ker]; congr 1; push_cast; ring

theorem w010403 {l m : ℤ} (hl : l ≤ m) : e l * e m = e m :=
  (v747052.Sub.w827412 (c.idem l)).1 (by rw [c.w373349, c.w373349]; exact z.anti (Int.cast_le.2 hl))

theorem w306505 {l m : ℤ} (hl : l ≤ m) : e m * e l = e m := by
  have H := (v747052.Sub.w827412 (f := 1 - e l) (c.w576380 m)).1
    (by rw [c.ker, c.ker]; exact z'.anti (Int.cast_le.2 (by omega)))
  calc _ = (1 - e m) * (1 - e l) - (1 - e m - e l) := by noncomm_ring
    _ = e m := by rw [H]; abel

theorem v500185 {m : ℤ} (hm : (R : ℤ) < m) : e m = 0 :=
  v747052.Sub.w924329.1 (by rw [c.w373349]; exact w576601 c.int hm)

theorem v157865 {m : ℤ} (hm : m ≤ -R) : e m = 1 :=
  (sub_eq_zero.1 (v747052.Sub.w924329.1
    (by rw [c.ker]; exact w576601 (w352986 c.w224517 c.int) (by omega)))).symm

theorem w162642 {l m : ℤ} (hl : l ≤ m) : e l * v382616 e m = v382616 e m := by
  rw [v382616, mul_sub, c.w010403 hl, c.w010403 (by omega : l ≤ m + 1)]

theorem w990583 {l m : ℤ} (hl : m < l) : e l * v382616 e m = 0 := by
  rw [v382616, mul_sub, c.w306505 hl.le, c.w306505 (by omega : m + 1 ≤ l), sub_self]

theorem w861863 {l m : ℤ} (hl : l ≤ m) : v382616 e m * e l = v382616 e m := by
  rw [v382616, sub_mul, c.w306505 hl, c.w306505 (by omega : l ≤ m + 1)]

theorem w614130 {l m : ℤ} (hl : m < l) : v382616 e m * e l = 0 := by
  rw [v382616, sub_mul, c.w010403 hl.le, c.w010403 (by omega : m + 1 ≤ l), sub_self]

theorem w479097 (m : ℤ) : v382616 e m * v382616 e m = v382616 e m := by
  nth_rw 1 [v382616]
  rw [sub_mul, c.w162642 le_rfl, c.w990583 (lt_add_one m), sub_zero]

theorem w982100 {l m : ℤ} (hl : l ≠ m) : v382616 e l * v382616 e m = 0 := by
  rw [v382616, sub_mul]
  rcases hl.lt_or_gt with hl | hl
  · rw [c.w162642 hl.le, c.w162642 (by omega), sub_self]
  · rw [c.w990583 hl, c.w990583 (by omega), sub_zero]

theorem w456722 : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, v382616 e m = 1 := by
  have := w807723 e (-R) (2 * R)
  rw [show -(R : ℤ) + ((2 * R : ℕ) : ℤ) = R by push_cast; ring] at this
  rw [this, c.v157865 le_rfl, c.v500185 (by omega), sub_zero]

theorem w552211 (m : ℤ) : v945542 (v382616 e m) ⊤ = z.step m ⊓ z'.step (-m) := by
  have h1 : v382616 e m = e m * (1 - e (m + 1)) := by
    rw [v382616, mul_sub, mul_one, c.w010403 (by omega)]
  rw [← c.w373349 m, ← c.w129160 m, v747052.Sub.w111516 (c.idem m) (c.w576380 (m + 1)) ?_, ← h1]
  rw [mul_sub, sub_mul, mul_one, one_mul, c.w010403 (by omega : m ≤ m + 1), c.w306505 (by omega : m ≤ m + 1)]

theorem w940152 {f : M.tov747052.w775052} {p : ℤ → Prop} (hf : ∀ i, ¬ p i → v382616 e i * f = 0) :
    v945542 f (⊤ : M.Sub Unit) ≤ ⨆ i, ⨆ _ : p i, (v945542 (v382616 e i) ⊤ : M.Sub Unit) := by
  rw [← one_mul f, ← c.w456722, Finset.sum_mul]
  refine v747052.Sub.w962122 fun i _ => ?_
  by_cases hp : p i
  · exact le_iSup₂_of_le i hp (v747052.Sub.w571547 _ _)
  · rw [hf i hp, v747052.Sub.w661116]; exact bot_le

theorem w750297 (m : ℤ) : z.step m = ⨆ i ≥ m, (v945542 (v382616 e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.w373349 m]; exact c.w940152 fun i hi => c.w614130 (not_le.1 hi)
  · rw [c.w552211]; exact inf_le_left.trans (z.anti (Int.cast_le.2 hi))

theorem w389788 (m : ℤ) : z'.step (-m) = ⨆ i ≤ m, (v945542 (v382616 e i) ⊤ : M.Sub Unit) := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => ?_)
  · rw [← c.w129160 m]
    exact c.w940152 fun i hi => by rw [mul_sub, mul_one, c.w861863 (by omega), sub_self]
  · rw [c.w552211]; exact inf_le_right.trans (z'.anti (neg_le_neg (Int.cast_le.2 hi)))

theorem w305748 (S : M.Sub Unit) : w560912.w911999 z z' S ↔ ∀ m, S.v945542 (e m) ≤ S := by
  have h' := w352986 c.w224517 c.int
  have key : ∀ m : ℤ, S.v945542 (e m) ≤ S ↔ S = S ⊓ z.step m ⊔ S ⊓ z'.step (1 - m : ℤ) := fun m => by
    rw [v747052.w388351 (c.idem m), c.w373349, c.ker]
  simp only [key, c.w224517.w023243]
  refine ⟨fun H m => ?_, fun H a _ => le_antisymm ?_ (sup_le inf_le_left inf_le_left)⟩
  · obtain ⟨h0, hs⟩ := w124431 c.int m
    have := H _ h0
    rwa [hs, h'.1, show ⌈-((m : ℝ) - 1 / 2)⌉ = 1 - m from
      Int.ceil_eq_iff.2 ⟨by push_cast; linarith, by push_cast; linarith⟩] at this
  · have := (H (1 - ⌈-a⌉)).le
    rw [sub_sub_cancel, ← h'.1] at this
    exact this.trans (sup_le_sup_right (inf_le_inf_left _
      (z.anti (by push_cast; linarith [Int.ceil_lt_add_one (-a)]))) _)

theorem w023243 (S : M.Sub Unit) : w560912.w911999 z z' S ↔ ∀ m, S.v945542 (v382616 e m) ≤ S := by
  rw [c.w305748]
  refine ⟨fun H m => (v747052.Sub.w712659 (e m) (e (m + 1)) S).trans (sup_le (H m) (H (m + 1))), fun H m => ?_⟩
  rw [← mul_one (e m), ← c.w456722, Finset.mul_sum]
  refine v747052.Sub.w962122 fun i _ => ?_
  rcases le_or_gt m i with hi | hi
  · rw [c.w162642 hi]; exact H i
  · rw [c.w990583 hi, v747052.Sub.w661116]; exact bot_le
end v916798

end w904492.w455130
end w357961
