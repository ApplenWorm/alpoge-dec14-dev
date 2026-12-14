module

public import P.M29954

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961
open w903466 v747052 v747052.Sub
namespace w904492.w455130
variable {K : Type} [Field K] {M : w322504.{0} K} {ι κ : Type} [Fintype ι] [Fintype κ]

def w189907 (z z' : M.F) (m : ℤ) (S : M.Sub ι) : M.Sub ι :=
  ((S ⊓ w264436 fun _ => z.step m) ⊔ w264436 fun _ => z.step (m + 1)) ⊓ w264436 fun _ => z'.step (-m)
def w779923 (z z' : M.F) (S : M.Sub ι) : M.Sub ι := ⨆ m : ℤ, w189907 z z' m S

variable {z z' : M.F} {R : ℕ} {e : ℤ → M.tov747052.w775052}

theorem w826480 : Monotone (w779923 z z' : M.Sub ι → M.Sub ι) := fun _ _ h =>
  iSup_mono fun _ => inf_le_inf_right _ (sup_le_sup_right (inf_le_inf_right _ h) _)

theorem w087857 (m : ℤ) (S : M.Sub ι) : w189907 z z' m S ≤ w779923 z z' S := le_iSup (fun m => w189907 z z' m S) m

theorem w778425 (U : M.Sub Unit) : (w264436 fun _ : Unit => U) = U :=
  Sub.ext fun x => (w380618 _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem v627375 {f g k : M.tov747052.w775052} (h : f * g = k) (w : M.W) : f.1 (g.1 w) = k.1 w :=
  LinearMap.congr_fun (congrArg Subtype.val h) w

theorem w767627 (m : ℤ) (w : M.W) : (v382616 e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace v916798
variable (c : v916798 z z' R e)
include c

theorem v998217 {m : ℤ} {x : ι → M.W} : x ∈ (w264436 fun _ : ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [w380618, ← c.w373349, w275936 (c.idem m), forall_const]

theorem w062953 {m : ℤ} {x : ι → M.W} :
    x ∈ (w264436 fun _ : ι => z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  rw [← c.v998217, Int.cast_add, Int.cast_one]

theorem w277327 {m : ℤ} {x : ι → M.W} : x ∈ (w264436 fun _ : ι => z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [w380618, ← c.w129160, w275936 (c.w576380 _), forall_const]
  exact forall_congr' fun i => sub_eq_self

omit [Fintype ι] in
theorem w554564 (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i => (v382616 e m).1 (x i)) = x := by
  funext i
  have h := LinearMap.congr_fun (congrArg Subtype.val c.w456722) (x i)
  rw [AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply] at h
  rw [Finset.sum_apply]
  exact h

theorem w894191 (m : ℤ) (S : M.Sub ι) : w189907 z z' m S = (S ⊓ w264436 fun _ => z.step m).v945542 (v382616 e m) := by
  refine le_antisymm ?_ (w457725.2 fun s hs => ⟨v041526.2 ⟨s, hs, fun i => -(e (m + 1)).1 (s i), ?_, ?_⟩, ?_⟩)
  · rintro x ⟨hx, hx'⟩
    obtain ⟨s, hs, t, ht, rfl⟩ := v041526.1 hx
    refine ⟨s, hs, funext fun i => ?_⟩
    have := c.w277327.1 hx' i
    rw [Pi.add_apply, map_add, c.w062953.1 ht i] at this
    change (v382616 e m).1 (s i) = s i + t i
    rw [w767627, c.v998217.1 hs.2 i, sub_eq_add_neg, eq_neg_of_add_eq_zero_right this]
  · exact c.w062953.2 fun i => by rw [map_neg, v627375 (c.idem _)]
  · funext i
    rw [Pi.add_apply, w767627, c.v998217.1 hs.2 i, sub_eq_add_neg]
  · exact c.w277327.2 fun i => v627375 (c.w990583 (by omega)) _

theorem w936182 {m : ℤ} {S : M.Sub ι} {x : ι → M.W} : x ∈ (w189907 z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (v382616 e m).1 (s i)) = x := by
  rw [c.w894191, w046610]
  simp only [v695908, c.v998217, and_assoc]

theorem w357954 {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (w779923 z z' S).1 ↔ ∀ m, (fun i => (v382616 e m).1 (x i)) ∈ (w189907 z z' m S).1 := by
  refine ⟨fun hx m => ?_, fun hx => ?_⟩
  · have le : w779923 z z' S ≤ (w189907 z z' m S).w884235 (v382616 e m) := iSup_le fun l y hy => by
      obtain ⟨s, -, -, rfl⟩ := c.w936182.1 hy
      rw [w100211]
      rcases eq_or_ne m l with rfl | hl
      · simpa only [v627375 (c.w479097 m)] using hy
      · exact Set.mem_of_eq_of_mem (funext fun i => v627375 (c.w982100 hl) _) (Submodule.zero_mem _)
    exact le hx
  · rw [← c.w554564 x]
    exact Submodule.sum_mem _ fun m _ => w087857 m S (hx m)

theorem w572311 (m : ℤ) (S : M.Sub ι) : w189907 z z' m (w779923 z z' S) = w189907 z z' m S := by
  refine le_antisymm (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨s, hs, -, rfl⟩ := c.w936182.1 hx
    exact c.w357954.1 hs m
  · obtain ⟨s, -, -, rfl⟩ := c.w936182.1 hx
    exact c.w936182.2 ⟨_, w087857 m S hx, fun i => v627375 (c.w162642 le_rfl) _,
      funext fun i => v627375 (c.w479097 m) _⟩

theorem w299117 (m : ℤ) (S : M.Sub ι) : w322504.w553964 (M := M) (S ⊓ w264436 fun _ => z.step m) =
    w322504.w553964 (w189907 z z' m S) + w322504.w553964 (M := M) (S ⊓ w264436 fun _ => z.step (m + 1 : ℤ)) := by
  rw [w322504.w193360 (v382616 e m), c.w894191]
  congr 2
  refine Sub.ext fun x => ?_
  simp only [v695908, w100211, v860310, c.v998217, funext_iff, Pi.zero_apply, w767627, sub_eq_zero, and_assoc]
  refine and_congr_right fun _ => ⟨fun hx i => (hx.2 i).symm.trans (hx.1 i), fun hx => ?_⟩
  have fix : ∀ i, (e m).1 (x i) = x i := fun i => by rw [← hx i, v627375 (c.w010403 (by omega))]
  exact ⟨fix, fun i => (fix i).trans (hx i).symm⟩

theorem w534829 (m : ℤ) (S : M.Sub ι) :
    w322504.w553964 (M := M) (w779923 z z' S ⊓ w264436 fun _ => z.step m) = w322504.w553964 (M := M) (S ⊓ w264436 fun _ => z.step m) := by
  have high : ∀ l : ℤ, R < l →
      w322504.w553964 (M := M) (w779923 z z' S ⊓ w264436 fun _ => z.step l) = w322504.w553964 (M := M) (S ⊓ w264436 fun _ => z.step l) :=
    fun l hl => by rw [w576601 c.int hl, w738055, inf_bot_eq, inf_bot_eq]
  rcases le_or_gt m (R + 1) with hm | hm
  · induction m, hm using Int.leInductionDown with
    | base => exact high _ (by omega)
    | pred m _ ih => rw [c.w299117, c.w299117 (m - 1) S, c.w572311, sub_add_cancel, ih]
  · exact high m (by omega)

theorem w554937 (S : M.Sub ι) : w322504.w553964 (w779923 z z' S) = w322504.w553964 S := by
  have := c.w534829 (-R) S
  rwa [w431374 c.int le_rfl, w800802, inf_top_eq, inf_top_eq] at this

theorem w572680 : w779923 z z' (⊤ : M.Sub ι) = ⊤ := w322504.w481802 le_top (c.w554937 ⊤).ge

theorem w119263 : w779923 z z' (⊥ : M.Sub ι) = ⊥ := (w322504.w481802 bot_le (c.w554937 ⊥).le).symm

theorem w804220 (t : Matrix κ ι K) (A : M.Sub ι) : (w779923 z z' A).map t ≤ w779923 z z' (A.map t) := by
  rintro _ ⟨x, hx, rfl⟩
  refine c.w357954.2 fun m => ?_
  obtain ⟨s, hs, fix, eq⟩ := c.w936182.1 (c.w357954.1 hx m)
  refine c.w936182.2 ⟨_, ⟨s, hs, rfl⟩, fun k => ?_, ?_⟩
  · rw [← congrFun (w552759 (e m).1 t s) k, funext fix]
  · rw [← w552759, ← w552759, eq]

theorem w573948 (t : Matrix κ ι K) (B : M.Sub κ) : w779923 z z' (B.v663963 t) ≤ (w779923 z z' B).v663963 t :=
  w122697.1 ((c.w804220 t _).trans (w826480 (w122697.2 le_rfl)))

theorem w279828 (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    w189907 z z' m (A.w530411 B) = (w189907 z z' m A).w530411 (w189907 z z' m B) := by
  refine Sub.ext fun x => ?_
  simp only [w509559, c.w936182]
  constructor
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨_, hs.1, fun i => fix _, rfl⟩, _, hs.2, fun i => fix _, rfl⟩
  · rintro ⟨⟨s, hs, fix, eq⟩, t, ht, fix', eq'⟩
    refine ⟨Sum.elim s t, ⟨hs, ht⟩, Sum.rec fix fix', funext (Sum.rec (congrFun eq) (congrFun eq'))⟩

theorem w718561 (A : M.Sub ι) (B : M.Sub κ) : w779923 z z' (A.w530411 B) = (w779923 z z' A).w530411 (w779923 z z' B) :=
  Sub.ext fun x => by simp only [w509559, c.w357954, c.w279828, forall_and]

theorem w457308 (S : M.Sub Unit) : w560912.w911999 z z' (w779923 z z' S) :=
  (c.w023243 _).2 fun m => w457725.2 fun _ hx => w087857 m S (c.w357954.1 hx m)

theorem w772401 {S : M.Sub Unit} (h : w560912.w911999 z z' S) : w779923 z z' S = S := by
  refine w322504.w481802 (iSup_le fun m => ?_) (c.w554937 S).ge
  rw [c.w894191]
  exact (w316784 _ inf_le_left).trans ((c.w023243 S).1 h m)

theorem w592379 (S : M.Sub Unit) (b : ℝ) :
    w322504.w553964 (M := M) (w779923 z z' S ⊓ z.step b) = w322504.w553964 (M := M) (S ⊓ z.step b) := by
  simpa only [w778425, ← c.int.1 b] using c.w534829 ⌈b⌉ S
end v916798

end w904492.w455130
end w357961
