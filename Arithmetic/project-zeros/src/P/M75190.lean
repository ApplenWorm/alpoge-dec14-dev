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

theorem w087857 (m : ℤ) (S : M.Sub ι) : w189907 z z' m S ≤ w779923 z z' S := le_iSup (w189907 z z' · S) m

theorem w778425 (U : M.Sub Unit) : (w264436 fun _ : Unit => U) = U :=
  v747052.Sub.ext fun x => (w380618 _ x).trans ⟨fun h => h (), fun h _ => h⟩

theorem v627375 {f g k : M.tov747052.w775052} (h : f * g = k) (w : M.W) : f.1 (g.1 w) = k.1 w := by
  subst h; rfl

theorem w767627 (m : ℤ) (w : M.W) : (v382616 e m).1 w = (e m).1 w - (e (m + 1)).1 w := rfl

namespace v916798
variable (c : v916798 z z' R e)
include c

theorem v998217 {m : ℤ} {x : ι → M.W} : x ∈ (w264436 fun _ : ι => z.step m).1 ↔ ∀ i, (e m).1 (x i) = x i := by
  simp only [w380618, ← c.w373349 m, w275936 (c.idem m)]
  exact forall_congr' fun _ => ⟨fun h => h (), fun h _ => h⟩

theorem w062953 {m : ℤ} {x : ι → M.W} :
    x ∈ (w264436 fun _ : ι => z.step (m + 1)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = x i := by
  simpa using c.v998217 (m := m + 1)

theorem w277327 {m : ℤ} {x : ι → M.W} : x ∈ (w264436 fun _ : ι => z'.step (-m)).1 ↔ ∀ i, (e (m + 1)).1 (x i) = 0 := by
  simp only [w380618, ← c.w129160 m, w275936 (c.w576380 (m + 1))]
  exact forall_congr' fun _ => ⟨fun h => by simpa using h (), fun h _ => by simp [h]⟩

private theorem w286086 (m : ℤ) : (w264436 fun _ : ι => z.step m) = (⊤ : M.Sub ι).v945542 (e m) :=
  v747052.Sub.ext fun _ => c.v998217.trans (w275936 (c.idem m)).symm

omit [Fintype ι] in
theorem w554564 (x : ι → M.W) : ∑ m ∈ Finset.Icc (-(R : ℤ)) R, (fun i => (v382616 e m).1 (x i)) = x := by
  funext i
  rw [Finset.sum_apply, ← LinearMap.sum_apply, ← AddSubmonoidClass.coe_finsetSum, c.w456722]
  rfl

theorem w936182 {m : ℤ} {S : M.Sub ι} {x : ι → M.W} : x ∈ (w189907 z z' m S).1 ↔
    ∃ s ∈ S.1, (∀ i, (e m).1 (s i) = s i) ∧ (fun i => (v382616 e m).1 (s i)) = x := by
  have idem := v627375 (c.idem (m + 1))
  simp only [w189907, v695908, v041526, c.v998217, c.w062953, c.w277327]
  constructor
  · rintro ⟨⟨s, ⟨hs, fix⟩, d, hd, rfl⟩, kill⟩
    refine ⟨s, hs, fix, funext fun i => ?_⟩
    have := kill i
    rw [Pi.add_apply, map_add, hd i] at this
    rw [w767627, fix i, Pi.add_apply, eq_neg_of_add_eq_zero_left this, sub_eq_add_neg, neg_neg]
  · rintro ⟨s, hs, fix, rfl⟩
    exact ⟨⟨s, ⟨hs, fix⟩, fun i => -(e (m + 1)).1 (s i), fun i => by simp [idem],
      funext fun i => by simp [w767627, fix, sub_eq_add_neg]⟩, fun i => by simp [w767627, fix, idem]⟩

theorem w894191 (m : ℤ) (S : M.Sub ι) : w189907 z z' m S = (S ⊓ w264436 fun _ => z.step m).v945542 (v382616 e m) :=
  v747052.Sub.ext fun _ => c.w936182.trans (by simp only [Sub.w046610, v695908, c.v998217, and_assoc])

theorem w357954 {S : M.Sub ι} {x : ι → M.W} :
    x ∈ (w779923 z z' S).1 ↔ ∀ m, (fun i => (v382616 e m).1 (x i)) ∈ (w189907 z z' m S).1 := by
  refine ⟨fun hx m =>
    (iSup_le fun l => ?_ : w779923 z z' S ≤ (w189907 z z' m S).w884235 (v382616 e m)) hx, fun h => ?_⟩
  · intro _ hy
    obtain ⟨s, hs, fix, rfl⟩ := c.w936182.1 hy
    obtain rfl | hl := eq_or_ne l m
    · exact c.w936182.2 ⟨s, hs, fix, funext fun i => (v627375 (c.w479097 l) _).symm⟩
    · simp only [Sub.w100211, v627375 (c.w982100 hl.symm)]
      exact zero_mem _
  · rw [← c.w554564 x]
    exact (w779923 z z' S).1.sum_mem fun m _ => w087857 m S (h m)

theorem w572311 (m : ℤ) (S : M.Sub ι) : w189907 z z' m (w779923 z z' S) = w189907 z z' m S := by
  refine v747052.Sub.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩ <;> obtain ⟨s, hs, fix, rfl⟩ := c.w936182.1 hx
  · exact c.w357954.1 hs m
  · exact c.w936182.2 ⟨_, w087857 m S hx, fun i => v627375 (c.w162642 le_rfl) _,
      funext fun i => v627375 (c.w479097 m) _⟩

theorem w299117 (m : ℤ) (S : M.Sub ι) : w322504.w553964 (M := M) (S ⊓ w264436 fun _ => z.step m) =
    w322504.w553964 (w189907 z z' m S) + w322504.w553964 (M := M) (S ⊓ w264436 fun _ => z.step (m + 1 : ℤ)) := by
  have ker : (S ⊓ w264436 fun _ => z.step m) ⊓ Sub.w884235 (v382616 e m) ⊥ = S ⊓ w264436 fun _ => z.step (m + 1 : ℤ) := by
    refine v747052.Sub.ext fun x => ?_
    simp only [v695908, Sub.w100211, v860310, c.v998217, funext_iff, Pi.zero_apply, w767627, sub_eq_zero]
    refine ⟨fun ⟨⟨hs, fix⟩, h⟩ => ⟨hs, fun i => (h i).symm.trans (fix i)⟩, fun ⟨hs, fix⟩ => ?_⟩
    have fix' : ∀ i, (e m).1 (x i) = x i := fun i => by
      rw [← fix i, v627375 (c.w010403 (le_add_of_nonneg_right zero_le_one))]
    exact ⟨⟨hs, fix'⟩, fun i => (fix' i).trans (fix i).symm⟩
  rw [c.w894191, ← ker]
  exact w322504.w193360 _ _

theorem w534829 (m : ℤ) (S : M.Sub ι) :
    w322504.w553964 (M := M) (w779923 z z' S ⊓ w264436 fun _ => z.step m) = w322504.w553964 (M := M) (S ⊓ w264436 fun _ => z.step m) := by
  have zero : ∀ (T : M.Sub ι) (n : ℤ), (R : ℤ) < n → w322504.w553964 (M := M) (T ⊓ w264436 fun _ => z.step n) = 0 :=
    fun T n h => by rw [w576601 c.int h, w738055, inf_bot_eq, w322504.w629957]
  obtain h | h := lt_or_ge (R : ℤ) m
  · rw [zero _ _ h, zero _ _ h]
  induction m, h using Int.leInductionDown with
  | base =>
    rw [c.w299117 _ (w779923 z z' S), c.w299117 _ S, c.w572311, zero _ _ (lt_add_one _),
      zero _ _ (lt_add_one _)]
  | pred n _ ih => rw [c.w299117 _ (w779923 z z' S), c.w299117 _ S, c.w572311, sub_add_cancel, ih]

theorem w554937 (S : M.Sub ι) : w322504.w553964 (w779923 z z' S) = w322504.w553964 S := by
  have := c.w534829 (-R) S
  rwa [w431374 c.int le_rfl, w800802, inf_top_eq, inf_top_eq] at this

theorem w572680 : w779923 z z' (⊤ : M.Sub ι) = ⊤ := w322504.w481802 le_top (c.w554937 ⊤).ge

theorem w119263 : w779923 z z' (⊥ : M.Sub ι) = ⊥ := (w322504.w481802 bot_le (c.w554937 ⊥).le).symm

theorem w804220 (t : Matrix κ ι K) (A : M.Sub ι) : (w779923 z z' A).map t ≤ w779923 z z' (A.map t) := by
  rw [w779923, w779923, w322504.v818941]
  refine iSup_mono fun m => ?_
  rw [c.w894191, c.w894191, ← Sub.w312588]
  refine Sub.w316784 _ ((v101918 _ _ _).trans (inf_le_inf_left _ ?_))
  rw [c.w286086, c.w286086, ← Sub.w312588]
  exact Sub.w316784 _ le_top

theorem w573948 (t : Matrix κ ι K) (B : M.Sub κ) : w779923 z z' (B.v663963 t) ≤ (w779923 z z' B).v663963 t :=
  w122697.1 ((c.w804220 t _).trans (w826480 (w122697.2 le_rfl)))

theorem w279828 (m : ℤ) (A : M.Sub ι) (B : M.Sub κ) :
    w189907 z z' m (A.w530411 B) = (w189907 z z' m A).w530411 (w189907 z z' m B) := by
  refine v747052.Sub.ext fun x => ?_
  simp only [c.w936182, Sub.w509559]
  constructor
  · rintro ⟨s, ⟨ha, hb⟩, fix, rfl⟩
    exact ⟨⟨_, ha, fun _ => fix _, rfl⟩, _, hb, fun _ => fix _, rfl⟩
  · rintro ⟨⟨a, ha, fa, w986238⟩, b, hb, fb, w779527⟩
    refine ⟨Sum.elim a b, ⟨ha, hb⟩, fun j => ?_, funext fun j => ?_⟩ <;> rcases j with i | k
    exacts [fa i, fb k, congrFun w986238 i, congrFun w779527 k]

theorem w718561 (A : M.Sub ι) (B : M.Sub κ) : w779923 z z' (A.w530411 B) = (w779923 z z' A).w530411 (w779923 z z' B) :=
  v747052.Sub.ext fun _ => by simp only [c.w357954, c.w279828, Sub.w509559, forall_and]

theorem w457308 (S : M.Sub Unit) : w560912.w911999 z z' (w779923 z z' S) :=
  (c.w023243 _).2 fun m => Sub.w457725.2 fun _ hx => w087857 m S (c.w357954.1 hx m)

theorem w772401 {S : M.Sub Unit} (h : w560912.w911999 z z' S) : w779923 z z' S = S := by
  refine w322504.w481802 (iSup_le fun m => ?_) (c.w554937 S).ge
  rw [c.w894191]
  exact (Sub.w316784 _ inf_le_left).trans ((c.w023243 S).1 h m)

theorem w592379 (S : M.Sub Unit) (b : ℝ) :
    w322504.w553964 (M := M) (w779923 z z' S ⊓ z.step b) = w322504.w553964 (M := M) (S ⊓ z.step b) := by
  have := c.w534829 ⌈b⌉ S
  rwa [w778425, ← c.int.1 b] at this
end v916798

end w904492.w455130
end w357961
