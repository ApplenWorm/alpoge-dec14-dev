module

public import P.M39656
public import P.M58294
public import P.M18542

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560 w904492
variable {K : Type} [Field K] {M : w322504.{0} K} (e : w904492.v174840 M) {S T : M.Sub Unit}

def w370625 (e : w904492.v174840 M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem w439924 (u : M.tov747052.w775052) (s : Finset ℤ) {A : ℤ → M.Sub Unit}
    (h : ∀ m ∈ s, (A m).v945542 u ≤ T) : v747052.Sub.v945542 u (s.sup A) ≤ T :=
  (v747052.Sub.w702029 u).l_le (Finset.sup_le fun m hm => (v747052.Sub.w702029 u).le_u (h m hm))

private theorem v062926 {f : M.tov747052.w775052} (hf : f * f = f) {x : Unit → M.W}
    (hx : x ∈ (v747052.Sub.v945542 f (⊤ : M.Sub Unit)).1) : (fun i => f.1 (x i)) = x := by
  obtain ⟨y, -, rfl⟩ := hx
  exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val hf) (y i)

private theorem w615601 : ∃ π : ℤ → M.tov747052.w775052,
    (∀ m (S : M.Sub Unit), S ⊓ w189907 e m ≤ S.v945542 (π m)) ∧
    (∀ m (S : M.Sub Unit), S.v945542 (π m) ≤ w189907 e m) ∧
    (∀ m (S : M.Sub Unit), S ≤ w189907 e m → S.v945542 (π m) ≤ S) ∧
    (∀ m m' (S : M.Sub Unit), m ≠ m' → S ≤ w189907 e m' → S.v945542 (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (w370625 e).sup fun m => S.v945542 (π m)) ∧
    ∀ S : M.Sub Unit, w560912.w911999 e.z e.z' S ↔ ∀ m, S.v945542 (π m) ≤ S := by
  obtain ⟨π, idem, w775305, sum, w373349, -, -, w990904⟩ := e.v420153
  have w510299 : ∀ m, v747052.Sub.v945542 (π m) ⊤ = w189907 e m := w373349
  have mem : ∀ m x, x ∈ (w189907 e m).1 → x ∈ (v747052.Sub.v945542 (π m) (⊤ : M.Sub Unit)).1 :=
    fun m x hx => by rwa [w510299]
  refine ⟨π, fun m S x hx => ⟨x, hx.1, v062926 (idem m) (mem m x hx.2)⟩,
    fun m S => (v747052.Sub.w316784 _ le_top).trans (w510299 m).le, fun m S hS => ?_,
    fun m m' S hmm hS => ?_, fun S => ?_, w990904⟩
  · rintro _ ⟨x, hx, rfl⟩
    show (fun i => (π m).1 (x i)) ∈ S.1
    rwa [v062926 (idem m) (mem m x (hS hx))]
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, -, rfl⟩ := mem m' x (hS hx)
    refine v747052.Sub.v860310.2 (funext fun i => ?_)
    exact LinearMap.congr_fun (congrArg Subtype.val (w775305 m m' hmm)) (y i)
  · have key (s : Finset ℤ) : S.v945542 (∑ m ∈ s, π m) ≤ s.sup fun m => S.v945542 (π m) := by
      induction s using Finset.induction_on with
      | empty => simp [v747052.Sub.w661116]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sup_insert]
        exact (v747052.Sub.w588601 _ _ S).trans (sup_le_sup_left ih _)
    simpa only [show ∑ m ∈ w370625 e, π m = 1 from sum, v747052.Sub.w830938] using key (w370625 e)

variable {e}
theorem w036670 (hS : w560912.w911999 e.z e.z' S) :
    S = (w370625 e).sup fun m => S ⊓ w189907 e m := by
  obtain ⟨π, -, w373349, -, -, cover, w990904⟩ := w615601 e
  exact le_antisymm ((cover S).trans (Finset.sup_mono_fun fun m _ => le_inf ((w990904 S).1 hS m)
    (w373349 m S))) (Finset.sup_le fun m _ => inf_le_left)

section w710782
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ w189907 e m)
include hA
theorem w116263 (m : ℤ) : s.sup A ⊓ w189907 e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, sub, -, self, w775305, -, -⟩ := w615601 e
  refine le_antisymm ((sub m _).trans (w439924 _ s fun k hk => ?_)) ?_
  · by_cases w815056 : k = m
    · subst w815056; simpa only [hk, ↓reduceIte] using self k _ (hA k)
    · exact (w775305 m k _ (Ne.symm w815056) (hA k)).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]

theorem w552778 (m : ℤ) : w560912.w911999 e.z e.z' (A m) := by
  obtain ⟨π, -, -, self, w775305, -, w990904⟩ := w615601 e
  refine (w990904 _).2 fun k => ?_
  by_cases w815056 : k = m
  · exact w815056 ▸ self k _ (hA k)
  · exact (w775305 k m _ w815056 (hA m)).trans bot_le

theorem w651417 : w560912.w911999 e.z e.z' (s.sup A) :=
  e.w224517.w428213 s fun m _ => w552778 hA m

theorem w901689 : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => simp [w694147.val_bot]
  | insert a s ha ih =>
    have meet : A a ⊓ s.sup A = ⊥ := le_bot_iff.1 <| (le_inf inf_le_right
      (inf_le_left.trans (hA a))).trans_eq (by simpa [ha] using w116263 s hA a)
    have := w919496.w391512 (A a) (s.sup A)
    rw [meet, w694147.val_bot] at this
    rw [Finset.sup_insert, Finset.sum_insert ha, ← ih]
    linarith

end w710782

theorem w161889 (e : w904492.v174840 M) : (w370625 e).sup (w189907 e) = ⊤ := by
  simpa using (w036670 e.w224517.w959651).symm

theorem w632778 {m : ℤ} (hm : m ∉ w370625 e) : w189907 e m = ⊥ := by
  simpa [w161889, hm] using w116263 (w370625 e) (fun k => le_refl (w189907 e k)) m

theorem w738743 (hS : w560912.w911999 e.z e.z' S) :
    val S = ∑ m ∈ w370625 e, val (S ⊓ w189907 e m) :=
  (congrArg val (w036670 hS)).trans (w901689 _ fun m => inf_le_right)

theorem w343562 (hS : w560912.w911999 e.z e.z' S) (hT : w560912.w911999 e.z e.z' T)
    (h : ∀ m ∈ w370625 e, S ⊓ w189907 e m = T ⊓ w189907 e m) : S = T :=
  (w036670 hS).trans ((Finset.sup_congr rfl h).trans (w036670 hT).symm)

def w433116 (e : w904492.v174840 M) (m : ℤ) : M.Sub Unit := ((w370625 e).erase m).sup (w189907 e)

theorem w724922 (e : w904492.v174840 M) (m : ℤ) : w189907 e m ⊓ w433116 e m = ⊥ := by
  simpa [w433116, inf_comm] using w116263 ((w370625 e).erase m) (fun k => le_refl (w189907 e k)) m

theorem w533903 (hS : w560912.w911999 e.z e.z' S) (m : ℤ) :
    S = (S ⊓ w189907 e m) ⊔ (S ⊓ w433116 e m) := by
  refine le_antisymm ((w036670 hS).le.trans (Finset.sup_le fun k hk => ?_))
    (sup_le inf_le_left inf_le_left)
  by_cases w815056 : k = m
  · exact w815056 ▸ le_sup_left
  · exact (inf_le_inf_left S (Finset.le_sup (f := w189907 e) (Finset.mem_erase.2 ⟨w815056, hk⟩))).trans
      le_sup_right

theorem w547701 {n n' : M.F} (h : w560912.w880964 n n') (hz : w560912.w746031 n n' e.z)
    (hz' : w560912.w746031 n n' e.z') (m : ℤ) : w560912.w911999 n n' (w189907 e m) :=
  (h.w953082 (hz _) (hz' _)).2

theorem w159207 {n n' : M.F} (h : w560912.w880964 n n') (hz : w560912.w746031 n n' e.z)
    (hz' : w560912.w746031 n n' e.z') (m : ℤ) : w560912.w911999 n n' (w433116 e m) :=
  h.w428213 _ fun k _ => w547701 h hz hz' k

theorem w123922 (hS : w560912.w911999 e.z e.z' S) {x : M.F} (hx : w560912.w746031 e.z e.z' x) :
    w530770 (w560912.v777704 S) x = ∑ m ∈ w370625 e, w530770 (w560912.v777704 (S ⊓ w189907 e m)) x := by
  simp only [w560912.w881173]
  rw [← integral_finsetSum _ fun m _ => w560912.w164374 _ _]
  congr 1 with a
  rw [Finset.sum_sub_distrib, w738743 (e.w224517.w953082 hS (hx a)).2]
  congr 1
  · exact Finset.sum_congr rfl fun m _ => by rw [inf_right_comm]
  · split_ifs
    exacts [w738743 hS, Finset.sum_const_zero.symm]

theorem w929716 {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) :
    w530770 (w560912.v777704 S) x = w530770 (w560912.v777704 S) y := by
  simp only [w560912.w881173, inf_comm S, h]

end w357961.w080701
