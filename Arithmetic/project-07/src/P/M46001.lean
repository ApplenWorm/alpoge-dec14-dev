module

public import P.M39656
public import P.M58294
public import P.M18542

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
open w904492
variable {K : Type} [Field K] {M : w322504.{0} K} (e : w904492.v174840 M) {S T : M.Sub Unit}

def w370625 (e : w904492.v174840 M) : Finset ℤ := Finset.Icc (-(e.R : ℤ)) e.R

private theorem w439924 (u : M.tov747052.w775052) (s : Finset ℤ) {A : ℤ → M.Sub Unit}
    (h : ∀ m ∈ s, (A m).v945542 u ≤ T) : v747052.Sub.v945542 u (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S : M.Sub Unit => S.v945542 u ≤ T) ?_ (fun a ha b hb => ?_) h
  · rintro _ ⟨x, hx, rfl⟩
    rw [show x = 0 from hx, map_zero]
    exact T.1.zero_mem
  · exact (Submodule.map_sup _ _ _).trans_le (sup_le ha hb)

private theorem w615601 : ∃ π : ℤ → M.tov747052.w775052,
    (∀ m (S : M.Sub Unit), S ⊓ w189907 e m ≤ S.v945542 (π m)) ∧
    (∀ m (S : M.Sub Unit), S.v945542 (π m) ≤ w189907 e m) ∧
    (∀ m (S : M.Sub Unit), S ≤ w189907 e m → S.v945542 (π m) ≤ S) ∧
    (∀ m m' (S : M.Sub Unit), m ≠ m' → S ≤ w189907 e m' → S.v945542 (π m) ≤ ⊥) ∧
    (∀ S : M.Sub Unit, S ≤ (w370625 e).sup fun m => S.v945542 (π m)) ∧
    ∀ S : M.Sub Unit, w560912.w911999 e.z e.z' S ↔ ∀ m, S.v945542 (π m) ≤ S := by
  obtain ⟨π, idem, w775305, sum, im, -, -, w990904⟩ := e.v420153
  have fix : ∀ m, ∀ x ∈ (w189907 e m).1, (fun i => (π m).1 (x i)) = x := fun m x hx => by
    rw [w189907, ← im] at hx
    obtain ⟨y, -, rfl⟩ := v747052.Sub.w046610.1 hx
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (idem m)) (y i)
  refine ⟨π, fun m S x hx => ⟨x, hx.1, fix m x hx.2⟩, fun m S => ?_, fun m S h y hy => ?_,
    fun m m' S ne h y hy => ?_, fun S x hx => ?_, w990904⟩
  · rw [w189907, ← im]
    exact v747052.Sub.w316784 _ le_top
  · obtain ⟨x, hx, rfl⟩ := v747052.Sub.w046610.1 hy
    rwa [fix m x (h hx)]
  · obtain ⟨x, hx, rfl⟩ := v747052.Sub.w046610.1 hy
    rw [← fix m' x (h hx)]
    exact funext fun i => LinearMap.congr_fun (congrArg Subtype.val (w775305 m m' ne)) (x i)
  · have : x = ∑ m ∈ w370625 e, fun i => (π m).1 (x i) := funext fun i => by
      have := LinearMap.congr_fun (congrArg Subtype.val sum) (x i)
      simpa [w370625] using this.symm
    rw [this]
    exact Submodule.sum_mem _ fun m hm => (Finset.le_sup (f := fun m => S.v945542 (π m)) hm :) ⟨x, hx, rfl⟩

variable {e}
theorem w036670 (hS : w560912.w911999 e.z e.z' S) : S = (w370625 e).sup fun m => S ⊓ w189907 e m := by
  obtain ⟨π, -, im, -, -, sum, w990904⟩ := w615601 e
  refine le_antisymm ((sum S).trans (Finset.sup_mono_fun fun m _ => le_inf ((w990904 S).1 hS m) (im m S))) ?_
  exact Finset.sup_le fun m _ => inf_le_left

section w710782
variable (s : Finset ℤ) {A : ℤ → M.Sub Unit} (hA : ∀ m, A m ≤ w189907 e m)
include hA
theorem w116263 (m : ℤ) : s.sup A ⊓ w189907 e m = if m ∈ s then A m else ⊥ := by
  obtain ⟨π, le, -, fix, w775305, -, -⟩ := w615601 e
  refine le_antisymm ((le m _).trans (w439924 _ s fun m' hm' => ?_)) ?_
  · rcases eq_or_ne m m' with rfl | ne
    · rw [ite_eq_left hm']
      exact fix m _ (hA m)
    · exact (w775305 m m' _ ne (hA m')).trans bot_le
  · split_ifs with hm
    exacts [le_inf (Finset.le_sup hm) (hA m), bot_le]

theorem w552778 (m : ℤ) : w560912.w911999 e.z e.z' (A m) := by
  obtain ⟨π, -, -, fix, w775305, -, w990904⟩ := w615601 e
  refine (w990904 _).2 fun m' => ?_
  rcases eq_or_ne m' m with rfl | ne
  exacts [fix _ _ (hA _), (w775305 m' m _ ne (hA m)).trans bot_le]

theorem w651417 : w560912.w911999 e.z e.z' (s.sup A) :=
  e.w224517.w428213 s fun m _ => w552778 hA m

theorem w901689 : val (s.sup A) = ∑ m ∈ s, val (A m) := by
  induction s using Finset.induction_on with
  | empty => exact w694147.val_bot
  | insert m s hm ih =>
    have h := w919496.w391512 (A m) (s.sup A)
    have w231040 : A m ⊓ s.sup A = ⊥ := by
      have := w116263 s hA m
      rw [ite_eq_right hm] at this
      rw [← le_bot_iff, inf_comm, ← this]
      exact inf_le_inf_left _ (hA m)
    rw [w231040, w694147.val_bot, add_zero] at h
    rw [Finset.sup_insert, Finset.sum_insert hm, h, ih]
end w710782

theorem w161889 (e : w904492.v174840 M) : (w370625 e).sup (w189907 e) = ⊤ := by
  simpa using (w036670 e.w224517.w959651).symm

theorem w632778 {m : ℤ} (hm : m ∉ w370625 e) : w189907 e m = ⊥ := by
  have := w116263 (w370625 e) (fun _ => le_rfl : ∀ m, w189907 e m ≤ w189907 e m) m
  rwa [w161889, top_inf_eq, ite_eq_right hm] at this

theorem w738743 (hS : w560912.w911999 e.z e.z' S) : val S = ∑ m ∈ w370625 e, val (S ⊓ w189907 e m) := by
  rw [← w901689 _ fun m => inf_le_right, ← w036670 hS]

theorem w343562 (hS : w560912.w911999 e.z e.z' S) (hT : w560912.w911999 e.z e.z' T)
    (h : ∀ m ∈ w370625 e, S ⊓ w189907 e m = T ⊓ w189907 e m) : S = T := by
  rw [w036670 hS, w036670 hT]
  exact Finset.sup_congr rfl h

def w433116 (e : w904492.v174840 M) (m : ℤ) : M.Sub Unit := ((w370625 e).erase m).sup (w189907 e)

theorem w724922 (e : w904492.v174840 M) (m : ℤ) : w189907 e m ⊓ w433116 e m = ⊥ := by
  rw [inf_comm, w433116, w116263 _ (fun _ => le_rfl), ite_eq_right (Finset.notMem_erase m _)]

theorem w533903 (hS : w560912.w911999 e.z e.z' S) (m : ℤ) : S = (S ⊓ w189907 e m) ⊔ (S ⊓ w433116 e m) := by
  refine le_antisymm ((w036670 hS).trans_le (Finset.sup_le fun m' hm' => ?_)) (sup_le inf_le_left inf_le_left)
  rcases eq_or_ne m' m with rfl | ne
  · exact le_sup_left
  · exact le_sup_of_le_right (inf_le_inf_left _ (Finset.le_sup (Finset.mem_erase.2 ⟨ne, hm'⟩)))

theorem w547701 {n n' : M.F} (h : w560912.w880964 n n') (hz : w560912.w746031 n n' e.z) (hz' : w560912.w746031 n n' e.z') (m : ℤ) :
    w560912.w911999 n n' (w189907 e m) := (h.w953082 (hz _) (hz' _)).2

theorem w159207 {n n' : M.F} (h : w560912.w880964 n n') (hz : w560912.w746031 n n' e.z) (hz' : w560912.w746031 n n' e.z') (m : ℤ) :
    w560912.w911999 n n' (w433116 e m) := h.w428213 _ fun m' _ => w547701 h hz hz' m'

theorem w123922 (hS : w560912.w911999 e.z e.z' S) {x : M.F} (hx : w560912.w746031 e.z e.z' x) :
    w530770 (w560912.v777704 S) x = ∑ m ∈ w370625 e, w530770 (w560912.v777704 (S ⊓ w189907 e m)) x := by
  simp only [w560912.w881173]
  rw [← integral_finsetSum _ fun m _ => w560912.w164374 _ x]
  congr 1
  ext a
  rw [w738743 (e.w224517.w953082 hS (hx a)).2, w738743 hS, Finset.sum_sub_distrib]
  simp only [inf_right_comm S]
  split_ifs <;> simp

theorem w929716 {x y : M.F} (h : ∀ a, x.step a ⊓ S = y.step a ⊓ S) : w530770 (w560912.v777704 S) x = w530770 (w560912.v777704 S) y := by
  simp only [w560912.w881173, inf_comm S, h]

end w357961.w080701
