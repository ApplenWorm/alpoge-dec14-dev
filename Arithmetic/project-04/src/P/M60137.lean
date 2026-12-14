import Mathlib
import P.M13907
import P.M54329
import P.M92771
import P.M53844

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace w733392.C.w238573
open Polynomial WeierstrassCurve.Affine


variable {w131897 : Type} [Field w131897] [CharZero w131897] [DecidableEq w131897]

theorem w822195 (a : WithTop ℤ) : a = ⊤ ∨ ∃ n : ℤ, a = (n : WithTop ℤ) := by
  induction a using WithTop.recTopCoe with
  | top => exact Or.inl rfl
  | coe n => exact Or.inr ⟨n, rfl⟩

theorem w172299 {a b c : WithTop ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h : a + b + c = 0) : a = 0 ∧ b = 0 := by
  rcases w822195 a with rfl | ⟨a, rfl⟩
  · simp at h
  rcases w822195 b with rfl | ⟨b, rfl⟩
  · simp at h
  rcases w822195 c with rfl | ⟨c, rfl⟩
  · simp at h
  have h' : a + b + c = 0 := by exact_mod_cast h
  have ha' : 0 ≤ a := by exact_mod_cast ha
  have hb' : 0 ≤ b := by exact_mod_cast hb
  have hc' : 0 ≤ c := by exact_mod_cast hc
  constructor
  · have : a = 0 := by omega
    simp [this]
  · have : b = 0 := by omega
    simp [this]

theorem w489196 (w : AddValuation w131897 (WithTop ℤ)) (n : ℕ) : 0 ≤ w (n : w131897) := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    exact AddValuation.map_le_add w ih (by simp)

theorem w207395 {l : w131897} (P : (w651222 l).toAffine.Point) : w972207 (-P) = w972207 P := by
  cases P with
  | zero => rfl
  | some x y h => rfl

theorem w137841 {l : w131897} : w972207 (0 : (w651222 l).toAffine.Point) = 0 := rfl

theorem w258723 {l : w131897} (hl : l ≠ 0) (P : (w651222 l).toAffine.Point) (hP : P ≠ 0)
    (hx : w972207 P = 0) : P = v994369 l hl := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    simp only [w972207] at hx
    subst hx
    have heq := h.1
    rw [equation_iff] at heq
    simp [w651222] at heq
    subst heq
    rfl

theorem w617713 {l : w131897} (hl : l ≠ 0) : -(v994369 l hl) = v994369 l hl := by
  unfold v994369
  rw [Point.neg_some]
  simp [negY, w651222]

theorem w607909 {l : w131897} (hl : l ≠ 0) : 2 • (v994369 l hl) = 0 := by
  calc 2 • (v994369 l hl) = v994369 l hl + v994369 l hl := two_nsmul _
    _ = v994369 l hl + -(v994369 l hl) := by rw [w617713]
    _ = 0 := add_neg_cancel _

theorem w359378 {l : w131897} (hl : l ≠ 0) : w972207 (v994369 l hl) = 0 := rfl

theorem v098781 (w234689 : w559187) {l : w131897} (hl : l ≠ 0) (w239942 : l ≠ 1) (w : AddValuation w131897 (WithTop ℤ))
    (hwl : 0 < w l) (n : ℕ) (hn : 0 < n) (hwn : w (n : w131897) = 0)
    (T : (w651222 l).toAffine.Point) (hT : n • T = 0) (w404670 : T ≠ 0) : 0 ≤ w (w972207 T) := by
  have h := w234689 w131897 (Multiplicative (WithTop ℤ)ᵒᵈ) (AddValuation.toValuation w) l hl w239942 T n hn hT w404670
  have e1 : ∀ x, AddValuation.toValuation w x = Multiplicative.ofAdd (OrderDual.toDual (w x)) :=
    fun x => rfl
  rw [e1, e1, e1, hwn] at h
  have h1 : Multiplicative.ofAdd (OrderDual.toDual (0 : WithTop ℤ)) = 1 := rfl
  rw [h1, one_pow, mul_one] at h
  have h2 : Multiplicative.ofAdd (OrderDual.toDual (w l)) ≤ 1 := by
    rw [← h1, Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual]
    exact hwl.le
  rw [max_eq_left h2, ← h1, Multiplicative.ofAdd_le, OrderDual.toDual_le_toDual] at h
  exact h

theorem w275701 {a b : ℤ} {X Y : WithTop ℤ} (h1 : (a : WithTop ℤ) ≤ X) (h2 : (b : WithTop ℤ) ≤ Y) :
    ((a + b : ℤ) : WithTop ℤ) ≤ X + Y := by
  rw [WithTop.coe_add]; exact add_le_add h1 h2

theorem w367835 {t : ℤ} {X : WithTop ℤ} (h : (t : WithTop ℤ) < X) : ((t + 1 : ℤ) : WithTop ℤ) ≤ X := by
  rcases w822195 X with rfl | ⟨m, rfl⟩
  · exact le_top
  · have : t < m := by exact_mod_cast h
    exact_mod_cast (by omega : t + 1 ≤ m)

theorem w693719 {X : WithTop ℤ} (h0 : 0 ≤ X) (h1 : X ≠ 0) : ((1 : ℤ) : WithTop ℤ) ≤ X := by
  rcases w822195 X with rfl | ⟨m, rfl⟩
  · exact le_top
  · have a : 0 ≤ m := by exact_mod_cast h0
    have b : m ≠ 0 := fun h => h1 (by rw [h]; rfl)
    exact_mod_cast (by omega : 1 ≤ m)

theorem w749444 {t : ℤ} {X Y : WithTop ℤ} (h1 : (t : WithTop ℤ) ≤ X) (h2 : (t : WithTop ℤ) ≤ Y)
    (h : X + Y = ((2 * t : ℤ) : WithTop ℤ)) : X = t := by
  rcases w822195 X with rfl | ⟨a, rfl⟩
  · exact absurd (h.symm.trans (top_add Y)) WithTop.coe_ne_top
  rcases w822195 Y with rfl | ⟨b, rfl⟩
  · exact absurd (h.symm.trans (add_top _)) WithTop.coe_ne_top
  have h' : a + b = 2 * t := by exact_mod_cast h
  have w860464 : t ≤ a := by exact_mod_cast h1
  have h2' : t ≤ b := by exact_mod_cast h2
  have : a = t := by omega
  rw [this]

structure w192698 (l : w131897) (w : AddValuation w131897 (WithTop ℤ)) (n : ℕ) : Prop where
  hl : l ≠ 0
  w239942 : l ≠ 1
  w234689 : w559187
  hwl : 0 < w l
  hn : 0 < n
  hwn : w (n : w131897) = 0
  w503105 : w (2 : w131897) = 0
  he0 : n • v994369 l hl = 0

section Main
variable {l : w131897} {w : AddValuation w131897 (WithTop ℤ)} {n : ℕ}

theorem w192698.v479103 (hS : w192698 l w n) {P : (w651222 l).toAffine.Point} (hP : n • P = 0)
    (hP0 : P ≠ 0) : 0 ≤ w (w972207 P) :=
  v098781 hS.w234689 hS.hl hS.w239942 w hS.hwl n hS.hn hS.hwn P hP hP0

theorem w192698.w392929 (hS : w192698 l w n) : w (4 : w131897) = 0 := by
  have : (4 : w131897) = 2 * 2 := by norm_num
  rw [this, AddValuation.map_mul, hS.w503105, add_zero]

theorem w192698.w400484 (hS : w192698 l w n) : w (v150566 l) = 0 := by
  have h : w (1 + l) = 0 := by
    rw [AddValuation.map_add_eq_of_lt_left w (by rw [AddValuation.map_one]; exact hS.hwl),
      AddValuation.map_one]
  rw [v150566, AddValuation.map_neg, h]

theorem w298375 {x : w131897} (hx : w x < w l) : w (x - l) = w x := by
  rw [sub_eq_add_neg]
  exact AddValuation.map_add_eq_of_lt_left w (by rwa [AddValuation.map_neg])

theorem w192698.w673549 (hS : w192698 l w n) {P : (w651222 l).toAffine.Point} {t : ℤ}
    (h : w (w972207 P) = (t : WithTop ℤ)) : P ≠ 0 := by
  rintro rfl
  rw [w137841, AddValuation.map_zero] at h
  exact WithTop.top_ne_coe h

theorem w921930 (hS : w192698 l w n) {P Q : (w651222 l).toAffine.Point} (hP : n • P = 0)
    (hQ : n • Q = 0) (hP0 : P ≠ 0) (w307765 : Q ≠ 0) (hwP : w (w972207 P) = 0) (w823039 : w (w972207 Q) = 0)
    (hPQ : P ≠ Q) (w768945 : P ≠ -Q) : w (w972207 (P + Q)) = 0 ∧ w (w972207 (P - Q)) = 0 := by
  have h := (w952544 w131897 l hS.hl hS.w239942 P Q hP0 w307765 hPQ w768945).1
  have hs : 0 ≤ w (w972207 P - w972207 Q) := AddValuation.map_le_sub w (by rw [hwP]) (by rw [w823039])
  have hpq : w (w972207 P * w972207 Q) = 0 := by rw [AddValuation.map_mul, hwP, w823039, add_zero]
  have hr : w (w972207 P * w972207 Q - l) = 0 := by
    rw [w298375 (by rw [hpq]; exact hS.hwl), hpq]
  have h2 := congrArg w h
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hr,
    smul_zero] at h2
  have hA : P + Q ≠ 0 := fun h0 => w768945 (eq_neg_of_add_eq_zero_left h0)
  have hB : P - Q ≠ 0 := sub_ne_zero.mpr hPQ
  exact w172299 (hS.v479103 (by rw [nsmul_add, hP, hQ, add_zero]) hA)
    (hS.v479103 (by rw [nsmul_sub, hP, hQ, sub_zero]) hB) (nsmul_nonneg hs 2) h2

theorem w817414 (hS : w192698 l w n) {P : (w651222 l).toAffine.Point} (hP : n • P = 0) (hP0 : P ≠ 0)
    (w322482 : 2 • P ≠ 0) (hwP : w (w972207 P) = 0) : w (w972207 (2 • P)) = 0 := by
  obtain ⟨hf, hx⟩ := w307038 w131897 l hS.hl hS.w239942 P hP0 w322482
  have hfe : (f l).eval (w972207 P) = w972207 P * (w972207 P - 1) * (w972207 P - l) := by simp [f]
  have h4 : (4 : w131897) * (f l).eval (w972207 P) ≠ 0 := mul_ne_zero (by norm_num) hf
  have hx2 : w972207 (2 • P) * (4 * (f l).eval (w972207 P)) = (w972207 P ^ 2 - l) ^ 2 := by
    rw [hx, div_mul_cancel₀ _ h4]
  have hpq : w (w972207 P ^ 2) = 0 := by rw [AddValuation.map_pow, hwP, smul_zero]
  have hr : w (w972207 P ^ 2 - l) = 0 := by rw [w298375 (by rw [hpq]; exact hS.hwl), hpq]
  have hxl : w (w972207 P - l) = 0 := by rw [w298375 (by rw [hwP]; exact hS.hwl), hwP]
  have hx1 : 0 ≤ w (w972207 P - 1) :=
    AddValuation.map_le_sub w (by rw [hwP]) (by rw [AddValuation.map_one])
  have w044520 : 0 ≤ w (4 * (f l).eval (w972207 P)) := by
    rw [hfe, AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hS.w392929, hwP, hxl]
    simpa using hx1
  have h2 := congrArg w hx2
  rw [AddValuation.map_mul, AddValuation.map_pow, hr, smul_zero] at h2
  have h3 : w (w972207 (2 • P)) + w (4 * (f l).eval (w972207 P)) + 0 = 0 := by rw [add_zero]; exact h2
  exact (w172299 (hS.v479103 (by rw [smul_comm, hP, smul_zero]) w322482) w044520 le_rfl h3).1

def w377384 (n : ℕ) (w : AddValuation w131897 (WithTop ℤ)) (P : (w651222 l).toAffine.Point) : Prop :=
  n • P = 0 ∧ (P = 0 ∨ w (w972207 P) = 0)

theorem w636853 {P : (w651222 l).toAffine.Point} (hP : w377384 n w P) : w377384 n w (-P) :=
  ⟨by rw [smul_neg, hP.1, neg_zero],
    hP.2.imp (fun h => by rw [h, neg_zero]) (fun h => by rw [w207395]; exact h)⟩

theorem w863377 (hS : w192698 l w n) {P Q : (w651222 l).toAffine.Point} (hP : w377384 n w P)
    (hQ : w377384 n w Q) : w377384 n w (P + Q) := by
  refine ⟨by rw [nsmul_add, hP.1, hQ.1, add_zero], ?_⟩
  by_cases hs : P + Q = 0
  · exact Or.inl hs
  right
  by_cases hP0 : P = 0
  · subst hP0; rw [zero_add]; exact hQ.2.resolve_left (by rintro rfl; exact hs (add_zero _))
  by_cases w307765 : Q = 0
  · subst w307765; rw [add_zero]; exact hP.2.resolve_left hP0
  have hwP := hP.2.resolve_left hP0
  have w823039 := hQ.2.resolve_left w307765
  by_cases hPQ : P = Q
  · subst hPQ
    rw [← two_nsmul]
    exact w817414 hS hP.1 hP0 (by rwa [two_nsmul]) hwP
  · exact (w921930 hS hP.1 hQ.1 hP0 w307765 hwP w823039 hPQ
      (fun h => hs (by rw [h, neg_add_cancel]))).1

def v458626 (hS : w192698 l w n) (C : AddSubgroup (w651222 l).toAffine.Point) (hC : ∀ T ∈ C, n • T = 0) :
    AddSubgroup (w651222 l).toAffine.Point where
  carrier := {T | T ∈ C ∧ (T = 0 ∨ w (w972207 T) = 0)}
  zero_mem' := ⟨C.zero_mem, Or.inl rfl⟩
  add_mem' := fun {a b} ha hb =>
    ⟨C.add_mem ha.1 hb.1, (w863377 hS ⟨hC a ha.1, ha.2⟩ ⟨hC b hb.1, hb.2⟩).2⟩
  neg_mem' := fun {a} ha => ⟨C.neg_mem ha.1, (w636853 ⟨hC a ha.1, ha.2⟩).2⟩

theorem w927177 (hS : w192698 l w n) (C : AddSubgroup (w651222 l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) (T : (w651222 l).toAffine.Point) :
    T ∈ v458626 hS C hC ↔ T ∈ C ∧ (T = 0 ∨ w (w972207 T) = 0) := Iff.rfl

theorem w408861 (hS : w192698 l w n) {T : (w651222 l).toAffine.Point} (hT : n • T = 0) (w404670 : T ≠ 0)
    (w600426 : w l ≤ w (w972207 T)) : w377384 n w (T + v994369 l hS.hl) := by
  have w796801 : n • (T + v994369 l hS.hl) = 0 := by rw [nsmul_add, hT, hS.he0, add_zero]
  refine ⟨w796801, ?_⟩
  by_cases he : T = v994369 l hS.hl
  · left; rw [he, ← two_nsmul, w607909]
  right
  have hx0 : w972207 T ≠ 0 := fun h => he (w258723 hS.hl T w404670 h)
  have w713276 : T + v994369 l hS.hl ≠ 0 := by
    intro h; apply he; rw [← w617713 hS.hl]; exact eq_neg_of_add_eq_zero_left h
  have h1 := hS.v479103 w796801 w713276
  rw [w633195 w131897 l hS.hl hS.w239942 T w404670 he] at h1 ⊢
  rw [AddValuation.map_div] at h1 ⊢
  have w254762 : w (w972207 T) ≠ ⊤ := by rwa [ne_eq, AddValuation.top_iff]
  have w180663 : w l ≠ ⊤ := by rw [ne_eq, AddValuation.top_iff]; exact hS.hl
  rcases w822195 (w l) with h | ⟨a, ha⟩
  · exact absurd h w180663
  rcases w822195 (w (w972207 T)) with h | ⟨b, hb⟩
  · exact absurd h w254762
  rw [ha, hb] at h1 w600426 ⊢
  have hsub : ((a : WithTop ℤ) - (b : WithTop ℤ)) = ((a - b : ℤ) : WithTop ℤ) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, WithTop.coe_add, WithTop.LinearOrderedAddCommGroup.coe_neg]
  rw [hsub] at h1 ⊢
  have w860464 : 0 ≤ a - b := by exact_mod_cast h1
  have h2' : a ≤ b := by exact_mod_cast w600426
  have : a - b = 0 := by omega
  rw [this]; rfl

theorem w563164 (hS : w192698 l w n) (C : AddSubgroup (w651222 l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) {T T' : (w651222 l).toAffine.Point} (hT : T ∈ C) (hT' : T' ∈ C)
    (w404670 : T ≠ 0) (w388132 : T' ≠ 0) (hw : w l ≤ w (w972207 T)) (hw' : w l ≤ w (w972207 T')) :
    T - T' ∈ v458626 hS C hC := by
  have hu := w863377 hS (w408861 hS (hC T hT) w404670 hw) (w636853 (w408861 hS (hC T' hT') w388132 hw'))
  have he : T + v994369 l hS.hl + -(T' + v994369 l hS.hl) = T - T' := by abel
  rw [he] at hu
  exact ⟨C.sub_mem hT hT', hu.2⟩

theorem w252449 (hS : w192698 l w n) (C : AddSubgroup (w651222 l).toAffine.Point)
    (hC : ∀ T ∈ C, n • T = 0) {S T : (w651222 l).toAffine.Point} (hSC : S ∈ C) (w807069 : T ∈ C) (t : ℤ)
    (w846707 : 0 < t) (w326185 : (t : WithTop ℤ) < w l) (w945463 : w (w972207 S) = t) (w738511 : w (w972207 T) = t) :
    S - T ∈ v458626 hS C hC ∨ S + T ∈ v458626 hS C hC := by
  by_cases h1 : S = T
  · left; rw [h1, sub_self]; exact (v458626 hS C hC).zero_mem
  by_cases h2 : S = -T
  · right; rw [h2, neg_add_cancel]; exact (v458626 hS C hC).zero_mem
  have hS0 : S ≠ 0 := hS.w673549 w945463
  have w404670 : T ≠ 0 := hS.w673549 w738511
  have h := (w952544 w131897 l hS.hl hS.w239942 S T hS0 w404670 h1 h2).2
  have hb : w (4 * v150566 l * w972207 S * w972207 T) = ((2 * t : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_mul, hS.w392929, hS.w400484, w945463, w738511,
      zero_add, zero_add, ← WithTop.coe_add]
    congr 1; ring
  have e1 : (t : WithTop ℤ) ≤ w (w972207 S + w972207 T) := AddValuation.map_le_add w w945463.ge w738511.ge
  have e2 : ((t + 1 : ℤ) : WithTop ℤ) ≤ w (w972207 S * w972207 T + l) := by
    apply AddValuation.map_le_add w
    · rw [AddValuation.map_mul, w945463, w738511, ← WithTop.coe_add, WithTop.coe_le_coe]; omega
    · exact w367835 w326185
  have ha : ((2 * t + 1 : ℤ) : WithTop ℤ) ≤ w (2 * (w972207 S + w972207 T) * (w972207 S * w972207 T + l)) := by
    rw [AddValuation.map_mul, AddValuation.map_mul, hS.w503105, zero_add]
    calc ((2 * t + 1 : ℤ) : WithTop ℤ) = ((t + (t + 1) : ℤ) : WithTop ℤ) := by congr 1; ring
      _ ≤ _ := w275701 e1 e2
  have hR : w (2 * (w972207 S + w972207 T) * (w972207 S * w972207 T + l) + 4 * v150566 l * w972207 S * w972207 T) =
      ((2 * t : ℤ) : WithTop ℤ) := by
    rw [AddValuation.map_add_eq_of_lt_right w (by
      rw [hb]; exact lt_of_lt_of_le (by exact_mod_cast (by omega : 2 * t < 2 * t + 1)) ha), hb]
  rw [← h, AddValuation.map_mul, AddValuation.map_pow] at hR
  have hs : (t : WithTop ℤ) ≤ w (w972207 S - w972207 T) := AddValuation.map_le_sub w w945463.ge w738511.ge
  have hA : S + T ≠ 0 := fun h0 => h2 (eq_neg_of_add_eq_zero_left h0)
  have hB : S - T ≠ 0 := sub_ne_zero.mpr h1
  by_contra hcon
  rw [not_or] at hcon
  have hp : ((1 : ℤ) : WithTop ℤ) ≤ w (w972207 (S + T)) :=
    w693719 (hS.v479103 (by rw [nsmul_add, hC S hSC, hC T w807069, add_zero]) hA)
      (fun h0 => hcon.2 ⟨C.add_mem hSC w807069, Or.inr h0⟩)
  have hm : ((1 : ℤ) : WithTop ℤ) ≤ w (w972207 (S - T)) :=
    w693719 (hS.v479103 (by rw [nsmul_sub, hC S hSC, hC T w807069, sub_zero]) hB)
      (fun h0 => hcon.1 ⟨C.sub_mem hSC w807069, Or.inr h0⟩)
  have hsum : ((1 : ℤ) : WithTop ℤ) ≤ w (w972207 (S + T) + w972207 (S - T)) := AddValuation.map_le_add w hp hm
  have h2s : ((t + t : ℤ) : WithTop ℤ) ≤ 2 • w (w972207 S - w972207 T) := by
    rw [two_nsmul]; exact w275701 hs hs
  have := w275701 hsum h2s
  rw [hR] at this
  have : 1 + (t + t) ≤ 2 * t := by exact_mod_cast this
  omega

theorem w636182 (hS : w192698 l w n) {T1 S : (w651222 l).toAffine.Point} (hS0 : S ≠ 0)
    (w945463 : w (w972207 S) = 0) (t1 : ℤ) (w846707 : 0 < t1) (w326185 : (t1 : WithTop ℤ) < w l)
    (w738511 : w (w972207 T1) = t1) :
    w (w972207 (T1 + S)) + w (w972207 (T1 - S)) = ((2 * t1 : ℤ) : WithTop ℤ) := by
  have w404670 : T1 ≠ 0 := hS.w673549 w738511
  have w713276 : t1 ≠ 0 := by omega
  have h1 : T1 ≠ S := by
    rintro rfl; rw [w945463] at w738511; exact w713276 (by exact_mod_cast w738511.symm)
  have h2 : T1 ≠ -S := by
    rintro rfl; rw [w207395, w945463] at w738511; exact w713276 (by exact_mod_cast w738511.symm)
  have h := (w952544 w131897 l hS.hl hS.w239942 T1 S w404670 hS0 h1 h2).1
  have hd : w (w972207 T1 - w972207 S) = 0 := by
    rw [sub_eq_add_neg, AddValuation.map_add_eq_of_lt_right w (by
      rw [AddValuation.map_neg, w945463, w738511]; exact_mod_cast w846707), AddValuation.map_neg, w945463]
  have hp : w (w972207 T1 * w972207 S) = t1 := by rw [AddValuation.map_mul, w738511, w945463, add_zero]
  have hr : w (w972207 T1 * w972207 S - l) = t1 := by rw [w298375 (by rw [hp]; exact w326185), hp]
  have h2' := congrArg w h
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow, hd, hr,
    smul_zero, add_zero] at h2'
  rw [h2', two_nsmul, ← WithTop.coe_add]; congr 1; ring

theorem w291018 (hS : w192698 l w n) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C]
    (hC : ∀ T ∈ C, n • T = 0) {T : (w651222 l).toAffine.Point} (w807069 : T ∈ C) (t : ℤ) (w846707 : 0 < t)
    (w326185 : (t : WithTop ℤ) < w l) (w738511 : w (w972207 T) = t) {S' : (w651222 l).toAffine.Point}
    (hS' : S' ∈ v458626 hS C hC) : w (w972207 (T + S')) = t := by
  have hfin : (v458626 hS C hC : Set (w651222 l).toAffine.Point).Finite :=
    (Set.toFinite (C : Set (w651222 l).toAffine.Point)).subset (fun x hx => hx.1)
  obtain ⟨S1, hS1, w159613⟩ := Set.exists_min_image _ (fun S => w (w972207 (T + S))) hfin
    ⟨0, (v458626 hS C hC).zero_mem⟩
  have w498253 : T + S1 ∈ C := C.add_mem w807069 hS1.1
  have hle : w (w972207 (T + S1)) ≤ t := by
    have := w159613 0 (v458626 hS C hC).zero_mem; rwa [add_zero, w738511] at this
  have w552901 : T + S1 ∉ v458626 hS C hC := by
    intro h
    have h' : T ∈ v458626 hS C hC := by
      have := (v458626 hS C hC).sub_mem h hS1; rwa [add_sub_cancel_right] at this
    rcases h'.2 with h0 | h0
    · exact hS.w673549 w738511 h0
    · rw [w738511] at h0; exact (by omega : t ≠ 0) (by exact_mod_cast h0)
  have w957931 : T + S1 ≠ 0 := fun h => w552901 (h ▸ (v458626 hS C hC).zero_mem)
  have hnn : 0 ≤ w (w972207 (T + S1)) := hS.v479103 (hC _ w498253) w957931
  have w713276 : w (w972207 (T + S1)) ≠ 0 := fun h => w552901 ⟨w498253, Or.inr h⟩
  rcases w822195 (w (w972207 (T + S1))) with h | ⟨t1, w038255⟩
  · rw [h] at hle; exact absurd hle (by simp)
  rw [w038255] at hle hnn w713276
  have w555484 : t1 ≤ t := by exact_mod_cast hle
  have w112853 : 0 < t1 := by
    have a : 0 ≤ t1 := by exact_mod_cast hnn
    have b : t1 ≠ 0 := fun h => w713276 (by rw [h]; rfl)
    omega
  have w072488 : (t1 : WithTop ℤ) < w l := lt_of_le_of_lt hle w326185
  have key : ∀ S ∈ v458626 hS C hC, w (w972207 (T + S1 + S)) = t1 := by
    intro S w898539
    by_cases hS0 : S = 0
    · rw [hS0, add_zero, w038255]
    have hp := w636182 hS hS0 (w898539.2.resolve_left hS0) t1 w112853 w072488 w038255
    have a1 : w (w972207 (T + S1)) ≤ w (w972207 (T + S1 + S)) := by
      have := w159613 (S1 + S) ((v458626 hS C hC).add_mem hS1 w898539); rwa [← add_assoc] at this
    have a2 : w (w972207 (T + S1)) ≤ w (w972207 (T + S1 - S)) := by
      have := w159613 (S1 - S) ((v458626 hS C hC).sub_mem hS1 w898539); rwa [← add_sub_assoc] at this
    rw [w038255] at a1 a2
    exact w749444 a1 a2 hp
  have w421401 : w (w972207 T) = t1 := by
    have := key (-S1) ((v458626 hS C hC).neg_mem hS1); rwa [add_neg_cancel_right] at this
  have := key (S' - S1) ((v458626 hS C hC).sub_mem hS' hS1)
  rw [show T + S1 + (S' - S1) = T + S' by abel] at this
  rw [this]; rw [w738511] at w421401; exact w421401.symm

end Main

section Count
variable {l : w131897} {w : AddValuation w131897 (WithTop ℤ)}

def val (w : AddValuation w131897 (WithTop ℤ)) (T : (w651222 l).toAffine.Point) : ℤ := WithTop.untopD 0 (w (w972207 T))

theorem w896945 {X : WithTop ℤ} (h : X ≠ ⊤) : ((WithTop.untopD 0 X : ℤ) : WithTop ℤ) = X := by
  rcases w822195 X with rfl | ⟨m, rfl⟩
  · exact absurd rfl h
  · rw [WithTop.untopD_coe]

theorem w057065 (X : WithTop ℤ) (t : ℤ) :
    (X ≤ (t : WithTop ℤ) ∧ X ≤ ((t - 1 : ℤ) : WithTop ℤ)) ↔ X ≤ ((t - 1 : ℤ) : WithTop ℤ) := by
  rcases w822195 X with rfl | ⟨m, rfl⟩
  · simp
  · rw [WithTop.coe_le_coe, WithTop.coe_le_coe]; omega

theorem w596876 (X : WithTop ℤ) (t : ℤ) :
    (X ≤ (t : WithTop ℤ) ∧ ¬ X ≤ ((t - 1 : ℤ) : WithTop ℤ)) ↔ X = (t : WithTop ℤ) := by
  rcases w822195 X with rfl | ⟨m, rfl⟩
  · simp
  · rw [WithTop.coe_le_coe, WithTop.coe_le_coe, WithTop.coe_eq_coe]; omega

theorem w087293 (w779472 : Finset (w651222 l).toAffine.Point) (t : ℤ) :
    ∑ T ∈ w779472.filter (fun T => w (w972207 T) ≤ (t : WithTop ℤ)), val w T =
      ∑ T ∈ w779472.filter (fun T => w (w972207 T) ≤ ((t - 1 : ℤ) : WithTop ℤ)), val w T +
        ((w779472.filter (fun T => w (w972207 T) = (t : WithTop ℤ))).card : ℤ) * t := by
  rw [← Finset.sum_filter_add_sum_filter_not (w779472.filter (fun T => w (w972207 T) ≤ (t : WithTop ℤ)))
    (fun T => w (w972207 T) ≤ ((t - 1 : ℤ) : WithTop ℤ)), Finset.filter_filter, Finset.filter_filter]
  rw [Finset.filter_congr (fun T _ => w057065 (w (w972207 T)) t),
    Finset.filter_congr (fun T _ => w596876 (w (w972207 T)) t)]
  congr 1
  rw [Finset.sum_congr rfl (g := fun _ => t), Finset.sum_const, nsmul_eq_mul]
  intro T hT
  rw [val, (Finset.mem_filter.1 hT).2, WithTop.untopD_coe]

theorem w269935 (K0 : Subfield w131897) (s : Multiset w131897)
    (h : ∀ i, ((s.map fun x => X - Polynomial.C x).prod).coeff i ∈ K0) (m : ℕ)
    (hm : m ≤ Multiset.card s) : s.esymm m ∈ K0 := by
  have h1 := Multiset.prod_X_sub_C_coeff s (k := Multiset.card s - m) (Nat.sub_le _ _)
  rw [Nat.sub_sub_self hm] at h1
  have h2 : s.esymm m = (-1) ^ m *
      ((s.map fun x => X - Polynomial.C x).prod).coeff (Multiset.card s - m) := by
    rw [h1, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  rw [h2]
  exact K0.mul_mem (K0.pow_mem (K0.neg_mem K0.one_mem) _) (h _)

theorem w008117 (C : AddSubgroup (w651222 l).toAffine.Point) (w779472 : Finset (w651222 l).toAffine.Point)
    (hCs : (w779472 : Set (w651222 l).toAffine.Point) = w571884 l C) :
    w962158 l C = ((w779472.val.map w972207).map fun x => X - Polynomial.C x).prod := by
  rw [w962158, ← hCs, finprod_mem_coe_finset, Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

theorem w105560 (K0 : Subfield w131897) (e : ℕ)
    (hK : ∀ x ∈ K0, x ≠ 0 → ∃ k : ℤ, w x = (((e : ℤ) * k : ℤ) : WithTop ℤ))
    (w779472 : Finset (w651222 l).toAffine.Point)
    (w639332 : ∀ i, (((w779472.val.map w972207).map fun x => X - Polynomial.C x).prod).coeff i ∈ K0) (u : ℤ) :
    (e : ℤ) ∣ ∑ T ∈ w779472.filter (fun T => w (w972207 T) ≤ (u : WithTop ℤ)), val w T := by
  have key : ∀ m, m ≤ Multiset.card (w779472.val.map w972207) → ∀ z : ℤ,
      w ((w779472.val.map w972207).esymm m) = (z : WithTop ℤ) → (e : ℤ) ∣ z := by
    intro m hm z hz
    have w660186 := w269935 K0 _ w639332 m hm
    have w713276 : (w779472.val.map w972207).esymm m ≠ 0 := by
      intro h0; rw [h0, AddValuation.map_zero] at hz; exact WithTop.top_ne_coe hz
    obtain ⟨k, hk⟩ := hK _ w660186 w713276
    rw [hk] at hz
    exact ⟨k, (WithTop.coe_eq_coe.1 hz).symm⟩
  have hG := w733392.G.w010964 w131897 w (w779472.val.map w972207) (u : WithTop ℤ)
  refine key _ (Multiset.card_le_card (Multiset.filter_le _ _)) _ (hG.trans ?_)
  rw [Multiset.filter_map, Multiset.map_map,
    Multiset.filter_congr (p := (fun x => w x ≤ (u : WithTop ℤ)) ∘ w972207)
      (q := fun T => w (w972207 T) ≤ (u : WithTop ℤ)) (fun _ _ => Iff.rfl)]
  rw [WithTop.coe_sum, Finset.sum_eq_multiset_sum, Finset.filter_val]
  apply congrArg Multiset.sum
  apply Multiset.map_congr rfl
  intro T hT
  have h2 := (Multiset.mem_filter.1 hT).2
  simp only [Function.comp, val]
  exact (w896945 (ne_top_of_le_ne_top WithTop.coe_ne_top h2)).symm

end Count

section w057328
variable {l : w131897} {w : AddValuation w131897 (WithTop ℤ)} {n : ℕ}

theorem w834099 (hS : w192698 l w n) (C : AddSubgroup (w651222 l).toAffine.Point) [Finite C]
    (hC : ∀ T ∈ C, n • T = 0) (w779472 : Finset (w651222 l).toAffine.Point)
    (hCs : ∀ T, T ∈ w779472 ↔ T ∈ C ∧ T ≠ 0) (w251140 : Finset (w651222 l).toAffine.Point)
    (w804100 : ∀ T, T ∈ w251140 ↔ T ∈ v458626 hS C hC) {w744651 : (w651222 l).toAffine.Point} (w404670 : w744651 ∈ C) (t : ℤ)
    (w846707 : 0 < t) (w326185 : (t : WithTop ℤ) < w l) (w074133 : w (w972207 w744651) = t) :
    (w779472.filter (fun T => w (w972207 T) = (t : WithTop ℤ))).card = w251140.card ∨
      (w779472.filter (fun T => w (w972207 T) = (t : WithTop ℤ))).card = 2 * w251140.card := by
  classical
  have w970366 : (w251140.image (fun S => w744651 + S)).card = w251140.card :=
    Finset.card_image_of_injective _ (add_right_injective w744651)
  have w536415 : (w251140.image (fun S => -w744651 + S)).card = w251140.card :=
    Finset.card_image_of_injective _ (add_right_injective (-w744651))
  have hwn : w (w972207 (-w744651)) = t := by rw [w207395]; exact w074133
  have hL : w779472.filter (fun T => w (w972207 T) = (t : WithTop ℤ)) =
      w251140.image (fun S => w744651 + S) ∪ w251140.image (fun S => -w744651 + S) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, hCs, w804100]
    constructor
    · rintro ⟨⟨w807069, _⟩, w738511⟩
      rcases w252449 hS C hC w807069 w404670 t w846707 w326185 w738511 w074133 with h | h
      · left; exact ⟨T - w744651, h, by abel⟩
      · right; exact ⟨T + w744651, h, by abel⟩
    · rintro (⟨S, hS', rfl⟩ | ⟨S, hS', rfl⟩)
      · have hw := w291018 hS C hC w404670 t w846707 w326185 w074133 hS'
        exact ⟨⟨C.add_mem w404670 hS'.1, hS.w673549 hw⟩, hw⟩
      · have hw := w291018 hS C hC (C.neg_mem w404670) t w846707 w326185 hwn hS'
        exact ⟨⟨C.add_mem (C.neg_mem w404670) hS'.1, hS.w673549 hw⟩, hw⟩
  rw [hL]
  by_cases hm : -w744651 - w744651 ∈ v458626 hS C hC
  · left
    have hsub : w251140.image (fun S => -w744651 + S) ⊆ w251140.image (fun S => w744651 + S) := by
      intro T hT
      simp only [Finset.mem_image, w804100] at hT ⊢
      obtain ⟨S, hS', rfl⟩ := hT
      exact ⟨-w744651 - w744651 + S, (v458626 hS C hC).add_mem hm hS', by abel⟩
    rw [Finset.union_eq_left.2 hsub, w970366]
  · right
    have hd : Disjoint (w251140.image (fun S => w744651 + S)) (w251140.image (fun S => -w744651 + S)) := by
      rw [Finset.disjoint_left]
      intro T w146135 w703352
      simp only [Finset.mem_image, w804100] at w146135 w703352
      obtain ⟨S, hS', rfl⟩ := w146135
      obtain ⟨S', hS'', h⟩ := w703352
      apply hm
      have he : -w744651 - w744651 = S - S' := by
        rw [show -w744651 - w744651 = (-w744651 + S') - S' - w744651 by abel, h]; abel
      rw [he]; exact (v458626 hS C hC).sub_mem hS' hS''
    rw [Finset.card_union_of_disjoint hd, w970366, w536415]; ring

theorem w548071 (L : Finset ℤ) (a W e : ℤ) (ha : 0 < a) (he : 0 < e) (hW : 0 < W)
    (w706962 : e ∣ W) (hL : ∀ t ∈ L, 0 < t ∧ t < W ∧ e ∣ 2 * a * t) :
    (L.card : ℤ) * e + e ≤ 2 * a * W := by
  obtain ⟨K, hK⟩ : e ∣ 2 * a * W := Dvd.dvd.mul_left w706962 _
  have w541066 : 0 < K := by
    by_contra h; rw [not_lt] at h
    have : e * K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le h
    have : 0 < 2 * a * W := by positivity
    linarith
  have hinj : Set.InjOn (fun t => 2 * a * t / e) (L : Set ℤ) := by
    intro t ht t' ht' h
    obtain ⟨k, hk⟩ := (hL t ht).2.2
    obtain ⟨k', hk'⟩ := (hL t' ht').2.2
    simp only at h
    rw [hk, hk', Int.mul_ediv_cancel_left _ he.ne', Int.mul_ediv_cancel_left _ he.ne'] at h
    have h2 : 2 * a * t = 2 * a * t' := by rw [hk, hk', h]
    have w536068 : 2 * a ≠ 0 := by positivity
    exact mul_left_cancel₀ w536068 h2
  have hmaps : ∀ t ∈ L, 2 * a * t / e ∈ Finset.Ioo 0 K := by
    intro t ht
    obtain ⟨h0, w448513, k, hk⟩ := hL t ht
    rw [hk, Int.mul_ediv_cancel_left _ he.ne', Finset.mem_Ioo]
    have h1 : 0 < 2 * a * t := by positivity
    have h2 : 2 * a * t < 2 * a * W := by
      have : 0 < 2 * a := by positivity
      exact mul_lt_mul_of_pos_left w448513 this
    constructor
    · by_contra w532320; rw [not_lt] at w532320
      have : e * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos he.le w532320
      linarith
    · by_contra w532320; rw [not_lt] at w532320
      have : e * K ≤ e * k := mul_le_mul_of_nonneg_left w532320 he.le
      linarith
  have hc := Finset.card_le_card_of_injOn _ hmaps hinj
  rw [Int.card_Ioo, sub_zero] at hc
  have hc' : (L.card : ℤ) ≤ K - 1 := by
    have := Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ K - 1)
    omega
  have : (L.card : ℤ) * e ≤ (K - 1) * e := mul_le_mul_of_nonneg_right hc' he.le
  nlinarith

end w057328

theorem w422592 (N Z M H a L e W : ℤ) (hc : N ≤ Z + M + H + 1) (w512847 : Z + 1 ≤ a) (hH : H ≤ a)
    (hM : M ≤ 2 * a * L) (w378092 : L * e + e ≤ 2 * a * W) (he : 0 ≤ e) (ha : 0 ≤ a) :
    N * e ≤ 4 * W * a ^ 2 := by
  have h1 : N ≤ 2 * a + 2 * a * L := by linarith
  have a1 := mul_le_mul_of_nonneg_right h1 he
  have a2 := mul_le_mul_of_nonneg_left w378092 (by linarith : (0 : ℤ) ≤ 2 * a)
  nlinarith

section Final

theorem w961925 (w234689 : w559187) : w998768 := by
  intro w131897 _ _ _ w l hl w239942 C _ K0 e wl w287166 hwl w955185 w194647 w639332 hK
  classical
  have w690640 : ∀ T ∈ C, v121985 l C • T = 0 := by
    intro T hT
    have h := card_nsmul_eq_zero' (G := C) (x := ⟨T, hT⟩)
    have h2 : ((Nat.card C • (⟨T, hT⟩ : C) : C) : (w651222 l).toAffine.Point) =
        ((0 : C) : (w651222 l).toAffine.Point) := by rw [h]
    rw [AddSubgroup.coe_nsmul, AddSubgroup.coe_zero] at h2
    exact h2
  have hC : ∀ T ∈ C, (2 * v121985 l C) • T = 0 := by
    intro T hT; rw [mul_smul, w690640 T hT, smul_zero]
  have w128625 : 0 < v121985 l C := Nat.card_pos
  have w147953 : 0 ≤ w (2 : w131897) := by
    have := w489196 w 2; simpa using this
  have hsplit := w287166
  rw [AddValuation.map_mul] at hsplit
  have w503105 : w (2 : w131897) = 0 :=
    (w172299 w147953 (w489196 w _) le_rfl (by rw [add_zero]; exact hsplit)).1
  have w576734 : 0 < w l := by rw [hwl]; exact_mod_cast w955185
  have hS : w192698 l w (2 * v121985 l C) :=
    { hl := hl, w239942 := w239942, w234689 := w234689, hwl := w576734, hn := by omega,
      hwn := by push_cast; exact w287166, w503105 := w503105,
      he0 := by rw [mul_comm, mul_smul, w607909, smul_zero] }
  obtain ⟨k, hk⟩ := hK l w194647 hl
  rw [hwl] at hk
  have w009188 : (wl : ℤ) = e * k := WithTop.coe_eq_coe.1 hk
  have w022898 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h] at w009188; simp at w009188; omega
    · exact h
  have w671045 : (e : ℤ) ∣ (wl : ℤ) := ⟨k, w009188⟩
  have hfin : (C : Set (w651222 l).toAffine.Point).Finite := Set.toFinite _
  have w494229 : (v458626 hS C hC : Set (w651222 l).toAffine.Point).Finite := hfin.subset (fun x hx => hx.1)
  set w779472 := hfin.toFinset.erase 0 with w594704
  have hCs : ∀ T, T ∈ w779472 ↔ T ∈ C ∧ T ≠ 0 := by
    intro T; rw [w594704, Finset.mem_erase, Set.Finite.mem_toFinset]; exact and_comm
  have w015457 : (w779472 : Set (w651222 l).toAffine.Point) = w571884 l C := by
    ext T; rw [Finset.mem_coe, hCs]; rfl
  set w251140 := w494229.toFinset with w967135
  have w804100 : ∀ T, T ∈ w251140 ↔ T ∈ v458626 hS C hC := fun T => Set.Finite.mem_toFinset _
  have hN : v121985 l C = w779472.card + 1 := by
    rw [w594704, Finset.card_erase_add_one ((Set.Finite.mem_toFinset _).2 C.zero_mem), v121985,
      ← Set.ncard_eq_toFinset_card _ hfin, ← Nat.card_coe_set_eq]
    rfl
  have hα : Nat.card (v458626 hS C hC) = w251140.card := by
    rw [w967135, ← Set.ncard_eq_toFinset_card _ w494229, ← Nat.card_coe_set_eq]
    rfl
  have w826049 : 0 < w251140.card := Finset.card_pos.2 ⟨0, (w804100 0).2 (v458626 hS C hC).zero_mem⟩
  have w416264 : ∀ i, (((w779472.val.map w972207).map fun x => X - Polynomial.C x).prod).coeff i ∈ K0 := by
    intro i; rw [← w008117 C w779472 w015457]; exact w639332 i

  have hnn : ∀ T ∈ w779472, 0 ≤ w (w972207 T) := fun T hT =>
    hS.v479103 (hC T ((hCs T).1 hT).1) ((hCs T).1 hT).2
  set Z := w779472.filter (fun T => w (w972207 T) = 0) with w508491
  set w698470 := w779472.filter (fun T => 0 < w (w972207 T) ∧ w (w972207 T) < w l) with w699501
  set w357067 := w779472.filter (fun T => w l ≤ w (w972207 T)) with w336206
  have hcover : w779472.card ≤ Z.card + w698470.card + w357067.card := by
    have hsub : w779472 ⊆ Z ∪ w698470 ∪ w357067 := by
      intro T hT
      simp only [w508491, w699501, w336206, Finset.mem_union, Finset.mem_filter]
      rcases (hnn T hT).lt_or_eq with h | h
      · rcases lt_or_ge (w (w972207 T)) (w l) with h' | h'
        · exact Or.inl (Or.inr ⟨hT, h, h'⟩)
        · exact Or.inr ⟨hT, h'⟩
      · exact Or.inl (Or.inl ⟨hT, h.symm⟩)
    calc w779472.card ≤ (Z ∪ w698470 ∪ w357067).card := Finset.card_le_card hsub
      _ ≤ (Z ∪ w698470).card + w357067.card := Finset.card_union_le _ _
      _ ≤ Z.card + w698470.card + w357067.card := by have := Finset.card_union_le Z w698470; omega
  have w512847 : Z.card + 1 ≤ w251140.card := by
    have hsub : Z ⊆ w251140.erase 0 := by
      intro T hT
      rw [w508491, Finset.mem_filter, hCs] at hT
      rw [Finset.mem_erase, w804100]
      exact ⟨hT.1.2, hT.1.1, Or.inr hT.2⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem ((w804100 0).2 (v458626 hS C hC).zero_mem)] at this
    omega
  have hH : w357067.card ≤ w251140.card := by
    rcases w357067.eq_empty_or_nonempty with h | ⟨T1, w857782⟩
    · rw [h, Finset.card_empty]; exact Nat.zero_le _
    rw [w336206, Finset.mem_filter, hCs] at w857782
    have hsub : w357067 ⊆ w251140.image (fun S => T1 + S) := by
      intro T hT
      rw [w336206, Finset.mem_filter, hCs] at hT
      rw [Finset.mem_image]
      exact ⟨T - T1, (w804100 _).2 (w563164 hS C hC hT.1.1 w857782.1.1 hT.1.2 w857782.1.2 hT.2 w857782.2),
        by abel⟩
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have w523915 : ∀ w744651 ∈ w698470, 0 < val w w744651 ∧ ((val w w744651 : ℤ) : WithTop ℤ) < w l ∧
      w (w972207 w744651) = ((val w w744651 : ℤ) : WithTop ℤ) ∧ w744651 ∈ C := by
    intro w744651 w404670
    rw [w699501, Finset.mem_filter, hCs] at w404670
    obtain ⟨⟨w807069, _⟩, h0, hl'⟩ := w404670
    have w713276 : w (w972207 w744651) ≠ ⊤ := ne_top_of_lt hl'
    have heq : w (w972207 w744651) = ((val w w744651 : ℤ) : WithTop ℤ) := (w896945 w713276).symm
    refine ⟨?_, by rw [← heq]; exact hl', heq, w807069⟩
    rw [heq] at h0; exact_mod_cast h0
  have w617538 : ∀ w744651 ∈ w698470,
      (w779472.filter (fun T => w (w972207 T) = ((val w w744651 : ℤ) : WithTop ℤ))).card = w251140.card ∨
        (w779472.filter (fun T => w (w972207 T) = ((val w w744651 : ℤ) : WithTop ℤ))).card = 2 * w251140.card := by
    intro w744651 w404670
    obtain ⟨h0, hl', heq, w807069⟩ := w523915 w744651 w404670
    exact w834099 hS C hC w779472 hCs w251140 w804100 w807069 _ h0 hl' heq
  have w160648 : w698470.card ≤ (2 * w251140.card) * (w698470.image (val w)).card := by
    apply Finset.card_le_mul_card_image
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨w744651, w404670, rfl⟩ := ht
    have hsub : w698470.filter (fun T => val w T = val w w744651) ⊆
        w779472.filter (fun T => w (w972207 T) = ((val w w744651 : ℤ) : WithTop ℤ)) := by
      intro T hT
      rw [Finset.mem_filter] at hT
      obtain ⟨-, -, heq, -⟩ := w523915 T hT.1
      have w171548 := hT.1
      rw [w699501, Finset.mem_filter] at w171548
      rw [Finset.mem_filter]
      exact ⟨w171548.1, by rw [heq, hT.2]⟩
    have := Finset.card_le_card hsub
    rcases w617538 w744651 w404670 with h | h <;> omega
  have hdvd : ∀ t ∈ w698470.image (val w),
      0 < t ∧ t < (wl : ℤ) ∧ (e : ℤ) ∣ 2 * (w251140.card : ℤ) * t := by
    intro t ht
    rw [Finset.mem_image] at ht
    obtain ⟨w744651, w404670, rfl⟩ := ht
    obtain ⟨h0, hl', heq, w807069⟩ := w523915 w744651 w404670
    refine ⟨h0, ?_, ?_⟩
    · rw [hwl] at hl'; exact_mod_cast hl'
    · have hd := w087293 (w := w) w779472 (val w w744651)
      have d1 := w105560 K0 e hK w779472 w416264 (val w w744651)
      have d2 := w105560 K0 e hK w779472 w416264 (val w w744651 - 1)
      have d3 : (e : ℤ) ∣
          ((w779472.filter (fun T => w (w972207 T) = ((val w w744651 : ℤ) : WithTop ℤ))).card : ℤ) * val w w744651 := by
        have := dvd_sub d1 d2
        rwa [hd, add_sub_cancel_left] at this
      rcases w617538 w744651 w404670 with h | h
      · rw [h] at d3
        have : 2 * (w251140.card : ℤ) * val w w744651 = 2 * ((w251140.card : ℤ) * val w w744651) := by ring
        rw [this]; exact Dvd.dvd.mul_left d3 2
      · rw [h] at d3; push_cast at d3; exact d3
  have w378092 := w548071 (w698470.image (val w)) (w251140.card : ℤ) (wl : ℤ) (e : ℤ)
    (by exact_mod_cast w826049) (by exact_mod_cast w022898) (by exact_mod_cast w955185) w671045 hdvd
  refine ⟨v458626 hS C hC, fun T => Iff.rfl, ?_, ?_⟩
  · intro h
    rcases h.2 with h0 | h0
    · exact absurd h0 (by simp [v994369])
    · rw [w359378, AddValuation.map_zero] at h0; exact absurd h0 (by simp)
  · rw [hα]
    have hM' : (w698470.card : ℤ) ≤ 2 * (w251140.card : ℤ) * (w698470.image (val w)).card := by
      exact_mod_cast w160648
    have hc' : ((v121985 l C : ℕ) : ℤ) ≤ Z.card + w698470.card + w357067.card + 1 := by
      rw [hN]; exact_mod_cast Nat.add_le_add_right hcover 1
    have hZ' : (Z.card : ℤ) + 1 ≤ w251140.card := by exact_mod_cast w512847
    have w837062 : (w357067.card : ℤ) ≤ w251140.card := by exact_mod_cast hH
    have w539228 := w422592 _ _ _ _ _ _ _ _ hc' hZ' w837062 hM' w378092 (Nat.cast_nonneg e)
      (Nat.cast_nonneg w251140.card)
    exact_mod_cast w539228

end Final

end w733392.C.w238573

namespace w733392.C

theorem w741249 : w733392.C.w998768 := w238573.w961925 w215429

end w733392.C
