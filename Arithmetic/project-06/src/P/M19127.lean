module

public import P.M75980
import P.M80717
import P.M00188
import P.M18360
import P.M57948

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
theorem w023178.v415705 {L : Type*} [w694147 L] {f : ℝ → L} (anti : Antitone f)
    (left : ∀ a, ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, f s = f a) (low : ∃ a, f a = ⊤) (high : ∃ a, f a = ⊥) :
    w023178 f := by
  obtain ⟨a, ha⟩ := low
  obtain ⟨b, hb⟩ := high
  have int := w560912.w011977 anti (R := max (-a) b)
    (fun c hc => top_unique (ha.ge.trans (anti (by linarith [le_max_left (-a) b]))))
    (fun c hc => bot_unique ((anti ((le_max_right _ _).trans hc.le)).trans hb.le))
  refine ⟨anti, fun c => le_antisymm (le_iInf₂ fun d hd => anti (le_of_lt hd)) ?_,
    top_unique (le_iSup_of_le a ha.ge), bot_unique (iInf_le_of_le b hb.le), int.1, int.2⟩
  obtain ⟨ε, hε, const⟩ := left c
  exact iInf₂_le_of_le (c - ε / 2) (sub_lt_self c (half_pos hε)) (const _ ⟨by linarith, by linarith⟩).le

namespace w904492
variable {K : Type} [Field K] {M : w322504.{0} K}

section
variable {J : Type} [Fintype J]
theorem w380618 (A : J → M.Sub Unit) (x : J → M.W) : x ∈ (w264436 A).1 ↔ ∀ j, (fun _ => x j) ∈ (A j).1 :=
  w322504.w487361.trans (forall_congr' fun j => v747052.Sub.w336600 (f := fun _ : Unit => j))
theorem w918782 (A : J → M.Sub Unit) : w322504.w553964 (w264436 A) = ∑ j, w322504.w553964 (A j) := by
  have e : w264436 A = (v747052.Sub.v361912 A).v663963 (w996693 K (Equiv.uniqueProd J Unit)) := v747052.Sub.ext fun x => by
    rw [w380618, v747052.Sub.w336600, v747052.Sub.v089462]
    rfl
  rw [e, w322504.w423731, w322504.w476142]
theorem w139815 (A B : J → M.Sub Unit) : w264436 A ⊓ w264436 B = w264436 fun j => A j ⊓ B j := v747052.Sub.ext fun x =>
  ((and_congr (w380618 A x) (w380618 B x)).trans forall_and.symm).trans (w380618 (fun j => A j ⊓ B j) x).symm
theorem w096462 {A B : J → M.Sub Unit} (h : ∀ j, A j ≤ B j) : w264436 A ≤ w264436 B :=
  fun x hx => (w380618 B x).2 fun j => h j ((w380618 A x).1 hx j)
theorem w800802 : w264436 (fun _ : J => (⊤ : M.Sub Unit)) = ⊤ :=
  top_unique fun x _ => (w380618 _ x).2 fun _ => trivial
theorem w738055 : w264436 (fun _ : J => (⊥ : M.Sub Unit)) = ⊥ :=
  bot_unique fun x hx => funext fun j => congrFun ((w380618 _ x).1 hx j) ()
theorem w333347 (x : J → M.F) : w023178 fun a => w264436 fun j => (x j).step a :=
  w560912.w022878 (f := w264436) (fun _ _ => w096462) w800802 w738055
    (fun U V _ => by simp only [w322504.w230914, w918782, Finset.sum_sub_distrib, le_refl]) x
def w768039 (x : J → M.F) : w560912 (M.Sub J) := (w333347 x).w392085
private theorem w953934 (x : J → M.F) (a : ℝ) : (w768039 x).step a = w264436 fun j => (x j).step a := rfl
private theorem w593178 (x y : J → M.F) : w560912.w663959 (w768039 x) (w768039 y) = ∑ j, w560912.w663959 (x j) (y j) :=
  w560912.w562734 _ _ fun a b => by
    rw [w953934, w953934, w139815, w322504.w230914, w918782, Measure.real, Measure.finsetSum_apply,
      ENNReal.toReal_sum fun j _ => measure_ne_top _ _]
    exact Finset.sum_congr rfl fun j _ => w560912.w076839 (x j) (y j) a b
private theorem w572166 (x : J → M.F) : (w768039 x).v463997 = ∑ j, (x j).v463997 := by
  simp only [fun j => w560912.w858248 (x j) (x j), w560912.w858248 (w768039 x) (w768039 x), w593178]
  exact integral_finsetSum_measure fun j _ => w560912.w811940 _ _
theorem w075336 (x y : J → M.F) : w530770 (w768039 x) (w768039 y) = ∑ j, w530770 (x j) (y j) := by
  simp only [w560912.w360990, w593178]
  exact integral_finsetSum_measure fun j _ => w560912.w074202 _ _
theorem w656314 (x y : J → M.F) : w768039 x ⊞₂ w768039 y = w768039 fun j => x j ⊞₂ y j := by
  refine w560912.w044329 (fun a b => ?_) ?_
  · rw [w953934, w953934, w139815]
    exact w096462 fun j => w560912.w570824 _ _ a b
  · simp only [w572166, w560912.w115079, Finset.sum_add_distrib, le_refl]
theorem w025257 (c : ℝ≥0) (x : J → M.F) : c • w768039 x = w768039 fun j => c • x j := by
  refine w560912.ext (funext fun a => ?_)
  simp only [w953934, w560912.v050755, w560912.w994537, w560912.w683294]
  split_ifs
  exacts [w800802.symm, w738055.symm, rfl]
end

private theorem w327685.v377363 {z : M.F} {R : ℕ} (h : w327685 z R) : z.v804745 R := w656444.w833015.w694196 h.1 h.2.1 h.2.2
private theorem w480122 {z : M.F} {R : ℕ} (h : w656444.w833015 z) {r : ℝ} (hr : z.v804745 r) (le : r ≤ R) :
    w327685 z R := ⟨h, hr.low _ (neg_le_neg le), hr.high _ (by linarith)⟩
private theorem w408450 (R : ℕ) (z : M.F) (a : ℝ) : (w381057 R z).step a = (z.v311397 R).step (⌈a⌉ : ℤ) := by
  simp only [w381057, w560912.w722726, sub_zero, div_one, one_mul, zero_add]
theorem w179018 (R : ℕ) (z : M.F) : w327685 (w381057 R z) R := by
  have range := w560912.w750666 z R
  refine ⟨fun a => by rw [w408450, w408450, Int.ceil_intCast], ?_, ?_⟩ <;> rw [w408450]
  · exact range.low _ (by simp [Int.ceil_neg])
  · exact range.high _ (by simp)
theorem w327685.w381057 {z : M.F} {R : ℕ} (h : w327685 z R) : w381057 R z = z :=
  w560912.ext (funext fun a => by rw [w408450, w560912.v804745.w630759 (R := R) h.v377363, ← h.1 a])
theorem w327685.mono {z : M.F} {R R' : ℕ} (h : w327685 z R) (hR : R ≤ R') : w327685 z R' :=
  w480122 h.1 h.v377363 (Nat.cast_le.2 hR)
theorem w327685.v665726 : w327685 (0 : M.F) 0 :=
  ⟨w656444.w833015.v665726, w560912.w747297 (by simp), w560912.w185575 (by simp)⟩
theorem w327685.box {z z' : M.F} {R R' : ℕ} (h : w327685 z R) (h' : w327685 z' R') : w327685 (z ⊞₂ z') (R + R') :=
  w480122 (w656444.w833015.box h.1 h'.1) (w656444.w953733 h.v377363 h'.v377363) (Nat.cast_add R R').ge
theorem w327685.w823686 {z z' : M.F} {R R' : ℕ} (h : w327685 z R) (h' : w327685 z' R') (c : ℤ) :
    (z ⊞₂ z').step c = ⨆ a : ℤ, z.step a ⊓ z'.step (c - a : ℤ) := by
  rw [w656444.w833015.w823686 h.1 h'.1, Int.ceil_intCast]
theorem w327685.smul {z : M.F} {R : ℕ} (h : w327685 z R) (n : ℕ) : w327685 ((n : ℝ≥0) • z) (n * R) :=
  w480122 (w656444.w833015.smul h.1 n) (h.v377363.smul n) (by simp)
theorem w327685.v933416 {z : M.F} {R : ℕ} (h : w327685 z R) (q : ℤ) : w327685 (z.v933416 q) (R + q.natAbs) := by
  have abs : ((q.natAbs : ℕ) : ℝ) = |(q : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
  refine ⟨w656444.w833015.v933416 h.1 q, h.v377363.low _ ?_, h.v377363.high _ ?_⟩ <;> rw [Nat.cast_add, abs]
  · linarith [neg_abs_le (q : ℝ)]
  · linarith [le_abs_self (q : ℝ)]
theorem w327685.w499633 {z : M.F} {R : ℕ} (h : w327685 z R) :
    z.v463997 + R * M.v296260 = ∑ i ∈ Finset.range (2 * R), w322504.w553964 (z.step (R - i)) :=
  w656444.w833015.w499633 h.1 h.v377363
theorem w327685.w803044 {z : M.F} {R : ℕ} (h : w327685 z R) :
    w225675 z ^ 2 = R ^ 2 * M.v296260 + ∑ i ∈ Finset.range (2 * R), (2 * (R - i : ℝ) - 1) * w322504.w553964 (z.step (R - i)) :=
  w656444.w833015.w803044 h.1 h.v377363
theorem w327685.w649972 {z : M.F} {R : ℕ} (h : w327685 z R) (S : M.Sub Unit) :
    w530770 (w560912.v777704 S) z + R * w322504.w553964 S = ∑ i ∈ Finset.range (2 * R), w322504.w553964 (M := M) (S ⊓ z.step (R - i)) :=
  w656444.w833015.w649972 h.1 h.v377363 S

end w904492
end w357961
