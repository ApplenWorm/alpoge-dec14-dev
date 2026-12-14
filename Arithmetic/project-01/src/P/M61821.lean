module

public import P.M99968
public import P.M72738
import P.M80329

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

abbrev v141761 (p m : ℕ) [Fact p.Prime] (ι : Type) := (ι → w702044 p) →₀ w617383 p m
def v208596 (𝔴 : w351584 p m ι) : v141761 p m ι := (𝔴.map fun l => Finsupp.single l.2 l.1).sum
def v489123 (x : v141761 p m ι) : w351584 p m ι := x.support.toList.map fun t => (x t, t)
def w942729 (χ : w335606 (ι → w702044 p)) (w : w617383 p m) : v141761 p m ι := χ.coeff.mapRange (· • w) (zero_smul _ _)
theorem w622113 (x : v141761 p m ι) : v208596 (v489123 x) = x := by
  rw [v208596, v489123, List.map_map]
  exact (Finset.sum_map_toList _ _).trans (Finsupp.sum_single x)
theorem w472652 (𝔴 w974467 : w351584 p m ι) : v208596 (𝔴 ++ w974467) = v208596 𝔴 + v208596 w974467 := by simp [v208596]
theorem w193066 (χ χ' : w335606 (ι → w702044 p)) (w : w617383 p m) : w942729 (χ + χ') w = w942729 χ w + w942729 χ' w := by
  ext1 t
  simp [w942729, add_smul]
theorem w571704 (χ : w335606 (ι → w702044 p)) (w : w617383 p m) : w942729 (-χ) w = -w942729 χ w := by
  ext1 t
  simp [w942729]
theorem w552403 (w : w617383 p m) : w942729 (0 : w335606 (ι → w702044 p)) w = 0 := by simp [w942729]
theorem w614168 (z : ℤ) (t : ι → w702044 p) (w : w617383 p m) : w942729 (z • w059037 t) w = Finsupp.single t (z • w) := by
  simp [w942729, w059037]
theorem w510296 (l : w617383 p m × (ι → w702044 p)) (𝔴 : w351584 p m ι) : v208596 (l :: 𝔴) = Finsupp.single l.2 l.1 + v208596 𝔴 := by
  simp [v208596]
theorem w106358 (χ : w335606 (ι → w702044 p)) (w : w617383 p m) (t : ι → w702044 p) : w942729 χ w t = χ.coeff t • w := rfl
theorem w616640 (s : ι → w702044 p) (χ : w335606 (ι → w702044 p)) (w : w617383 p m) :
    w942729 (w059037 s * χ) w = (w942729 χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [w552403]
  | add χ χ' h h' => rw [mul_add, w193066, w193066, Finsupp.mapDomain_add, h, h']
  | single t z => simp [w942729, w059037, MonoidAlgebra.single_mul_single]
theorem w016954 {x : v141761 p m ι} {l : w617383 p m × (ι → w702044 p)} (h : l ∈ v489123 x) : l.1 = x l.2 := by
  obtain ⟨t, _, rfl⟩ := List.mem_map.1 h
  rfl
theorem w136671 {a b : ℕ} (hab : a ≠ b) (χ : w335606 (ι → w702044 p)) {y : v141761 p m ι} (hy : ∀ t, y t a = 0)
    (t : ι → w702044 p) : (w942729 χ (v663444 b) + y : v141761 p m ι) t a = 0 := by
  rw [Finsupp.add_apply, Finsupp.add_apply, hy, w106358, Finsupp.smul_apply, Finsupp.single_eq_of_ne hab,
    _root_.smul_zero, add_zero]
private theorem w924138 (s : ι → w702044 p) (𝔴 : w351584 p m ι) :
    v208596 (𝔴.map fun l => (l.1, s * l.2)) = (v208596 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [v208596]
  | cons l 𝔴 ih => rw [List.map_cons, w510296, w510296, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def w133764 (a b : ℕ) : v141761 p m ι →+ v141761 p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (v663444 b : w617383 p m)).toAddMonoidHom
private theorem w910452 (a b : ℕ) (x : v141761 p m ι) (t : ι → w702044 p) : w133764 a b x t = x t a • v663444 b := rfl
private theorem w807699 (a b : ℕ) (s : ι → w702044 p) (𝔴 : w351584 p m ι) :
    v208596 (𝔴.flatMap fun l => [l, (l.1 a • v663444 b, s * l.2)]) = v208596 𝔴 + (w133764 a b (v208596 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [v208596]
  | cons l 𝔴 ih =>
    have h : w133764 a b (Finsupp.single l.2 l.1 : v141761 p m ι) = Finsupp.single l.2 (l.1 a • v663444 b) :=
      Finsupp.mapRange_single (hf := map_zero _)
    rw [List.flatMap_cons, w472652, ih, w510296, w510296, w510296, map_add, h, Finsupp.mapDomain_add,
      Finsupp.mapDomain_single, show v208596 ([] : w351584 p m ι) = 0 from rfl]
    abel

namespace w248723
private theorem w617727 (x : v141761 p m ι) (t : ι → w702044 p) :
    w249114 p (X.v662648 (v489123 x)) (X.v662648 ((x t, t) :: v489123 (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · refine w249114.v712382 fun D i => ?_
    rw [w223822, ht, w055155, one_smul, Finsupp.erase_of_notMem_support (by simpa using ht)]
  · have h : v489123 (x.erase t) = (x.support.erase t).toList.map fun s => (x s, s) := by
      rw [v489123, Finsupp.support_erase]
      refine List.map_congr_left fun s hs => ?_
      rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hs))]
    rw [h, v489123]
    refine X.w250737 (List.Perm.map (fun s => (x s, s)) (l₂ := t :: (x.support.erase t).toList) ?_)
    have h' := Finset.toList_insert (Finset.notMem_erase t x.support)
    rwa [Finset.insert_erase (Finsupp.mem_support_iff.2 ht)] at h'
private theorem w187757 (𝔴 : w351584 p m ι) : w249114 p (X.v662648 𝔴) (X.v662648 (v489123 (v208596 𝔴))) := by
  induction 𝔴 with
  | nil => exact w249114.v712382 fun D i => by simp [v208596, v489123]
  | cons l 𝔴 ih =>
    have h := (ih.trans (X.w617727 (v208596 𝔴) l.2)).smul fun D i => X.w868153 0 l.1 D (l.2 i)
    refine ((w249114.v712382 fun D i => X.w223822 l 𝔴 D i).trans h).trans
      ((w249114.v712382 fun D i => ?_).trans (X.w617727 (v208596 (l :: 𝔴)) l.2).symm)
    rw [w510296, w223822, w223822, Finsupp.erase_add, Finsupp.erase_single, zero_add, Finsupp.add_apply,
      Finsupp.single_eq_same, w205080, mul_smul]
theorem w924332 {𝔴 w974467 : w351584 p m ι} (h : v208596 𝔴 = v208596 w974467) : w249114 p (X.v662648 𝔴) (X.v662648 w974467) :=
  (X.w187757 𝔴).trans (h ▸ (X.w187757 w974467).symm)
def w507285 (x : v141761 p m ι) : ℕ → ι → w033884 (Ω.Sub Unit) := X.w341874 (v489123 x)
def w322294 (x : v141761 p m ι) : ℕ → ι → Ω.F := X.v662648 (v489123 x)
theorem w399605 (𝔴 : w351584 p m ι) : w249114 p (X.v662648 𝔴) (X.w322294 (v208596 𝔴)) := X.w924332 (w622113 _).symm
theorem w370876 (D : ℕ) (i : ι) : X.w322294 (0 : v141761 p m ι) D i = X.ζ (v657442 (v663444 0)) := by
  simp [w322294, v489123, w636421]
theorem w353688 (𝔴 : w351584 p m ι) (x : v141761 p m ι) : w249114 p (fun D i => X.w341874 𝔴 D i • X.w322294 x D i) (X.w322294 (v208596 𝔴 + x)) :=
  (w249114.v712382 fun D i => (X.w580030 𝔴 (v489123 x) D i).symm).trans (X.w924332 (by rw [w472652, w622113, w622113]))
theorem w311840 (x y : v141761 p m ι) : w249114 p (fun D i => X.w507285 x D i • X.w322294 y D i) (X.w322294 (x + y)) := by
  simpa only [w622113, w507285] using X.w353688 (v489123 x) y
theorem w961198 (x : v141761 p m ι) (D : ℕ) (i : ι) {N : w943200 p m} (h : w480725 N) (hN : N ≤ hyp 1 0) :
    X.w507285 x D i • X.ζ N = X.ζ N := by
  rw [w507285]
  induction v489123 x with
  | nil => exact one_smul _ _
  | cons l 𝔴 ih => rw [w198913, mul_smul, ih, X.w600455 0 _ D _ h hN]
theorem w835007 (w : w617383 p m) : w249114 p (X.w322294 (Finsupp.single (1 : ι → w702044 p) w)) fun _ _ => (X.v836415 w).up := by
  have h : v208596 [(w, (1 : ι → w702044 p))] = Finsupp.single 1 w := by simp [v208596]
  refine (h ▸ (X.w399605 [(w, 1)]).symm).trans (w249114.v712382 fun D i => ?_)
  have h1 : Units.mk0 (1 : w702044 p) one_ne_zero = 1 := Units.ext rfl
  rw [w223822, w636421]
  change X.w868153 0 w D 1 • _ = _
  rw [w868153, dite_eq_right one_ne_zero, h1, map_one, inv_one, map_one, one_mul, mul_one,
    X.w217645 _ (w826190 _), w650187, w892202, Finsupp.single_eq_same, one_smul]
  rfl
theorem w369946 {𝒩 : Set (w943200 p m)} {W : w943200 p m} (hW : ∀ u ∈ W, v657442 (v663444 0 + u.erase 0) ∈ 𝒩) (hH : hyp 1 0 ∈ 𝒩)
    {x : v141761 p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.w322294 x D i) := by
  refine X.w032890 hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  exact w016954 hl' ▸ h l'.2

variable {a b : ℕ} (ha : a ≠ 0) (χ : w335606 (ι → w702044 p)) {y : v141761 p m ι} (hy : ∀ t, y t a = 0)
include ha hy
theorem w686296 (r : ι → (w702044 p)ˣ) : w249114 p (fun D i => w287216 ((X.w110838 a).tor p D (r i)) • X.w322294 (w942729 χ (v663444 a) + y) D i)
    (X.w322294 (w942729 (w059037 (fun i => (r i : w702044 p)) * χ) (v663444 a) + y)) := by
  have c₁ : ∀ D i, w853853 (X.v945348 (Finsupp.single 0 1 + Finsupp.single a 1)) (X.w507285 (w942729 χ (v663444 a)) D i) :=
    X.w342552 fun x hx l _ hl => by
      obtain rfl : l = a := by
        by_contra h
        exact hl (by rw [w016954 hx, w106358, Finsupp.smul_apply, Finsupp.single_eq_of_ne h, _root_.smul_zero])
      simp [ha, ha.symm]
  have c₂ : ∀ D i, w853853 (X.w110838 a) (X.w507285 y D i) := X.w342552 fun x hx l _ hl => by
    have h : l ≠ a := fun h => hl (by rw [w016954 hx, h, hy])
    rw [Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne ha.symm]
  have y₀ : w509634 (X.w110838 0) p (X.w322294 y) := X.w557718 _
  have w005471 : w509634 (X.w110838 a) p (X.w322294 y) :=
    (w509634.w574338 fun _ _ => X.w834862 (w826190 (v663444 0)) (w358566 _ 0)).w477954 c₂
  have fix : ∀ D i, w287216 ((X.w110838 a).tor p D (r i)) • X.w322294 y D i = X.w322294 y D i := fun D i => by
    rw [w322294, w774059, ← mul_smul, ← w507285, ← (c₂ D i).w543280, mul_smul, w110838, w894873]
  have q₀ := (X.w557718 (v489123 (w942729 χ (v663444 a) + y))).w051283 (X.w311840 _ y).symm
  have w304205 := w278568 ((w278568 y₀ w005471).w477954 c₁) (w526364 q₀)
  rw [add_neg_cancel_comm] at w304205
  have s₁ := ((w932938 q₀ w304205 r).smul fun D i => w287216 ((X.w110838 0).tor p D (r i))⁻¹).symm
  have s₂ := (w932938 y₀ w005471 r).smul fun D i => w287216 ((X.w110838 0).tor p D (r i))⁻¹ * X.w507285 (w942729 χ (v663444 a)) D i
  have s₃ := X.w353688 ((v489123 (w942729 χ (v663444 a))).map fun x => (x.1, (fun i => (r i : w702044 p)) * x.2)) y
  rw [w924138, w622113, ← w616640] at s₃
  refine ((X.w311840 _ y).symm.smul _).trans (((w249114.v712382 fun D i => ?_).trans s₁).trans
    (((w249114.v712382 fun D i => ?_).trans s₂).trans ((w249114.v712382 fun D i => ?_).trans s₃)))
  · rw [map_mul, mul_smul, map_inv]
    exact (inv_smul_smul _ _).symm
  · rw [mul_smul, ← mul_smul _ (X.w507285 _ D i), ← (c₁ D i).w543280, mul_smul]
  · rw [map_mul, mul_smul (w287216 _) (w287216 _), ← X.w045133, mul_smul _ (w287216 _)]
    exact congrArg _ (congrArg _ (fix D i))
theorem w279948 (hb : b ≠ 0) (hab : a ≠ b) (s : ι → w702044 p) :
    w249114 p (fun D i => X.w868153 a (v663444 b) D (s i) • X.w322294 (w942729 χ (v663444 a) + y) D i)
      (X.w322294 (w942729 χ (v663444 a) + (w942729 (w059037 s * χ) (v663444 b) + y))) := by
  classical
  let r : ι → (w702044 p)ˣ := fun i => if h : s i = 0 then 1 else Units.mk0 _ h
  let ε : ι → w702044 p := fun i => if s i = 0 then 0 else 1
  let g : ι → w033884 (Ω.Sub Unit) := fun i => if s i = 0 then 1 else X.a (w519805 a (v663444 b))
  have hs : w059037 ε * w059037 (fun i => (r i : w702044 p)) = w059037 s := by
    rw [w059037, w059037, MonoidAlgebra.single_mul_single, one_mul, w059037]
    congr 1
    funext i
    by_cases h : s i = 0 <;> simp [ε, r, h]
  have hγ : ∀ D i, X.w868153 a (v663444 b) D (s i) =
      (w287216 ((X.w110838 a).tor p D (r i)))⁻¹ * g i * w287216 ((X.w110838 a).tor p D (r i)) := fun D i => by
    by_cases h : s i = 0 <;> simp [w868153, r, g, h]
  have hy' := w136671 hab (w059037 s * χ) hy
  set χ' := w059037 (fun i => (r i : w702044 p)) * χ with hχ'
  have hc : w133764 a b (w942729 χ' (v663444 a) + y) = w942729 χ' (v663444 b) := by
    ext1 t
    rw [w910452, Finsupp.add_apply, Finsupp.add_apply, hy, add_zero, w106358, w106358, Finsupp.smul_apply,
      Finsupp.single_eq_same, smul_assoc, one_smul]
  have s₁ := (X.w686296 ha χ hy r).smul fun _ i => g i
  have s₂ := X.w399605 ((v489123 (w942729 χ' (v663444 a) + y)).flatMap fun l => [l, (l.1 a • v663444 b, ε * l.2)])
  rw [w807699, w622113, hc, ← w616640, hχ', ← mul_assoc, hs, add_assoc, add_comm y] at s₂
  have s₃ := (s₁.trans ((w249114.v712382 fun D i => X.w663660 ha hb hab s _ D i).trans s₂)).trans (X.w686296 ha χ hy' r).symm
  refine (w249114.v712382 fun D i => ?_).trans ((s₃.smul fun D i => (w287216 ((X.w110838 a).tor p D (r i)))⁻¹).trans
    (w249114.v712382 fun D i => inv_smul_smul _ _))
  rw [hγ, mul_smul, mul_smul]
theorem w757579 (hb : b ≠ 0) (hab : a ≠ b) (s : ι → w702044 p) :
    w249114 p (fun D i => (X.w868153 a (v663444 b) D (s i))⁻¹ • X.w322294 (w942729 χ (v663444 a) + y) D i)
      (X.w322294 (w942729 χ (v663444 a) + (w942729 (-(w059037 s * χ)) (v663444 b) + y))) := by
  have hy' := w136671 hab (-(w059037 s * χ)) hy
  have h := X.w279948 ha χ hy' hb hab s
  rw [w571704, add_neg_cancel_left, ← w571704] at h
  exact (h.smul fun D i => (X.w868153 a (v663444 b) D (s i))⁻¹).symm.trans (w249114.v712382 fun D i => inv_smul_smul _ _)
end w248723

end w357961.w560388
