module

public import P.M99968
public import P.M72738
import P.M80329
import P.M22993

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
  simp only [v208596, v489123, List.map_map, Function.comp_def, Finset.sum_map_toList]
  exact Finsupp.sum_single x
theorem w472652 (𝔴 w974467 : w351584 p m ι) : v208596 (𝔴 ++ w974467) = v208596 𝔴 + v208596 w974467 := by simp [v208596]
theorem w193066 (χ χ' : w335606 (ι → w702044 p)) (w : w617383 p m) : w942729 (χ + χ') w = w942729 χ w + w942729 χ' w := by
  ext; simp [w942729, add_smul]
theorem w571704 (χ : w335606 (ι → w702044 p)) (w : w617383 p m) : w942729 (-χ) w = -w942729 χ w := by
  ext; simp [w942729, neg_smul]
theorem w552403 (w : w617383 p m) : w942729 (0 : w335606 (ι → w702044 p)) w = 0 := by simp [w942729]
theorem w614168 (z : ℤ) (t : ι → w702044 p) (w : w617383 p m) :
    w942729 (z • w059037 t) w = Finsupp.single t (z • w) := by
  ext u; by_cases h : t = u <;> simp [w942729, w059037, Finsupp.single_apply, h]
theorem w510296 (l : w617383 p m × (ι → w702044 p)) (𝔴 : w351584 p m ι) :
    v208596 (l :: 𝔴) = Finsupp.single l.2 l.1 + v208596 𝔴 := by simp [v208596]
theorem w106358 (χ : w335606 (ι → w702044 p)) (w : w617383 p m) (t : ι → w702044 p) :
    w942729 χ w t = χ.coeff t • w := rfl
theorem w616640 (s : ι → w702044 p) (χ : w335606 (ι → w702044 p)) (w : w617383 p m) :
    w942729 (w059037 s * χ) w = (w942729 χ w).mapDomain (s * ·) := by
  induction χ using MonoidAlgebra.induction_linear with
  | zero => simp [w942729]
  | add f g hf hg => rw [mul_add, w193066, w193066, hf, hg, Finsupp.mapDomain_add]
  | single c z => simp [w942729, w059037, MonoidAlgebra.single_mul_single, Finsupp.mapDomain_single]
theorem w016954 {x : v141761 p m ι} {l : w617383 p m × (ι → w702044 p)} (h : l ∈ v489123 x) : l.1 = x l.2 := by
  obtain ⟨t, -, rfl⟩ := List.mem_map.1 h
  rfl
theorem w136671 {a b : ℕ} (hab : a ≠ b) (χ : w335606 (ι → w702044 p)) {y : v141761 p m ι}
    (hy : ∀ t, y t a = 0)
        (t : ι → w702044 p) : (w942729 χ (v663444 b) + y : v141761 p m ι) t a = 0 := by
  simp [w106358, hy, Finsupp.single_eq_of_ne hab]
private theorem w924138 (s : ι → w702044 p) (𝔴 : w351584 p m ι) :
    v208596 (𝔴.map fun l => (l.1, s * l.2)) = (v208596 𝔴).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [v208596]
  | cons l 𝔴 ih =>
    rw [List.map_cons, w510296, w510296, ih, Finsupp.mapDomain_add, Finsupp.mapDomain_single]
private def w133764 (a b : ℕ) : v141761 p m ι →+ v141761 p m ι :=
  Finsupp.mapRange.addMonoidHom
    ((Finsupp.lapply (R := ZMod (p ^ (m + 1))) a).smulRight (v663444 b : w617383 p m)).toAddMonoidHom
private theorem w910452 (a b : ℕ) (x : v141761 p m ι) (t : ι → w702044 p) :
    w133764 a b x t = x t a • v663444 b := rfl
private theorem w807699 (a b : ℕ) (s : ι → w702044 p) (𝔴 : w351584 p m ι) :
    v208596 (𝔴.flatMap fun l => [l, (l.1 a • v663444 b, s * l.2)]) =
      v208596 𝔴 + (w133764 a b (v208596 𝔴)).mapDomain (s * ·) := by
  induction 𝔴 with
  | nil => simp [v208596]
  | cons l 𝔴 ih =>
    rw [List.flatMap_cons, w472652, ih, w510296, w510296, w510296, map_add, Finsupp.mapDomain_add]
    simp [v208596, w133764, Finsupp.mapDomain_single]
    abel

namespace w248723
private theorem w617727 (x : v141761 p m ι) (t : ι → w702044 p) :
    w249114 p (X.v662648 (v489123 x)) (X.v662648 ((x t, t) :: v489123 (x.erase t))) := by
  classical
  by_cases ht : x t = 0
  · exact w249114.v712382 fun D i => by
      rw [w223822, ht, w055155, one_smul, Finsupp.erase_of_notMem_support (by simp [ht])]
  have e : v489123 (x.erase t) = (x.support.erase t).toList.map fun u => (x u, u) := by
    rw [v489123, Finsupp.support_erase]
    exact List.map_congr_left fun u hu =>
      by rw [Finsupp.erase_ne (Finset.ne_of_mem_erase (Finset.mem_toList.1 hu))]
  refine X.w250737 ?_
  rw [e, v489123]
  conv_lhs => rw [← Finset.insert_erase (Finsupp.mem_support_iff.2 ht)]
  exact (Finset.toList_insert (Finset.notMem_erase t _)).map _
def w507285 (x : v141761 p m ι) : ℕ → ι → w033884 (Ω.Sub Unit) := X.w341874 (v489123 x)
def w322294 (x : v141761 p m ι) : ℕ → ι → Ω.F := X.v662648 (v489123 x)
theorem w399605 (𝔴 : w351584 p m ι) : w249114 p (X.v662648 𝔴) (X.w322294 (v208596 𝔴)) := by
  induction 𝔴 with
  | nil => exact w249114.v712382 fun D i => by simp [w322294, v208596, v489123]
  | cons l 𝔴 ih =>
    obtain ⟨w, t⟩ := l
    simp only [w510296]
    refine (w249114.v712382 fun D i => X.w223822 _ _ D i).trans <|
      (ih.smul fun D i => X.w868153 0 w D (t i)).trans <|
      ((X.w617727 _ t).smul fun D i => X.w868153 0 w D (t i)).trans <|
      (w249114.v712382 fun D i => ?_).trans (X.w617727 _ t).symm
    simp [w223822, ← mul_smul, ← w205080, Finsupp.erase_add]
theorem w370876 (D : ℕ) (i : ι) : X.w322294 (0 : v141761 p m ι) D i = X.ζ (v657442 (v663444 0)) := by
  simp [w322294, v489123, w636421]
theorem w353688 (𝔴 : w351584 p m ι) (x : v141761 p m ι) :
    w249114 p (fun D i => X.w341874 𝔴 D i • X.w322294 x D i) (X.w322294 (v208596 𝔴 + x)) := by
  have h := X.w399605 (𝔴 ++ v489123 x)
  rw [w472652, w622113] at h
  exact (w249114.v712382 fun D i => (X.w580030 𝔴 (v489123 x) D i).symm).trans h
theorem w311840 (x y : v141761 p m ι) : w249114 p (fun D i => X.w507285 x D i • X.w322294 y D i) (X.w322294 (x + y)) := by
  have h := X.w353688 (v489123 x) y
  rw [w622113] at h
  exact h
theorem w961198 (x : v141761 p m ι) (D : ℕ) (i : ι) {N : w943200 p m} (h : w480725 N) (hN : N ≤ hyp 1 0) :
    X.w507285 x D i • X.ζ N = X.ζ N := by
  simp only [w507285, w341874, w942977]
  generalize (v489123 x).at i = w
  induction w with
  | nil => exact one_smul _ _
  | cons l w ih => rw [List.map_cons, List.prod_cons, mul_smul, ih, X.w600455 0 _ D _ h hN]
theorem w835007 (w : w617383 p m) :
    w249114 p (X.w322294 (Finsupp.single (1 : ι → w702044 p) w)) fun _ _ => (X.v836415 w).up := by
  have h := (X.w399605 [(w, (1 : ι → w702044 p))]).symm
  rw [show v208596 [(w, (1 : ι → w702044 p))] = Finsupp.single 1 w by simp [v208596]] at h
  refine h.trans (w249114.v712382 fun D i => ?_)
  simp [w223822, w636421, w868153, w879110]
theorem w369946 {𝒩 : Set (w943200 p m)} {W : w943200 p m} (hW : ∀ u ∈ W, v657442 (v663444 0 + u.erase 0) ∈ 𝒩)
    (hH : hyp 1 0 ∈ 𝒩)
       {x : v141761 p m ι} (h : ∀ t, x t ∈ W) (D : ℕ) (i : ι) : X.Over 𝒩 (X.w322294 x D i) := by
  show X.Over 𝒩 (X.w857491 D ((v489123 x).at i))
  refine X.w032890 hW hH D fun l hl => ?_
  obtain ⟨l', hl', rfl⟩ := List.mem_map.1 hl
  rw [w016954 hl']
  exact h _

variable {a b : ℕ} (ha : a ≠ 0) (χ : w335606 (ι → w702044 p)) {y : v141761 p m ι} (hy : ∀ t, y t a = 0)
include ha hy
theorem w686296 (r : ι → (w702044 p)ˣ) :
    w249114 p (fun D i => w287216 ((X.w110838 a).tor p D (r i)) • X.w322294 (w942729 χ (v663444 a) + y) D i)
    (X.w322294 (w942729 (w059037 (fun i => (r i : w702044 p)) * χ) (v663444 a) + y)) := by
  have c₁ : ∀ D i, w853853 (X.v945348 (Finsupp.single 0 1 + Finsupp.single a 1)) (X.w507285 (w942729 χ (v663444 a)) D i) :=
    X.w342552 fun z hz l hl h => by
      rw [w016954 hz, w106358] at h
      obtain rfl : l = a := by
        by_contra e
        exact h (by simp [Finsupp.single_eq_of_ne e])
      simp [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne ha.symm]
  have c₂ : ∀ D i, w853853 (X.v945348 (Finsupp.single a 1)) (X.w507285 y D i) :=
    X.w342552 fun z hz l hl h => by
      rw [w016954 hz] at h
      rw [Finsupp.single_eq_of_ne fun (e : l = a) => h (e ▸ hy _), Finsupp.single_eq_of_ne ha.symm]
  have w285138 : w509634 (X.w110838 0) p (X.w322294 y) := X.w557718 _
  have hay : w509634 (X.v945348 (Finsupp.single a 1)) p (X.w322294 y) :=
    (w509634.w574338 (y := fun _ _ => X.ζ (v657442 (v663444 0))) fun _ _ =>
      X.w834862 (w826190 _) (w358566 _ 0)).w477954 c₂
  have h0q : w509634 (X.w110838 0) p fun D i => X.w507285 (w942729 χ (v663444 a)) D i • X.w322294 y D i :=
    funext₂ (X.w580030 (v489123 (w942729 χ (v663444 a))) (v489123 y)) ▸ X.w557718 _
  have haq : w509634 (X.v945348 (Finsupp.single a 1)) p fun D i => X.w507285 (w942729 χ (v663444 a)) D i • X.w322294 y D i := by
    have := X.w278568 ((X.w278568 w285138 hay).w477954 c₁) (X.w526364 h0q)
    rwa [add_neg_cancel_comm] at this
  have hfix : ∀ D i, w287216 ((X.v945348 (Finsupp.single a 1)).tor p D (r i)) • X.w322294 y D i = X.w322294 y D i :=
    fun D i => by
      show _ • (X.w507285 y D i • X.ζ (v657442 (v663444 0))) = X.w507285 y D i • X.ζ (v657442 (v663444 0))
      rw [← mul_smul, ← (c₂ D i).w543280, mul_smul]
      exact congrArg (X.w507285 y D i • ·) (X.w894873 _ 0 D _)
  refine ((X.w311840 _ y).symm.smul fun D i => w287216 ((X.w110838 a).tor p D (r i))).trans ?_
  refine (w249114.v712382 fun D i => ?_).trans
    (((X.w932938 h0q haq r).smul fun D i =>
      (w287216 ((X.v945348 (Finsupp.single 0 1)).tor p D (r i)))⁻¹).symm.trans ?_)
  · simp [mul_smul, w110838]
  refine (w249114.v712382 fun D i => ?_).trans
    (((X.w932938 w285138 hay r).smul fun D i =>
      (w287216 ((X.v945348 (Finsupp.single 0 1)).tor p D (r i)))⁻¹ * X.w507285 (w942729 χ (v663444 a)) D i).trans ?_)
  · rw [← mul_smul (w287216 _) (X.w507285 _ D i), ← (c₁ D i).w543280]
    simp only [mul_smul]
  refine (w249114.v712382 fun D i => ?_).trans ((X.w353688 ((v489123 (w942729 χ (v663444 a))).map fun l =>
    (l.1, (fun i => (r i : w702044 p)) * l.2)) y).trans (w249114.v712382 fun D i => ?_))
  · simp only [map_mul, mul_smul, hfix]
    rw [← X.w045133, map_inv, mul_smul, mul_smul]
    rfl
  · rw [w924138, w622113, w616640]
theorem w279948 (hb : b ≠ 0) (hab : a ≠ b) (s : ι → w702044 p) :
    w249114 p (fun D i => X.w868153 a (v663444 b) D (s i) • X.w322294 (w942729 χ (v663444 a) + y) D i)
      (X.w322294 (w942729 χ (v663444 a) + (w942729 (w059037 s * χ) (v663444 b) + y))) := by
  classical
  obtain ⟨r, hr⟩ : ∃ r : ι → (w702044 p)ˣ, ∀ i, s i ≠ 0 → (r i : w702044 p) = s i :=
    ⟨fun i => if h : s i = 0 then 1 else Units.mk0 (s i) h, fun i h => by simp [h]⟩
  have hs : (fun i => if s i = 0 then (0 : w702044 p) else 1) * (fun i => (r i : w702044 p)) = s :=
    funext fun i => by by_cases h : s i = 0 <;> simp [h, hr]
  have w120650 : w133764 a b (w942729 (w059037 (fun i => (r i : w702044 p)) * χ) (v663444 a) + y) =
      w942729 (w059037 (fun i => (r i : w702044 p)) * χ) (v663444 b) := by
    ext t : 1
    simp [w910452, w106358, hy]
  let S := fun D i => w287216 ((X.w110838 a).tor p D (r i))
  refine (w249114.v712382 fun D i => ?_).trans <|
    ((X.w686296 ha χ hy r).smul fun D i =>
      (S D i)⁻¹ * if s i = 0 then 1 else X.a (w519805 a (v663444 b))).trans <|
    (w249114.v712382 fun D i => (mul_smul _ _ _).trans
      (congrArg ((S D i)⁻¹ • ·) (X.w663660 ha hb hab s _ D i))).trans <|
    ((X.w399605 _).smul fun D i => (S D i)⁻¹).trans <|
    (w249114.v712382 fun D i => ?_).trans <|
    ((X.w686296 ha χ (w136671 hab (w059037 s * χ) hy) r).symm.smul fun D i => (S D i)⁻¹).trans <|
    w249114.v712382 fun D i => inv_smul_smul _ _
  · unfold w868153
    split_ifs with h
    · simp [S]
    · simp [S, mul_smul, show Units.mk0 (s i) h = r i from Units.ext (hr i h).symm]
  · rw [w807699, w622113, w120650, ← w616640, ← mul_assoc, ← w559825, hs, add_comm (w942729 _ (v663444 b)),
      add_assoc]
theorem w757579 (hb : b ≠ 0) (hab : a ≠ b) (s : ι → w702044 p) :
    w249114 p (fun D i => (X.w868153 a (v663444 b) D (s i))⁻¹ • X.w322294 (w942729 χ (v663444 a) + y) D i)
      (X.w322294 (w942729 χ (v663444 a) + (w942729 (-(w059037 s * χ)) (v663444 b) + y))) := by
  have h := X.w279948 ha χ (w136671 hab (-(w059037 s * χ)) hy) hb hab s
  refine ((h.trans (w249114.v712382 fun D i => by rw [w571704, add_neg_cancel_left])).smul fun D i =>
    (X.w868153 a (v663444 b) D (s i))⁻¹).symm.trans (w249114.v712382 fun D i => inv_smul_smul _ _)
end w248723

end w357961.w560388
