module

public import P.M30984
public import P.M18057

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701

section w697109
variable {K : Type} [Field K] {M : w322504.{0} K}

def w853853 (N : w816164 M) (e : w033884 (M.Sub Unit)) : Prop :=
  ∀ f S, e.1 (S.v945542 (N.v688623 f)) = (e.1 S).v945542 (N.v688623 f)

namespace w853853
variable {N : w816164 M} {e e' : w033884 (M.Sub Unit)}
theorem v122109 : w853853 N 1 :=
  fun _ _ => rfl
theorem mul (h : w853853 N e) (h' : w853853 N e') : w853853 N (e * e') :=
  fun f S => (congrArg e.1 (h' f S)).trans (h f _)
theorem v227210 {l : List (w033884 (M.Sub Unit))} (h : ∀ e ∈ l, w853853 N e) : w853853 N l.prod :=
  List.prod_induction _ (fun _ _ => mul) v122109 h
theorem v791575 {u : (v879065 M)ˣ} (h : N.w697109 u.1) : w853853 N (w287216 u) :=
  fun f S => by
    change (S.v945542 _).v945542 u.1 = (S.v945542 u.1).v945542 _
    rw [← v747052.Sub.w135733, ← v747052.Sub.w135733, (h f).eq]
theorem w017790 (h : w853853 N e) {f : ℝ → K} {x y : M.F} {c : ℝ} (s : w633124 (N.v688623 f) x y c) :
    w633124 (N.v688623 f) (e • x) (e • y) c :=
  fun a => by
    rw [w033884.w927538, w033884.w927538, ← h]
    exact e.1.monotone (s a)
theorem w543280 (h : w853853 N e) (p D : ℕ) (t : Kˣ) :
    e * w287216 (N.tor p D t) = w287216 (N.tor p D t) * e :=
  Subtype.ext (OrderIso.ext (funext fun S => h _ S))
end w853853

theorem w509634.w477954 {N : w816164 M} {p : ℕ} {ι : Type} {y : ℕ → ι → M.F} (h : w509634 N p y)
    {e : ℕ → ι → w033884 (M.Sub Unit)}
    (he : ∀ D i, w853853 N (e D i)) : w509634 N p fun D i => e D i • y D i :=
  h.imp fun _ hc => hc.mono fun D hD i f hf hp => (he D i).w017790 (hD i f hf hp)
end w697109

section w065918
variable {p m : ℕ}
theorem w797332 {k : ℕ →₀ ℤ} {a : ℕ} {u : w617383 p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) :
    w161170 (w519805 a u) k k :=
  w743046 (w214036.2 fun l hl => by
    by_cases e : l = a
    · rw [e, Finsupp.erase_same]
    · rw [Finsupp.erase_ne e]
      exact not_not.1 fun hu => hl (h l e hu))
theorem w265902 {a : ℕ} (ha : a ≠ 0) {w : w617383 p m} (hw : w 0 = 0) (u : w617383 p m) :
    w519805 a w * w519805 0 u = w519805 0 (u + u a • w.erase a) * w519805 a w :=
  Subtype.ext (LinearEquiv.ext fun v => Finsupp.ext fun l => by
    change ((w519805 a w).1 ((w519805 0 u).1 v)) l = ((w519805 0 _).1 ((w519805 a w).1 v)) l
    simp only [w892202, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_apply, smul_eq_mul]
    split_ifs <;> simp_all <;> ring)
theorem w826190 (v : w617383 p m) : w480725 (v657442 v) :=
  .inl (Submodule.fg_span_singleton _)
theorem w358566 (k : ℕ →₀ ℤ) (a : ℕ) : w735106 k (v657442 (v663444 a : w617383 p m)) :=
  w417160 ((Submodule.span_singleton_le_iff_mem _ _).2
    (w214036.2 fun l hl => Finsupp.single_eq_of_ne fun e => hl (by rw [e])))
end w065918

variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

namespace w248723
theorem w056386 {g : w234091 p m} {N : w816164 Ω} (h : X.w677758 g N = N) : w853853 N (X.a g) :=
  fun f S => by
    change (X.act.hom g).app Unit (S.v945542 _) = ((X.act.hom g).app Unit S).v945542 _
    rw [w147806, N.w196339 (X.act.w880008 g), show N.map (X.act.w880008 g) = N from h]
theorem w459291 {k : ℕ →₀ ℤ} {a : ℕ} {u : w617383 p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a)
    (D : ℕ) (t : w702044 p) :
    w853853 (X.v945348 k) (X.w868153 a u D t) := by
  unfold w868153
  split
  · exact w853853.v122109
  · exact ((w853853.v791575 (X.w533742 k _ _).v308409).mul (X.w056386 (X.w684678 (w797332 h)))).mul
      (w853853.v791575 (X.w533742 k _ _))
theorem w342552 {k : ℕ →₀ ℤ} {𝔴 : w351584 p m ι} (h : ∀ x ∈ 𝔴, ∀ l, l ≠ 0 → x.1 l ≠ 0 → k l = k 0)
    (D : ℕ) (i : ι) :
    w853853 (X.v945348 k) (X.w341874 𝔴 D i) := by
  unfold w341874 w942977 w351584.at
  refine w853853.v227210 fun e he => ?_
  simp only [List.map_map, List.mem_map, Function.comp_apply] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact X.w459291 (h x hx) D _
theorem w894873 (k : ℕ →₀ ℤ) (a D : ℕ) (t : (w702044 p)ˣ) :
    w287216 ((X.v945348 k).tor p D t) • X.ζ (v657442 (v663444 a)) = X.ζ (v657442 (v663444 a)) :=
  w963078 fun c => w816164.w522434 (X.w834862 (w826190 _) (w358566 k a) c) _

theorem w198913 (x : w617383 p m × (ι → w702044 p)) (𝔴 : w351584 p m ι) (D : ℕ) (i : ι) :
    X.w341874 (x :: 𝔴) D i = X.w868153 0 x.1 D (x.2 i) * X.w341874 𝔴 D i := by simp [w341874, w942977, w351584.at]
theorem w774059 (𝔴 : w351584 p m ι) (D : ℕ) (i : ι) : X.v662648 𝔴 D i = X.w341874 𝔴 D i • X.ζ (v657442 (v663444 0)) := rfl
theorem w223822 (x : w617383 p m × (ι → w702044 p)) (𝔴 : w351584 p m ι) (D : ℕ) (i : ι) :
    X.v662648 (x :: 𝔴) D i = X.w868153 0 x.1 D (x.2 i) • X.v662648 𝔴 D i :=
  (by rw [w774059, w774059, w198913, mul_smul])
theorem w045133 (𝔴 : w351584 p m ι) (r : ι → (w702044 p)ˣ) (D : ℕ) (i : ι) :
    w287216 ((X.w110838 0).tor p D (r i))⁻¹ * X.w341874 𝔴 D i * w287216 ((X.w110838 0).tor p D (r i)) =
      X.w341874 (𝔴.map fun x => (x.1, (fun i => (r i : w702044 p)) * x.2)) D i := by
  induction 𝔴 with
  | nil => simp [w341874, w942977, w351584.at]
  | cons x 𝔴 ih =>
    simp only [List.map_cons, w198913, Pi.mul_apply]
    rw [← ih, ← w256450]
    simp only [map_inv, mul_assoc, mul_inv_cancel_left]
theorem w346696 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (u : w617383 p m) (D : ℕ) (t : w702044 p) :
    X.a (w519805 a (v663444 b)) * X.w868153 0 u D t = X.w868153 0 (u + u a • v663444 b) D t * X.a (w519805 a (v663444 b)) := by
  have hS : w853853 (X.w110838 0) (X.a (w519805 a (v663444 b))) := X.w056386 (X.w684678 (w797332 fun l _ hl => by
    have hlb : l = b := not_not.1 fun e => hl (Finsupp.single_eq_of_ne e)
    rw [hlb, Finsupp.single_eq_of_ne hb, Finsupp.single_eq_of_ne ha]))
  rcases GroupWithZero.eq_zero_or_unit t with rfl | ⟨t, rfl⟩
  · rw [w951076, w951076, mul_one, one_mul]
  have h1 := hS.w543280 p D t⁻¹
  rw [map_inv] at h1
  have w800729 : X.a (w519805 a (v663444 b)) * X.a (w519805 0 u) =
      X.a (w519805 0 (u + u a • v663444 b)) * X.a (w519805 a (v663444 b)) := by
    rw [← map_mul, ← map_mul, w265902 ha (Finsupp.single_eq_of_ne hb.symm) u,
      Finsupp.erase_single_ne hab]
  rw [w868153, w868153, dite_eq_right t.ne_zero, dite_eq_right t.ne_zero, Units.mk0_val,
    ← mul_assoc, ← mul_assoc, h1]
  simp only [mul_assoc]
  rw [← mul_assoc (X.a (w519805 a (v663444 b))) (X.a (w519805 0 u)), w800729]
  simp only [mul_assoc, hS.w543280 p D t]
open Classical in
theorem w663660 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (s : ι → w702044 p) (𝔴 : w351584 p m ι)
    (D : ℕ) (i : ι) :
    (if s i = 0 then 1 else X.a (w519805 a (v663444 b))) • X.v662648 𝔴 D i =
      X.v662648 (𝔴.flatMap fun x => [x, (x.1 a • v663444 b,
        (fun i => if s i = 0 then 0 else 1) * x.2)]) D i := by
  induction 𝔴 with
  | nil =>
    rw [List.flatMap_nil, w636421]
    split_ifs
    · exact one_smul _ _
    · rw [X.w217645 _ (w826190 _), w650187, w371780 _ ha.symm]
  | cons x 𝔴 ih =>
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, w223822, ← ih, Pi.mul_apply]
    by_cases hs : s i = 0
    · simp only [hs, if_true, zero_mul, w951076, one_smul]
    · simp only [hs, if_false, one_mul]
      conv_lhs => rw [smul_smul, X.w346696 ha hb hab, X.w205080, mul_smul, mul_smul]
end w248723

end w357961.w560388
