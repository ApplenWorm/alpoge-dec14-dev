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
theorem v122109 : w853853 N 1 := fun _ _ => rfl
theorem mul (h : w853853 N e) (h' : w853853 N e') : w853853 N (e * e') := fun f S => by
  change e.1 (e'.1 _) = (e.1 (e'.1 S)).v945542 _
  rw [h', h]
theorem v227210 {l : List (w033884 (M.Sub Unit))} (h : ∀ e ∈ l, w853853 N e) : w853853 N l.prod :=
  List.prod_induction _ (fun _ _ => mul) v122109 h
theorem v791575 {u : (v879065 M)ˣ} (h : N.w697109 u.1) : w853853 N (w287216 u) := fun f S => by
  change (S.v945542 _).v945542 u.1 = (S.v945542 u.1).v945542 _
  rw [← v747052.Sub.w135733, ← v747052.Sub.w135733, (h f).eq]
theorem w017790 (h : w853853 N e) {f : ℝ → K} {x y : M.F} {c : ℝ} (s : w633124 (N.v688623 f) x y c) :
    w633124 (N.v688623 f) (e • x) (e • y) c := fun a => by
  rw [w033884.w927538, w033884.w927538, ← h]
  exact e.1.monotone (s a)
theorem w543280 (h : w853853 N e) (p D : ℕ) (t : Kˣ) : e * w287216 (N.tor p D t) = w287216 (N.tor p D t) * e :=
  Subtype.ext (OrderIso.ext (funext fun S => h _ S))
end w853853

theorem w509634.w477954 {N : w816164 M} {p : ℕ} {ι : Type} {y : ℕ → ι → M.F} (h : w509634 N p y) {e : ℕ → ι → w033884 (M.Sub Unit)}
    (he : ∀ D i, w853853 N (e D i)) : w509634 N p fun D i => e D i • y D i := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c, hc.mono fun D hD i f hf hp => (he D i).w017790 (hD i f hf hp)⟩
end w697109

section w065918
variable {p m : ℕ}
theorem w797332 {k : ℕ →₀ ℤ} {a : ℕ} {u : w617383 p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) :
    w161170 (w519805 a u) k k := w743046 (w214036.2 fun l hl => by
  by_cases hla : l = a
  · rw [hla, Finsupp.erase_same]
  · rw [Finsupp.erase_ne hla]
    exact not_not.1 fun hu => hl (h l hla hu))
theorem w265902 {a : ℕ} (ha : a ≠ 0) {w : w617383 p m} (hw : w 0 = 0) (u : w617383 p m) :
    w519805 a w * w519805 0 u = w519805 0 (u + u a • w.erase a) * w519805 a w := by
  refine Subtype.ext (LinearEquiv.ext fun v => ?_)
  change (w519805 a w).1 ((w519805 0 u).1 v) = (w519805 0 _).1 ((w519805 a w).1 v)
  have h0 : (w.erase a) 0 = 0 := by rw [Finsupp.erase_ne ha.symm, hw]
  have h1 : (u a • w.erase a).erase 0 = u a • w.erase a :=
    Finsupp.erase_of_notMem_support (by simp [h0])
  simp only [w892202, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.erase_ne ha, h0, Finsupp.erase_add, h1,
    smul_eq_mul, mul_zero, add_zero, add_smul, smul_add, mul_smul]
  abel
theorem w826190 (v : w617383 p m) : w480725 (v657442 v) := Or.inl (Submodule.fg_span_singleton v)
theorem w358566 (k : ℕ →₀ ℤ) (a : ℕ) : w735106 k (v657442 (v663444 a : w617383 p m)) :=
  w417160 (c := k a) ((Submodule.span_singleton_le_iff_mem _ _).2 (Finsupp.single_mem_supported _ _ rfl))
end w065918

variable {p m : ℕ} [Fact p.Prime] {Ω : w322504.{0} (w702044 p)} {κ : ℝ} (X : w248723 m Ω κ) {ι : Type}

namespace w248723
theorem w056386 {g : w234091 p m} {N : w816164 Ω} (h : X.w677758 g N = N) : w853853 N (X.a g) := fun f S => by
  change (X.act.hom g).app Unit _ = ((X.act.hom g).app Unit S).v945542 _
  rw [w147806, N.w196339 (X.act.w880008 g)]
  exact congrArg (fun N' : w816164 Ω => v747052.Sub.v945542 (N'.v688623 f) _) h
theorem w459291 {k : ℕ →₀ ℤ} {a : ℕ} {u : w617383 p m} (h : ∀ l, l ≠ a → u l ≠ 0 → k l = k a) (D : ℕ) (t : w702044 p) :
    w853853 (X.v945348 k) (X.w868153 a u D t) := by
  unfold w868153
  split_ifs with ht
  · exact w853853.v122109
  · have hc : (X.v945348 k).w697109 ((X.w110838 a).tor p D (Units.mk0 t ht)).1 := X.w533742 _ _ _
    exact ((w853853.v791575 hc.v308409).mul (X.w056386 (X.w684678 (w797332 h)))).mul (w853853.v791575 hc)
theorem w342552 {k : ℕ →₀ ℤ} {𝔴 : w351584 p m ι} (h : ∀ x ∈ 𝔴, ∀ l, l ≠ 0 → x.1 l ≠ 0 → k l = k 0) (D : ℕ) (i : ι) :
    w853853 (X.v945348 k) (X.w341874 𝔴 D i) := by
  refine w853853.v227210 fun e he => ?_
  simp only [w351584.at, List.map_map, List.mem_map] at he
  obtain ⟨x, hx, rfl⟩ := he
  exact X.w459291 (h x hx) D _
theorem w894873 (k : ℕ →₀ ℤ) (a D : ℕ) (t : (w702044 p)ˣ) :
    w287216 ((X.v945348 k).tor p D t) • X.ζ (v657442 (v663444 a)) = X.ζ (v657442 (v663444 a)) :=
  w963078 fun c => w816164.w522434 (X.w834862 (w826190 _) (w358566 k a) c) _

theorem w198913 (x : w617383 p m × (ι → w702044 p)) (𝔴 : w351584 p m ι) (D : ℕ) (i : ι) :
    X.w341874 (x :: 𝔴) D i = X.w868153 0 x.1 D (x.2 i) * X.w341874 𝔴 D i := by simp [w341874, w942977, w351584.at]
theorem w325347 (D : ℕ) (i : ι) : X.w341874 ([] : w351584 p m ι) D i = 1 := rfl
theorem w774059 (𝔴 : w351584 p m ι) (D : ℕ) (i : ι) : X.v662648 𝔴 D i = X.w341874 𝔴 D i • X.ζ (v657442 (v663444 0)) := rfl
theorem w223822 (x : w617383 p m × (ι → w702044 p)) (𝔴 : w351584 p m ι) (D : ℕ) (i : ι) :
    X.v662648 (x :: 𝔴) D i = X.w868153 0 x.1 D (x.2 i) • X.v662648 𝔴 D i := by rw [w774059, w198913, mul_smul, w774059]
theorem w045133 (𝔴 : w351584 p m ι) (r : ι → (w702044 p)ˣ) (D : ℕ) (i : ι) :
    w287216 ((X.w110838 0).tor p D (r i))⁻¹ * X.w341874 𝔴 D i * w287216 ((X.w110838 0).tor p D (r i)) =
      X.w341874 (𝔴.map fun x => (x.1, (fun i => (r i : w702044 p)) * x.2)) D i := by
  induction 𝔴 with
  | nil => simp [w325347]
  | cons x 𝔴 ih =>
    rw [List.map_cons, w198913, w198913, ← ih]
    simp only [Pi.mul_apply]
    rw [← w256450, map_inv]
    group
theorem w346696 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (u : w617383 p m) (D : ℕ) (t : w702044 p) :
    X.a (w519805 a (v663444 b)) * X.w868153 0 u D t = X.w868153 0 (u + u a • v663444 b) D t * X.a (w519805 a (v663444 b)) := by
  unfold w868153
  split_ifs with ht
  · rw [mul_one, one_mul]
  have hc : w853853 (X.w110838 0) (X.a (w519805 a (v663444 b))) := X.w056386 (X.w684678 (w797332 fun l _ hl => by
    obtain rfl : l = b := by
      by_contra h
      exact hl (Finsupp.single_eq_of_ne h)
    rw [Finsupp.single_eq_of_ne ha, Finsupp.single_eq_of_ne hb]))
  have h₁ : Commute (X.a (w519805 a (v663444 b))) (w287216 ((X.w110838 0).tor p D (Units.mk0 t ht))) := hc.w543280 p D _
  have h₂ := congrArg X.a (w265902 ha (w := v663444 b) (Finsupp.single_eq_of_ne hb.symm) u)
  rw [map_mul, map_mul, Finsupp.erase_single_ne hab] at h₂
  rw [map_inv, ← mul_assoc, ← mul_assoc, h₁.inv_right.eq, mul_assoc _ (X.a _) (X.a _), h₂, mul_assoc, mul_assoc,
    h₁.eq]
  simp only [mul_assoc]
open Classical in
theorem w663660 {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ≠ b) (s : ι → w702044 p) (𝔴 : w351584 p m ι) (D : ℕ) (i : ι) :
    (if s i = 0 then 1 else X.a (w519805 a (v663444 b))) • X.v662648 𝔴 D i =
      X.v662648 (𝔴.flatMap fun x => [x, (x.1 a • v663444 b, (fun i => if s i = 0 then 0 else 1) * x.2)]) D i := by
  induction 𝔴 with
  | nil =>
    rw [List.flatMap_nil, w636421]
    split_ifs
    · exact one_smul _ _
    · rw [X.w217645 _ (w826190 _), w650187, w892202, Finsupp.single_eq_of_ne ha, zero_smul, add_zero]
  | cons x 𝔴 ih =>
    rw [List.flatMap_cons, List.cons_append, List.cons_append, List.nil_append, w223822, w223822, w223822, ← ih]
    by_cases hs : s i = 0
    · simp [hs, w951076]
    · simp only [hs, ite_false, Pi.mul_apply, one_mul, ← mul_smul]
      rw [X.w346696 ha hb hab, w205080, mul_assoc]
end w248723

end w357961.w560388
