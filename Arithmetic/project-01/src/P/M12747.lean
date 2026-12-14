module

public import P.M18949
public import P.M78526

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w910652
open w903466 v287062
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M} {L : Type}

theorem w103506 {i j : ℕ} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s t hst =>
    ⟨by simpa [h] using congrArg (w864331 p i) hst, by simpa [h.symm] using congrArg (w864331 p j) hst⟩

theorem w259617 {X Y : v287062 a} (h : v874542 X Y) (i j : ℕ) : Y.w628572 i (X.f j) ∧ Y.w628572 i (X.h j) := by
  rcases eq_or_ne i j with rfl | ne
  · exact ⟨h.w381038 (w689043 i) (by simp) (v107074 i) (.inr ⟨1, (one_smul _ _).symm⟩),
      h.w569088 (w689043 i) (by simp) (w689043 i) (.inr ⟨1, (one_smul _ _).symm⟩)⟩
  · exact ⟨h.w381038 (w689043 i) (by simp) (v107074 j) (.inl (by simp [ne])),
      h.w569088 (w689043 i) (by simp) (w689043 j) (.inl (by simp [ne.symm]))⟩

section Block
variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : w355524 t) {δ : w921064 p →* w921064 p} (hδ : v976404 t Finset.univ δ)
include ht hδ
theorem w181483 (X : v287062 a) (l : L) :
    w515450 (a.comp δ) (fun d => X.F (w166090 (t l) d)) fun φ => X.H (w946462 (t l) φ) :=
  { w759493 X (t l) with
    w062493 g d hd := by rw [w696799.w936682, X.w062493 _ _ (w577917 hd), (hδ g).1 l (Finset.mem_univ l)]
    w985462 g φ hφ := (X.w985462 _ _ (hφ.w946462 _)).trans (congrArg X.H (hδ.w246182 ht g l φ)) }
def v108763 (X : v287062 a) (l : L) : v287062 (a.comp δ) := (w181483 ht hδ X l).w688782
theorem w352734 (X : v287062 a) (l : L) (i : ℕ) : (v108763 ht hδ X l).f i = X.f (t l i) := w832055 X (t l) i
theorem w140230 (X : v287062 a) (l : L) (i : ℕ) : (v108763 ht hδ X l).h i = X.h (t l i) := w121323 X (t l) i
theorem w543528 {X Y : v287062 a} (h : v874542 X Y) (l l' : L) : v874542 (v108763 ht hδ X l) (v108763 ht hδ Y l') := by
  simp only [v874542, w628572, w352734, w140230]
  exact ⟨(w259617 h _ _).1, (w259617 h _ _).2, (w259617 h _ _).1, (w259617 h _ _).2⟩
theorem w345219 [DecidableEq L] {X Y : v287062 a} (h : v874542 X Y) (l l' : L) :
    w087324 (v108763 ht hδ X l) (v108763 ht hδ Y l') = if l = l' then w087324 X Y else 0 := by
  rw [w087324, w352734, w352734]
  split_ifs with e
  · exact e ▸ h.w418773 (v107074 _)
  · exact h.w414083 (w103506 fun e' => Set.disjoint_left.1 (ht e) ⟨0, rfl⟩ ⟨0, e'.symm⟩)
end Block

section Products
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : w354910 (p := p) → X}
  (hf : ∀ γ γ', w530770 (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
include supp hf
theorem w472167 {γ γ' w570956 : w354910} (h : ∀ μ, w570956.1 μ = γ.1 μ + γ'.1 μ) : f w570956 = f γ ⊞₂ f γ' := by
  have add : ∀ η, w530770 (f η) (f w570956) = w530770 (f η) (f γ) + w530770 (f η) (f γ') := fun η => by
    rw [hf, hf, hf, ← integral_add (v154376 supp η.2 γ.2) (v154376 supp η.2 γ'.2)]
    simp only [h, NNReal.coe_add, mul_add]
  have sq : w225675 (f γ ⊞₂ f γ') ^ 2 = w225675 (f w570956) ^ 2 := by
    rw [w909958, ← w206583, ← w206583, ← w206583, add, w044525 (f w570956), w044525 (f w570956), add, add,
      w044525 (f γ') (f γ)]
    ring
  exact w966426 ((sq_le_sq₀ (w603083 _) (w603083 _)).1 sq.ge) (by rw [sq, ← w206583, add])
omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem w961934 {c : ℝ≥0} {γ γ' : w354910} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have mul : ∀ η, w530770 (f η) (f γ') = c * w530770 (f η) (f γ) := fun η => by
    rw [hf, hf, ← integral_const_mul]
    simp only [h, NNReal.coe_mul, mul_left_comm]
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [v758105, ← w206583, ← w206583, w335579, w659468, mul, w044525 (f γ'), mul]
  ring
end Products

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
def w887435 (P : w354910 (p := p) → v287062 a) (m : Measure ℝ) [fin : IsFiniteMeasure m]
    (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (hc : ∀ γ γ', v874542 (P γ) (P γ'))
    (hip : ∀ γ γ', w087324 (P γ) (P γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)
    (w368210 : ∀ (I : Set ℝ) (γ : w354910), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) → (P γ).w775541) :
    w882689 (P (.const 1)) :=
  have w808304 := fun γ γ' => ((hc γ γ').w317515 (w689043 0)).trans (hip γ γ')
  { m := m, fin := fin, supp := supp, w740982 := P, w360990 := hip, one := ⟨rfl, rfl⟩, w190132 := w368210
    add γ γ' _ h := ⟨hc γ γ', w472167 supp hip h, w472167 supp w808304 h⟩
    smul _ _ _ h := ⟨w961934 hip h, w961934 w808304 h⟩ }

variable [IsAlgClosed K]
private theorem w196276 (hM : M.v296260 = 1) (X₀ : v287062 a) (Y : L → v287062 a) (hc : ∀ i j, v874542 (Y i) (Y j))
    {s : List L} (hs : s.Nodup) : ∃ Z : v287062 a, (∀ d, Z.F d = (s.map fun i => (Y i).F d).foldr (· ⊞₂ ·) 0) ∧
      (∀ φ, Z.H φ = (s.map fun i => (Y i).H φ).foldr (· ⊞₂ ·) 0) ∧
      (∀ V, (∀ i, v874542 (Y i) V) → v874542 Z V ∧ w087324 Z V = (s.map fun i => w087324 (Y i) V).sum) ∧
      ((∀ i j, i ≠ j → w087324 (Y i) (Y j) = 0) → (∀ i, (Y i).w775541) → Z.w775541) := by
  induction s with
  | nil =>
    refine ⟨(0 : ℝ≥0) • X₀, by simp, by simp, fun V _ => ⟨?_, by simp [w087324, v287062.f]⟩, fun _ _ => w997489 hM X₀⟩
    have : V.w628572 0 0 := (V.w224517.w584887 0).2 (by simp)
    simp only [v874542, w532822, w093968, w903466.v720974, this, and_self]
  | cons i s ih =>
    obtain ⟨hi, hs⟩ := List.nodup_cons.1 hs
    obtain ⟨Z, hF, hH, hV, hU⟩ := ih hs
    obtain ⟨w519884, w557633⟩ := hV (Y i) fun j => hc j i
    have sum := w467018 w519884.symm
    refine ⟨(Y i).box Z w519884.symm, fun d => congrArg ((Y i).F d ⊞₂ ·) (hF d), fun φ => congrArg ((Y i).H φ ⊞₂ ·) (hH φ),
      fun V h => ⟨sum.v670676 (h i) (hV V h).1, ?_⟩, fun w775305 w368210 => w775541.v078602 hM sum ?_ (w368210 i) (hU w775305 w368210)⟩
    · rw [sum.w087324 (h i) (hV V h).1, (hV V h).2, List.map_cons, List.sum_cons]
    · rw [w087324, w044525]
      refine w557633.trans (List.sum_eq_zero fun x hx => ?_)
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
      exact w775305 j i fun e => hi (e ▸ hj)

theorem v378646 [Fintype L] (hM : M.v296260 = 1) (X₀ : v287062 a) (Y : L → v287062 a)
    (hc : ∀ i j, v874542 (Y i) (Y j)) : ∃ Z : v287062 a, (∀ d, Z.F d = w381257 Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = w381257 Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, v874542 (Y i) V) → v874542 Z V ∧ w087324 Z V = ∑ i, w087324 (Y i) V) ∧
      ((∀ i j, i ≠ j → w087324 (Y i) (Y j) = 0) → (∀ i, (Y i).w775541) → Z.w775541) := by
  simpa only [Finset.sum_map_toList, w381257] using w196276 hM X₀ Y hc (Finset.nodup_toList Finset.univ)

end w357961.w080701.w910652
