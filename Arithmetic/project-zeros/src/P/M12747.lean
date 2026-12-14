module

public import P.M18949

public import P.M78526

import P.M50574

@[expose] public section

open MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w080701.w910652

open w903466 v287062

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : w322504.{0} K} {a : w696799 (w921064 p) M} {L : Type}

theorem w103506 {i j : ℕ} (h : i ≠ j) : LinearIndependent (ZMod p) ![e p i, e p j] :=
  LinearIndependent.pair_iff.2 fun s u w905690 => by
    simpa [e, h, h.symm] using And.intro (congrArg (· i) w905690) (congrArg (· j) w905690)

theorem w259617 {X Y : v287062 a} (h : v874542 X Y) (i j : ℕ) : Y.w628572 i
    (X.f j) ∧ Y.w628572 i (X.h j) := by
  have hii : w864331 p i (e p i) ≠ 0 := by simp
  refine ⟨h.w381038 (w689043 i) hii (v107074 j) ?_, h.w569088 (w689043 i) hii
      (w689043 j) ?_⟩ <;>
  · by_cases hij : i = j
    · exact Or.inr ⟨1, by rw [one_smul, hij]⟩
    · exact Or.inl (by simp [hij, Ne.symm hij])

section Block

variable [Fintype L] {t : L → ℕ ↪ ℕ} (ht : w355524 t) {δ : w921064 p →* w921064 p}
    (hδ : v976404 t Finset.univ δ)

include ht hδ

theorem w181483 (X : v287062 a) (l : L) :
    w515450 (a.comp δ) (fun d => X.F (w166090 (t l) d)) fun φ => X.H (w946462 (t l) φ) := by
  have w329244 : t l 0 ≠ t l 1 := (t l).injective.ne zero_ne_one
  have w140793 : LinearIndependent (ZMod p) ![w864331 p (t l 0), w864331 p (t l 1)] :=
    LinearIndependent.pair_iff.2 fun s u w905690 => by
      simpa [w329244, w329244.symm] using
        And.intro (LinearMap.congr_fun w905690 (e p (t l 0))) (LinearMap.congr_fun w905690 (e p (t l 1)))
  have span : ∀ {V : Type} [AddCommGroup V] [Module (ZMod p) V] (x y : V),
      Submodule.span (ZMod p) {x + y, y} = Submodule.span (ZMod p) {x, y} := fun {V} _ _ x y => by
    have m := fun {s : Set V} {z : V} (h : z ∈ s) => Submodule.subset_span (R := ZMod p) h
    apply le_antisymm <;> rw [Submodule.span_le, Set.insert_subset_iff, Set.singleton_subset_iff] <;>
      refine ⟨?_, m (by simp)⟩
    · exact Submodule.add_mem _ (m (by simp)) (m (by simp))
    · simpa using Submodule.sub_mem _ (m (Set.mem_insert (x + y) {y})) (m (by simp : y ∈ ({x + y, y} : Set _)))
  constructor
  · intro g d hd
    rw [w696799.w936682, X.w062493 _ _ (w577917 hd), (hδ g).1 l (Finset.mem_univ _)]
  · intro g φ hφ
    rw [w696799.w936682, X.w985462 _ _ (hφ.w946462 _)]
    exact congrArg X.H (hδ.w246182 ht g l φ)
  · intro c d hc
    rw [map_smul, X.w306921 _ _ hc]
  · intro c φ hc
    rw [show w946462 (t l) (c • φ) = c • w946462 (t l) φ from LinearMap.smul_comp _ _ _]
    exact X.w524043 c _ hc
  · simpa using X.w292090 (v107074 (t l 0))
  · simpa using X.w066619 (w689043 (t l 0)) (by simp)
  · simpa using X.w863753.w414083 (w103506 w329244)
  · simpa [Ne.symm w329244] using X.w863753.w959880 (w689043 (t l 1)) (v107074 (t l 0))
  · simpa using X.w863753.w318104 (w689043 _) (w689043 _) w140793
  · simpa using X.w463282 (LinearIndependent.pair_add_left_iff.mpr (w103506 w329244)) (span _ _)
  · rw [show w946462 (t l) (w864331 p 0 + w864331 p 1) = w864331 p (t l 0) + w864331 p (t l 1) by
      rw [← w404810, ← w404810]; exact LinearMap.add_comp _ _ _]
    simpa using X.w161784 (⟨fun e0 => by simpa [w329244] using LinearMap.congr_fun e0 (e p (t l 0)),
      ((w689043 (p := p) (t l 0)).2.and (w689043 (p := p) (t l 1)).2).mono
          fun n hn => by
        rw [LinearMap.add_apply, hn.1, hn.2, add_zero]⟩) (w689043 _)
            (LinearIndependent.pair_add_left_iff.mpr w140793) (span _ _)

def v108763 (X : v287062 a) (l : L) : v287062 (a.comp δ) := (w181483 ht hδ X l).w688782

theorem w352734 (X : v287062 a) (l : L) (i : ℕ) : (v108763 ht hδ X l).f i = X.f (t l i) := congrArg X.F
    (w331788 (t l) i)

theorem w140230 (X : v287062 a) (l : L) (i : ℕ) : (v108763 ht hδ X l).h i = X.h (t l i) := congrArg X.H
    (w404810 (t l) i)

theorem w543528 {X Y : v287062 a} (h : v874542 X Y) (l l' : L) : v874542 (v108763 ht hδ X l)
    (v108763 ht hδ Y l') := by
  have key : ∀ j, (v108763 ht hδ Y l').w628572 0 ((v108763 ht hδ X l).f j) ∧
      (v108763 ht hδ Y l').w628572 0 ((v108763 ht hδ X l).h j) := fun j => by
    simp only [v287062.w628572, w352734, w140230]
    exact w259617 h _ _
  exact ⟨(key 0).1, (key 0).2, (key 1).1, (key 1).2⟩

theorem w345219 [DecidableEq L] {X Y : v287062 a} (h : v874542 X Y) (l l' : L) :
    w087324 (v108763 ht hδ X l) (v108763 ht hδ Y l') = if l = l' then w087324 X Y else 0 := by
  simp only [v287062.w087324, w352734]
  split_ifs with hl
  · subst hl
    exact h.w418773 (v107074 _)
  · exact h.w414083 (w103506 fun h' => Set.disjoint_left.1 (ht hl) ⟨0, rfl⟩ ⟨0, h'.symm⟩)

end Block

section Products

variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {m : Measure ℝ} [IsFiniteMeasure m]
  (supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {f : w354910 (p := p) → X}
  (hf : ∀ γ γ', w530770 (f γ) (f γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m)

include supp hf

theorem w472167 {γ γ' w570956 : w354910} (h : ∀ μ, w570956.1 μ = γ.1 μ + γ'.1 μ) : f w570956 = f γ ⊞₂ f γ' := by
  have I := fun (γ γ' : w354910 (p := p)) => w910652.v154376 supp γ.2 γ'.2
  have g : ∀ γ₀ : w354910, ∫ μ, (w570956.1 μ * γ₀.1 μ : ℝ) ∂m =
      ∫ μ, (γ.1 μ * γ₀.1 μ : ℝ) ∂m + ∫ μ, (γ'.1 μ * γ₀.1 μ : ℝ) ∂m := fun γ₀ => by
    rw [← integral_add (I _ _) (I _ _)]; congr 1; ext μ; simp only [h]; push_cast; ring
  have c : ∀ a b : w354910 (p := p), ∫ μ, (a.1 μ * b.1 μ : ℝ) ∂m = ∫ μ, (b.1 μ * a.1 μ : ℝ) ∂m :=
    fun a b => by simp only [mul_comm]
  refine w357961.w903466.w539883.w620398 ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_left (w828581 _ _ _) two_pos.le))
  rw [w909958, ← w206583, ← w206583, ← w206583]
  simp only [hf, g, c γ w570956, c γ' w570956, c γ' γ]
  ring

omit supp [Fact p.Prime] [IsFiniteMeasure m] in
theorem w961934 {c : ℝ≥0} {γ γ' : w354910} (h : ∀ μ, γ'.1 μ = c * γ.1 μ) : f γ' = c • f γ := by
  have e1 : ∫ μ, (γ'.1 μ * γ'.1 μ : ℝ) ∂m = c ^ 2 * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]; congr 1; ext μ; simp [h]; ring
  have e2 : ∫ μ, (γ'.1 μ * γ.1 μ : ℝ) ∂m = c * ∫ μ, (γ.1 μ * γ.1 μ : ℝ) ∂m := by
    rw [← integral_const_mul]; congr 1; ext μ; simp [h]; ring
  refine w357961.w903466.w539883.w620398 (le_of_eq ?_)
  rw [w659468, hf, w889675, mul_pow, ← w206583, ← w206583, hf, hf, e1, e2]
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

private theorem w196276 (hM : M.v296260 = 1) (X₀ : v287062 a) (Y : L → v287062 a)
    (hY : ∀ i j, v874542 (Y i) (Y j)) (l : List L) (hl : l.Nodup) :
    ∃ Z : v287062 a, (∀ d, Z.F d = (l.map fun i => (Y i).F d).foldr w903466.box 0) ∧
      (∀ φ, Z.H φ = (l.map fun i => (Y i).H φ).foldr w903466.box 0) ∧
      (∀ V : v287062 a, (∀ i ∈ l, v874542 (Y i) V) → v874542 Z V ∧ w087324 Z V =
          (l.map fun i => w087324 (Y i) V).sum) ∧
      ((∀ i ∈ l, ∀ j ∈ l, i ≠ j → w087324 (Y i) (Y j) = 0) → (∀ i ∈ l, (Y i).w775541) →
          Z.w775541) := by
  induction l with
  | nil =>
    refine ⟨0 • X₀, fun d => by simp, fun φ => by simp, fun V _ => ⟨?_, ?_⟩, fun _ _ =>
        v287062.w997489 hM X₀⟩
    · have h0 := (v287062.w863753 V).smul 0 1
      rw [v287062.v660773] at h0
      simpa [v287062.v874542, v287062.w628572] using h0
    · simp [v287062.w087324]
  | cons i l ih =>
    obtain ⟨Z, hF, hH, hC, hU⟩ := ih (List.nodup_cons.1 hl).2
    have w222497 := hC (Y i) fun j _ => hY j i
    have hs := v287062.w467018 w222497.1.symm
    refine ⟨(Y i).box Z w222497.1.symm, fun d => by simp [hF], fun φ => by simp [hH], fun V hV => ?_,
        fun w118788 w916552 => ?_⟩
    · have w259312 := hC V fun j hj => hV j (List.mem_cons_of_mem _ hj)
      refine ⟨hs.v670676 (hV i List.mem_cons_self) w259312.1, ?_⟩
      rw [hs.w087324 (hV i List.mem_cons_self) w259312.1, w259312.2, List.map_cons, List.sum_cons]
    · refine v287062.w775541.v078602 hM hs ?_ (w916552 i List.mem_cons_self)
        (hU (fun j hj k hk => w118788 j (List.mem_cons_of_mem _ hj) k (List.mem_cons_of_mem _ hk))
          fun j hj => w916552 j (List.mem_cons_of_mem _ hj))
      have w579418 : w087324 Z (Y i) = 0 := by
        rw [w222497.2]
        refine List.sum_eq_zero fun x hx => ?_
        obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hx
        exact w118788 j (List.mem_cons_of_mem _ hj) i List.mem_cons_self fun h =>
            (List.nodup_cons.1 hl).1 (h ▸ hj)
      rw [v287062.w087324, w044525]
      exact w579418

theorem v378646 [Fintype L] (hM : M.v296260 = 1) (X₀ : v287062 a) (Y : L → v287062 a)
    (hc : ∀ i j, v874542 (Y i) (Y j)) : ∃ Z : v287062 a,
        (∀ d, Z.F d = w381257 Finset.univ fun i => (Y i).F d) ∧
      (∀ φ, Z.H φ = w381257 Finset.univ fun i => (Y i).H φ) ∧
      (∀ V, (∀ i, v874542 (Y i) V) → v874542 Z V ∧ w087324 Z V = ∑ i, w087324 (Y i) V) ∧
      ((∀ i j, i ≠ j → w087324 (Y i) (Y j) = 0) → (∀ i, (Y i).w775541) → Z.w775541) := by
  classical
  obtain ⟨Z, hF, hH, hC, hU⟩ := w196276 hM X₀ Y hc Finset.univ.toList
      (Finset.nodup_toList _)
  refine ⟨Z, hF, hH, fun V hV => ?_, fun w118788 w916552 => hU (fun i _ j _ hij => w118788 i j hij)
      fun i _ => w916552 i⟩
  obtain ⟨h1, h2⟩ := hC V fun i _ => hV i
  exact ⟨h1, h2.trans (Finset.sum_map_toList _ _)⟩

end w357961.w080701.w910652
