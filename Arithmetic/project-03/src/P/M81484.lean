module

public import P.M56694

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w808979
open w903466 v767560 v287062 w856741
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : w322504.{0} K} {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}

theorem w810109 {d : v954643 p} {φ : w042895 p} (hφ : w736061 p φ) (hd : φ d ≠ 0) :
    ∃ g : w921064 p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ w246182 g (w864331 p 0) = φ := by
  obtain ⟨g, hg⟩ := w921064.w911203 ![(φ d)⁻¹ • d] ![φ] (by simpa using hφ) (by simp [hd])
  exact ⟨g, hg 0⟩

theorem w240713 (Y : v287062 a) {𝒦 : Set M.F} (hc : IsClosed 𝒦) (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦)
    (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ) (h : ∀ l > n, ∀ s, a.w392085 (w825630 p 1 l) (Y.w803705 s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  have lim : ∀ s z, Tendsto (w901257 fun l => a.w392085 (w825630 p 1 (l + n + 1)) (Y.w803705 s)) atTop
      (𝓝 ((1 / 2 : ℝ≥0) • z)) → z ∈ 𝒦 := fun s z hz => by
    have w755921 := hc.mem_of_tendsto hz (.of_forall fun k =>
      w134811 (w051577 hs hb) k fun l _ => h _ (by omega) s)
    simpa [← mul_smul] using hs 2 _ w755921
  exact ⟨lim _ _ (Y.w674700 n).1, lim _ _ (Y.w674700 n).2⟩

theorem w420023 (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ w530770 z u}, c • z ∈ {z | 0 ≤ w530770 z u} := fun z hz => by
  rw [Set.mem_ofPred_eq, w126598]
  exact mul_nonneg c.2 hz
theorem w775586 (u : M.F) : ∀ z ∈ {z | 0 ≤ w530770 z u}, ∀ w ∈ {z | 0 ≤ w530770 z u}, z ⊞₂ w ∈ {z | 0 ≤ w530770 z u} :=
  fun _ hz _ hw => w701848 (w400106 u).2 (w420023 u) hz hw

theorem w069370 (X : v287062 a) (g : w921064 p) {u : M.F}
    (h : ∀ s t, s ≠ t → w530770 u (X.F (g.1 (w924615 s))) + w530770 u (X.H (w246182 g (w953457 t))) = 0) (s) :
    w530770 u (a.w392085 g (X.w803705 s)) = 0 := by
  have pair : ∀ s t, s ≠ t → w530770 u (a.w392085 g (X.w803705 s)) + w530770 u (a.w392085 g (X.w803705 t)) = 0 := fun s t hst => by
    refine le_antisymm (w560912.w880964.w572674 ((w253856 _ _).2 (X.w447189 hst)) u) ?_
    rw [w890334, w890334, w659468, w659468, ← mul_add]
    refine mul_nonneg (NNReal.coe_nonneg _) ?_
    linarith [h s t hst, h t s hst.symm, w828581 u (X.F (g.1 (w924615 s))) (X.H (w246182 g (w953457 s))),
      w828581 u (X.F (g.1 (w924615 t))) (X.H (w246182 g (w953457 t)))]
  obtain ⟨t, v, h₁, h₂, h₃⟩ := w329652 s
  linarith [pair _ _ h₁, pair _ _ h₂, pair _ _ h₃]

theorem w084357 (g : w921064 p) {n : ℕ} (hn : ∀ i < n, w246182 g (w864331 p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, w246182 (g * w825630 p 1 l) (w953457 s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (w921064.w343512 g)
  refine ⟨N + n, fun l hl s i hi => ?_⟩
  have mul : ∀ j, w246182 (g * w825630 p 1 l) (w864331 p j) = w246182 g (w864331 p (Equiv.swap 1 l j)) := fun j => by
    rw [← w659192 _ (w285459 1 l)]
    rfl
  have h₀ : w246182 (g * w825630 p 1 l) (w864331 p 0) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega), hn i hi]
  have h₁ : w246182 (g * w825630 p 1 l) (w864331 p 1) (e p i) = 0 := by
    rw [mul, Equiv.swap_apply_left, hN l (by omega), w049190, ite_eq_right (by omega)]
  rcases s with _ | s
  · exact h₀
  · change s • w246182 (g * w825630 p 1 l) (w864331 p 0) (e p i) - w246182 (g * w825630 p 1 l) (w864331 p 1) (e p i) = 0
    rw [h₀, h₁, _root_.smul_zero, sub_zero]

section Descent
variable (i : w024512 a b)
theorem w221301 : Function.Injective i.w392085 := (w673103 _ _).injective
theorem w323264 {z : N.F} (h : z ∈ Set.range i.w392085) (g : w921064 p) : b.w392085 g z ∈ Set.range i.w392085 := by
  obtain ⟨x, rfl⟩ := h
  exact ⟨_, i.w861383 g x⟩
theorem v749095 : IsClosed (Set.range i.w392085) := (w673103 _ _).isClosedEmbedding.isClosed_range
theorem w258335 (c : ℝ≥0) : ∀ z ∈ Set.range i.w392085, c • z ∈ Set.range i.w392085 := by
  rintro _ ⟨x, rfl⟩
  exact ⟨_, w919229 _ _ c x⟩
theorem w585364 : ∀ z ∈ Set.range i.w392085, ∀ w ∈ Set.range i.w392085, z ⊞₂ w ∈ Set.range i.w392085 := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  exact ⟨_, w127528 _ _ x y⟩
variable {Y : v287062 b} (hf : Y.f 0 ∈ Set.range i.w392085) (hh : Y.h 0 ∈ Set.range i.w392085)
include hf in
theorem w560416 {v : v954643 p} (w573381 : v ≠ 0) : Y.F v ∈ Set.range i.w392085 := by
  obtain ⟨j, hj⟩ := Finsupp.ne_iff.1 w573381
  obtain ⟨g, hg, -⟩ := w810109 (d := v) (w689043 j) hj
  rw [← Y.w306921 _ v (inv_ne_zero hj), show (v j)⁻¹ • v = g.1 (e p 0) from hg.symm, ← Y.w062493 g _ (v107074 0)]
  exact w323264 i hf g
include hh in
theorem w339176 {φ : w042895 p} (hφ : w736061 p φ) : Y.H φ ∈ Set.range i.w392085 := by
  obtain ⟨v, w573381⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := w810109 (d := v) hφ w573381
  rw [← hg, ← Y.w985462 g _ (w689043 0)]
  exact w323264 i hh g
include hf hh in
theorem w673107 :
    w515450 a (fun v => Function.invFun i.w392085 (Y.F v)) fun φ => Function.invFun i.w392085 (Y.H φ) := by
  have F : ∀ {v}, v ≠ 0 → i.w392085 (Function.invFun i.w392085 (Y.F v)) = Y.F v := fun w573381 =>
    Function.invFun_eq (w560416 i hf w573381)
  have H : ∀ {φ}, w736061 p φ → i.w392085 (Function.invFun i.w392085 (Y.H φ)) = Y.H φ := fun hφ =>
    Function.invFun_eq (w339176 i hh hφ)
  have w360990 : ∀ x y, w530770 x y = w530770 (i.w392085 x) (i.w392085 y) := fun x y => (w314965 _ _ x y).symm
  have box : ∀ x y, i.w392085 (x ⊞₂ y) = i.w392085 x ⊞₂ i.w392085 y := w127528 _ _
  have F₀ := F (v107074 0)
  have F₁ := F (v107074 1)
  have H₀ := H (w689043 0)
  have H₁ := H (w689043 1)
  have F₀₁ : e p 0 + e p 1 ≠ 0 := w609196 (p := p) ▸ w888454 _
  have w094336 : w736061 p (w864331 p 0 + w864331 p 1) := by simpa [w310011] using w883922 F₀₁
  refine ⟨fun g d hd => w221301 i ?_, fun g φ hφ => w221301 i ?_, fun c d hc => by rw [Y.w306921 c d hc],
    fun c φ hc => by rw [Y.w524043 c φ hc], ?_, ?_, ?_, ?_, ?_, w221301 i ?_, w221301 i ?_⟩
  · rw [i.w861383, F hd, F (g.1.map_ne_zero_iff.2 hd), Y.w062493 g d hd]
  · rw [i.w861383, H hφ, H (hφ.w246182 g), Y.w985462 g φ hφ]
  · exact (w028751 _ (i.w553964 Unit) _).symm.trans (F₀.symm ▸ Y.mean :)
  · exact (w253856 _ (i.w553964 Unit)).1 (F₀.symm ▸ H₀.symm ▸ Y.w224517 :)
  · rw [w360990, F₀, F₁, Y.w365569]
  · rw [w360990, F₀, H₁, Y.w748445]
  · rw [w360990, H₀, H₁, Y.w332361]
  · rw [box, box, F F₀₁, F₀, F₁, Y.w357752]
  · rw [box, box, H w094336, H₀, H₁, Y.w958428]
end Descent
theorem w770977 (i : w024512 a b) {Y : v287062 b} (h : ∀ s, Y.w803705 s ∈ Set.range i.w392085) :
    ∃ Z : v287062 a, (Z.w386463 i).Eqv Y := by
  obtain ⟨hf, hh⟩ := w240713 Y (v749095 i) (w258335 i) (w585364 i) 0
    fun l _ s => w323264 i (h s) _
  exact ⟨(w673107 i hf hh).w688782, Function.invFun_eq hf, Function.invFun_eq hh⟩

end w357961.w080701.w808979
