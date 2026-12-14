module

public import P.M56694

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w808979
open w903466 v767560 v287062 w856741
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : w322504.{0} K} {a : w696799 (w921064 p) M}
  {b : w696799 (w921064 p) N}
theorem w810109 {d : v954643 p} {φ : w042895 p} (hφ : w736061 p φ) (hd : φ d ≠ 0) :
    ∃ g : w921064 p, g.1 (e p 0) = (φ d)⁻¹ • d ∧ w246182 g (w864331 p 0) = φ := by
  obtain ⟨g, hg⟩ := w921064.w911203 (n := 1) (fun _ => (φ d)⁻¹ • d) (fun _ => φ) (fun _ => hφ)
    fun i j => by simp [Subsingleton.elim i j, inv_mul_cancel₀ hd]
  exact ⟨g, hg 0⟩
theorem w240713 (Y : v287062 a) {𝒦 : Set M.F} (hc : IsClosed 𝒦)
    (hs : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, c • x ∈ 𝒦) (hb : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, x ⊞₂ y ∈ 𝒦) (n : ℕ)
    (h : ∀ l > n, ∀ s, a.w392085 (w825630 p 1 l) (Y.w803705 s) ∈ 𝒦) :
    Y.f 0 ∈ 𝒦 ∧ Y.h 0 ∈ 𝒦 := by
  obtain ⟨t₀, t₁⟩ := w674700 Y n
  have m : ∀ s k, w502595 (fun l => a.w392085 (w825630 p 1 (l + n + 1)) (Y.w803705 s)) k ∈ 𝒦 := fun s k => by
    induction k with
    | zero => simpa [w502595] using hs 0 _ (h (n + 1) (by omega) s)
    | succ k ih => exact hb _ ih _ (h _ (by omega) s)
  have w755921 : ∀ y : M.F, (1 / 2 : ℝ≥0) • y ∈ 𝒦 → y ∈ 𝒦 := fun y hy => by
    simpa [_root_.smul_smul] using hs 2 _ hy
  refine ⟨w755921 _ (hc.mem_of_tendsto t₀ ?_), w755921 _ (hc.mem_of_tendsto t₁ ?_)⟩ <;>
    exact .of_forall fun k => by rw [w629692]; exact hs _ _ (m _ _)
theorem w420023 (u : M.F) (c : ℝ≥0) : ∀ z ∈ {z | 0 ≤ w530770 z u}, c • z ∈ {z | 0 ≤ w530770 z u} :=
  fun z hz => by rw [Set.mem_setOf_eq, w126598]; exact mul_nonneg c.coe_nonneg hz
theorem w775586 (u : M.F) :
    ∀ z ∈ {z | 0 ≤ w530770 z u}, ∀ w ∈ {z | 0 ≤ w530770 z u}, z ⊞₂ w ∈ {z | 0 ≤ w530770 z u} :=
  fun z hz w hw => (add_nonneg hz hw).trans (by simpa only [w044525 u] using w828581 u z w)
theorem w069370 (X : v287062 a) (g : w921064 p) {u : M.F}
    (h : ∀ s t, s ≠ t → w530770 u (X.F (g.1 (w924615 s))) + w530770 u (X.H (w246182 g (w953457 t))) = 0) (s) :
    w530770 u (a.w392085 g (X.w803705 s)) = 0 := by
  have pair : ∀ s t, s ≠ t → w530770 u (a.w392085 g (X.w803705 s)) + w530770 u (a.w392085 g (X.w803705 t)) = 0 :=
    fun s t hst => by
    refine le_antisymm (w677269 (by rw [← w939713, X.w447189 hst]; exact w608777 _ _) u) ?_
    rw [w890334, w890334, w659468, w659468]
    push_cast
    linarith [h s t hst, h t s hst.symm, w828581 u (X.F (g.1 (w924615 s))) (X.H (w246182 g (w953457 s))),
      w828581 u (X.F (g.1 (w924615 t))) (X.H (w246182 g (w953457 t)))]
  obtain ⟨t, w, h₁, h₂, h₃⟩ := w329652 s
  linarith [pair s t h₁, pair s w h₂, pair t w h₃]
theorem w084357 (g : w921064 p) {n : ℕ} (hn : ∀ i < n, w246182 g (w864331 p 0) (e p i) = 0) :
    ∃ N, ∀ l > N, ∀ s, ∀ i < n, w246182 (g * w825630 p 1 l) (w953457 s) (e p i) = 0 := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((w921064.w343512 g).and (eventually_gt_atTop n))
  refine ⟨N, fun l hl s i hi => ?_⟩
  obtain ⟨hg, hln⟩ := hN l hl.le
  have c₀ : w246182 g (w246182 (w825630 p 1 l) (w864331 p 0)) (e p i) = 0 := by
    rw [w825630, w659192, Equiv.swap_apply_of_ne_of_ne zero_ne_one (by omega)]
    exact hn i hi
  have c₁ : w246182 g (w246182 (w825630 p 1 l) (w864331 p 1)) (e p i) = 0 := by
    rw [w825630, w659192, Equiv.swap_apply_left, hg, w049190]
    exact ite_eq_right_iff.2 fun h => absurd h (by omega)
  change w246182 g (w246182 (w825630 p 1 l) (w953457 s)) (e p i) = 0
  induction s using OnePoint.rec with
  | infty => exact c₀
  | coe c =>
    simp only [w953457, w246182, LinearMap.sub_comp, LinearMap.smul_comp, LinearMap.sub_apply,
      LinearMap.smul_apply] at c₀ c₁ ⊢
    rw [c₀, c₁, _root_.smul_zero, sub_zero]
section Descent
variable (i : w024512 a b)
theorem w221301 : Function.Injective i.w392085 := (w673103 _ _).injective
theorem w323264 {z : N.F} (h : z ∈ Set.range i.w392085) (g : w921064 p) :
    b.w392085 g z ∈ Set.range i.w392085 := by
  obtain ⟨x, rfl⟩ := h; exact ⟨a.w392085 g x, i.w861383 g x⟩
theorem v749095 : IsClosed (Set.range i.w392085) :=
  (w673103 _ _).isClosedEmbedding.isClosed_range
theorem w258335 (c : ℝ≥0) : ∀ z ∈ Set.range i.w392085, c • z ∈ Set.range i.w392085 := by
  rintro _ ⟨x, rfl⟩; exact ⟨c • x, w919229 _ _ c x⟩
theorem w585364 : ∀ z ∈ Set.range i.w392085, ∀ w ∈ Set.range i.w392085, z ⊞₂ w ∈ Set.range i.w392085 := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨x ⊞₂ y, w127528 _ _ x y⟩
variable {Y : v287062 b} (hf : Y.f 0 ∈ Set.range i.w392085) (hh : Y.h 0 ∈ Set.range i.w392085)
include hf in
theorem w560416 {v : v954643 p} (w573381 : v ≠ 0) : Y.F v ∈ Set.range i.w392085 := by
  obtain ⟨j, hj : w864331 p j v ≠ 0⟩ := Finsupp.ne_iff.1 w573381
  obtain ⟨g, hg, -⟩ := w810109 (w689043 j) hj
  have := w323264 i hf g
  rwa [Y.w062493 g _ (v107074 0), hg, Y.w306921 _ _ (inv_ne_zero hj)] at this
include hh in
theorem w339176 {φ : w042895 p} (hφ : w736061 p φ) : Y.H φ ∈ Set.range i.w392085 := by
  obtain ⟨v, w573381⟩ := DFunLike.ne_iff.1 hφ.1
  obtain ⟨g, -, hg⟩ := w810109 hφ (d := v) w573381
  have := w323264 i hh g
  rw [Y.w985462 g _ (w689043 0)] at this
  exact hg ▸ this
include hf hh in
theorem w673107 :
    w515450 a (fun v => Function.invFun i.w392085 (Y.F v)) fun φ => Function.invFun i.w392085 (Y.H φ) := by
  have F' : ∀ {v}, v ≠ 0 → i.w392085 (Function.invFun i.w392085 (Y.F v)) = Y.F v :=
    fun w573381 => Function.invFun_eq (w560416 i hf w573381)
  have H' : ∀ {φ}, w736061 p φ → i.w392085 (Function.invFun i.w392085 (Y.H φ)) = Y.H φ :=
    fun hφ => Function.invFun_eq (w339176 i hh hφ)
  have w800637 : ∀ x y, w530770 (i.w392085 x) (i.w392085 y) = w530770 x y := w314965 _ _
  have w839895 : ∀ x y, i.w392085 (x ⊞₂ y) = i.w392085 x ⊞₂ i.w392085 y := w127528 _ _
  have mean' : ∀ x, (i.w392085 x).v463997 = x.v463997 := w028751 _ _
  have w066619 : ∀ {x y}, w560912.w880964 (i.w392085 x) (i.w392085 y) → w560912.w880964 x y := (w253856 _ _).1
  have e₂ : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (w864331 p 0) h
  have s₂ : w736061 p (w864331 p 0 + w864331 p 1) := by
    rw [← w836425, ← w836425, ← w310011]; exact w883922 e₂
  refine
    { w062493 := fun g v w573381 => w221301 i (by
        rw [i.w861383, F' w573381, F' (g.1.map_ne_zero_iff.2 w573381), Y.w062493 g v w573381])
      w985462 := fun g φ hφ => w221301 i (by rw [i.w861383, H' hφ, H' (hφ.w246182 g), Y.w985462 g φ hφ])
      w306921 := fun c v hc => by simp only [Y.w306921 c v hc]
      w524043 := fun c φ hc => by simp only [Y.w524043 c φ hc]
      mean := (mean' _).symm.trans ?_
      w224517 := w066619 ?_
      w365569 := (w800637 _ _).symm.trans ?_
      w748445 := (w800637 _ _).symm.trans ?_
      w332361 := (w800637 _ _).symm.trans ?_
      w357752 := w221301 i ?_
      w958428 := w221301 i ?_ }
  all_goals simp only [w839895, F' (v107074 0), F' (v107074 1), F' e₂, H' (w689043 0),
    H' (w689043 1), H' s₂, Y.mean, Y.w224517, Y.w365569, Y.w748445, Y.w332361, Y.w357752, Y.w958428]
end Descent
theorem w770977 (i : w024512 a b) {Y : v287062 b} (h : ∀ s, Y.w803705 s ∈ Set.range i.w392085) :
    ∃ Z : v287062 a, (Z.w386463 i).Eqv Y := by
  obtain ⟨hf, hh⟩ := w240713 Y (v749095 i) (w258335 i) (w585364 i) 0
    fun _ _ s => w323264 i (h s) _
  exact ⟨(w673107 i hf hh).w688782, ⟨Function.invFun_eq hf, Function.invFun_eq hh⟩⟩
end w357961.w080701.w808979
