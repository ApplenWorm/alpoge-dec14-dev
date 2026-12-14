module

public import P.M13756

public import P.M99325

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w080701.w714229

open w903466 v767560

variable {p : ℕ} [Fact p.Prime] {M : w322504.{0} (w702044 p)}

section w897473

variable (N : Finset (OnePoint (ZMod p))) {z z' : OnePoint (ZMod p) → M.F} (s : OnePoint (ZMod p))

@[simp] theorem w737623 (v : OnePoint (ZMod p)) :
    Function.invFun (v343061 (K := w702044 p) p) (v343061 p v) = v :=
  Function.leftInverse_invFun (v343061 (K := w702044 p) p).injective v

theorem w996528 (h : ∀ v ∈ N, z v = z' v) : v812354 p N z s = v812354 p N z' s := by
  unfold v812354
  refine w771558 p _ _ _ _ fun v w573381 => ?_
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 w573381
  simpa only [w737623] using h u hu

theorem w928192 : dist (v812354 p N z s) (v812354 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) := by
  unfold v812354; refine (w228926 p _ _ _ _).trans_eq ?_; simp only [Finset.sum_map, w737623]

theorem w971349 : v812354 p N (fun _ => (0 : M.F)) s = 0 := by unfold v812354; exact w686456 p _ _

theorem w697910 (s') : w225675 (v812354 p N z s) = w225675 (v812354 p N z s') := by unfold v812354; exact w862496 p _ _ _ _

variable {n n' : M.F} (hn : w560912.w880964 n n') (hk : ∀ v ∈ N, w478944 n n' (z v))

include hn hk

theorem w941638 : w478944 n n' (v812354 p N z s) := by
  refine (hn.w584887 _).1 (w275538 p _ _ _ hn fun v w573381 => ?_)
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 w573381
  rw [w737623]; exact (hn.w584887 _).2 (hk u hu)

theorem w201735 (c : ℝ≥0) :
    v812354 p N (fun v => z v ⊞₂ c • n) s = v812354 p N z s ⊞₂ (N.card * c) • n := by
  unfold v812354
  rw [w406516 p _ _ _ hn (fun v w573381 => ?_) (fun _ => c), Finset.sum_const, Finset.card_map,
    nsmul_eq_mul]
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.1 w573381
  rw [w737623]; exact (hn.w584887 _).2 (hk u hu)

end w897473

section w850933

variable {s t : OnePoint (ZMod p)}

theorem w281005 (s : OnePoint (ZMod p)) : w953457 s (w924615 s) = 0 := by
  cases s <;> simp [w953457, w924615, w049190]

theorem w214073 (h : s ≠ t) : w953457 s (w924615 t) ≠ 0 := by
  cases s <;> cases t <;> simp_all [w953457, w924615, w049190, sub_eq_zero, eq_comm]

theorem w985597 (h : s ≠ t) : LinearIndependent (ZMod p) ![w924615 s, w924615 t] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ⟨?_, ?_⟩
  · simpa [w281005, w214073 h.symm] using congrArg (w953457 t) hab
  · simpa [w281005, w214073 h] using congrArg (w953457 s) hab

theorem w957386 (h : s ≠ t) : LinearIndependent (ZMod p) ![w953457 s, w953457 t] := by
  refine LinearIndependent.pair_iff.2 fun a b hab => ⟨?_, ?_⟩
  · simpa [w281005, w214073 h] using LinearMap.congr_fun hab (w924615 t)
  · simpa [w281005, w214073 h.symm] using LinearMap.congr_fun hab (w924615 s)

end w850933

private theorem w579243 {n n' y : M.F} (hn : w560912.w880964 n n') (h1 : 0 ≤ w530770 y n)
    (h2 : 0 ≤ w530770 y n') : w478944 n n' y := by
  have := hn.w572674 y; unfold w478944; linarith

variable (B : w052702 p M)

abbrev v957874 (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (w924615 s)

abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (w953457 s)

def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)

def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (w864331 p 0) ⊞₂ B.H γ (w864331 p 1)

def w803705 (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (v957874 B γ s ⊞₂ hyp B γ s)

abbrev w530496 (x : B.M₀.F) : M.F := w322504.w842033 B.φ (B.w553964 Unit) x

private theorem w055133 (x y : B.M₀.F) : w530496 B (x ⊞₂ y) = w530496 B x ⊞₂ w530496 B y :=
  w322504.w127528 _ _ x y

private theorem w850208 (t : ℝ≥0) (x : B.M₀.F) : w530496 B (t • x) = t • w530496 B x :=
  w322504.w919229 _ _ t x

include B in
theorem w136977 : M.v296260 = 1 := w052702.w948958 B

variable {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ') {s t : OnePoint (ZMod p)}

include hγ

theorem w753883 (d) : B.F γ d = w530496 B ((B.B.w740982 ⟨γ, hγ⟩).F d) := by
  unfold w052702.F; exact dite_eq_left hγ

theorem w634693 (φ) : B.H γ φ = w530496 B ((B.B.w740982 ⟨γ, hγ⟩).H φ) := by
  unfold w052702.H; exact dite_eq_left hγ

theorem w475575 : V B γ = w530496 B (B.B.w740982 ⟨γ, hγ⟩).V := by
  rw [V, w753883 B hγ, w753883 B hγ, ← w055133]; rfl

theorem w352895 : V' B γ = w530496 B (B.B.w740982 ⟨γ, hγ⟩).V' := by
  rw [V', w634693 B hγ, w634693 B hγ, ← w055133]; rfl

theorem w170891 (s) : w803705 B γ s = w530496 B ((B.B.w740982 ⟨γ, hγ⟩).w803705 s) := by
  rw [w803705, v287062.w803705, w850208, w055133, ← w753883 B hγ, ← w634693 B hγ]

theorem w816516 : w560912.w880964 (V B γ) (V' B γ) := by
  rw [w475575 B hγ, w352895 B hγ]; exact w322504.w253856 _ _ (v287062.w816516 _)

theorem w297946 (h : s ≠ t) : w560912.w880964 (w803705 B γ s) (w803705 B γ t) := by
  rw [w170891 B hγ, w170891 B hγ]; exact w322504.w253856 _ _ (v287062.w447189 _ h)

theorem w354287 (s) : w803705 B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = v957874 B γ s ∧
    w803705 B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  rw [w170891 B hγ, w475575 B hγ, w352895 B hγ, v957874, hyp, w753883 B hγ, w634693 B hγ, ← w850208, ← w055133,
    ← w850208, ← w055133, (v287062.w354287 _ s).1, (v287062.w354287 _ s).2]
  exact ⟨rfl, rfl⟩

include hγ' in
theorem w770024 (s) : w478944 (V B γ) (V' B γ) (w803705 B γ' s) ∧ w478944 (V B γ) (V' B γ) (v957874 B γ' s) ∧
    w478944 (V B γ) (V' B γ) (hyp B γ' s) := by
  obtain ⟨h1, h2, h3⟩ := (B.B.v670676 ⟨γ', hγ'⟩ ⟨γ, hγ⟩).w341521 s
  have k : ∀ {a}, w560912.w746031 (B.B.w740982 ⟨γ, hγ⟩).V (B.B.w740982 ⟨γ, hγ⟩).V' a →
      w478944 (V B γ) (V' B γ) (w530496 B a) := fun h => ((w816516 B hγ).w584887 _).1 <| by
    rw [w475575 B hγ, w352895 B hγ]; exact (w391645 B.φ (B.w553964 Unit)).2 h
  rw [w170891 B hγ', v957874, hyp, w753883 B hγ', w634693 B hγ']
  exact ⟨k h1, k h2, k h3⟩

theorem w893107 (h : s ≠ t) :
    V B γ = v957874 B γ s ⊞₂ v957874 B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have pr := fun u => (w770024 B hγ hγ u).1
  have hz : w803705 B γ s ⊞₂ w803705 B γ t = 0 := w297946 B hγ h
  constructor
  · rw [← (w354287 B hγ s).1, ← (w354287 B hγ t).1, w296124 (V B γ) _ _
      (w478944.w772878 (w816516 B hγ) (pr s) (pr t)), hz, w305512, add_halves, one_smul]
  · rw [← (w354287 B hγ s).2, ← (w354287 B hγ t).2, w296124 (V' B γ) _ _
      (w478944.w772878 ((w661912 _ _).trans (w816516 B hγ)) (pr s).symm (pr t).symm), hz,
      w305512, add_halves, one_smul]

section Products

open Classical

include hγ'

theorem w133424 (s t) :
    w530770 (v957874 B γ s) (v957874 B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with hst
  · subst hst; exact w052702.w418773 B hγ hγ' (w888454 s)
  · exact w052702.w219161 B hγ hγ' (w985597 hst)

theorem w184793 (s t) :
    w530770 (v957874 B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  split_ifs with hst
  · subst hst; exact w052702.w620473 B hγ hγ' (w155416 s) (w888454 s) (w281005 s)
  · exact w052702.w959880 B hγ hγ' (w155416 t) (w214073 (Ne.symm hst))

theorem w076149 (s t) :
    w530770 (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with hst
  · subst hst; exact w052702.w317515 B hγ hγ' (w155416 s)
  · exact w052702.w202193 B hγ hγ' (w155416 s) (w155416 t) (w957386 hst)

theorem w428762 (h0 : ∀ μ, γ μ * γ' μ = 0) (s t) : w530770 (v957874 B γ s) (v957874 B γ' t) = 0 ∧
    w530770 (v957874 B γ s) (hyp B γ' t) = 0 ∧ w530770 (hyp B γ s) (hyp B γ' t) = 0 := by
  have hint : ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m = 0 := by simp [← NNReal.coe_mul, h0]
  rw [w133424 B hγ hγ', w184793 B hγ hγ', w076149 B hγ hγ', hint, neg_zero]
  exact ⟨ite_self 0, ite_self 0, ite_self 0⟩

end Products

omit hγ in
def v010796 (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ w530770 y (v957874 B γ s) ∧ 0 ≤ w530770 y (hyp B γ s)

variable {B} {y y' : M.F}

theorem w535379 (h : B.w543273 y) : v010796 B γ y := fun s =>
  ⟨le_of_eq ((w052702.w543273.w740982 h hγ).1 _ (w888454 s)).symm,
    le_of_eq ((w052702.w543273.w740982 h hγ).2.1 _ (w155416 s)).symm⟩

include hγ' in
theorem w437200 (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : v010796 B γ' (v957874 B γ s) := fun t =>
  ⟨le_of_eq (w428762 B hγ hγ' h0 s t).1.symm,
    le_of_eq (w428762 B hγ hγ' h0 s t).2.1.symm⟩

omit hγ in
theorem v010796.box (h : v010796 B γ y) (h' : v010796 B γ y') : v010796 B γ (y ⊞₂ y') := fun s => by
  rw [w044525, w044525 _ (hyp B γ s)]
  exact ⟨w722039 (by rw [w044525]; exact (h s).1) (by rw [w044525]; exact (h' s).1),
    w722039 (by rw [w044525]; exact (h s).2) (by rw [w044525]; exact (h' s).2)⟩

omit hγ in
private theorem w612400 (h : v010796 B γ y) (s : OnePoint (ZMod p)) : 0 ≤ w530770 y (w803705 B γ s) := by
  rw [w803705, w659468]; exact mul_nonneg (by positivity) (w722039 (h s).1 (h s).2)

omit hγ in
private theorem w511749 :
    v343061 (K := w702044 p) p ((0 : ZMod p) : OnePoint (ZMod p)) = ((0 : w702044 p) : OnePoint (w702044 p)) := by
  simp [v343061]

omit hγ in
private theorem w166739 :
    v343061 (K := w702044 p) p ((1 : ZMod p) : OnePoint (ZMod p)) = ((1 : w702044 p) : OnePoint (w702044 p)) := by
  simp [v343061]

omit hγ in
private theorem w312135 :
    v343061 (K := w702044 p) p OnePoint.infty = (OnePoint.infty : OnePoint (w702044 p)) := rfl

theorem v010796.w770024 (h : v010796 B γ y) : w478944 (V B γ) (V' B γ) y := by
  obtain ⟨hV, hV'⟩ := w893107 B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  refine w579243 (w816516 B hγ) ?_ ?_
  · rw [hV]; exact w722039 (h _).1 (h _).1
  · rw [hV']; exact w722039 (h _).2 (h _).2

theorem v010796.w194761 (h : v010796 B γ y) (hst : t ≠ s) : w478944 (v957874 B γ s) (hyp B γ t) y :=
  w579243 (w052702.w224517 B hγ (w155416 t) (w214073 hst)) (h s).1 (h t).2

theorem v010796.w781298 (h : v010796 B γ y) (hst : s ≠ t) : w560912.w746031 (w803705 B γ s) (w803705 B γ t) y :=
  (w297946 B hγ hst).w083920.2
    (w579243 (w297946 B hγ hst) (w612400 h s) (w612400 h t))

open Classical in
theorem w906104 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    w182691 p fun v => w803705 B γ (Function.invFun (v343061 p) v) := by
  refine ⟨fun s s' h => by simpa only [w737623] using w297946 B hγ h, fun s => ?_⟩
  have hT : ({((0 : w702044 p) : OnePoint (w702044 p)), ((1 : w702044 p) : OnePoint (w702044 p)), OnePoint.infty} :
      Finset (OnePoint (w702044 p))) = Finset.map (v343061 p)
        {((0 : ZMod p) : OnePoint (ZMod p)), ((1 : ZMod p) : OnePoint (ZMod p)),
          OnePoint.infty} := by
    simp [v343061]
  have h3 := v287062.w775541.v395425 B.mass (B.B.w190132 I ⟨γ, hγ⟩ fun μ => congrFun hI μ) _
    (Finset.card_eq_three.2 ⟨_, _, _, by simp, OnePoint.coe_ne_infty 0, OnePoint.coe_ne_infty 1,
      rfl⟩) s
  rw [hT, w737623, w170891 B hγ, ← h3]
  simp only [w170891 B hγ]
  exact w761758 p _ _ _ B.φ (B.w553964 Unit)

theorem v010796.w980652 (h : v010796 B γ y) : w105516 (fun v => w803705 B γ (Function.invFun (v343061 p) v)) y := by
  have w254759 : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) :=
    fun e => zero_ne_one (OnePoint.coe_injective e)
  simp only [w105516, ← w511749, ← w166739, ← w312135, w737623]
  exact ⟨h.w781298 hγ w254759, h.w781298 hγ (OnePoint.coe_ne_infty 0),
    h.w781298 hγ (OnePoint.coe_ne_infty 1)⟩

omit hγ in
theorem w064070 {n n' : M.F} (hn : w560912.w880964 n n') (hy : w478944 n n' y) (hy' : w478944 n n' y')
    (c : ℝ≥0) : y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [w661912 y y', w478944.v084743 (w586972 hn c) (hy'.v391426 c) (hy.v391426 c), w661912 y']

theorem w465666 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (N : Finset (OnePoint (ZMod p))) {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, v010796 B γ (y v))
    (s) : v812354 p N (fun v => ω • v957874 B γ v ⊞₂ y v) s =
      ((N.card * ω - w964486 N ω) / 2) • V B γ ⊞₂ w964486 N ω • v957874 B γ (v054334 N ω s) ⊞₂ v812354 p N y s := by
  have w224517 := w816516 B hγ
  have w066048 := fun v => (w770024 B hγ hγ v).1
  have w586911 : ∀ v ∈ N, ω • v957874 B γ v ⊞₂ y v = (ω • w803705 B γ v ⊞₂ y v) ⊞₂ (ω * (1 / 2)) • V B γ :=
    fun v w573381 => by
      rw [← (w354287 B hγ v).1, w658576, smul_smul]
      exact w064070 w224517 ((w066048 v).smul ω) ((hy v w573381).w770024 hγ) _
  have w651658 : v812354 p N (fun v => ω • w803705 B γ v ⊞₂ y v) s =
      w964486 N ω • w803705 B γ (v054334 N ω s) ⊞₂ v812354 p N y s := by
    have := w332306 p (w136977 B) (w906104 hγ hI) N
      (fun v => y (Function.invFun (v343061 p) v))
      (fun v w573381 => by rw [w737623]; exact (hy v w573381).w980652 hγ) (fun _ => ω) (fun _ => ω)
      (fun _ _ => rfl) s
    rwa [w737623] at this
  have hd : w964486 N ω ≤ N.card * ω := by
    simpa [Finset.sum_const, nsmul_eq_mul] using w442408 N (fun _ => ω)
  have hk : w964486 N ω * (1 / 2) + (N.card * ω - w964486 N ω) / 2 = N.card * (ω * (1 / 2)) := by
    apply NNReal.eq; push_cast [NNReal.coe_sub hd]; ring
  rw [w996528 N s w586911,
    w201735 N s w224517 (fun v w573381 => w478944.box w224517 ((w066048 v).smul ω) ((hy v w573381).w770024 hγ)), w651658,
    ← (w354287 B hγ _).1, w658576, smul_smul, w661912 _ (_ • w803705 B γ _ ⊞₂ _),
    (((w066048 _).smul _).w920465 w224517 _ _).1, hk,
    w064070 w224517 ((w066048 _).smul _) (w941638 N s w224517 fun v w573381 => (hy v w573381).w770024 hγ)]

end w357961.w080701.w714229
