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
@[simp] theorem w737623 (v : OnePoint (ZMod p)) : Function.invFun (v343061 (K := w702044 p) p) (v343061 p v) = v :=
  Function.leftInverse_invFun (v343061 p).injective v
theorem w996528 (h : ∀ v ∈ N, z v = z' v) : v812354 p N z s = v812354 p N z' s :=
  w771558 p _ _ _ _ (Finset.forall_mem_map.2 fun v w573381 => by simpa using h v w573381)
theorem w928192 : dist (v812354 p N z s) (v812354 p N z' s) ≤ ∑ v ∈ N, dist (z v) (z' v) :=
  (w228926 p _ _ _ _).trans_eq (by simp)
theorem w971349 : v812354 p N (fun _ => (0 : M.F)) s = 0 := w686456 p _ _
theorem w697910 (s') : w225675 (v812354 p N z s) = w225675 (v812354 p N z s') := w862496 p _ _ _ _
variable {n n' : M.F} (hn : w560912.w880964 n n') (hk : ∀ v ∈ N, w478944 n n' (z v))
include hn hk
theorem w941638 : w478944 n n' (v812354 p N z s) :=
  (hn.w584887 _).1 (w275538 p _ _ _ hn (Finset.forall_mem_map.2 fun v w573381 => by
    simpa using (hn.w584887 _).2 (hk v w573381)))
theorem w201735 (c : ℝ≥0) : v812354 p N (fun v => z v ⊞₂ c • n) s = v812354 p N z s ⊞₂ (N.card * c) • n := by
  have := w406516 p (N.map (v343061 p)) (fun v => z (Function.invFun (v343061 p) v)) (v343061 p s) hn
    (Finset.forall_mem_map.2 fun v w573381 => by simpa using (hn.w584887 _).2 (hk v w573381)) fun _ => c
  simpa [v812354] using this
end w897473

section w850933
variable {s t : OnePoint (ZMod p)}
theorem w281005 (s : OnePoint (ZMod p)) : w953457 s (w924615 s) = 0 := w559240.2 rfl
theorem w214073 (h : s ≠ t) : w953457 s (w924615 t) ≠ 0 := mt w559240.1 h
theorem w985597 (h : s ≠ t) : LinearIndependent (ZMod p) ![w924615 s, w924615 t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := congrArg (w953457 s) e
    have h₂ := congrArg (w953457 t) e
    simp only [map_add, _root_.map_smul, w281005, smul_eq_mul, mul_zero, zero_add, add_zero, map_zero] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (w214073 h.symm), (mul_eq_zero.1 h₁).resolve_right (w214073 h)⟩
theorem w957386 (h : s ≠ t) : LinearIndependent (ZMod p) ![w953457 s, w953457 t] :=
  LinearIndependent.pair_iff.2 fun a b e => by
    have h₁ := LinearMap.congr_fun e (w924615 s)
    have h₂ := LinearMap.congr_fun e (w924615 t)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, w281005, smul_eq_mul, mul_zero, zero_add, add_zero,
      LinearMap.zero_apply] at h₁ h₂
    exact ⟨(mul_eq_zero.1 h₂).resolve_right (w214073 h), (mul_eq_zero.1 h₁).resolve_right (w214073 h.symm)⟩
end w850933

variable (B : w052702 p M)
abbrev v957874 (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.F γ (w924615 s)
abbrev hyp (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := B.H γ (w953457 s)
def V (γ : ℝ → ℝ≥0) : M.F := B.F γ (e p 0) ⊞₂ B.F γ (e p 1)
def V' (γ : ℝ → ℝ≥0) : M.F := B.H γ (w864331 p 0) ⊞₂ B.H γ (w864331 p 1)
def w803705 (γ : ℝ → ℝ≥0) (s : OnePoint (ZMod p)) : M.F := (1 / 2 : ℝ≥0) • (v957874 B γ s ⊞₂ hyp B γ s)
abbrev w530496 (x : B.M₀.F) : M.F := w322504.w842033 B.φ (B.w553964 Unit) x
include B in
theorem w136977 : M.v296260 = 1 := by
  rw [← B.mass, w322504.v296260, w322504.v296260, ← B.w553964 Unit ⊤]
  exact congrArg _ (B.φ.app Unit).map_top'.symm

variable {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ') {s t : OnePoint (ZMod p)}
include hγ
theorem w753883 (d) : B.F γ d = w530496 B ((B.B.w740982 ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem w634693 (φ) : B.H γ φ = w530496 B ((B.B.w740982 ⟨γ, hγ⟩).H φ) := dite_eq_left hγ
theorem w475575 : V B γ = w530496 B (B.B.w740982 ⟨γ, hγ⟩).V := by rw [V, w753883 B hγ, w753883 B hγ, ← w127528]; rfl
theorem w352895 : V' B γ = w530496 B (B.B.w740982 ⟨γ, hγ⟩).V' := by rw [V', w634693 B hγ, w634693 B hγ, ← w127528]; rfl
theorem w170891 (s) : w803705 B γ s = w530496 B ((B.B.w740982 ⟨γ, hγ⟩).w803705 s) := by
  rw [w803705, v957874, hyp, w753883 B hγ, w634693 B hγ, ← w127528, ← w919229]; rfl
theorem w816516 : w560912.w880964 (V B γ) (V' B γ) := by
  rw [w475575 B hγ, w352895 B hγ]
  exact (w253856 _ _).2 (v287062.w816516 _)
theorem w297946 (h : s ≠ t) : w560912.w880964 (w803705 B γ s) (w803705 B γ t) := by
  rw [w170891 B hγ, w170891 B hγ]
  exact (w253856 _ _).2 (v287062.w447189 _ h)
theorem w354287 (s) : w803705 B γ s ⊞₂ (1 / 2 : ℝ≥0) • V B γ = v957874 B γ s ∧
    w803705 B γ s ⊞₂ (1 / 2 : ℝ≥0) • V' B γ = hyp B γ s := by
  rw [w170891 B hγ, w475575 B hγ, w352895 B hγ, v957874, hyp, w753883 B hγ, w634693 B hγ, ← w919229, ← w919229, ← w127528,
    ← w127528, (v287062.w354287 _ s).1, (v287062.w354287 _ s).2]
  exact ⟨rfl, rfl⟩
include hγ' in
theorem w770024 (s) : w478944 (V B γ) (V' B γ) (w803705 B γ' s) ∧ w478944 (V B γ) (V' B γ) (v957874 B γ' s) ∧
    w478944 (V B γ) (V' B γ) (hyp B γ' s) := by
  have h := (B.B.v670676 ⟨γ', hγ'⟩ ⟨γ, hγ⟩).w341521 s
  simp only [w478944, ← (w816516 B hγ).w584887]
  rw [w475575 B hγ, w352895 B hγ, w170891 B hγ', v957874, hyp, w753883 B hγ', w634693 B hγ']
  exact ⟨(w391645 _ _).2 h.1, (w391645 _ _).2 h.2.1, (w391645 _ _).2 h.2.2⟩
theorem w893107 (h : s ≠ t) : V B γ = v957874 B γ s ⊞₂ v957874 B γ t ∧ V' B γ = hyp B γ s ⊞₂ hyp B γ t := by
  have o : V B γ ⊞₂ V' B γ = 0 := w816516 B hγ
  have o' : V' B γ ⊞₂ V B γ = 0 := (w661912 _ _).trans o
  have w933840 : w803705 B γ s ⊞₂ w803705 B γ t = 0 := w297946 B hγ h
  have w076561 := (w770024 B hγ hγ s).1
  have kt := (w770024 B hγ hγ t).1
  rw [← (w354287 B hγ s).1, ← (w354287 B hγ t).1, ← (w354287 B hγ s).2, ← (w354287 B hγ t).2,
    w296124 _ _ _ (w478944.w772878 o w076561 kt), w296124 _ _ _ (w478944.w772878 o' w076561.symm kt.symm), w933840]
  norm_num

section Products
open Classical
include hγ'
theorem w133424 (s t) :
    w530770 (v957874 B γ s) (v957874 B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.w418773 hγ hγ' (w888454 s), B.w219161 hγ hγ' (w985597 h)]
theorem w184793 (s t) :
    w530770 (v957874 B γ s) (hyp B γ' t) = if s = t then 0 else -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  split_ifs with h
  exacts [B.w620473 hγ hγ' (w155416 t) (w888454 s) (w559240.2 h.symm),
    B.w959880 hγ hγ' (w155416 t) (w214073 (Ne.symm h))]
theorem w076149 (s t) :
    w530770 (hyp B γ s) (hyp B γ' t) = if s = t then ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m else 0 := by
  split_ifs with h
  exacts [h ▸ B.w317515 hγ hγ' (w155416 s),
    B.w202193 hγ hγ' (w155416 s) (w155416 t) (w957386 h)]
theorem w428762 (h0 : ∀ μ, γ μ * γ' μ = 0) (s t) : w530770 (v957874 B γ s) (v957874 B γ' t) = 0 ∧
    w530770 (v957874 B γ s) (hyp B γ' t) = 0 ∧ w530770 (hyp B γ s) (hyp B γ' t) = 0 := by
  have : ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m = 0 := by simp only [← NNReal.coe_mul, h0, NNReal.coe_zero, integral_zero]
  simp [w133424 B hγ hγ', w184793 B hγ hγ', w076149 B hγ hγ', this]
end Products

omit hγ in
def v010796 (γ : ℝ → ℝ≥0) (y : M.F) : Prop := ∀ s, 0 ≤ w530770 y (v957874 B γ s) ∧ 0 ≤ w530770 y (hyp B γ s)
variable {B} {y y' : M.F}
theorem w535379 (h : B.w543273 y) : v010796 B γ y := fun s =>
  ⟨((h.w740982 hγ).1 _ (w888454 s)).ge, ((h.w740982 hγ).2.1 _ (w155416 s)).ge⟩
include hγ' in
theorem w437200 (h0 : ∀ μ, γ μ * γ' μ = 0) (s) : v010796 B γ' (v957874 B γ s) := fun t =>
  ⟨(w428762 B hγ hγ' h0 s t).1.ge, (w428762 B hγ hγ' h0 s t).2.1.ge⟩
omit hγ in
theorem v010796.box (h : v010796 B γ y) (h' : v010796 B γ y') : v010796 B γ (y ⊞₂ y') := fun s => by
  simp only [w044525 (y ⊞₂ y')]
  exact ⟨w722039 (w044525 y _ ▸ (h s).1) (w044525 y' _ ▸ (h' s).1),
    w722039 (w044525 y _ ▸ (h s).2) (w044525 y' _ ▸ (h' s).2)⟩
theorem v010796.w770024 (h : v010796 B γ y) : w478944 (V B γ) (V' B γ) y := by
  have pair := w893107 B hγ (OnePoint.coe_ne_infty (0 : ZMod p))
  refine w579243 (w816516 B hγ) ?_ ?_
  · rw [pair.1]; exact w722039 (h _).1 (h _).1
  · rw [pair.2]; exact w722039 (h _).2 (h _).2
theorem v010796.w194761 (h : v010796 B γ y) (hst : t ≠ s) : w478944 (v957874 B γ s) (hyp B γ t) y :=
  w579243 (B.w224517 hγ (w155416 t) (w214073 hst)) (h s).1 (h t).2
theorem v010796.w781298 (h : v010796 B γ y) (hst : s ≠ t) : w560912.w746031 (w803705 B γ s) (w803705 B γ t) y := by
  have pos : ∀ u, 0 ≤ w530770 y (w803705 B γ u) := fun u => by
    rw [w803705, w659468]
    exact mul_nonneg (NNReal.coe_nonneg _) (w722039 (h u).1 (h u).2)
  exact ((w297946 B hγ hst).w584887 y).2 (w579243 (w297946 B hγ hst) (pos s) (pos t))

theorem w906104 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) :
    w182691 p fun v => w803705 B γ (Function.invFun (v343061 p) v) where
  w224517 s s' h := by simpa only [w737623] using w297946 B hγ h
  w368210 s := by
    classical
    let T : Finset (OnePoint (ZMod p)) := {((0 : ZMod p) : OnePoint _), ((1 : ZMod p) : OnePoint _), OnePoint.infty}
    have card : T.card = 3 := Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩
    have three := (B.B.w190132 I ⟨γ, hγ⟩ (congrFun hI)).v395425 B.mass T card s
    simp only [w737623, w170891 B hγ]
    rw [w761758, ← three]
    congr 2
    ext v
    simp [T, v343061]
theorem v010796.w980652 (h : v010796 B γ y) : w105516 (fun v => w803705 B γ (Function.invFun (v343061 p) v)) y := by
  have h₀ : ((0 : w702044 p) : OnePoint (w702044 p)) = v343061 p (0 : ZMod p) := by simp [v343061]
  have h₁ : ((1 : w702044 p) : OnePoint (w702044 p)) = v343061 p (1 : ZMod p) := by simp [v343061]
  have h₂ : (OnePoint.infty : OnePoint (w702044 p)) = v343061 p OnePoint.infty := by simp [v343061]
  simp only [w105516, h₀, h₁]
  rw [h₂]
  simp only [w737623]
  exact ⟨h.w781298 hγ (by simp), h.w781298 hγ (by simp), h.w781298 hγ (by simp)⟩

omit hγ in
theorem w064070 {n n' : M.F} (hn : w560912.w880964 n n') (hy : w478944 n n' y) (hy' : w478944 n n' y') (c : ℝ≥0) :
    y ⊞₂ c • n ⊞₂ y' = y ⊞₂ y' ⊞₂ c • n := by
  rw [w661912 _ y', w661912 y y', w478944.v084743 (w586972 hn c) (hy'.v391426 c) (hy.v391426 c)]

theorem w465666 {I : Set ℝ} (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) (N : Finset (OnePoint (ZMod p)))
    {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, v010796 B γ (y v)) (s) :
    v812354 p N (fun v => ω • v957874 B γ v ⊞₂ y v) s =
      ((N.card * ω - w964486 N ω) / 2) • V B γ ⊞₂ w964486 N ω • v957874 B γ (v054334 N ω s) ⊞₂ v812354 p N y s := by
  have o := w816516 B hγ
  have w429742 := fun v => (w770024 B hγ hγ v).1
  have w983981 := fun v w573381 => (hy v w573381).w770024 hγ
  have split : ∀ (c : ℝ≥0) v, c • v957874 B γ v = c • w803705 B γ v ⊞₂ (c / 2) • V B γ := fun c v => by
    rw [← (w354287 B hγ v).1, w658576, ← mul_smul, mul_one_div]
  have w351979 : ∀ v ∈ N, ω • v957874 B γ v ⊞₂ y v = ω • w803705 B γ v ⊞₂ y v ⊞₂ (ω / 2) • V B γ := fun v w573381 => by
    rw [split, w064070 o ((w429742 v).smul ω) (w983981 v w573381)]
  have S : v812354 p N (fun v => ω • w803705 B γ v ⊞₂ y v) s = w964486 N ω • w803705 B γ (v054334 N ω s) ⊞₂ v812354 p N y s := by
    have := w332306 p (w136977 B) (w906104 hγ hI) N (fun v => y (Function.invFun (v343061 p) v))
      (fun v w573381 => by simpa using (hy v w573381).w980652 hγ) (fun _ => ω) (fun _ => ω) (fun _ _ => rfl) s
    simpa only [w737623, v812354] using this
  have weights : w964486 N ω / 2 + (N.card * ω - w964486 N ω) / 2 = N.card * (ω / 2) := by
    rw [← add_div, add_tsub_cancel_of_le (by simpa using w442408 N fun _ => ω), mul_div_assoc]
  rw [w996528 N s w351979, w201735 N s o fun v w573381 => w478944.box o ((w429742 v).smul ω) (w983981 v w573381), S,
    ← w064070 o ((w429742 _).smul _) (w941638 N s o w983981), split, w661912 (_ • V B γ), w493080, weights]

end w357961.w080701.w714229
