module

public import P.M79838
public import P.M41576
public import P.M07926
import P.M43580
import P.M86689
import P.M58667

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable (p : ℕ) [Fact p.Prime]

abbrev w702044 : Type := AlgebraicClosure (ZMod p)
def w485894 (γ : ℝ → ℝ≥0) : Prop := Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)
def w099946 : Measure ℝ := (volume.restrict (Set.Ico (1 : ℝ) p)).withDensity fun μ => ENNReal.ofReal μ⁻¹
def v812354 {M : w322504.{0} (w702044 p)} (N : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F)
    (s : OnePoint (ZMod p)) : M.F :=
  w926984 p (N.map (v343061 p)) (fun v => z (Function.invFun (v343061 p) v)) (v343061 p s)
def w509259 (i : ℕ) (d : v954643 p) : Prop := d.support ⊆ Finset.range i
def w910661 (i : ℕ) (φ : w042895 p) : Prop := ∀ l < i, φ (Finsupp.single l 1) = 0
def w990774 (d d' : v954643 p) : OnePoint (ZMod p) → v954643 p
  | OnePoint.infty => d'
  | (s : ZMod p) => d + s • d'

structure w052702 (M : w322504.{0} (w702044 p)) where
  M₀ : w322504.{0} (w702044 p)
  mass : M₀.v296260 = 1
  a : w696799 (w921064 p) M₀
  X : v287062 a
  B : w882689 X
  φ : M₀.tov747052.Hom M.tov747052
  w553964 : ∀ (ι : Type) [Fintype ι] (S : M₀.Sub ι), w322504.w553964 (M := M) (φ.app ι S) = w322504.w553964 S

variable {p} {M M' : w322504.{0} (w702044 p)}
structure w148287 (𝒦 : Set M.F) : Prop where
  cone : w848504 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z s, (∀ v ∈ N, z v ∈ 𝒦) → v812354 p N z s ∈ 𝒦
structure w123835 (𝒦 : Set (M.F × M'.F)) : Prop where
  zero : (0, 0) ∈ 𝒦
  smul : ∀ (c : ℝ≥0) x x', (x, x') ∈ 𝒦 → (c • x, c • x') ∈ 𝒦
  box : ∀ x x' y y', (x, x') ∈ 𝒦 → (y, y') ∈ 𝒦 → (x ⊞₂ y, x' ⊞₂ y') ∈ 𝒦
  closed : IsClosed 𝒦
  fib : ∀ N z z' s, (∀ v ∈ N, (z v, z' v) ∈ 𝒦) → (v812354 p N z s, v812354 p N z' s) ∈ 𝒦
set_option linter.unusedVariables false in
theorem w932540 (hM : M.v296260 = 1) (u : M.F) : w148287 {x | 0 ≤ w530770 u x} where
  cone := (w142346 u).1
  closed := (w142346 u).2
  fib N z s hz := by
    refine le_trans ?_ ((w269580 p _ _ _ u).trans_eq (w044525 _ _))
    refine Finset.sum_nonneg fun v w573381 => ?_
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 w573381
    rw [Function.leftInverse_invFun (v343061 p).injective, w044525]
    exact hz w hw
set_option linter.unusedVariables false in
theorem w015067 (hM : M.v296260 = 1) {n n' : M.F} (h : w560912.w880964 n n') : w148287 {x | w560912.w746031 n n' x} where
  cone := ⟨(h.w584887 _).2 (w858241 n n'), fun c x hx => (h.w584887 _).2 (w478944.smul ((h.w584887 x).1 hx) c),
    fun x hx y hy => (h.w584887 _).2 (w478944.box h ((h.w584887 x).1 hx) ((h.w584887 y).1 hy))⟩
  closed := (w651856 h).closed
  fib N z s hz := w275538 p _ _ _ h fun v w573381 => by
    obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 w573381
    rw [Function.leftInverse_invFun (v343061 p).injective]
    exact hz w hw
private theorem w148287.v206528 {𝒦 : Set M.F} (h : w148287 𝒦) : w123835 {x : M.F × M'.F | x.1 ∈ 𝒦} :=
  ⟨h.cone.zero, fun c x _ => h.cone.smul c x, fun _ _ _ _ hx hy => h.cone.box _ hx _ hy,
    h.closed.preimage continuous_fst, fun N z _ s => h.fib N z s⟩
private theorem w123835.w769982 {𝒦 : Set (M.F × M'.F)} (h : w123835 𝒦) : w986027 p 𝒦 :=
  ⟨h.closed, fun c x => h.smul c x.1 x.2, fun _ hx _ hy => h.box _ _ _ _ hx hy,
    fun z z' s hz => h.fib Finset.univ z z' s fun v _ => hz v⟩

section w397902
set_option linter.unusedSectionVars false
theorem w485894.const (c : ℝ≥0) : w485894 p fun _ => c := w354910.w167683 c
theorem w485894.add {γ γ' : ℝ → ℝ≥0} (h : w485894 p γ) (h' : w485894 p γ') : w485894 p (γ + γ') :=
  w354910.w856779 ⟨γ, h⟩ ⟨γ', h'⟩
theorem w485894.mul {γ γ' : ℝ → ℝ≥0} (h : w485894 p γ) (h' : w485894 p γ') : w485894 p (γ * γ') := by
  obtain ⟨C, hC⟩ := h.2
  obtain ⟨C', hC'⟩ := h'.2
  refine ⟨h.1.mul h'.1, C * C', ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact mul_le_mul' (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)
theorem w485894.smul {γ : ℝ → ℝ≥0} (h : w485894 p γ) (c : ℝ≥0) : w485894 p (c • γ) := w354910.w351821 c ⟨γ, h⟩
omit [Fact p.Prime] in
private theorem w485894.v558824 {γ γ' : ℝ → ℝ≥0} (h : w485894 p γ) (h' : Measurable γ') (le : ∀ μ, γ' μ ≤ γ μ) :
    w485894 p γ' := by
  obtain ⟨C, hC⟩ := h.2
  refine ⟨h', C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact (le μ).trans (hC ⟨μ, hμ, rfl⟩)
theorem w485894.v121055 {γ γ' : ℝ → ℝ≥0} (h : w485894 p γ) (h' : Measurable γ') : w485894 p (γ - γ') :=
  h.v558824 (h.1.sub h') fun _ => tsub_le_self
theorem w485894.min {γ γ' : ℝ → ℝ≥0} (h : w485894 p γ) (h' : Measurable γ') : w485894 p (γ ⊓ γ') :=
  h.v558824 (h.1.inf h') fun _ => inf_le_left
theorem w485894.v371112 {γ : ℝ → ℝ≥0} (h : w485894 p γ) {I : Set ℝ} (hI : MeasurableSet I) :
    w485894 p (I.indicator γ) := h.v558824 (h.1.indicator hI) (Set.indicator_le_self I γ)
theorem w485894.v011996 : w485894 p Real.toNNReal := by
  refine ⟨measurable_real_toNNReal, Real.toNNReal p, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  exact Real.toNNReal_le_toNNReal hμ.2.le
private def w485894.w153588 {γ : ℝ → ℝ≥0} (h : w485894 p γ) : w354910 (p := p) := ⟨γ, h⟩
end w397902

namespace w052702
variable (B : w052702 p M)
open Classical in
def F (γ : ℝ → ℝ≥0) (d : v954643 p) : M.F :=
  if h : w485894 p γ then w322504.w842033 B.φ (B.w553964 Unit) ((B.B.w740982 ⟨γ, h⟩).F d) else 0
open Classical in
def H (γ : ℝ → ℝ≥0) (φ : w042895 p) : M.F :=
  if h : w485894 p γ then w322504.w842033 B.φ (B.w553964 Unit) ((B.B.w740982 ⟨γ, h⟩).H φ) else 0
def m : Measure ℝ := B.B.m
instance : IsFiniteMeasure B.m := B.B.fin
theorem w122488 : B.m (Set.Ico 1 (p : ℝ))ᶜ = 0 := B.B.supp
include B in
theorem w948958 : M.v296260 = 1 := by
  rw [← B.mass, w322504.v296260, w322504.v296260, ← B.w553964 Unit ⊤]
  exact congrArg w322504.w553964 (B.φ.app Unit).map_top'.symm
private theorem w753883 {γ} (hγ : w485894 p γ) (d) :
    B.F γ d = w322504.w842033 B.φ (B.w553964 Unit) ((B.B.w740982 hγ.w153588).F d) := dite_eq_left hγ
private theorem w634693 {γ} (hγ : w485894 p γ) (φ) :
    B.H γ φ = w322504.w842033 B.φ (B.w553964 Unit) ((B.B.w740982 hγ.w153588).H φ) := dite_eq_left hγ
theorem w029412 {d} (hd : d ≠ 0) : B.F 1 d = w322504.w842033 B.φ (B.w553964 Unit) (B.X.F d) :=
  (B.w753883 (w485894.const 1) d).trans (congrArg _ (B.B.one.F hd))
theorem w000454 {φ} (hφ : w736061 p φ) : B.H 1 φ = w322504.w842033 B.φ (B.w553964 Unit) (B.X.H φ) :=
  (B.w634693 (w485894.const 1) φ).trans (congrArg _ (B.B.one.H hφ))
variable {γ γ' : ℝ → ℝ≥0} (hγ : w485894 p γ) (hγ' : w485894 p γ')
include hγ
theorem w777231 {c : ZMod p} (hc : c ≠ 0) (d) : B.F γ (c • d) = B.F γ d := by
  rw [B.w753883 hγ, B.w753883 hγ, v287062.w306921 _ c d hc]
theorem w306921 (c : ℝ≥0) {d} (hd : d ≠ 0) : B.F (c • γ) d = c • B.F γ d := by
  rw [B.w753883 (hγ.smul c), B.w753883 hγ, (B.B.smul c hγ.w153588 (hγ.smul c).w153588 fun _ => rfl).F hd,
    v287062.w532822, w919229]
theorem w524043 (c : ℝ≥0) {φ} (hφ : w736061 p φ) : B.H (c • γ) φ = c • B.H γ φ := by
  rw [B.w634693 (hγ.smul c), B.w634693 hγ, (B.B.smul c hγ.w153588 (hγ.smul c).w153588 fun _ => rfl).H hφ,
    v287062.w093968, w919229]
theorem w224517 {d φ} (hφ : w736061 p φ) (h : φ d ≠ 0) : w560912.w880964 (B.F γ d) (B.H γ φ) := by
  rw [B.w753883 hγ, B.w634693 hγ, w253856]
  exact v287062.w066619 _ hφ h
theorem w357752 {d d'} (h : LinearIndependent (ZMod p) ![d, d']) :
    B.F γ (d + d') ⊞₂ B.F γ d' = B.F γ d ⊞₂ B.F γ d' := by
  simp only [B.w753883 hγ, ← w127528, v287062.w299017 _ h]
include hγ'
theorem w793539 {d} (hd : d ≠ 0) : B.F (γ + γ') d = B.F γ d ⊞₂ B.F γ' d := by
  rw [B.w753883 (hγ.add hγ'), B.w753883 hγ, B.w753883 hγ', ← w127528,
    (B.B.add hγ.w153588 hγ'.w153588 (hγ.add hγ').w153588 fun _ => rfl).F hd]
theorem w063142 {φ} (hφ : w736061 p φ) : B.H (γ + γ') φ = B.H γ φ ⊞₂ B.H γ' φ := by
  rw [B.w634693 (hγ.add hγ'), B.w634693 hγ, B.w634693 hγ', ← w127528,
    (B.B.add hγ.w153588 hγ'.w153588 (hγ.add hγ').w153588 fun _ => rfl).H hφ]
theorem w418773 {d} (hd : d ≠ 0) : w530770 (B.F γ d) (B.F γ' d) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.w753883 hγ, B.w753883 hγ', w314965, (B.B.v670676 _ _).w418773 hd, B.B.w360990]
  rfl
theorem w219161 {d d'} (h : LinearIndependent (ZMod p) ![d, d']) : w530770 (B.F γ d) (B.F γ' d') = 0 := by
  rw [B.w753883 hγ, B.w753883 hγ', w314965, (B.B.v670676 _ _).w414083 h]
theorem w959880 {d φ} (hφ : w736061 p φ) (h : φ d ≠ 0) :
    w530770 (B.F γ d) (B.H γ' φ) = -∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have hd : d ≠ 0 := fun h0 => h (by rw [h0, map_zero])
  rw [B.w753883 hγ, B.w634693 hγ', w314965, (B.B.v670676 _ _).w959880 hφ hd, ite_eq_right h, B.B.w360990]
  rfl
theorem w620473 {d φ} (hφ : w736061 p φ) (hd : d ≠ 0) (h : φ d = 0) : w530770 (B.F γ d) (B.H γ' φ) = 0 := by
  rw [B.w753883 hγ, B.w634693 hγ', w314965, (B.B.v670676 _ _).w959880 hφ hd, ite_eq_left h]
theorem w317515 {φ} (hφ : w736061 p φ) : w530770 (B.H γ φ) (B.H γ' φ) = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  rw [B.w634693 hγ, B.w634693 hγ', w314965, (B.B.v670676 _ _).w317515 hφ, B.B.w360990]
  rfl
theorem w202193 {φ φ'} (hφ : w736061 p φ) (hφ' : w736061 p φ') (h : LinearIndependent (ZMod p) ![φ, φ']) :
    w530770 (B.H γ φ) (B.H γ' φ') = 0 := by
  rw [B.w634693 hγ, B.w634693 hγ', w314965, (B.B.v670676 _ _).w318104 hφ hφ' h]
theorem w477003 (h : γ =ᵐ[B.m] γ') {d} (hd : d ≠ 0) : B.F γ d = B.F γ' d := by
  rw [B.w753883 hγ, B.w753883 hγ', (B.B.w023928 (γ := hγ.w153588) (γ' := hγ'.w153588) h).F hd]
omit hγ hγ'
theorem w084757 {σ : Type} [Fintype σ] [DecidableEq σ] (d : σ → v954643 p) (φ : σ → w042895 p)
    (hφ : ∀ α, w736061 p (φ α)) (h : ∀ α β, φ α (d β) = if α = β then 1 else 0) : ∃ 𝒦 : Set M.F, w062227 𝒦 ∧
      (∀ γ α, w485894 p γ → B.F γ (d α) ∈ 𝒦 ∧ B.H γ (φ α) ∈ 𝒦) ∧
      ∀ γ α, w485894 p γ → ∀ x ∈ 𝒦, w560912.w746031 (B.F γ (d α)) (B.H γ (φ α)) x := by
  have hd : ∀ α, φ α (d α) ≠ 0 := fun α => by simp [h]
  have comm : w560912.w469112 (fun q : w354910 (p := p) × σ => B.F q.1.1 (d q.2)) fun q => B.H q.1.1 (φ q.2) := by
    refine ⟨fun q => B.w224517 q.1.2 (hφ _) (hd _), fun ⟨γ, α⟩ ⟨γ', β⟩ => ?_⟩
    simp only [B.w753883 γ.2, B.w753883 γ'.2, B.w634693 γ.2, B.w634693 γ'.2, w391645]
    refine ⟨(B.B.v670676 _ _).w381038 (hφ α) (hd α) (fun h0 => hd β (by rw [h0, map_zero])) ?_,
      (B.B.v670676 _ _).w569088 (hφ α) (hd α) (hφ β) ?_⟩
    all_goals obtain rfl | w713276 := eq_or_ne α β
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, w713276])
    · exact .inr ⟨1, (one_smul _ _).symm⟩
    · exact .inl (by simp [h, w713276.symm])
  obtain ⟨𝒦, h₁, h₂, h₃⟩ := comm.w535262
  exact ⟨𝒦, h₁, fun γ α hγ => h₂ (⟨γ, hγ⟩, α), fun γ α hγ => h₃ (⟨γ, hγ⟩, α)⟩
private def pull (B' : w052702 p M') (𝒦 : Set (M.F × M'.F)) (g : w921064 p) : Set (B.M₀.F × B'.M₀.F) :=
  {x | (w322504.w842033 B.φ (B.w553964 Unit) (B.a.w392085 1 x.1), w322504.w842033 B'.φ (B'.w553964 Unit) (B'.a.w392085 g x.2)) ∈ 𝒦}
private theorem w923962 (B' : w052702 p M') {𝒦 : Set (M.F × M'.F)} (w209780 : w123835 𝒦) (g : w921064 p) :
    w986027 p (B.pull B' 𝒦 g) := (w209780.w769982.v663963 B.φ (B.w553964 Unit) B'.φ (B'.w553964 Unit)).v089970 1 g
private theorem w756154 (B' : w052702 p M') {𝒦 : Set (M.F × M'.F)} (g : w921064 p) {γ} (hγ : w485894 p γ) {d}
    (hd : d ≠ 0) : ((B.B.w740982 hγ.w153588).F d, (B'.B.w740982 hγ.w153588).F d) ∈ B.pull B' 𝒦 g ↔
      (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, w696799.w312175, v287062.w062493 _ g d hd, w753883 _ hγ]
private theorem w422554 (B' : w052702 p M') {𝒦 : Set (M.F × M'.F)} (g : w921064 p) {γ} (hγ : w485894 p γ) {φ}
    (hφ : w736061 p φ) : ((B.B.w740982 hγ.w153588).H φ, (B'.B.w740982 hγ.w153588).H φ) ∈ B.pull B' 𝒦 g ↔
      (B.H γ φ, B'.H γ (w246182 g φ)) ∈ 𝒦 := by
  simp only [pull, Set.mem_ofPred_eq, w696799.w312175, v287062.w985462 _ g φ hφ, w634693 _ hγ]
private theorem w105718 (B' : w052702 p M') {𝒦 : Set (M.F × M'.F)} (g : w921064 p) {d} (hd : d ≠ 0)
    (h : (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦) : (B.X.F d, B'.X.F d) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.F hd, ← B'.B.one.F hd]
  exact (B.w756154 B' g (w485894.const 1) hd).2 h
private theorem w520533 (B' : w052702 p M') {𝒦 : Set (M.F × M'.F)} (g : w921064 p) {φ} (hφ : w736061 p φ)
    (h : (B.H 1 φ, B'.H 1 (w246182 g φ)) ∈ 𝒦) : (B.X.H φ, B'.X.H φ) ∈ B.pull B' 𝒦 g := by
  rw [← B.B.one.H hφ, ← B'.B.one.H hφ]
  exact (B.w422554 B' g (w485894.const 1) hφ).2 h
private theorem w935898 (B' : w052702 p M') {𝒦 : Set (M.F × M'.F)} (w209780 : w123835 𝒦) (g : w921064 p) (i : ℕ)
    (hF : ∀ d, ¬ w509259 p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, w736061 p φ → w910661 p i φ → (B.H 1 φ, B'.H 1 (w246182 g φ)) ∈ 𝒦) {γ} (hγ : w485894 p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, w736061 p φ → w910661 p i φ → (B.H γ φ, B'.H γ (w246182 g φ)) ∈ 𝒦 := by
  obtain ⟨h₁, h₂⟩ := (B.w923962 B' w209780 g).all B.mass B'.mass B.B B'.B (i := i)
    (fun φ hφ hi => B.w520533 B' g hφ (hH φ hφ hi))
    (fun d hd => B.w105718 B' g (fun h0 => hd (by simp [h0])) (hF d hd)) hγ.w153588
  exact ⟨fun d hd => (B.w756154 B' g hγ hd).1 (h₁ d hd), fun φ hφ hi => (B.w422554 B' g hγ hφ).1 (h₂ φ hφ hi)⟩
theorem v439092 {𝒦 : Set M.F} (w209780 : w148287 𝒦) (i : ℕ) (hF : ∀ d, ¬ w509259 p i d → B.F 1 d ∈ 𝒦)
    (hH : ∀ φ, w736061 p φ → w910661 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : w485894 p γ) :
    (∀ d, d ≠ 0 → B.F γ d ∈ 𝒦) ∧ ∀ φ, w736061 p φ → w910661 p i φ → B.H γ φ ∈ 𝒦 :=
  B.w935898 B w209780.v206528 1 i hF hH hγ
theorem w156536 {𝒦 : Set M.F} (w209780 : w148287 𝒦) (i : ℕ) (d₀ : v954643 p) (h₀ : d₀ ≠ 0) (hi : w509259 p i d₀)
    (hF : ∀ (c : ZMod p) (d : v954643 p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → B.F 1 (c • d₀ + d) ∈ 𝒦)
    (hH : ∀ φ, w736061 p φ → w910661 p i φ → B.H 1 φ ∈ 𝒦) {γ} (hγ : w485894 p γ) : B.F γ d₀ ∈ 𝒦 := by
  refine (B.w756154 B (𝒦 := {x | x.1 ∈ 𝒦}) 1 hγ h₀).1 ?_
  refine (B.w923962 B w209780.v206528 1).v532100 B.mass B.mass B.B B.B (i := i)
    (fun φ hφ hi => B.w520533 B 1 hφ (hH φ hφ hi)) h₀ hi
    (fun c d hd hd' => B.w105718 B 1 (fun h0 => ?_) (hF c d hd hd')) hγ.w153588
  obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
  have hl₀ : d₀ l = 0 := by
    by_contra h
    exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hd' l hl)
  exact Finsupp.mem_support_iff.1 hl (by simpa [hl₀] using DFunLike.congr_fun h0 l)
theorem w158826 (B' : w052702 p M') {𝒦 : Set (M.F × M'.F)} (w209780 : w123835 𝒦) (g : w921064 p) (i : ℕ)
    (hF : ∀ d, ¬ w509259 p i d → (B.F 1 d, B'.F 1 (g.1 d)) ∈ 𝒦)
    (hH : ∀ φ, w736061 p φ → w910661 p i φ → (B.H 1 φ, B'.H 1 (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦) {γ} (hγ : w485894 p γ) :
    (∀ d, d ≠ 0 → (B.F γ d, B'.F γ (g.1 d)) ∈ 𝒦) ∧
      ∀ φ, w736061 p φ → w910661 p i φ → (B.H γ φ, B'.H γ (φ ∘ₗ g.1.symm.toLinearMap)) ∈ 𝒦 :=
  B.w935898 B' w209780 g i hF hH hγ
def w543273 (y : M.F) : Prop := ∀ d φ, w736061 p φ → φ d ≠ 0 → w560912.w746031 (B.F 1 d) (B.H 1 φ) y
private theorem w769330 (x : ℕ → B.M₀.F) (n : ℕ) :
    w169990 (fun i => w322504.w842033 B.φ (B.w553964 Unit) (x i)) n = w322504.w842033 B.φ (B.w553964 Unit) (w169990 x n) := by
  induction n with
  | zero => exact (w608777 _ _).symm
  | succ n ih => rw [w169990, w169990, ih, w127528]
private theorem w543273.v122109 {B : w052702 p M} {y : M.F} (h : B.w543273 y) :
    (∀ d, d ≠ 0 → w530770 y (B.F 1 d) = 0) ∧ ∀ φ, w736061 p φ → w530770 y (B.H 1 φ) = 0 := by
  have sum : ∀ d φ, w736061 p φ → φ d ≠ 0 → w530770 y (B.F 1 d) + w530770 y (B.H 1 φ) = 0 := fun d φ hφ hd =>
    ((B.w224517 (w485894.const 1) hφ hd).w584887 y).1 (h d φ hφ hd)
  have diag : ∀ n, w530770 y (B.F 1 (e p n)) + w530770 y (B.H 1 (w864331 p n)) = 0 := fun n =>
    sum _ _ (w689043 n) (by simp)
  have w118672 : ∀ n, w530770 y (B.F 1 (e p n)) = w530770 y (B.F 1 (e p 0)) := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · rfl
    have h₀ : (w864331 p 0 + w864331 p n) (e p 0) ≠ 0 := by simp [hn]
    have hφ : w736061 p (w864331 p 0 + w864331 p n) := ⟨fun h0 => h₀ (by simp [h0]), by
      filter_upwards [eventually_gt_atTop n] with m hm
      simp [hm.ne, (Nat.zero_lt_of_lt hm).ne]⟩
    linarith [sum _ _ hφ h₀, sum (e p n) _ hφ (by simp [hn.symm])]
  have w152785 := B.X.w877036 (Function.Embedding.refl ℕ)
  have le : w530770 y (B.F 1 (e p 0)) ≤ 0 := by
    refine w616788 (x := fun i => B.F 1 (e p i)) (ξ := y) (C := w225675 (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [w044525 _ y, w118672 i]
    simp only [B.w029412 (v107074 _), B.w769330, w438667]
    exact (w152785 n).1.le
  have ge : -w530770 y (B.F 1 (e p 0)) ≤ 0 := by
    refine w616788 (x := fun i => B.H 1 (w864331 p i)) (ξ := y) (C := w225675 (B.X.f 0) ^ 2) (fun n => ?_)
      fun i => by rw [w044525 _ y]; linarith [w118672 i, diag i]
    simp only [B.w000454 (w689043 _), B.w769330, w438667]
    exact (w152785 n).2.le
  refine ⟨fun d hd => ?_, fun φ hφ => ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    linarith [sum d _ (w689043 l) (Finsupp.mem_support_iff.1 hl), diag l, w118672 l]
  · obtain ⟨l, hl⟩ := hφ.w638511
    linarith [sum _ φ hφ hl, w118672 l]
theorem w543273.w740982 {B : w052702 p M} {y : M.F} (h : B.w543273 y) {γ} (hγ : w485894 p γ) :
    (∀ d, d ≠ 0 → w530770 y (B.F γ d) = 0) ∧ (∀ φ, w736061 p φ → w530770 y (B.H γ φ) = 0) ∧
      ∀ d φ, w736061 p φ → φ d ≠ 0 → w560912.w746031 (B.F γ d) (B.H γ φ) y := by
  obtain ⟨h₁, h₂⟩ := B.v439092 (w932540 B.w948958 y) 0 (fun d hd => (h.v122109.1 d fun h0 => hd (by simp [w509259, h0])).ge)
    (fun φ hφ _ => (h.v122109.2 φ hφ).ge) hγ
  have zero : ∀ d φ, w736061 p φ → φ d ≠ 0 → w530770 y (B.F γ d) = 0 ∧ w530770 y (B.H γ φ) = 0 := fun d φ hφ hd => by
    have hF : 0 ≤ w530770 y (B.F γ d) := h₁ d fun h0 => hd (by rw [h0, map_zero])
    have hH : 0 ≤ w530770 y (B.H γ φ) := h₂ φ hφ fun l hl => absurd hl l.not_lt_zero
    constructor <;> linarith [(B.w224517 hγ hφ hd).w572674 y]
  refine ⟨fun d hd => ?_, fun φ hφ => ?_, fun d φ hφ hd => ((B.w224517 hγ hφ hd).w584887 y).2 ?_⟩
  · obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd
    exact (zero d _ (w689043 l) (Finsupp.mem_support_iff.1 hl)).1
  · obtain ⟨l, hl⟩ := hφ.w638511
    exact (zero _ φ hφ hl).2
  · rw [(zero d φ hφ hd).1, (zero d φ hφ hd).2, add_zero]
theorem w095315 {y : M.F} (hF : ∀ d, d ≠ 0 → 0 ≤ w530770 y (B.F 1 d)) (hH : ∀ φ, w736061 p φ → 0 ≤ w530770 y (B.H 1 φ)) :
    B.w543273 y := fun d φ hφ hd => by
  have w224517 := B.w224517 (w485894.const 1) hφ hd
  exact (w224517.w584887 y).2 (le_antisymm (w224517.w572674 y)
    (add_nonneg (hF d fun h0 => hd (by rw [h0, map_zero])) (hH φ hφ)))
theorem w338977 : w148287 {y | B.w543273 y} := by
  have h : ∀ d φ, w736061 p φ → φ d ≠ 0 → w148287 {y | w560912.w746031 (B.F 1 d) (B.H 1 φ) y} := fun d φ hφ hd =>
    w015067 B.w948958 (B.w224517 (w485894.const 1) hφ hd)
  refine ⟨⟨fun d φ hφ hd => (h d φ hφ hd).cone.zero,
    fun c x hx d φ hφ hd => (h d φ hφ hd).cone.smul c x (hx d φ hφ hd),
    fun x hx y hy d φ hφ hd => (h d φ hφ hd).cone.box x (hx d φ hφ hd) y (hy d φ hφ hd)⟩, ?_,
    fun N z s hz d φ hφ hd => (h d φ hφ hd).fib N z s fun v w573381 => hz v w573381 d φ hφ hd⟩
  simp only [w543273, Set.ofPred_forall]
  exact isClosed_iInter fun d => isClosed_iInter fun φ => isClosed_iInter fun hφ => isClosed_iInter fun hd =>
    (h d φ hφ hd).closed
def w822224 (l : ℝ≥0) : ℝ :=
  w225675 (v812354 p Finset.univ (fun v => l • B.F 1 (w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v)) OnePoint.infty) ^ 2
private theorem w728365 (l : ℝ≥0) : B.w822224 l = (l • B.X).v384309 := by
  have line : ∀ v, w990774 p (Finsupp.single 0 1) (Finsupp.single 1 1) v = w924615 v := fun v => by
    induction v using OnePoint.rec <;> rfl
  rw [v287062.v384309, v287062.w725965, ← w438667 B.φ (B.w553964 Unit), ← w842947]
  simp only [w822224, line, B.w029412 (w888454 _), v287062.w532822, w919229]
  rfl
theorem w866767 {l : ℝ≥0} (hl : 0 < l) : B.w822224 l = (p + 1) ^ 2 * l ^ 2 / 2 * B.m.real Set.univ +
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂B.m := by
  have mass : w225675 (B.X.f 0) ^ 2 = B.m.real Set.univ := by
    rw [← B.B.one.1, ← w206583]
    simpa [w354910.const, m] using B.B.w360990 (.const 1) (.const 1)
  rw [w728365, v287062.w849625 B.mass, ← v287062.w210940 B.mass B.X l OnePoint.infty,
    B.B.w757756 B.mass l hl, v287062.f, v287062.w532822, w889675, mul_pow, mass, m]
  ring
theorem w652058 (B' : w052702 p M') (hm : B.m Set.univ = B'.m Set.univ) (h : ∀ l, B.w822224 l ≤ B'.w822224 l) :
    B.m = B'.m := by
  refine w450752 B.w122488 B'.w122488 hm fun l hl => ?_
  have le := h l
  rwa [B.w866767 hl, B'.w866767 hl, Measure.real, Measure.real, hm, add_le_add_iff_left] at le
end w052702

end w357961.w080701
