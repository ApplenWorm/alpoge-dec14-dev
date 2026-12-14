module

public import P.M52225

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N M' N' : w322504.{0} K}

variable (p) in
structure w986027 (𝒦 : Set (M.F × N.F)) : Prop where
  closed : IsClosed 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦
  fib : ∀ (z : OnePoint (ZMod p) → M.F) (z' : OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (w590955 z (v343061 p s), w590955 z' (v343061 p s)) ∈ 𝒦

theorem w842947 (φ : M.tov747052.Hom N.tov747052) (h : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A)
    (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) :
    w590955 (fun v => w322504.w842033 φ h (z v)) t = w322504.w842033 φ h (w590955 z t) :=
  w761758 p _ (fun v => z (Function.invFun (v343061 p) v)) t φ h

namespace w986027
variable {𝒦 : Set (M.F × N.F)} (w209780 : w986027 p 𝒦)
include w209780
theorem v663963 (φ : M'.tov747052.Hom M.tov747052) (h : ∀ A : M'.Sub Unit, w322504.w553964 (M := M) (φ.app Unit A) = w322504.w553964 A)
    (ψ : N'.tov747052.Hom N.tov747052) (k : ∀ A : N'.Sub Unit, w322504.w553964 (M := N) (ψ.app Unit A) = w322504.w553964 A) :
    w986027 p {x : M'.F × N'.F | (w322504.w842033 φ h x.1, w322504.w842033 ψ k x.2) ∈ 𝒦} where
  closed := w209780.closed.preimage ((w673103 φ h).continuous.prodMap (w673103 ψ k).continuous)
  smul c x hx := by simpa only [Set.mem_ofPred_eq, w919229] using w209780.smul c _ hx
  box x hx y hy := by simpa only [Set.mem_ofPred_eq, w127528] using w209780.box _ hx _ hy
  fib z z' s hz := by simpa only [Set.mem_ofPred_eq, w842947] using w209780.fib _ _ s hz

theorem w134811 {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) (n : ℕ) :
    (w901257 x n, w901257 y n) ∈ 𝒦 := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have ht : (1 / (n + 2) : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)])⟩
    rw [w901257, w901257, w918220 _ _ ht, w918220 _ _ ht]
    exact w209780.box (_, _) (w209780.smul _ (w901257 x n, w901257 y n) ih) (_, _) (w209780.smul _ (x _, y _) (h (n + 1)))

theorem w672036 {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) {u : M.F} {v : N.F}
    (hx : Tendsto (w901257 x) atTop (𝓝 ((1 / 2 : ℝ≥0) • u)))
    (hy : Tendsto (w901257 y) atTop (𝓝 ((1 / 2 : ℝ≥0) • v))) : (u, v) ∈ 𝒦 := by
  have w755921 := w209780.closed.mem_of_tendsto (hx.prodMk_nhds hy) (Eventually.of_forall (w209780.w134811 h))
  simpa [← mul_smul] using w209780.smul 2 _ w755921

variable {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
theorem v089970 (g g' : w921064 p) : w986027 p {x : M.F × N.F | (a.w392085 g x.1, b.w392085 g' x.2) ∈ 𝒦} :=
  w209780.v663963 _ (a.w553964 g Unit) _ (b.w553964 g' Unit)

variable [IsAlgClosed K] (hM : M.v296260 = 1) (hN : N.v296260 = 1) {X : v287062 a} {X' : v287062 b}
  (B : w882689 X) (B' : w882689 X')
include hM hN
theorem w933840 (g : w921064 p) (hF : ∀ s, (X.F (g.1 (w924615 s)), X'.F (g.1 (w924615 s))) ∈ 𝒦)
    (hH : ∀ s, (X.H (w246182 g (w953457 s)), X'.H (w246182 g (w953457 s))) ∈ 𝒦) (γ s) :
    (a.w392085 g ((B.w740982 γ).w803705 s), b.w392085 g ((B'.w740982 γ).w803705 s)) ∈ 𝒦 := by
  have h := w209780.v089970 (a := a) (b := b) g g
  have w803705 : ∀ s, (X.w803705 s, X'.w803705 s) ∈ {x : M.F × N.F | (a.w392085 g x.1, b.w392085 g x.2) ∈ 𝒦} := fun s => by
    refine h.smul _ (_, _) (h.box (_, _) ?_ (_, _) ?_)
    · simpa only [Set.mem_ofPred_eq, v287062.w062493 _ g _ (w888454 s)] using hF s
    · simpa only [Set.mem_ofPred_eq, v287062.w985462 _ g _ (w155416 s)] using hH s
  exact B.w158826 hM hN B' _ h.closed h.smul h.box w803705
    (fun l s => h.fib _ _ s fun v => h.smul l _ (w803705 v)) γ s

theorem v761929 (g : w921064 p) (n : ℕ)
    (hF : ∀ m > n, ∀ s, (X.F ((g * w825630 p 1 m).1 (w924615 s)), X'.F ((g * w825630 p 1 m).1 (w924615 s))) ∈ 𝒦)
    (hH : ∀ m > n, ∀ s, (X.H (w246182 (g * w825630 p 1 m) (w953457 s)), X'.H (w246182 (g * w825630 p 1 m) (w953457 s))) ∈ 𝒦)
    (γ) : ((B.w740982 γ).F (g.1 (e p 0)), (B'.w740982 γ).F (g.1 (e p 0))) ∈ 𝒦 ∧
      ((B.w740982 γ).H (w246182 g (w864331 p 0)), (B'.w740982 γ).H (w246182 g (w864331 p 0))) ∈ 𝒦 := by
  have h := w209780.v089970 (a := a) (b := b) g g
  have w803705 : ∀ s l, (a.w392085 (w825630 p 1 (l + n + 1)) ((B.w740982 γ).w803705 s), b.w392085 (w825630 p 1 (l + n + 1))
      ((B'.w740982 γ).w803705 s)) ∈ {x : M.F × N.F | (a.w392085 g x.1, b.w392085 g x.2) ∈ 𝒦} := fun s l => by
    simpa only [Set.mem_ofPred_eq, ← w696799.w444935] using
      w209780.w933840 hM hN B B' _ (hF (l + n + 1) (by omega)) (hH (l + n + 1) (by omega)) γ s
  constructor
  · simpa only [Set.mem_ofPred_eq, v287062.w062493 _ g _ (v107074 0)] using
      h.w672036 (w803705 _) ((B.w740982 γ).w674700 n).1 ((B'.w740982 γ).w674700 n).1
  · simpa only [Set.mem_ofPred_eq, v287062.w985462 _ g _ (w689043 0)] using
      h.w672036 (w803705 _) ((B.w740982 γ).w674700 n).2 ((B'.w740982 γ).w674700 n).2
end w986027

private theorem w892145 (g : w921064 p) {m : ℕ} (hm : 0 < m) (h : g.1 (e p m) = e p m)
    (h' : w246182 g (w864331 p m) = w864331 p m) :
    (∀ s : ZMod p, (g * w825630 p 1 m).1 (w924615 s) = g.1 (e p 0) + s • e p m) ∧
    (g * w825630 p 1 m).1 (w924615 OnePoint.infty) = e p m ∧
    (∀ s : ZMod p, w246182 (g * w825630 p 1 m) (w953457 s) = s • w246182 g (w864331 p 0) - w864331 p m) ∧
    w246182 (g * w825630 p 1 m) (w953457 OnePoint.infty) = w246182 g (w864331 p 0) := by
  have s0 : Equiv.swap 1 m 0 = 0 := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have v : ∀ i, (g * w825630 p 1 m).1 (e p i) = g.1 (e p (Equiv.swap 1 m i)) := fun i => by
    rw [← w525421 _ (w285459 1 m)]; rfl
  have f : ∀ i, w246182 (g * w825630 p 1 m) (w864331 p i) = w246182 g (w864331 p (Equiv.swap 1 m i)) := fun i => by
    rw [← w659192 _ (w285459 1 m)]; rfl
  refine ⟨fun s => ?_, ?_, fun s => ?_, ?_⟩
  · change (g * w825630 p 1 m).1 (e p 0 + s • e p 1) = _
    rw [map_add, _root_.map_smul, v, v, s0, Equiv.swap_apply_left, h]
  · change (g * w825630 p 1 m).1 (e p 1) = _
    rw [v, Equiv.swap_apply_left, h]
  · change s • w246182 (g * w825630 p 1 m) (w864331 p 0) - w246182 (g * w825630 p 1 m) (w864331 p 1) = _
    rw [f, f, s0, Equiv.swap_apply_left, h']
  · change w246182 (g * w825630 p 1 m) (w864331 p 0) = _
    rw [f, s0]

theorem w986027.v908891 {𝒦 : Set (M.F × N.F)} (w209780 : w986027 p 𝒦) {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
    [IsAlgClosed K] (hM : M.v296260 = 1) (hN : N.v296260 = 1) {X : v287062 a} {X' : v287062 b}
    (B : w882689 X) (B' : w882689 X') {d : v954643 p} {φ : w042895 p} (hφ : w736061 p φ) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦)
    (hH : ∀ᶠ m in atTop, ∀ s : ZMod p, (X.H (s • φ - w864331 p m), X'.H (s • φ - w864331 p m)) ∈ 𝒦)
    (w004413 : (X.H φ, X'.H φ) ∈ 𝒦) (γ) :
    ((B.w740982 γ).F d, (B'.w740982 γ).F d) ∈ 𝒦 ∧ ((B.w740982 γ).H φ, (B'.w740982 γ).H φ) ∈ 𝒦 := by
  obtain ⟨g, hg⟩ := w921064.w911203 (n := 1) (fun _ => d) (fun _ => φ) (fun _ => hφ) fun i j => by
    rw [hd, Subsingleton.elim i j, ite_eq_left rfl]
  obtain ⟨rfl, rfl⟩ : g.1 (e p 0) = d ∧ w246182 g (w864331 p 0) = φ := hg 0
  have w278090 : ∀ᶠ m in atTop, g.1 (e p m) = e p m := g.2
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((w278090.and (w921064.w343512 g)).and (hF.and hH))
  refine w209780.v761929 hM hN B B' g n (fun m hm s => ?_) (fun m hm s => ?_) γ
  all_goals
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩, h₅⟩ := hn m hm.le
    obtain ⟨p₁, p₂, p₃, p₄⟩ := w892145 g (Nat.zero_lt_of_lt hm) h₁ h₂
  · induction s using OnePoint.rec with
    | infty => rwa [p₂]
    | coe s => rw [p₁]; exact h₄ s
  · induction s using OnePoint.rec with
    | infty => rwa [p₄]
    | coe s => rw [p₃]; exact h₅ s

theorem w736061.w638511 {φ : w042895 p} (h : w736061 p φ) : ∃ l, φ (e p l) ≠ 0 := by
  by_contra! h0
  exact h.1 (Finsupp.lhom_ext' fun l => LinearMap.ext_ring (h0 l))

private theorem w147022 {i : ℕ} {φ : w042895 p} (hφ : w736061 p φ) (hi : ∀ l < i, φ (e p l) = 0) :
    ∀ᶠ m in atTop, ∀ s : ZMod p, w736061 p (s • φ - w864331 p m) ∧ ∀ l < i, (s • φ - w864331 p m) (e p l) = 0 := by
  filter_upwards [hφ.2, eventually_ge_atTop i] with m hm w588651 s
  refine ⟨⟨fun h => ?_, ?_⟩, fun l hl => ?_⟩
  · simpa [hm] using LinearMap.congr_fun h (e p m)
  · filter_upwards [hφ.2, eventually_gt_atTop m] with n hn hmn
    simp [hn, hmn.ne]
  · simp [hi l hl, (hl.trans_le w588651).ne']

private theorem w159254 {i l : ℕ} (h : i ≤ l) (c : ZMod p) : ∀ k < i, (c • w864331 p l) (e p k) = 0 :=
  fun k hk => by simp [(hk.trans_le h).ne']

private theorem w845680 (l m : ℕ) : e p l m = if m = l then 1 else 0 := w049190 m l

private theorem w237300 {i m : ℕ} (h : i < m) (s : ZMod p) :
    e p i + s • e p m ≠ 0 ∧ ∀ l ∈ (e p i + s • e p m).support, i ≤ l := by
  refine ⟨fun h0 => ?_, fun l hl => ?_⟩
  · simpa [w845680, h.ne] using DFunLike.congr_fun h0 i
  · by_contra hlt
    have hlt := not_le.1 hlt
    simp [w845680, hlt.ne, (hlt.trans h).ne] at hl

private theorem w551369 {i m : ℕ} (h : i ≤ m) : ∀ l ∈ (e p m).support, i ≤ l := fun l hl => by
  have : l = m := by simpa [w845680] using hl
  omega

private theorem w446876 {i : ℕ} {d : v954643 p} (h₀ : d ≠ 0) (hi : d.support ⊆ Finset.range i) :
    LinearIndependent (ZMod p) ![d, e p i] := by
  have hd : d i = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  refine LinearIndependent.pair_iff.2 fun s t h => ?_
  have ht : t = 0 := by simpa [w845680, hd] using DFunLike.congr_fun h i
  exact ⟨by simpa [ht, h₀] using h, ht⟩

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem v287062.w299017 {a : w696799 (w921064 p) M} (X : v287062 a) {d d' : v954643 p}
    (h : LinearIndependent (ZMod p) ![d, d']) : X.F (d + d') ⊞₂ X.F d' = X.F d ⊞₂ X.F d' :=
  (X.w463282 h <| Submodule.span_eq_span
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, -1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))
    (Set.pair_subset (Submodule.mem_span_pair.2 ⟨1, 1, by simp⟩) (Submodule.mem_span_pair.2 ⟨0, 1, by simp⟩))).symm

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem w380605 {a : w696799 (w921064 p) M} (X : v287062 a) {i : ℕ} {d : v954643 p} (h₀ : d ≠ 0)
    (hi : d.support ⊆ Finset.range i) : X.F d = X.F (d + e p i) ⊞₂ X.f i ⊞₂ X.h i := by
  have hd : w864331 p i d = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have w713276 : w864331 p i (e p i) ≠ 0 := by simp
  have w224517 := X.w066619 (w689043 i) w713276
  rw [X.w299017 (w446876 h₀ hi)]
  exact (w478944.v193183 w224517 ((w224517.w584887 _).1 (X.w863753.w381038 (w689043 i) w713276 h₀ (.inl hd)))).symm

namespace w986027
variable {𝒦 : Set (M.F × N.F)} (w209780 : w986027 p 𝒦) {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
  [IsAlgClosed K] (hM : M.v296260 = 1) (hN : N.v296260 = 1) {X : v287062 a} {X' : v287062 b}
  (B : w882689 X) (B' : w882689 X') {i : ℕ}
  (hH : ∀ φ, w736061 p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)
include w209780 hM hN hH

theorem w118478 {d : v954643 p} {φ : w042895 p} (hφ : w736061 p φ) (hi : ∀ l < i, φ (e p l) = 0) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦) (γ) :
    ((B.w740982 γ).F d, (B'.w740982 γ).F d) ∈ 𝒦 ∧ ((B.w740982 γ).H φ, (B'.w740982 γ).H φ) ∈ 𝒦 :=
  w209780.v908891 hM hN B B' hφ hd hF ((w147022 hφ hi).mono fun _ h s => hH _ (h s).1 (h s).2) (hH φ hφ hi) γ

theorem v532100 {d₀ : v954643 p} (h₀ : d₀ ≠ 0) (hi : d₀.support ⊆ Finset.range i)
    (hF : ∀ (c : ZMod p) (d : v954643 p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) → (X.F (c • d₀ + d), X'.F (c • d₀ + d)) ∈ 𝒦)
    (γ) : ((B.w740982 γ).F d₀, (B'.w740982 γ).F d₀) ∈ 𝒦 := by
  have hd : w864331 p i d₀ = 0 := by
    by_contra h
    simpa using hi (Finsupp.mem_support_iff.2 h)
  have main : ∀ c : ZMod p, ((B.w740982 γ).F (c • d₀ + e p i), (B'.w740982 γ).F (c • d₀ + e p i)) ∈ 𝒦 ∧
      ((B.w740982 γ).h i, (B'.w740982 γ).h i) ∈ 𝒦 := fun c => by
    refine w209780.w118478 hM hN B B' hH (w689043 i) (by simpa using w159254 (p := p) (le_refl i) 1)
      (by simp [hd]) ?_ γ
    filter_upwards [eventually_gt_atTop i] with m hm
    refine ⟨by simpa using hF 0 _ (v107074 m) (w551369 hm.le), fun s => ?_⟩
    rw [add_assoc]
    exact hF c _ (w237300 hm s).1 (w237300 hm s).2
  have m₀ := main 0
  have m₁ := main 1
  simp only [_root_.zero_smul, zero_add, one_smul] at m₀ m₁
  rw [w380605 (B.w740982 γ) h₀ hi, w380605 (B'.w740982 γ) h₀ hi]
  exact w209780.box (_, _) (w209780.box (_, _) m₁.1 (_, _) m₀.1) (_, _) m₀.2

theorem all (hF : ∀ d : v954643 p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.w740982 γ).F d, (B'.w740982 γ).F d) ∈ 𝒦) ∧
      ∀ φ, w736061 p φ → (∀ l < i, φ (e p l) = 0) → ((B.w740982 γ).H φ, (B'.w740982 γ).H φ) ∈ 𝒦 := by
  have out : ∀ (d : v954643 p) (l : ℕ), i ≤ l → d l ≠ 0 → (X.F d, X'.F d) ∈ 𝒦 := fun d l hl h => hF d fun hs => by
    have := Finset.mem_range.1 (hs (Finsupp.mem_support_iff.2 h))
    omega
  have w278090 : ∀ (d : v954643 p) (l : ℕ), i ≤ l → d l ≠ 0 → ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦 := fun d l hl h => by
    filter_upwards [eventually_gt_atTop l] with m hm
    exact ⟨out _ m (by omega) (by simp [w845680]), fun s => out _ l hl (by simpa [w845680, hm.ne] using h)⟩
  refine ⟨fun d hd => ?_, fun φ hφ hi => ?_⟩
  · by_cases hi : d.support ⊆ Finset.range i
    · refine w209780.v532100 hM hN B B' hH hd hi (fun c v w573381 hv' => ?_) γ
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 w573381
      have hdl : d l = 0 := by
        by_contra h
        exact (Finset.mem_range.1 (hi (Finsupp.mem_support_iff.2 h))).not_ge (hv' l hl)
      exact out _ l (hv' l hl) (by simpa [hdl] using hl)
    · obtain ⟨l, hl, w425870⟩ := Finset.not_subset.1 hi
      have hl := Finsupp.mem_support_iff.1 hl
      have w425870 : i ≤ l := by simpa using w425870
      exact (w209780.w118478 hM hN B B' hH ((w689043 l).smul (inv_ne_zero hl)) (w159254 w425870 _)
        (inv_mul_cancel₀ hl) (w278090 d l w425870 hl) γ).1
  · obtain ⟨l, hl⟩ := hφ.w638511
    have w425870 : i ≤ l := not_lt.1 fun h => hl (hi l h)
    exact (w209780.w118478 hM hN B B' hH hφ hi (d := (φ (e p l))⁻¹ • e p l) (by simp [hl])
      (w278090 _ l w425870 (by simp [w845680, hl])) γ).2
end w986027

end w357961.w080701
