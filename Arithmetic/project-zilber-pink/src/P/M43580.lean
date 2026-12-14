module

public import P.M52225

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace w357961.w080701

open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]

variable {M N M' N' : w322504.{0} K}

variable (p) in
structure w986027 (𝒦 : Set (M.F × N.F)) : Prop where
  closed : IsClosed 𝒦
  smul : ∀ (c : ℝ≥0), ∀ x ∈ 𝒦, (c • x.1, c • x.2) ∈ 𝒦
  box : ∀ x ∈ 𝒦, ∀ y ∈ 𝒦, (x.1 ⊞₂ y.1, x.2 ⊞₂ y.2) ∈ 𝒦
  fib : ∀ (z : OnePoint (ZMod p) → M.F) (z' : OnePoint (ZMod p) → N.F) s, (∀ v, (z v, z' v) ∈ 𝒦) →
    (w590955 z (v343061 p s), w590955 z' (v343061 p s)) ∈ 𝒦

theorem w842947 (φ : M.tov747052.Hom N.tov747052)
    (h : ∀ A : M.Sub Unit, w322504.w553964 (M := N) (φ.app Unit A) = w322504.w553964 A)
    (z : OnePoint (ZMod p) → M.F) (t : OnePoint K) :
    w590955 (fun v => w322504.w842033 φ h (z v)) t = w322504.w842033 φ h (w590955 z t) :=
  w761758 (N := Finset.univ.map (v343061 p)) (z := fun v => z (Function.invFun (v343061 p) v))
      (s := t) p φ h

private theorem w360848 {v : v954643 p} {i l : ℕ} (w573381 : v l ≠ 0) (hl : i ≤ l) :
    ¬ v.support ⊆ Finset.range i := fun h =>
  absurd hl (Nat.not_le.2 (Finset.mem_range.1 (h (Finsupp.mem_support_iff.2 w573381))))

private theorem w233251 (m l : ℕ) : e p m l = if m = l then 1 else 0 := by
  simp [e, Finsupp.single_apply]

private theorem w554361 {d : v954643 p} {i : ℕ} (hi : d.support ⊆ Finset.range i) :
    w864331 p i d = 0 := by
  by_contra h
  exact w360848 (i := i) (l := i) (by simpa [w864331] using h) le_rfl hi

private theorem w840673 {d : v954643 p} {i : ℕ} (h₀ : d ≠ 0) (hd : w864331 p i d = 0) :
    LinearIndependent (ZMod p) ![d, e p i] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have ht : t = 0 := by simpa [hd, w049190] using congrArg (w864331 p i) hst
  subst ht
  exact ⟨(smul_eq_zero.1 (by simpa using hst)).resolve_right h₀, rfl⟩

private theorem w754211 {i m : ℕ} (hm : i ≤ m) (s : ZMod p) :
    ∀ l ∈ (e p i + s • e p m).support, i ≤ l := fun l hl => by
  by_contra h
  simp [w233251, show i ≠ l by omega, show m ≠ l by omega] at hl

namespace w986027

variable {𝒦 : Set (M.F × N.F)} (w209780 : w986027 p 𝒦)

include w209780

theorem v663963 (φ : M'.tov747052.Hom M.tov747052)
    (h : ∀ A : M'.Sub Unit, w322504.w553964 (M := M) (φ.app Unit A) = w322504.w553964 A)
    (ψ : N'.tov747052.Hom N.tov747052) (k : ∀ A : N'.Sub Unit, w322504.w553964 (M := N) (ψ.app Unit A) = w322504.w553964 A) :
    w986027 p {x : M'.F × N'.F | (w322504.w842033 φ h x.1, w322504.w842033 ψ k x.2) ∈ 𝒦} := by
  refine ⟨w209780.closed.preimage (((w322504.w483992 φ h).continuous.comp continuous_fst).prodMk
    ((w322504.w483992 ψ k).continuous.comp continuous_snd)), fun c x hx => ?_,
    fun x hx y hy => ?_, fun z z' s hz => ?_⟩
  · simpa only [Set.mem_ofPred_eq, w322504.w919229] using w209780.smul c _ hx
  · simpa only [Set.mem_ofPred_eq, w322504.w127528] using w209780.box _ hx _ hy
  · simpa only [Set.mem_ofPred_eq, w842947] using
      w209780.fib (fun v => w322504.w842033 φ h (z v)) (fun v => w322504.w842033 ψ k (z' v)) s hz

theorem w134811 {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) (n : ℕ) :
    (w901257 x n, w901257 y n) ∈ 𝒦 := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    have ht : (1 / ((n:ℝ) + 2)) ∈ Set.Icc (0:ℝ) 1 :=
      ⟨by positivity, by rw [div_le_one (by positivity)]; linarith [(n.cast_nonneg : (0:ℝ) ≤ n)]⟩
    rw [w901257, w901257, w903466.w918220 _ _ ht, w903466.w918220 _ _ ht]
    exact w209780.box (_ • w901257 x n, _ • w901257 y n) (w209780.smul _ _ ih) (_ • x (n + 1), _ • y (n + 1))
      (w209780.smul _ _ (h (n + 1)))

theorem w672036 {x : ℕ → M.F} {y : ℕ → N.F} (h : ∀ i, (x i, y i) ∈ 𝒦) {u : M.F}
    {v : N.F} (hx : Tendsto (w901257 x) atTop (𝓝 ((1 / 2 : ℝ≥0) • u)))
    (hy : Tendsto (w901257 y) atTop (𝓝 ((1 / 2 : ℝ≥0) • v))) : (u, v) ∈ 𝒦 := by
  have h2 := w209780.smul 2 _ (w209780.closed.mem_of_tendsto (hx.prodMk_nhds hy)
    (Eventually.of_forall (w134811 w209780 h)))
  norm_num [← mul_smul] at h2
  exact h2

variable {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}

theorem v089970 (g g' : w921064 p) : w986027 p {x : M.F × N.F | (a.w392085 g x.1, b.w392085 g' x.2) ∈ 𝒦} :=
  w209780.v663963 _ (a.w553964 g Unit) _ (b.w553964 g' Unit)

variable [IsAlgClosed K] (hM : M.v296260 = 1) (hN : N.v296260 = 1) {X : v287062 a} {X' : v287062 b}
  (B : w882689 X) (B' : w882689 X')

include hM hN

theorem w933840 (g : w921064 p) (hF : ∀ s, (X.F (g.1 (w924615 s)), X'.F (g.1 (w924615 s))) ∈ 𝒦)
    (hH : ∀ s, (X.H (w246182 g (w953457 s)), X'.H (w246182 g (w953457 s))) ∈ 𝒦) (γ s) :
    (a.w392085 g ((B.w740982 γ).w803705 s), b.w392085 g ((B'.w740982 γ).w803705 s)) ∈ 𝒦 := by
  have hg := v089970 w209780 (a := a) (b := b) g g
  have w068746 : ∀ s, (X.w803705 s, X'.w803705 s) ∈ {x : M.F × N.F | (a.w392085 g x.1, b.w392085 g x.2) ∈ 𝒦} :=
    fun s => hg.smul _ _ (hg.box (X.F (w924615 s), X'.F (w924615 s))
      (by change (a.w392085 g _, b.w392085 g _) ∈ 𝒦
          rw [X.w062493 g _ (w888454 s), X'.w062493 g _ (w888454 s)]; exact hF s)
      (X.H (w953457 s), X'.H (w953457 s))
      (by change (a.w392085 g _, b.w392085 g _) ∈ 𝒦
          rw [X.w985462 g _ (w155416 s), X'.w985462 g _ (w155416 s)]; exact hH s))
  exact w882689.w158826 hM hN B B' _ hg.closed hg.smul hg.box w068746
    (fun l t => hg.fib _ _ _ fun v => hg.smul l _ (w068746 v)) γ s

theorem v761929 (g : w921064 p) (n : ℕ)
    (hF : ∀ m > n, ∀ s,
      (X.F ((g * w825630 p 1 m).1 (w924615 s)), X'.F ((g * w825630 p 1 m).1 (w924615 s))) ∈ 𝒦)
    (hH : ∀ m > n, ∀ s,
      (X.H (w246182 (g * w825630 p 1 m) (w953457 s)), X'.H (w246182 (g * w825630 p 1 m) (w953457 s))) ∈ 𝒦)
    (γ) : ((B.w740982 γ).F (g.1 (e p 0)), (B'.w740982 γ).F (g.1 (e p 0))) ∈ 𝒦 ∧
      ((B.w740982 γ).H (w246182 g (w864331 p 0)), (B'.w740982 γ).H (w246182 g (w864331 p 0))) ∈ 𝒦 := by
  have hg := v089970 w209780 (a := a) (b := b) g g
  obtain ⟨hf, hh⟩ := (B.w740982 γ).w674700 n
  obtain ⟨hf', hh'⟩ := (B'.w740982 γ).w674700 n
  have w706694 := w672036 hg ?_ hf hf'
  have w635002 := w672036 hg ?_ hh hh'
  · change (a.w392085 g _, b.w392085 g _) ∈ 𝒦 at w706694 w635002
    rw [v287062.w062493 _ g _ (v107074 0), v287062.w062493 _ g _ (v107074 0)] at w706694
    rw [v287062.w985462 _ g _ (w689043 0), v287062.w985462 _ g _ (w689043 0)] at w635002
    exact ⟨w706694, w635002⟩
  all_goals
    intro l
    change (a.w392085 g _, b.w392085 g _) ∈ 𝒦
    rw [← w696799.w444935, ← w696799.w444935]
    exact w933840 w209780 hM hN B B' _ (hF _ (by omega)) (hH _ (by omega)) γ _

end w986027

theorem w986027.v908891 {𝒦 : Set (M.F × N.F)} (w209780 : w986027 p 𝒦) {a : w696799 (w921064 p) M}
    {b : w696799 (w921064 p) N} [IsAlgClosed K] (hM : M.v296260 = 1) (hN : N.v296260 = 1) {X : v287062 a}
    {X' : v287062 b} (B : w882689 X) (B' : w882689 X') {d : v954643 p} {φ : w042895 p}
    (hφ : w736061 p φ) (hd : φ d = 1)
    (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦)
    (hH : ∀ᶠ m in atTop, ∀ s : ZMod p, (X.H (s • φ - w864331 p m), X'.H (s • φ - w864331 p m)) ∈ 𝒦)
    (w004413 : (X.H φ, X'.H φ) ∈ 𝒦) (γ) :
    ((B.w740982 γ).F d, (B'.w740982 γ).F d) ∈ 𝒦 ∧ ((B.w740982 γ).H φ, (B'.w740982 γ).H φ) ∈ 𝒦 := by
  obtain ⟨g, hg⟩ := w921064.w911203 ![d] ![φ] (by simpa using hφ) (by simpa using hd)
  obtain ⟨hg₀, w801912⟩ : g.1 (e p 0) = d ∧ w246182 g (w864331 p 0) = φ := by simpa using hg 0
  obtain ⟨n, hn⟩ := eventually_atTop.1 ((hF.and hH).and
    (((show ∀ᶠ m in atTop, g.1 (e p m) = e p m from g.2).and (w921064.w343512 g)).and
      (eventually_gt_atTop 1)))
  have key := w986027.v761929 w209780 hM hN B B' g n ?_ ?_ γ
  · rwa [hg₀, w801912] at key
  · intro m hm s
    obtain ⟨⟨⟨w115941, hFs⟩, -⟩, ⟨hgm, -⟩, hm₁⟩ := hn m hm.le
    induction s using OnePoint.rec with
    | infty =>
      rwa [show (g * w825630 p 1 m).1 (w924615 OnePoint.infty) = e p m by
        change g.1 ((w825630 p 1 m).1 (e p 1)) = e p m
        rw [w825630, w525421, Equiv.swap_apply_left, hgm]]
    | coe s =>
      have : (g * w825630 p 1 m).1 (w924615 (s : OnePoint (ZMod p))) = d + s • e p m := by
        change g.1 ((w825630 p 1 m).1 (e p 0 + s • e p 1)) = d + s • e p m
        rw [map_add, map_smul, w825630, w525421, w525421, Equiv.swap_apply_left,
          Equiv.swap_apply_of_ne_of_ne (show (0:ℕ) ≠ 1 by omega) (show (0:ℕ) ≠ m by omega),
          map_add, map_smul, hg₀, hgm]
      exact this ▸ hFs s
  · intro m hm s
    obtain ⟨⟨-, w403411⟩, ⟨-, w672386⟩, hm₁⟩ := hn m hm.le
    have h₀ : w246182 (g * w825630 p 1 m) (w864331 p 0) = φ := by
      change w246182 g (w246182 (w825630 p 1 m) (w864331 p 0)) = φ
      rw [w825630, w659192, Equiv.swap_apply_of_ne_of_ne (show (0:ℕ) ≠ 1 by omega)
          (show (0:ℕ) ≠ m by omega), w801912]
    induction s using OnePoint.rec with
    | infty =>
      change (X.H (w246182 (g * w825630 p 1 m) (w864331 p 0)),
        X'.H (w246182 (g * w825630 p 1 m) (w864331 p 0))) ∈ 𝒦
      exact h₀ ▸ w004413
    | coe s =>
      have : w246182 (g * w825630 p 1 m) (w953457 (s : OnePoint (ZMod p))) = s • φ - w864331 p m := by
        change (s • w864331 p 0 - w864331 p 1) ∘ₗ (g * w825630 p 1 m).1.symm.toLinearMap =
          s • φ - w864331 p m
        rw [LinearMap.sub_comp, LinearMap.smul_comp]
        change s • w246182 (g * w825630 p 1 m) (w864331 p 0) -
          w246182 g (w246182 (w825630 p 1 m) (w864331 p 1)) = _
        rw [h₀, w825630, w659192, Equiv.swap_apply_left, w672386]
      exact this ▸ w403411 s

theorem w736061.w638511 {φ : w042895 p} (h : w736061 p φ) : ∃ l, φ (e p l) ≠ 0 := by
  by_contra h'
  push Not at h'
  refine h.1 (Finsupp.lhom_ext fun l c => ?_)
  have : (Finsupp.single l c : v954643 p) = c • e p l := by simp [e]
  simp [this, h' l]

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem v287062.w299017 {a : w696799 (w921064 p) M} (X : v287062 a) {d d' : v954643 p}
    (h : LinearIndependent (ZMod p) ![d, d']) : X.F (d + d') ⊞₂ X.F d' = X.F d ⊞₂ X.F d' := by
  obtain ⟨φ, hφ, w103759⟩ := w871280 ![d, d'] h
  obtain ⟨g, hg⟩ := w921064.w911203 ![d, d'] φ hφ w103759
  obtain ⟨hg₀, -⟩ := hg 0
  obtain ⟨hg₁, -⟩ := hg 1
  simp at hg₀ hg₁
  have w046396 : ∀ x y, a.w392085 g (x ⊞₂ y) = a.w392085 g x ⊞₂ a.w392085 g y := fun x y => w322504.w127528 _ _ x y
  have w206365 : e p 0 + e p 1 ≠ 0 := fun h => by
    simpa [w233251] using congrArg (fun v : v954643 p => v 0) h
  have key := congrArg (a.w392085 g) X.w357752
  rw [w046396, w046396, X.w062493 g _ w206365, X.w062493 g _ (v107074 1), X.w062493 g _ (v107074 0), map_add, hg₀,
    hg₁] at key
  exact key

omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem w892687 {a : w696799 (w921064 p) M} (X : v287062 a) {d : v954643 p} {i : ℕ} (h₀ : d ≠ 0)
    (hd : w864331 p i d = 0) : X.F d = X.F (d + e p i) ⊞₂ X.F (e p i) ⊞₂ X.H (w864331 p i) := by
  rw [v287062.w299017 X (w840673 h₀ hd)]
  exact ((X.w066619 (w689043 i) (by simp [w049190])).w527326
    (X.w863753.w381038 (w689043 i) (by simp [w049190]) h₀ (Or.inl hd))).symm

namespace w986027

variable {𝒦 : Set (M.F × N.F)} (w209780 : w986027 p 𝒦) {a : w696799 (w921064 p) M} {b : w696799 (w921064 p) N}
  [IsAlgClosed K] (hM : M.v296260 = 1) (hN : N.v296260 = 1) {X : v287062 a} {X' : v287062 b}
  (B : w882689 X) (B' : w882689 X') {i : ℕ}
  (hH : ∀ φ, w736061 p φ → (∀ l < i, φ (e p l) = 0) → (X.H φ, X'.H φ) ∈ 𝒦)

include w209780 hM hN hH

theorem w118478 {d : v954643 p} {φ : w042895 p} (hφ : w736061 p φ) (hi : ∀ l < i, φ (e p l) = 0)
    (hd : φ d = 1) (hF : ∀ᶠ m in atTop, (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧
      ∀ s : ZMod p, (X.F (d + s • e p m), X'.F (d + s • e p m)) ∈ 𝒦) (γ) :
    ((B.w740982 γ).F d, (B'.w740982 γ).F d) ∈ 𝒦 ∧ ((B.w740982 γ).H φ, (B'.w740982 γ).H φ) ∈ 𝒦 := by
  refine w986027.v908891 w209780 hM hN B B' hφ hd hF ?_ (hH φ hφ hi) γ
  filter_upwards [hφ.2, eventually_ge_atTop i] with m w584886 w588651 s
  refine hH _ ⟨fun h₀ => ?_, ?_⟩ fun l hl => ?_
  · have := LinearMap.congr_fun h₀ (e p m)
    simp [w584886, w049190] at this
  · filter_upwards [hφ.2, eventually_gt_atTop m] with n w487160 hmn
    simp [w487160, w049190, hmn.ne]
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, hi l hl, w049190]
    simp [(hl.trans_le w588651).ne']

theorem v532100 {d₀ : v954643 p} (h₀ : d₀ ≠ 0) (hi : d₀.support ⊆ Finset.range i)
    (hF : ∀ (c : ZMod p) (d : v954643 p), d ≠ 0 → (∀ l ∈ d.support, i ≤ l) →
      (X.F (c • d₀ + d), X'.F (c • d₀ + d)) ∈ 𝒦)
    (γ) : ((B.w740982 γ).F d₀, (B'.w740982 γ).F d₀) ∈ 𝒦 := by
  have hd₀ := w554361 hi
  have w257393 : ∀ l < i, w864331 p i (e p l) = 0 := fun l hl => by simp [w049190, hl.ne']
  have w286148 := fun c : ZMod p =>
    w118478 w209780 hM hN B B' hH (d := c • d₀ + e p i) (w689043 i) w257393
      (by simp [hd₀, w049190])
      (Filter.eventually_atTop.2 ⟨i + 1, fun m hm => ⟨by
        have h := hF 0 (e p m) (v107074 m) fun l hl => by
          simp [e] at hl; omega
        rwa [zero_smul, zero_add] at h, fun s => by
        have hne' : e p i + s • e p m ≠ 0 := fun h => by
          simpa [w049190, show i ≠ m by omega] using congrArg (w864331 p i) h
        have h := hF c _ hne' (w754211 (by omega) s)
        rwa [← add_assoc] at h⟩⟩) γ
  obtain ⟨h₁, h₂⟩ := w286148 1
  have h₀' := (w286148 0).1
  simp only [one_smul, zero_smul, zero_add] at h₁ h₀'
  rw [w892687 (B.w740982 γ) h₀ hd₀, w892687 (B'.w740982 γ) h₀ hd₀]
  have h3 := w209780.box _ (w209780.box _ h₁ _ h₀') _ h₂
  dsimp only at h3
  exact h3

theorem all (hF : ∀ d : v954643 p, ¬ d.support ⊆ Finset.range i → (X.F d, X'.F d) ∈ 𝒦) (γ) :
    (∀ d, d ≠ 0 → ((B.w740982 γ).F d, (B'.w740982 γ).F d) ∈ 𝒦) ∧
      ∀ φ, w736061 p φ → (∀ l < i, φ (e p l) = 0) → ((B.w740982 γ).H φ, (B'.w740982 γ).H φ) ∈ 𝒦 := by
  have w965006 : ∀ {v : v954643 p} {l : ℕ}, i ≤ l → v l ≠ 0 → ∀ᶠ m in Filter.atTop,
      (X.F (e p m), X'.F (e p m)) ∈ 𝒦 ∧ ∀ s : ZMod p,
          (X.F (v + s • e p m), X'.F (v + s • e p m)) ∈ 𝒦 :=
    fun {v l} hl w573381 => Filter.eventually_atTop.2 ⟨l + 1, fun m hm =>
      ⟨hF _ (w360848 (l := m) (by simp [w233251]) (by omega)),
        fun s => hF _ (w360848 (l := l)
          (by simpa [w233251, show m ≠ l by omega] using w573381) hl)⟩⟩
  refine ⟨fun d h₀ => ?_, fun φ hφ w096076 => ?_⟩
  · by_cases hsub : d.support ⊆ Finset.range i
    · refine v532100 w209780 hM hN B B' hH h₀ hsub (fun c d' hd' hsupp => hF _ ?_) γ
      obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hd'
      have hdl : d l = 0 := by_contra fun h => w360848 h (hsupp l hl) hsub
      exact w360848 (l := l) (by simpa [hdl] using Finsupp.mem_support_iff.1 hl)
        (hsupp l hl)
    · obtain ⟨l, hl, hli⟩ := Finset.not_subset.1 hsub
      have w425870 : i ≤ l := by simpa using hli
      have w573381 : d l ≠ 0 := Finsupp.mem_support_iff.1 hl
      exact (w118478 w209780 hM hN B B' hH ((w689043 l).smul (inv_ne_zero w573381))
        (fun k hk => by simp [w049190, show l ≠ k by omega]) (by simp [w864331, w573381])
            (w965006 w425870 w573381) γ).1
  · obtain ⟨l, hl⟩ := w736061.w638511 hφ
    have w425870 : i ≤ l := by_contra fun h => hl (w096076 l (by omega))
    exact (w118478 w209780 hM hN B B' hH (d := (φ (e p l))⁻¹ • e p l) hφ w096076
      (by simp [hl]) (w965006 w425870 (by simpa [w233251] using hl)) γ).2

end w986027

end w357961.w080701
