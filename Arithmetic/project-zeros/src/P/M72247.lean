module

public import P.M94857

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {P : Set X} {x y z u u' : X}
  {φ ψ : X → ℝ}

omit [v767560 X] in
theorem w904157 (hx : x ∈ P) (hy : y ∈ P) (h : ∀ z ∈ P, w530770 z x = w530770 z y) : x = y := by
  refine dist_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp ?_)
  linarith [h x hx, h y hy, v758105 x y, w206583 x, w206583 y, w044525 x y]

private theorem w760562 {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {u : σ → X} {c : σ → A} :
    ∀ l : List σ, (∀ i ∈ l, r (u i) (c i)) → r ((l.map u).foldr (· ⊞₂ ·) 0) (l.map c).sum
  | [], _ => zero
  | a :: l, h => add _ _ _ _ (h a (by simp)) (w760562 zero add l fun i hi => h i (by simp [hi]))

theorem w134641 {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {s : Finset σ} {u : σ → X} {c : σ → A}
    (h : ∀ i ∈ s, r (u i) (c i)) : r (w381257 s u) (∑ i ∈ s, c i) := by
  simpa only [w381257, Finset.sum_map_toList] using
    w760562 zero add s.toList fun i hi => h i (Finset.mem_toList.mp hi)

theorem w438877 {Y : Type} [MetricSpace Y] [w903466 Y] [v767560 Y] {K : Set X} (hK : w248633 K)
    {f : X → Y}
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y) {u : ℕ → X} (hu : ∀ i, u i ∈ K) (N : ℕ) :
    f (w199037 u N) = w199037 (fun i => f (u i)) N := by
  have : v767560 K := hK.v257266
  have : Nonempty K := ⟨⟨u 0, hu 0⟩⟩
  have : Nonempty Y := ⟨f (u 0)⟩
  have h0 : ∀ i ∈ Finset.range (N + 1), 0 ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have h1 : ∑ i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by simp; field_simp
  have w573381 := w864220 _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 isometry_subtype_coe
  have hi : Isometry fun p : K => f p := Isometry.of_dist_eq fun p q => hf p p.2 q q.2
  exact (congrArg f w573381.symm).trans (w864220 _ _ _ h0 h1 hi)

structure w302273 (P : Set X) (x : X) (φ : X → ℝ) : Prop where
  mem : x ∈ P
  w360990 : ∀ z ∈ P, w530770 z x = φ z
  w224517 : ∃ x' ∈ P, ∀ z ∈ P, w530770 z x' = -φ z

namespace w302273
theorem w535709 (h : w302273 P x φ) : ∃ x', x ⊞₂ x' = 0 ∧ ∀ z ∈ P, w903466.w478944 x x' z := by
  obtain ⟨x', hx', e'⟩ := h.w224517
  have h1 := h.w360990 x h.mem
  have h2 := e' x h.mem
  refine ⟨x', w097547 ((pow_left_inj₀ (w603083 _) (w603083 _) two_ne_zero).mp ?_)
    (by linarith [w206583 x]), fun z hz => ?_⟩
  · linarith [w206583 x, w206583 x', h.w360990 x' hx', e' x' hx', w044525 x x']
  simp [w903466.w478944, h.w360990 z hz, e' z hz]

omit [v767560 X] in
theorem w494991 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, w903466.w478944 n n' z) :
    w302273 P n fun z => w530770 z n :=
  ⟨hn, fun _ _ => rfl, n', hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz)⟩

omit [v767560 X] in
theorem w615383 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, w903466.w478944 n n' z) :
    w302273 P n' fun z => -w530770 z n :=
  ⟨hn', fun z hz => eq_neg_of_add_eq_zero_right (h z hz), n, hn, fun _ _ => (neg_neg _).symm⟩

omit [v767560 X] in
theorem congr (h : w302273 P x φ) (e : ∀ z ∈ P, φ z = ψ z) : w302273 P x ψ :=
  let ⟨x', hx', e'⟩ := h.w224517
  ⟨h.mem, fun z hz => (h.w360990 z hz).trans (e z hz), x', hx', fun z hz => by
    rw [e' z hz, e z hz]⟩

omit [v767560 X] in
theorem v633342 (h : w302273 P x φ) (h' : w302273 P y ψ) (e : ∀ z ∈ P, φ z = ψ z) : x = y :=
  w904157 h.mem h'.mem fun z hz => by rw [h.w360990 z hz, h'.w360990 z hz, e z hz]

theorem w828581 (h : w302273 P x φ) (hu : u ∈ P) (hz : z ∈ P) :
    w530770 z (u ⊞₂ x) = w530770 z u + w530770 z x :=
  let ⟨_, ho, hp⟩ := h.w535709
  (hp u hu).w828581 ho (hp z hz)

theorem v084743 (h : w302273 P x φ) (hu : u ∈ P) (hu' : u' ∈ P) : u ⊞₂ u' ⊞₂ x = u ⊞₂ (u' ⊞₂ x) :=
  let ⟨_, ho, hp⟩ := h.w535709
  (hp u hu).v084743 ho (hp u' hu')

theorem w455863 (h : w302273 P x φ) {v : ℕ → X} (w573381 : ∀ i, v i ∈ P) (N : ℕ) :
    w199037 v N ⊞₂ x = w199037 (fun i => v i ⊞₂ x) N :=
  let ⟨_, ho, hp⟩ := h.w535709
  w438877 (w076971 ho) (f := (· ⊞₂ x)) (fun _ ha _ hb => w478944.w933315 ho ha hb)
    (fun i => hp _ (w573381 i)) N

variable (hP : w848504 P)
include hP
theorem v665726 : w302273 P 0 fun _ => 0 :=
  ⟨hP.zero, fun z _ => w087532 z, 0, hP.zero, fun z _ => by simp⟩

theorem smul (h : w302273 P x φ) (c : ℝ≥0) : w302273 P (c • x) fun z => c * φ z :=
  let ⟨x', hx', e'⟩ := h.w224517
  ⟨hP.smul c x h.mem, fun z hz => by rw [w659468, h.w360990 z hz], c • x',
    hP.smul c x' hx', fun z hz => by rw [w659468, e' z hz, mul_neg]⟩

theorem box (h : w302273 P x φ) (h' : w302273 P y ψ) : w302273 P (x ⊞₂ y) fun z => φ z + ψ z := by
  obtain ⟨x', hx', e⟩ := h.w224517
  obtain ⟨y', hy', e'⟩ := h'.w224517
  have g' : w302273 P y' fun z => -ψ z :=
    ⟨hy', e', y, h'.mem, fun z hz => by rw [h'.w360990 z hz, neg_neg]⟩
  refine ⟨hP.box x h.mem y h'.mem, fun z hz => ?_, x' ⊞₂ y', hP.box x' hx' y' hy', fun z hz => ?_⟩
  · rw [h'.w828581 h.mem hz, h.w360990 z hz, h'.w360990 z hz]
  · rw [g'.w828581 hx' hz, e z hz, e' z hz, neg_add]

theorem w381257 {σ : Type} {s : Finset σ} {v : σ → X} {χ : σ → X → ℝ}
    (h : ∀ i ∈ s, w302273 P (v i) (χ i)) : w302273 P (w381257 s v) fun z => ∑ i ∈ s, χ i z :=
  (w134641 (r := fun x (φ : X → ℝ) => w302273 P x φ) (w302273.v665726 hP)
    (fun _ _ _ _ a b => w302273.box hP a b) h).congr fun z _ => Finset.sum_apply z s χ

theorem w499190 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, w903466.w478944 n n' z) (α : ℝ) :
    w302273 P (w499190 n n' α) fun z => α * w530770 z n := by
  refine (w302273.box hP (w302273.smul hP (w494991 hn hn' h) α.toNNReal)
    (w302273.smul hP (w615383 hn hn' h) (-α).toNNReal)).congr fun z _ => ?_
  simp only [Real.coe_toNNReal']
  linear_combination w530770 z n * max_zero_sub_max_neg_zero_eq_self α

theorem w703333 (h : w302273 P x φ) (h' : w302273 P y ψ) (hu : u ∈ P) (hu' : u' ∈ P) :
    (u ⊞₂ x) ⊞₂ (u' ⊞₂ y) = (u ⊞₂ u') ⊞₂ (x ⊞₂ y) := by
  rw [← h'.v084743 (hP.box u hu x h.mem) hu', w661912 (u ⊞₂ x) u', ← h.v084743 hu' hu, w661912 u' u,
    h'.v084743 (hP.box u hu u' hu') h.mem]
end w302273

end w357961.w080701
