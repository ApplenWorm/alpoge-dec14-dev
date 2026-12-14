module

public import P.M94857

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X] {P : Set X} {x y z u u' : X} {φ ψ : X → ℝ}

omit [v767560 X] in
theorem w904157 (hx : x ∈ P) (hy : y ∈ P) (h : ∀ z ∈ P, w530770 z x = w530770 z y) : x = y := by
  refine dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ?_)
  rw [v758105, ← w206583, ← w206583, h x hx, ← h y hy, w044525 y x]
  ring

theorem w134641 {σ A : Type} [AddCommMonoid A] {r : X → A → Prop} (zero : r 0 0)
    (add : ∀ x a y b, r x a → r y b → r (x ⊞₂ y) (a + b)) {s : Finset σ} {u : σ → X} {c : σ → A}
    (h : ∀ i ∈ s, r (u i) (c i)) : r (w381257 s u) (∑ i ∈ s, c i) := by
  have list : ∀ l : List σ, (∀ i ∈ l, r (u i) (c i)) → r ((l.map u).foldr (· ⊞₂ ·) 0) (l.map c).sum := by
    intro l
    induction l with
    | nil => exact fun _ => zero
    | cons a l ih =>
      exact fun hl => add _ _ _ _ (hl a List.mem_cons_self) (ih fun i hi => hl i (List.mem_cons_of_mem a hi))
  rw [← Finset.sum_map_toList]
  exact list _ fun i hi => h i (Finset.mem_toList.1 hi)

theorem w438877 {Y : Type} [MetricSpace Y] [w903466 Y] [v767560 Y] {K : Set X} (hK : w248633 K) {f : X → Y}
    (hf : ∀ x ∈ K, ∀ y ∈ K, dist (f x) (f y) = dist x y) {u : ℕ → X} (hu : ∀ i, u i ∈ K) (N : ℕ) :
    f (w199037 u N) = w199037 (fun i => f (u i)) N := by
  have := hK.v257266
  have : Nonempty K := hK.ne.to_subtype
  have h0 : ∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ) := fun _ _ => by positivity
  have h1 : ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    field_simp
  have iso : Isometry fun x : K => f x := Isometry.of_dist_eq fun x y => hf x x.2 y y.2
  have e₁ := w864220 _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 isometry_subtype_coe
  have e₂ := w864220 _ _ (fun i => (⟨u i, hu i⟩ : K)) h0 h1 iso
  rw [w199037, w199037, ← e₂, e₁]

structure w302273 (P : Set X) (x : X) (φ : X → ℝ) : Prop where
  mem : x ∈ P
  w360990 : ∀ z ∈ P, w530770 z x = φ z
  w224517 : ∃ x' ∈ P, ∀ z ∈ P, w530770 z x' = -φ z

namespace w302273
theorem w535709 (h : w302273 P x φ) : ∃ x', x ⊞₂ x' = 0 ∧ ∀ z ∈ P, w903466.w478944 x x' z := by
  obtain ⟨x', hx', e⟩ := h.w224517
  have cross : w530770 x x' = -w225675 x ^ 2 := by rw [e x h.mem, ← h.w360990 x h.mem, w206583]
  have sq : w225675 x' ^ 2 = w225675 x ^ 2 := by
    rw [← w206583, e x' hx', ← h.w360990 x' hx', w044525, cross, neg_neg]
  exact ⟨x', w097547 ((sq_eq_sq₀ (w603083 _) (w603083 _)).1 sq) cross.le,
    fun z hz => by rw [w903466.w478944, h.w360990 z hz, e z hz, add_neg_cancel]⟩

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
  ⟨h.mem, fun z hz => (h.w360990 z hz).trans (e z hz),
    h.w224517.imp fun _ hx' => ⟨hx'.1, fun z hz => by rw [hx'.2 z hz, e z hz]⟩⟩

omit [v767560 X] in
theorem v633342 (h : w302273 P x φ) (h' : w302273 P y ψ) (e : ∀ z ∈ P, φ z = ψ z) : x = y :=
  w904157 h.mem h'.mem fun z hz => by rw [h.w360990 z hz, h'.w360990 z hz, e z hz]

theorem w828581 (h : w302273 P x φ) (hu : u ∈ P) (hz : z ∈ P) : w530770 z (u ⊞₂ x) = w530770 z u + w530770 z x :=
  let ⟨_, o, k⟩ := h.w535709
  w903466.w478944.w828581 o (k u hu) (k z hz)

theorem v084743 (h : w302273 P x φ) (hu : u ∈ P) (hu' : u' ∈ P) : u ⊞₂ u' ⊞₂ x = u ⊞₂ (u' ⊞₂ x) :=
  let ⟨_, o, k⟩ := h.w535709
  w903466.w478944.v084743 o (k u hu) (k u' hu')

theorem w455863 (h : w302273 P x φ) {v : ℕ → X} (w573381 : ∀ i, v i ∈ P) (N : ℕ) :
    w199037 v N ⊞₂ x = w199037 (fun i => v i ⊞₂ x) N :=
  let ⟨_, o, k⟩ := h.w535709
  w438877 (f := (· ⊞₂ x)) (w076971 o) (fun _ ha _ hb => w903466.w478944.w933315 o ha hb) (fun i => k _ (w573381 i)) N

variable (hP : w848504 P)
include hP
theorem v665726 : w302273 P 0 fun _ => 0 :=
  ⟨hP.zero, fun z _ => w087532 z, 0, hP.zero, fun z _ => by rw [w087532, neg_zero]⟩

theorem smul (h : w302273 P x φ) (c : ℝ≥0) : w302273 P (c • x) fun z => c * φ z := by
  obtain ⟨x', hx', e⟩ := h.w224517
  exact ⟨hP.smul c x h.mem, fun z hz => by rw [w659468, h.w360990 z hz], c • x', hP.smul c x' hx',
    fun z hz => by rw [w659468, e z hz, mul_neg]⟩

theorem box (h : w302273 P x φ) (h' : w302273 P y ψ) : w302273 P (x ⊞₂ y) fun z => φ z + ψ z := by
  obtain ⟨x', hx', e⟩ := h.w224517
  obtain ⟨y', hy', e'⟩ := h'.w224517
  have w777676 : w302273 P y' fun z => -ψ z :=
    ⟨hy', e', y, h'.mem, fun z hz => by rw [h'.w360990 z hz, neg_neg]⟩
  exact ⟨hP.box x h.mem y h'.mem, fun z hz => by rw [h'.w828581 h.mem hz, h.w360990 z hz, h'.w360990 z hz],
    x' ⊞₂ y', hP.box x' hx' y' hy', fun z hz => by rw [w777676.w828581 hx' hz, e z hz, e' z hz, neg_add]⟩

theorem w381257 {σ : Type} {s : Finset σ} {v : σ → X} {χ : σ → X → ℝ} (h : ∀ i ∈ s, w302273 P (v i) (χ i)) :
    w302273 P (w381257 s v) fun z => ∑ i ∈ s, χ i z :=
  (w134641 (r := w302273 P) (v665726 hP) (fun _ _ _ _ => box hP) h).congr fun z _ => Finset.sum_apply z s χ

theorem w499190 {n n' : X} (hn : n ∈ P) (hn' : n' ∈ P) (h : ∀ z ∈ P, w903466.w478944 n n' z) (α : ℝ) :
    w302273 P (w499190 n n' α) fun z => α * w530770 z n := by
  refine (((w494991 hn hn' h).smul hP _).box hP ((w615383 hn hn' h).smul hP _)).congr fun z _ => ?_
  rw [Real.coe_toNNReal', Real.coe_toNNReal', mul_neg, ← sub_eq_add_neg, ← sub_mul, max_zero_sub_max_neg_zero_eq_self]

theorem w703333 (h : w302273 P x φ) (h' : w302273 P y ψ) (hu : u ∈ P) (hu' : u' ∈ P) :
    (u ⊞₂ x) ⊞₂ (u' ⊞₂ y) = (u ⊞₂ u') ⊞₂ (x ⊞₂ y) := by
  rw [← h'.v084743 (hP.box u hu x h.mem) hu', w661912 (u ⊞₂ x) u', ← h.v084743 hu' hu, w661912 u' u,
    h'.v084743 (hP.box u hu u' hu') h.mem]
end w302273

end w357961.w080701
