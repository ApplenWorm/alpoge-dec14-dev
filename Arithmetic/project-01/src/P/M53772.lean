import P.M44600

set_option autoImplicit false

noncomputable section

open Filter Topology MeasureTheory UniformSpace
open Matrix hiding vec
open scoped ContDiff ComplexOrder

namespace w675311.w776185
namespace w348495
variable {n : ℕ}

theorem v460242 {f g : E n → ℂ} {y : E n} (a : ℂ) (p : DifferentiableAt ℝ f y) (q : DifferentiableAt ℝ g y) :
    fderiv ℝ (fun z => f z + a • g z) y = fderiv ℝ f y + a • fderiv ℝ g y :=
  (p.hasFDerivAt.add (q.hasFDerivAt.const_smul a)).fderiv

theorem w884873 {g g' : E n → w427199 n} {θ θ' : E n → Fin n → ℂ} {y₀ : E n} (a : ℂ) (p : w693941 g θ y₀) (q : w693941 g' θ' y₀) :
    w693941 (fun y => g y + a • g' y) (fun y => θ y + a • θ' y) y₀ := by
  unfold w693941 at p q ⊢
  filter_upwards [p, q] with y p q
  have d : ∀ j, DifferentiableAt ℝ (fun z => θ z j) y := fun j =>
    differentiableAt_pi.1 (p.1.differentiableAt (by simp)) j
  have d' : ∀ j, DifferentiableAt ℝ (fun z => θ' z j) y := fun j =>
    differentiableAt_pi.1 (q.1.differentiableAt (by simp)) j
  have e : ∀ j, fderiv ℝ (fun z => (θ z + a • θ' z) j) y = fderiv ℝ (fun z => θ z j) y + a • fderiv ℝ (fun z => θ' z j) y :=
    fun j => v460242 a (d j) (d' j)
  refine ⟨p.1.add (q.1.const_smul a), fun j k => ?_⟩
  obtain ⟨p1, p2⟩ := p.2 j k
  obtain ⟨w087246, w105579⟩ := q.2 j k
  unfold v024928 at p1 w087246 ⊢
  unfold w044465 at p2 w105579 ⊢
  rw [e j, e k]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul, Matrix.add_apply,
    Matrix.smul_apply] at p1 p2 w087246 w105579 ⊢
  exact ⟨by linear_combination p1 + a * w087246, by linear_combination p2 + a * w105579⟩

theorem w981310 (y₀ : E n) : w693941 (fun _ => (0 : w427199 n)) (fun _ => 0) y₀ :=
  Eventually.of_forall fun y => ⟨contDiffAt_const, fun j k => by simp [v024928, w044465]⟩

theorem w431740 {Z : w990568 n} (g g' : Z.M → w427199 n) (a : ℂ) (c : w289150 n Z.M) :
    w646849 (fun x => g x + a • g' x) c = fun y => w646849 g c y + a • w646849 g' c y := by
  funext y
  simp only [w646849, pull, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

theorem w647756 {Z : w990568 n} (c : w289150 n Z.M) : w646849 (fun _ => (0 : w427199 n)) c = fun _ => 0 := by
  funext y
  simp only [w646849, pull, Matrix.mul_zero, Matrix.zero_mul]

variable {Z₀ Z : w990568 n}

def T (Φ : Z₀.M ≃ₜ Z.M) (x : Z₀.M) (c₀ : w289150 n Z₀.M) (c : w289150 n Z.M) (g₀ : Z₀.M → w427199 n) (g : Z.M → w427199 n)
    (η : Z₀.M → E n →L[ℝ] ℂ) : Prop :=
  ∃ (w930615 θ : E n → Fin n → ℂ) (ψ : E n → ℂ), w693941 (w646849 g₀ c₀) w930615 (c₀ x) ∧ w693941 (w646849 g c) θ (c (Φ x)) ∧
    ∀ᶠ y in 𝓝 (c₀ x), ContDiffAt ℝ ∞ ψ y ∧ w959177 η c₀ y =
      ∑ j, θ (c (Φ (c₀.symm y))) j • (w833574 j ∘L v159054 c₀ (v037707 Φ c) y) - ∑ j, w930615 y j • w833574 j + fderiv ℝ ψ y

variable {Φ : Z₀.M ≃ₜ Z.M} {x : Z₀.M} {c₀ : w289150 n Z₀.M} {c : w289150 n Z.M}

theorem w403760 {g₀ g₀' : Z₀.M → w427199 n} {g g' : Z.M → w427199 n} {η η' : Z₀.M → E n →L[ℝ] ℂ} (a : ℂ) (p : T Φ x c₀ c g₀ g η)
    (q : T Φ x c₀ c g₀' g' η') :
    T Φ x c₀ c (fun x => g₀ x + a • g₀' x) (fun x => g x + a • g' x) (fun x => η x + a • η' x) := by
  obtain ⟨w930615, θ, ψ, p1, p2, w042049⟩ := p
  obtain ⟨w355275, θ', ψ', w087246, w105579, w358612⟩ := q
  refine ⟨fun y => w930615 y + a • w355275 y, fun y => θ y + a • θ' y, fun y => ψ y + a • ψ' y, ?_, ?_, ?_⟩
  · rw [w431740]; exact w884873 a p1 w087246
  · rw [w431740]; exact w884873 a p2 w105579
  filter_upwards [w042049, w358612] with y p q
  refine ⟨p.1.add (q.1.const_smul a), ?_⟩
  have e : w959177 (fun x => η x + a • η' x) c₀ y = w959177 η c₀ y + a • w959177 η' c₀ y := rfl
  rw [e, p.2, q.2, v460242 a (p.1.differentiableAt (by simp)) (q.1.differentiableAt (by simp))]
  simp only [Pi.add_apply, Pi.smul_apply, add_smul, Finset.sum_add_distrib, smul_add, smul_sub, Finset.smul_sum,
    smul_assoc]
  abel

theorem v105993 : T Φ x c₀ c (fun _ => 0) (fun _ => 0) (fun _ => 0) := by
  refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, ?_, ?_, Eventually.of_forall fun y => ⟨contDiffAt_const, ?_⟩⟩
  · rw [w647756]; exact w981310 _
  · rw [w647756]; exact w981310 _
  · simp [w959177]

theorem w689531 {ι : Type} (s : Finset ι) {g₀ : ι → Z₀.M → w427199 n} {g : ι → Z.M → w427199 n} {η : ι → Z₀.M → E n →L[ℝ] ℂ}
    (h : ∀ i, T Φ x c₀ c (g₀ i) (g i) (η i)) :
    T Φ x c₀ c (fun x => ∑ i ∈ s, g₀ i x) (fun x => ∑ i ∈ s, g i x) (fun x => ∑ i ∈ s, η i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using v105993
  | insert i s hi ih => simpa only [Finset.sum_insert hi, one_smul] using w403760 1 (h i) ih

theorem v592540 {A B : w427199 n} {ε : ℝ} (hA : A.PosSemidef) (hB : B.PosDef) (e : 0 < ε) : (A + (ε : ℂ) • B).PosDef :=
  Matrix.PosDef.posSemidef_add hA (hB.smul (by exact_mod_cast e))

theorem w059609 {ι : Type} (s : Finset ι) {A : ι → w427199 n} (h : ∀ i, (A i).PosSemidef) : (∑ i ∈ s, A i).PosSemidef :=
  Finset.sum_induction A _ (fun _ _ a b => a.add b) Matrix.PosSemidef.zero fun i _ => h i

end w348495

open w348495 in
theorem w911609 : w623878 → w496871 → w480528 → w922719 → w015866 := by
  intro h w628036 w517237 w685942 n V _ _ _ G Z K Z₀ K₀ Φ hΦ hs r γ₀ γ hγ
  obtain ⟨η, hη⟩ := hs
  choose ξ hξ using fun i => (hγ i).1
  have key : ∀ x, ∃ (c₀ : w289150 n Z₀.M) (c : w289150 n Z.M), w660551 c₀ ∧ w660551 c ∧ x ∈ c₀.source ∧ Φ x ∈ c.source ∧
      T Φ x c₀ c (fun x => ∑ i, γ₀ i x) (fun x => ∑ i, γ i x) (fun x => ∑ i, ξ i x) ∧ T Φ x c₀ c Z₀.g Z.g η := fun x => by
    obtain ⟨c₀, c, w930615, θ, ψ, a1, a2, a3, w560602, w531508⟩ := hη x
    exact ⟨c₀, c, a1, a2, a3, w560602, w689531 _ fun i => hξ i x c₀ c a1 a2 a3 w560602, w930615, θ, ψ, w531508⟩
  have cont : ∀ {g : E n → w427199 n} {θ y}, w693941 g θ y → ContinuousAt g y := fun p =>
    continuousAt_pi.2 fun j => continuousAt_pi.2 fun k => (((h.E8 n V G).1 _ _ _ p).self_of_nhds.1 j k).continuousAt
  have d₀ := w685942 n Z₀ (fun x => ∑ i, γ₀ i x) fun x => by
    obtain ⟨c₀, c, a1, -, a3, -, ⟨w930615, θ, ψ, p, -⟩, -⟩ := key x
    exact ⟨c₀, a1, a3, cont p⟩
  have d := w685942 n Z (fun x => ∑ i, γ i x) fun z => by
    obtain ⟨x, rfl⟩ := Φ.surjective z
    obtain ⟨c₀, c, -, a2, -, w560602, ⟨w930615, θ, ψ, -, p, -⟩, -⟩ := key x
    exact ⟨c, a2, w560602, cont p⟩
  haveI := K.w907786.1
  haveI := K₀.w907786.1
  have l₀ := w419764.v054060 K₀.μ d₀
  have l := w419764.v054060 K.μ d
  simp only [Complex.ofReal_zero, zero_smul, add_zero] at l₀ l
  refine tendsto_nhds_unique_of_eventuallyEq l₀ l (eventually_mem_nhdsWithin.mono fun ε hε => ?_)
  have e0 : 0 < ε := hε
  have k₀ : w990445 Z₀ fun x => ∑ i, γ₀ i x + (ε : ℂ) • Z₀.g x :=
    ⟨fun x => v592540 (w059609 _ fun i => (hγ i).2.1 x) (Z₀.pos x) e0, fun x => by
      obtain ⟨c₀, c, a1, -, a3, -, p, q⟩ := key x
      obtain ⟨w930615, θ, ψ, p, -⟩ := w403760 (ε : ℂ) p q
      exact ⟨c₀, w930615, a1, a3, p⟩⟩
  have k : w990445 Z fun x => ∑ i, γ i x + (ε : ℂ) • Z.g x :=
    ⟨fun x => v592540 (w059609 _ fun i => (hγ i).2.2 x) (Z.pos x) e0, fun z => by
      obtain ⟨x, rfl⟩ := Φ.surjective z
      obtain ⟨c₀, c, -, a2, -, w560602, p, q⟩ := key x
      obtain ⟨w930615, θ, ψ, -, p, -⟩ := w403760 (ε : ℂ) p q
      exact ⟨c, θ, a2, w560602, p⟩⟩
  obtain ⟨w162143⟩ := (h.w254642 n V G (Z₀.v382633 _ k₀)).1
  obtain ⟨K'⟩ := (h.w254642 n V G (Z.v382633 _ k)).1
  have v := w628036 n V G (Z.v382633 _ k) K' (Z₀.v382633 _ k₀) w162143 Φ hΦ ⟨fun x => ∑ i, ξ i x + (ε : ℂ) • η x, fun x => by
    obtain ⟨c₀, c, a1, a2, a3, w560602, p, q⟩ := key x
    obtain ⟨w930615, θ, ψ, p⟩ := w403760 (ε : ℂ) p q
    exact ⟨c₀, c, w930615, θ, ψ, a1, a2, a3, w560602, p⟩⟩
  have r₀ := (w517237 n V G Z₀ K₀ _ k₀ w162143).1 (fun _ => 1) continuous_const
  have r₁ := (w517237 n V G Z K _ k K').1 (fun _ => 1) continuous_const
  simp only [integral_const, smul_eq_mul, mul_one, one_mul] at r₀ r₁
  exact r₀.symm.trans (v.trans r₁)

end w675311.w776185
