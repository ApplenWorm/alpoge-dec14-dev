import P.M12484
import P.M44677
import P.M32220

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

section Norm

variable {Ω Y : Type} [Field Ω] [AddCommGroup Y] [Module Ω Y] {b : Valuation Ω ℝ≥0} {ν : Y → ℝ≥0}
  {U : Submodule Ω Y}

theorem w488219 (h : v885827 b ν U) : ν 0 = 0 := let ⟨_, _, _, h⟩ := h; h.v558892

theorem w586524 (h : v885827 b ν U) (c : Ω) {φ : Y} (hφ : φ ∈ U) : ν (c • φ) = b c * ν φ := by
  obtain ⟨_, e, rfl, h⟩ := h
  exact h.smul c hφ

theorem w240570 (h : v885827 b ν U) {φ ψ : Y} (hφ : φ ∈ U) (hψ : ψ ∈ U) {r : ℝ≥0} (h1 : ν φ ≤ r) (h2 : ν ψ ≤ r) :
    ν (φ + ψ) ≤ r := by
  obtain ⟨_, e, rfl, h⟩ := h
  exact (h.v707039 hφ hψ).trans (sup_le h1 h2)

theorem w437064 (h : v885827 b ν U) {ι : Type} (s : Finset ι) {φ : ι → Y} {r : ℝ≥0} (hφ : ∀ i ∈ s, φ i ∈ U ∧ ν (φ i) ≤ r) :
    ν (∑ i ∈ s, φ i) ≤ r :=
  (Finset.sum_induction φ (fun z => z ∈ U ∧ ν z ≤ r) (fun _ _ a c => ⟨add_mem a.1 c.1, w240570 h a.1 c.1 a.2 c.2⟩)
    ⟨zero_mem _, by simp [w488219 h]⟩ hφ).2

theorem w460030 (h : v885827 b ν U) {φ : Y} (hφ : φ ∈ U) (h0 : φ ≠ 0) : ∃ c : Ω, c ≠ 0 ∧ b c = ν φ := by
  obtain ⟨r, e, rfl, h⟩ := h
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hφ
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra hn
    push Not at hn
    exact h0 (by simp [hn])
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i, Finset.mem_univ i⟩ fun i => b (a i)
  refine ⟨a j, fun e0 => hi ?_, by rw [h, hj]⟩
  have := Finset.le_sup (f := fun i => b (a i)) (Finset.mem_univ i)
  rw [hj, e0] at this
  simpa using this

theorem w287042 {Y' : Type} [AddCommGroup Y'] [Module Ω Y'] (f : Y →ₗ[Ω] Y') {φ : Y} (hφ : φ ∈ U) :
    v687809 ν f U (f φ) ≤ ν φ :=
  csInf_le' ⟨φ, hφ, rfl, rfl⟩

end Norm

variable {L Ω K W σ : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] [AddCommGroup W] [Module K W]

theorem w790937.v544266 (o : w078915 σ) (i : σ) : ¬w790937 o i i := lt_irrefl _

theorem w790937.trans {o : w078915 σ} {i j k : σ} (h : w790937 o i j) (h' : w790937 o j k) : w790937 o i k := lt_trans h h'

theorem w790937.v333875 (o : w078915 σ) {i j : σ} (h : i ≠ j) : w790937 o i j ∨ w790937 o j i :=
  lt_or_gt_of_ne fun e => h (Finsupp.single_left_injective one_ne_zero (o.toSyn.injective e))

theorem w619639 [IsAlgClosed K] [Fintype σ] (o : w078915 σ) (e : Basis σ K W) (S : σ → Finset K) (h : ∀ i, w534867 (S i)) :
    v887503 L Ω o (Finset.univ.biUnion fun i => (S i).image (· • e i)) e fun i => v510590 K (S i) := fun i => by
  have k : ∀ z ∈ Submodule.span K (e '' {j | w790937 o j i}), e.coord i z = 0 := fun z hz => by
    have := (e.mem_span_image).mp hz
    by_contra hn
    exact w790937.v544266 o i (this (Finsupp.mem_support_iff.mpr hn))
  refine ⟨fun hi => by simpa using k _ hi, fun V _ a => ⟨fun ⟨z, hz, hm⟩ => ?_, fun ha => ⟨0, zero_mem _, ?_⟩⟩⟩
  · have := v522662 (γ' := v115716 (v510590 K (S i)) V) ?_ (v501117 (e.coord i) hm)
    · rw [map_add, k z hz] at this
      simpa using this
    · rintro _ ⟨g, hg, rfl⟩
      obtain ⟨j, s, hs, rfl⟩ : ∃ j, ∃ s ∈ S j, s • e j = g := by simpa using hg
      by_cases hj : j = i
      · subst hj; simpa using w356637 (h j) V hs
      · simp [hj]
  · obtain ⟨s, hs, w410163⟩ := w859990 (K := K) (h i) V
    have es' : V.valuation s = v115716 (v510590 K (S i)) V := w410163
    have s0 : s ≠ 0 := fun e0 => w781220 _ V (by rw [← es', e0, map_zero])
    have : a • e i + 0 = (a / s) • s • e i := by rw [smul_smul, div_mul_cancel₀ _ s0, add_zero]
    rw [this]
    refine w524130 (by simpa using ⟨i, s, hs, rfl⟩) ?_
    rwa [map_div₀, es', div_le_one₀ (w849682 _ V)]

end w439130.w893729.w657597
