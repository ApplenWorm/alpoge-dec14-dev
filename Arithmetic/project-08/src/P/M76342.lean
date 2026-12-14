module
public import P.M28044

@[expose] public section

noncomputable section
namespace w387988.w875162
open MvPowerSeries

namespace w974887

theorem w612755 {φ : (Fin 2 → ℂ) → ℂ} : φ ∈ w112260 ↔ AnalyticOnNhd ℂ φ Set.univ := Iff.rfl

theorem w408979 {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ w112260) (y : Fin 2 → ℂ) : (fun z => φ (z + y)) ∈ w112260 :=
  fun z _ => by
    have hy : AnalyticAt ℂ (fun w : Fin 2 → ℂ => w + y) z := analyticAt_id.add analyticAt_const
    exact AnalyticAt.comp (g := φ) (f := fun w => w + y) (hφ _ trivial) hy

def w504527 (i : Fin 2) (G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (p : (Fin 2 → ℂ) × (Fin 2 → ℂ)) : ℂ :=
  fderiv ℂ G p (0, Pi.single i 1)

theorem w751424 {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2) :
    AnalyticOnNhd ℂ (w504527 i G) Set.univ := fun p _ =>
  (ContinuousLinearMap.apply ℂ ℂ ((0 : Fin 2 → ℂ), (Pi.single i 1 : Fin 2 → ℂ))).analyticAt _ |>.comp
    (hG.fderiv p trivial)

theorem w951481 {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2) (n : ℕ) :
    AnalyticOnNhd ℂ ((w504527 i)^[n] G) Set.univ := by
  induction n with
  | zero => exact hG
  | succ n ih => rw [Function.iterate_succ_apply']; exact w751424 ih i

theorem w352312 {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ) (i : Fin 2)
    (a : Fin 2 → ℂ) : w693501 i (fun ε => G (a, ε)) = fun ε => w504527 i G (a, ε) := by
  funext ε
  have h := (hG (a, ε) trivial).differentiableAt.hasFDerivAt.comp ε (hasFDerivAt_prodMk_right a ε)
  unfold w693501 w504527
  rw [show (fun ε => G (a, ε)) = G ∘ fun ε => (a, ε) from rfl, h.fderiv]
  rfl

theorem w286957 {G : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hG : AnalyticOnNhd ℂ G Set.univ)
    (i : Fin 2) (n : ℕ) (a : Fin 2 → ℂ) :
    (w693501 i)^[n] (fun ε => G (a, ε)) = fun ε => (w504527 i)^[n] G (a, ε) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, w352312 (w951481 hG i n), Function.iterate_succ_apply']

def w380061 (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (μ : Fin 2 →₀ ℕ) (a : Fin 2 → ℂ) : ℂ :=
  coeff μ (w324956 0 fun ε => U (a, ε))

theorem w346014 {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (hU : AnalyticOnNhd ℂ U Set.univ) (μ : Fin 2 →₀ ℕ) :
    w380061 U μ ∈ w112260 := by
  have e : w380061 U μ = fun a => (((μ 0).factorial * (μ 1).factorial : ℕ) : ℂ)⁻¹ *
      (w504527 0)^[μ 0] ((w504527 1)^[μ 1] U) (a, 0) := by
    funext a
    change _ * (w693501 0)^[μ 0] ((w693501 1)^[μ 1] fun ε => U (a, ε)) 0 = _
    rw [w286957 hU, w286957 (w951481 hU 1 _)]
  rw [e]
  intro a _
  have hp : AnalyticAt ℂ (fun b : Fin 2 → ℂ => (b, (0 : Fin 2 → ℂ))) a := analyticAt_id.prod analyticAt_const
  exact analyticAt_const.mul (AnalyticAt.comp (f := fun b : Fin 2 → ℂ => (b, (0 : Fin 2 → ℂ)))
    (w951481 (w951481 hU 1 _) 0 _ (a, 0) trivial) hp)

def w786985 (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) : w599573 (w599573 ℂ) := fun μ => w324956 0 (w380061 U μ)

theorem w841202 (U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ) (μ : Fin 2 →₀ ℕ) :
    coeff μ (w786985 U) = w324956 0 (w380061 U μ) := rfl

theorem w388288 (x : Fin 2 → ℂ) (φ : (Fin 2 → ℂ) → ℂ) : constantCoeff (w324956 x φ) = φ x := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change ((((0 : Fin 2 →₀ ℕ) 0).factorial * ((0 : Fin 2 →₀ ℕ) 1).factorial : ℕ) : ℂ)⁻¹ *
    (w693501 0)^[(0 : Fin 2 →₀ ℕ) 0] ((w693501 1)^[(0 : Fin 2 →₀ ℕ) 1] φ) x = φ x
  simp

theorem w744355 {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ} (w416294 : U 0 ≠ 0) : IsUnit (w786985 U) := by
  rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, w841202, isUnit_iff_constantCoeff,
    w388288, w380061, coeff_zero_eq_constantCoeff_apply, w388288]
  rw [Prod.zero_eq_mk] at w416294
  exact isUnit_iff_ne_zero.2 w416294

section Laws
variable (L : w914200)
include L

theorem w871760 (x : Fin 2 → ℂ) {φ ψ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ w112260) (hψ : ψ ∈ w112260) :
    w324956 x (φ * ψ) = w324956 x φ * w324956 x ψ := by
  obtain ⟨⟨ι, -, hι⟩, -⟩ := L x
  have h := hι (⟨φ, hφ⟩ * ⟨ψ, hψ⟩)
  rw [map_mul, hι, hι] at h
  exact h.symm

theorem w963453 (x : Fin 2 → ℂ) {κ : Type} (s : Finset κ) (c : κ → ℂ) {φ : κ → (Fin 2 → ℂ) → ℂ}
    (hφ : ∀ i, φ i ∈ w112260) : w324956 x (∑ i ∈ s, c i • φ i) = ∑ i ∈ s, c i • w324956 x (φ i) := by
  obtain ⟨⟨ι, -, hι⟩, -⟩ := L x
  have e : ((∑ i ∈ s, c i • (⟨φ i, hφ i⟩ : w112260) : w112260) : (Fin 2 → ℂ) → ℂ) = ∑ i ∈ s, c i • φ i := by simp
  rw [← e, ← hι, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, hι]

theorem w682978 (x : Fin 2 → ℂ) {κ : Type} (s : Finset κ) {φ : κ → (Fin 2 → ℂ) → ℂ} (hφ : ∀ i, φ i ∈ w112260) :
    w324956 x (∑ i ∈ s, φ i) = ∑ i ∈ s, w324956 x (φ i) := by
  simpa using w963453 L x s (fun _ => 1) hφ

theorem w473091 (x : Fin 2 → ℂ) (i : Fin 2) (n : ℕ) {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ w112260) :
    (w693501 i)^[n] φ ∈ w112260 ∧ w324956 x ((w693501 i)^[n] φ) = (pderiv i)^[n] (w324956 x φ) := by
  induction n with
  | zero => exact ⟨hφ, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨h₁, h₂⟩ := ((L x).2 _ ih.1).1 i
    exact ⟨h₁, h₂.trans (congrArg _ ih.2)⟩

theorem w957485 (x₀ : Fin 2 → ℂ) {f : (Fin 2 → ℂ) → ℂ} (hf : f ∈ w112260) (ν : Fin 2 →₀ ℕ) :
    (fun a => coeff ν (w324956 (x₀ + a) f)) ∈ w112260 ∧
      w324956 0 (fun a => coeff ν (w324956 (x₀ + a) f)) = coeff ν (shift (w324956 x₀ f)) := by
  obtain ⟨m₁, j₁⟩ := w473091 L x₀ 1 (ν 1) hf
  obtain ⟨m₀, j₀⟩ := w473091 L x₀ 0 (ν 0) m₁
  have e : (fun a => coeff ν (w324956 (x₀ + a) f)) = (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ •
      fun a => (w693501 0)^[ν 0] ((w693501 1)^[ν 1] f) (a + x₀) := by
    funext a
    change (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ * (w693501 0)^[ν 0] ((w693501 1)^[ν 1] f) (x₀ + a) =
      (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹ * (w693501 0)^[ν 0] ((w693501 1)^[ν 1] f) (a + x₀)
    rw [add_comm]
  have m := w408979 m₀ x₀
  refine ⟨e ▸ Subalgebra.smul_mem _ m _, ?_⟩
  have h := w963453 L 0 {()} (fun _ => (((ν 0).factorial * (ν 1).factorial : ℕ) : ℂ)⁻¹) (fun _ => m)
  simp only [Finset.sum_singleton] at h
  rw [e, h, ((L 0).2 _ m₀).2.1 x₀, zero_add, j₀, j₁]
  rfl

theorem w047279 {φ : (Fin 2 → ℂ) → ℂ} (hφ : φ ∈ w112260) (y : Fin 2 → ℂ) :
    w324956 0 (fun z => φ (z + y)) = w324956 y φ := by
  rw [((L 0).2 φ hφ).2.1 y, zero_add]

theorem w499260 {κ : Type} [Fintype κ] {f : (Fin 2 → ℂ) → ℂ} {U : (Fin 2 → ℂ) × (Fin 2 → ℂ) → ℂ}
    {g h : κ → (Fin 2 → ℂ) → ℂ} {x₀ x : Fin 2 → ℂ} (hf : f ∈ w112260) (hU : AnalyticOnNhd ℂ U Set.univ)
    (hh : ∀ i, h i ∈ w112260) (hfg : ∀ a ε, f (x₀ + a + ε) * U (a, ε) = ∑ i, g i a * h i (x + ε)) (a : Fin 2 → ℂ) :
    w324956 (x₀ + a) f * w324956 0 (fun ε => U (a, ε)) = ∑ i, g i a • w324956 x (h i) := by
  have m : (fun ε => U (a, ε)) ∈ w112260 := fun ε _ => by
    have hp : AnalyticAt ℂ (fun e : Fin 2 → ℂ => (a, e)) ε := analyticAt_const.prod analyticAt_id
    exact AnalyticAt.comp (g := U) (f := fun e : Fin 2 → ℂ => (a, e)) (hU _ trivial) hp
  have e₁ : (fun ε => f (x₀ + a + ε) * U (a, ε)) = (fun ε => f (ε + (x₀ + a))) * fun ε => U (a, ε) := by
    funext ε; simp [add_comm]
  have e₂ : (fun ε => ∑ i, g i a * h i (x + ε)) = ∑ i, g i a • fun ε => h i (ε + x) := by
    funext ε; simp [add_comm]
  have k := congrArg (w324956 0) (funext (hfg a))
  rw [e₁, e₂, w871760 L 0 (w408979 hf _) m, w963453 L 0 _ _ fun i => w408979 (hh i) x,
    w047279 L hf] at k
  rw [k]
  exact Finset.sum_congr rfl fun i _ => by rw [w047279 L (hh i)]

end Laws

theorem w196776 (L : w914200) : w498489 := by
  intro κ _ f U g h x₀ x hf hU w416294 hgh hfg
  refine ⟨w786985 U, w744355 w416294, MvPowerSeries.ext fun μ => ?_⟩
  have w871141 := fun ν => (w957485 L x₀ hf ν).1
  have key : (∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, (fun a => coeff p.1 (w324956 (x₀ + a) f)) * w380061 U p.2) =
      ∑ i, coeff μ (w324956 x (h i)) • g i := by
    funext a
    have k := congrArg (coeff μ) (w499260 L hf hU (fun i => (hgh i).2) hfg a)
    rw [coeff_mul, map_sum] at k
    simp only [Finset.sum_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, w380061, coeff_smul] at k ⊢
    rw [k]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  calc coeff μ (shift (w324956 x₀ f) * w786985 U)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, w324956 0 (fun a => coeff p.1 (w324956 (x₀ + a) f)) * w324956 0 (w380061 U p.2) := by
        rw [coeff_mul]
        exact Finset.sum_congr rfl fun p _ => by rw [(w957485 L x₀ hf p.1).2, w841202]
    _ = w324956 0 (∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, (fun a => coeff p.1 (w324956 (x₀ + a) f)) * w380061 U p.2) := by
        rw [w682978 L 0 (Finset.HasAntidiagonal.antidiagonal μ)
          (φ := fun p : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ) => (fun a => coeff p.1 (w324956 (x₀ + a) f)) * w380061 U p.2)
          fun p => Subalgebra.mul_mem _ (w871141 p.1) (w346014 hU p.2)]
        exact Finset.sum_congr rfl fun p _ => (w871760 L 0 (w871141 p.1) (w346014 hU p.2)).symm
    _ = ∑ i, coeff μ (w324956 x (h i)) • w324956 0 (g i) := by rw [key, w963453 L 0 _ _ fun i => (hgh i).1]
    _ = coeff μ (∑ i, C (w324956 0 (g i)) * map C (w324956 x (h i))) := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [coeff_C_mul, coeff_map, smul_eq_C_mul, mul_comm]

end w974887

theorem w635914 : w974887 := w974887.w196776

end w387988.w875162
