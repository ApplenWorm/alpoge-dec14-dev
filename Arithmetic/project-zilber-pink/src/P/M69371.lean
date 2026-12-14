module
public import P.M65344
public import P.M70872
public import P.M47195
public import P.M29175
public import P.M29798

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w178017.v753664.w359618 {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hab : ∀ P ∈ ω.S, a P = b P) {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.v753664 ω S n a q B e) :
    w.v753664 ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, hf, hfe, hd⟩ := h X hX
  exact ⟨y, f, hy, hf, hfe, fun P hP E hE => by rw [← hab P hP]; exact hd P hP E hE⟩

theorem w178017.v753664.mono' {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.v753664 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') :
    w.v753664 ω S n a q B' e' := fun X hX => (h X hX).mono hB he

theorem w611100 (g : ℝ → ℝ≥0) (θ : ℝ≥0) :
    (fun i μ => w710744 g i μ - θ) = w710744 fun μ => g μ - θ := by
  funext i μ
  by_cases h : i = 0 <;> simp [w710744, h]

theorem w949531 (c : ℝ≥0) (g : ℝ → ℝ≥0) : c • w710744 g = w710744 (c • g) := by
  funext i μ
  by_cases h : i = 0 <;> simp [w710744, h]

theorem w000782 {η : ℝ} (hη : 0 < η) (x : ℝ) :
    (1 / η).toNNReal * (η * w891696 η x).toNNReal = (w891696 η x).toNNReal := by
  rw [← Real.toNNReal_mul (by positivity)]
  congr 1
  field_simp

private theorem w394413 {ω : v052466} {S : ℝ} (hS : 1 ≤ S) (w463900 : ∀ P ∈ ω.S, Real.log P ≤ S)
    {g : Nat.Primes → ℝ → ℝ≥0} (hgm : ∀ P ∈ ω.S, Measurable (g P)) (hgb : ∀ P ∈ ω.S, ∀ μ, (g P μ : ℝ) ≤ S) :
    w263960 ω S 1 (fun P (_ : Unit) => w710744 (g P)) := by
  refine ⟨fun P hP => ⟨fun _ => w228168 (hgm P hP) ⟨S.toNNReal, fun μ => ?_⟩, fun _ m μ => ?_⟩,
    ?_, fun P hP => ?_⟩
  · exact (Real.le_toNNReal_iff_coe_le (by linarith)).2 (hgb P hP μ)
  · show ((w710744 (g P) m μ : ℝ≥0) : ℝ) ≤ S
    by_cases h : m = 0
    · simp only [w710744, h, if_true]
      exact hgb P hP μ
    · simp only [w710744, h, if_false, Pi.zero_apply, NNReal.coe_zero]
      linarith
  · simp only [Fintype.card_unit, Nat.cast_one]
    exact hS
  · simpa using w463900 P hP

theorem w178017.w917619 {w : w178017} {ω : v052466} {S G η l : ℝ} (hreg : w913560 ω S G) (hη : 0 < η)
    (w807206 : η ≤ 1 / 5) (w982261 : 1 / η ≤ S) (w463900 : ∀ P ∈ ω.S, Real.log P ≤ S) {q q₁ : ℕ} [NeZero q] [NeZero q₁] (hq : w323743 ω S 1 (fun _ : Unit => q))
    (hq₁ : w323743 ω S 1 (fun _ : Unit => q₁)) (w985840 : (q : ℝ) * S ^ 20 ≤ q₁) {f : Nat.Primes → ℝ → ℝ≥0}
    (hfm : ∀ P, Measurable (f P)) (hfb : ∀ P μ, (f P μ : ℝ) ≤ 3)
    (hf : ∀ P ∈ ω.S, ∀ μ, f P μ - (2 - η / 2).toNNReal = (η * w891696 η (μ / l)).toNNReal)
    {B e : ℝ} (hB : B ≤ G) (hB' : B + 2 * S ^ 30 ≤ G) (he : e ≤ 1) (w681963 : e + 2 / S ≤ 1)
    (hce : (1 / η) * (e + 2 / S) ≤ 1)
    (h : w.v753664 ω S 1 (fun P (_ : Unit) => w710744 (f P)) (fun _ => q₁) B e) :
    w.v753664 ω S 1 (fun (_ : Nat.Primes) (_ : Unit) => w710744 fun μ => (w891696 η (μ / l)).toNNReal)
      (fun _ => q) ((1 / η) * (B + 2 * S ^ 30)) ((1 / η) * (e + 2 / S) + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1
  set θ : ℝ≥0 := (2 - η / 2).toNNReal with hθ
  have w601357 : (θ : ℝ) ≤ S := by
    rw [hθ, Real.coe_toNNReal _ (by linarith)]
    linarith
  have hst : w263960 ω S 1 (fun P (_ : Unit) => w710744 (f P)) :=
    w394413 (by linarith) w463900 (fun P _ => hfm P) (fun P _ μ => (hfb P μ).trans (by linarith))
  have hσ : 2 * (Fintype.card Unit : ℝ) ≤ S := by simp; linarith
  have h1 := h.v036057 hreg hst hσ hq₁ hq (fun _ => w985840) w601357 hB he
  have w887369 : (fun (P : Nat.Primes) (α : Unit) (i : ℕ) (μ : ℝ) => w710744 (f P) i μ - θ) =
      fun P (_ : Unit) => w710744 fun μ => f P μ - θ := by
    funext P α
    exact w611100 (f P) θ
  rw [w887369] at h1
  have hgt : ∀ P ∈ ω.S, ∀ μ, ((f P μ - θ : ℝ≥0) : ℝ) ≤ η / 2 := by
    intro P hP μ
    rw [hf P hP μ, Real.coe_toNNReal _ (mul_nonneg hη.le (w816795 hη _))]
    have := w485259 hη (μ / l)
    nlinarith
  have hst' : w263960 ω S 1 (fun P (_ : Unit) => w710744 fun μ => f P μ - θ) :=
    w394413 (by linarith) w463900 (fun P _ => (hfm P).sub measurable_const)
      (fun P hP μ => (hgt P hP μ).trans (by linarith))
  set c : ℝ≥0 := (1 / η).toNNReal with hc
  have w584012 : (c : ℝ) = 1 / η := by rw [hc, Real.coe_toNNReal _ (by positivity)]
  have w234599 : (c : ℝ) ≤ S := by rw [w584012]; exact w982261
  have w387345 : (c • fun (P : Nat.Primes) (_ : Unit) => w710744 fun μ => f P μ - θ) =
      fun P (_ : Unit) => w710744 (c • fun μ => f P μ - θ) := by
    funext P α
    simp only [Pi.smul_apply]
    exact w949531 c _
  have w006590 : w263960 ω S 1 (c • fun (P : Nat.Primes) (_ : Unit) => w710744 fun μ => f P μ - θ) := by
    rw [w387345]
    refine w394413 (by linarith) w463900 (fun P _ => ((hfm P).sub measurable_const).const_smul c) ?_
    intro P hP μ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
    rw [w584012]
    have := hgt P hP μ
    have h0 : (0 : ℝ) ≤ ((f P μ - θ : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
    calc 1 / η * ((f P μ - θ : ℝ≥0) : ℝ) ≤ 1 / η * (η / 2) := by gcongr
      _ = 1 / 2 := by field_simp
      _ ≤ S := by linarith
  have h2 := h1.smul hreg hst' w234599 w006590 hq hB' w681963 (by rw [w584012]; exact hce)
  rw [w584012] at h2
  refine w178017.v753664.w359618 (fun P hP => ?_) h2
  funext α
  simp only [Pi.smul_apply]
  rw [w949531]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hf P hP μ, hc]
  exact w000782 hη _

end w883580
