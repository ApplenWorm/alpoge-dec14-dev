module

public import P.M19709
public import P.M18949
import P.M70446
import P.M06899
import P.M94857

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense]

omit [W.IsDense] in
private theorem w196662 (D : v873289 W) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → w131897 → ZMod p}
    (hE : w369767 fun ω α => E α ω) {n : σ → ℕ} (hn : Function.Injective n) :
    ∃ g : w328301, ∀ γ, w485894 p γ → ∀ α, g • D.w173384 γ (v724479 p (n α)) = D.w173384 γ (E α) := by
  have names := w750216 (Fact.out : p.Prime).two_le ⟨n, hn⟩
  obtain ⟨g, hg⟩ := conj' names.1 hE.1 fun c => (names.2 c).trans (hE.2 c).symm
  exact ⟨g, fun γ hγ α => (D.eqv γ hγ g _ ((w834876.1 names).1 α)).trans
    (congrArg _ (funext fun ω => congrFun (congrFun hg ω) α))⟩

set_option linter.unusedSectionVars false in
theorem v873289.v440608 (D : v873289 W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → w131897 → ZMod p} {E' : (Σ α, Fin (q α)) → w131897 → ZMod p} (hE : w369767 fun ω α => E α ω)
    (w745764 : w369767 fun ω a => E' a ω) : ∃ (M₀ : w322504.{0} (w702044 p)) (φ ψ : M₀.tov747052.Hom W.M.tov747052)
      (hφ : ∀ S : M₀.Sub Unit, w322504.w553964 (M := W.M) (φ.app Unit S) = w322504.w553964 S)
      (hψ : ∀ S : M₀.Sub Unit, w322504.w553964 (M := W.M) (ψ.app Unit S) = w322504.w553964 S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // w485894 p γ} → M₀.F), w560912.w469112 x x' ∧ ∀ α γ,
        w322504.w842033 φ hφ (x (α, γ)) = D.w173384 γ.1 (E α) ∧ w322504.w842033 ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • w381257 Finset.univ fun l => D.w173384 (γ.1 ∘ w645499 p √(q α)) (E' ⟨α, l⟩) := by
  obtain ⟨s, hs⟩ := w910652.w783092 σ
  obtain ⟨t, ht⟩ := w910652.w783092 (Σ α, Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, h⟩ := w910652.w829666 hq hs ht D
  obtain ⟨g, hg⟩ := w196662 D hE hs.v109856
  obtain ⟨g', hg'⟩ := w196662 D w745764 ht.v109856
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.w610832 g Unit _).trans (hφ S),
    fun S => (W.w610832 g' Unit _).trans (hψ S), x, x', comm, fun α γ => ⟨?_, ?_⟩⟩
  · exact (congrArg (g • ·) (h α γ).1).trans (hg _ γ.2 α)
  · refine (congrArg (g' • ·) (h α γ).2).trans ?_
    have pos : 0 < √(q α) := Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α))
    simp only [smul_comm g', w093033, hg' _ (w910652.w518993 γ.2 pos)]
theorem w810512 (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (w645499 p √2) = m) : m = w099946 p :=
  w910652.w418380 hp m h0 h1 h

private theorem w929795 (n : ℕ) : w369767 (v724479 p n) :=
  (w834876.1 (w750216 (Fact.out : p.Prime).two_le ⟨fun _ : Unit => n, fun _ _ _ => rfl⟩)).1 ()
private theorem w644385 : w369767 fun ω (l : Fin 2) => v724479 p l ω :=
  w750216 (Fact.out : p.Prime).two_le Fin.valEmbedding

private theorem w975578 (D : v873289 W) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) :
    w225675 (w381257 Finset.univ fun l : Fin 2 => D.w173384 γ (v724479 p l)) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat w644385
  have w775305 : w530770 (D.w173384 γ (v724479 p 0)) (D.w173384 γ (v724479 p 1)) = 0 := by
    have := (D.B w910652.all).w219161 hγ hγ (w910652.w103506 zero_ne_one)
    rwa [D.link _ _ _ hγ (v107074 _), D.link _ _ _ hγ (v107074 _), e, e, w037283, w037283] at this
  have w433116 : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
  rw [flat.w540025 zero_ne_one fun l => mem γ l hγ, w433116, w715694, w360789, w909958, ← w206583, ← w206583,
    D.w360990 hγ hγ (w929795 _), D.w360990 hγ hγ (w929795 _)]
  exact (congrArg (_ + 2 * ·) w775305).trans (by ring)

private theorem w941443 (D : v873289 W) {γ : ℝ → ℝ≥0} (hγ : w485894 p γ) :
    ∫ μ, (γ μ * γ μ : ℝ) ∂D.m = ∫ μ, (γ (w645499 p √2 μ) * γ (w645499 p √2 μ) : ℝ) ∂D.m := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, h⟩ := D.v440608 (fun _ : Unit => 2) (fun _ => two_pos) (E := fun _ => v724479 p 0)
    (E' := fun a => v724479 p a.2) ((w929795 0).comp (w546029 (Equiv.funUnique Unit _).symm))
    (w644385.comp (w546029 ((Equiv.uniqueSigma fun _ : Unit => Fin 2).symm.arrowCongr (Equiv.refl _))))
  have e := congrArg (· ^ 2) ((w438667 φ hφ (x ((), ⟨γ, hγ⟩))).trans (w438667 ψ hψ _).symm)
  rw [(h () ⟨γ, hγ⟩).1, (h () ⟨γ, hγ⟩).2] at e
  simp only [Nat.cast_ofNat] at e
  rw [← w206583, D.w360990 hγ hγ (w929795 0), w889675, mul_pow, w975578 D (w910652.w518993 hγ (by positivity))] at e
  simpa using e

theorem v873289.w288990 (D : v873289 W) (hp : 3 ≤ p) : D.m = w099946 p := by
  obtain ⟨fin, supp, mass⟩ := D.w550038
  refine w810512 hp D.m supp mass (Measure.ext fun A hA => ?_)
  have sq : ∀ μ, ((A.indicator fun _ => (1 : ℝ≥0)) μ * (A.indicator fun _ => (1 : ℝ≥0)) μ : ℝ) =
      A.indicator 1 μ := fun μ => by by_cases h : μ ∈ A <;> simp [h]
  have := w941443 D ((w485894.const 1).v371112 hA)
  simp only [sq] at this
  rw [integral_indicator_one hA] at this
  rw [Measure.map_apply (w910652.w119225 _) hA, ← measureReal_eq_measureReal_iff, this,
    ← integral_indicator_one (w910652.w119225 _ hA)]
  rfl

end w357961.w080701
