module

public import P.M61198
public import P.M26168
import all P.M61198

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388
open w080701 w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (D : v873289 W)
  {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, w485894 p (γ α))
  {E : σ → w131897 → ZMod p} (hE : w369767 fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : w560912.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.w173384 (γ α) (E α)))
include rep

private theorem w488932 (j : σ) {F : ℝ → ℝ} (hF : w666622 F) : ∫ ω, X j ω * F (∑ i, X i ω - X j ω) ∂ν = 0 := by
  have w405995 := hE.v182645 (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.w298725 (fun i : {i // i ≠ j} => hγ i) w405995
  have w775305 := D.w939551 (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.w396899 (hγ j) (hE.v122109 j) w405995.1 fix fix w775305 w775305 (rep j) (D.w325120 rep j)
    (D.w325120 rep j) (hF.w766448.comp measurable_fst)
    (hF.v154376 (D.w376654 (hγ j) (hE.v122109 j) (rep j)).v425929 (D.w329819 hγ hE rep j).w766448)

private theorem w061859 (hp : 3 ≤ p) (j : σ) {F : ℝ → ℝ} (hF : w666622 F) :
    ∫ ω, X j ω ^ 2 * F (∑ i, X i ω - X j ω) ∂ν =
      w225675 (D.w173384 (γ j) (E j)) ^ 2 * ∫ ω, F (∑ i, X i ω - X j ω) ∂ν := by
  have others := (D.w329819 hγ hE rep j).w766448
  exact w560912.Flat.w668475 (rep j) (D.w325120 rep j) (fun a => D.w728205 (fun i : {i // i ≠ j} => hγ i)
    (hE.v182645 (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) hF.w766448
    (hF.v154376 ((D.w376654 (hγ j) (hE.v122109 j) (rep j)).pow 2).v425929 others) (hF.v425929 others)

private theorem w253701 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : w990675 f f' L) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν - (∑ j, w225675 (D.w173384 (γ j) (E j)) ^ 2) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ t, |t| ^ 3 ∂(D.w173384 (γ j) (E j)).v008408 +
        w225675 (D.w173384 (γ j) (E j)) ^ 2 * ∫ t, |t| ∂(D.w173384 (γ j) (E j)).v008408) := by
  simp only [fun j => w560912.Flat.w358507 (rep j) (F := fun t => |t| ^ 3) (by fun_prop),
    fun j => w560912.Flat.w358507 (rep j) (F := fun t => |t|) (by fun_prop)]
  exact h.v812981 (fun α => D.w376654 (hγ α) (hE.v122109 α) (rep α)) (fun _ => sq_nonneg _)
    (fun j => w488932 D hγ hE rep j h.bdd) fun j => w061859 D hγ hE rep hp j h.w649207
end Flat

private theorem w235487 {N q : ℕ} (hq : q = p ^ (2 * N)) : ∃ (E' : (Σ _ : σ, Fin q) → w131897 → ZMod p)
    (_ : w369767 fun ω j => E' j ω) (ν : Measure ((Σ _ : σ, Fin q) → ℝ)) (_ : IsFiniteMeasure ν)
    (Φ : w560912.Flat (W.M.Sub Unit) ν), (∀ j, Φ.Rep (fun ω => ω j) (D.w173384 (γ j.1) (E' j))) ∧
      ∀ F : ℝ → ℝ, Measurable F → ∫ s, F s ∂(D.w228578 γ E).v008408 = ∫ ω, F (((p : ℝ) ^ N)⁻¹ * ∑ j, ω j) ∂ν := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = ((p : ℝ) ^ N)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, hq, Nat.cast_pow, pow_mul', Real.sqrt_sq (by positivity)]
  obtain ⟨E', w745764⟩ := w229916 p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.v440608 (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE w745764
  obtain ⟨ν, fin, Φ, rep⟩ := D.w079459 w745764 id (fun j => γ j.1) fun j => hγ j.1
  have left : w322504.w842033 φ hφ (w381257 Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.w228578 γ E := by
    rw [w297091]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, ((p : ℝ) ^ N)⁻¹ * ∑ l, ω ⟨α, l⟩)
      (w322504.w842033 ψ hψ (w381257 Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [w297091]
    refine w464872 _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.w969973 (hγ α) (w745764.v122109 _) hq, ← root]
    exact Φ.smul _ (w464872 _ fun l => rep ⟨α, l⟩)
  refine ⟨E', w745764, ν, fin, Φ, rep, fun F hF => ?_⟩
  rw [← left, w186187, ← w186187 ψ hψ, w560912.Flat.w358507 right hF]
  simp only [← Finset.mul_sum, Fintype.sum_sigma]

private theorem w137451 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : w990675 f f' L) (N : ℕ) :
    |∫ s, s * f s ∂(D.w228578 γ E).v008408 - (∑ α, w225675 (D.w173384 (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.w228578 γ E).v008408| ≤
      ((p : ℝ) ^ N)⁻¹ * (L * ∑ α, (∫ t, |t| ^ 3 ∂(D.w173384 (γ α) (E α)).v008408 +
        w225675 (D.w173384 (γ α) (E α)) ^ 2 * ∫ t, |t| ∂(D.w173384 (γ α) (E α)).v008408)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * N) := ⟨_, rfl⟩
  obtain ⟨E', w745764, ν, _, Φ, rep, law⟩ := w235487 D hγ hE hq
  obtain ⟨u, hu⟩ : ∃ u, u = ((p : ℝ) ^ N)⁻¹ := ⟨_, rfl⟩
  have w695145 : 0 < u := by rw [hu]; positivity
  have w145165 : u ^ 2 * q = 1 := by
    rw [hu, hq, inv_pow, ← pow_mul, Nat.cast_pow, mul_comm N 2]
    exact inv_mul_cancel₀ (by positivity)
  have w727006 : ∀ j : Σ _ : σ, Fin q, (D.w173384 (γ j.1) (E' j)).v008408 = (D.w173384 (γ j.1) (E j.1)).v008408 := fun j =>
    D.w313218 hγ j.1 (w745764.v122109 j) (hE.v122109 j.1)
  have w427422 : ∀ g : σ → ℝ, ∑ j : Σ _ : σ, Fin q, g j.1 = q * ∑ α, g α := fun g => by
    simp [Fintype.sum_sigma, Finset.mul_sum]
  have main := w253701 D (fun j => hγ j.1) w745764 rep hp (h.v563462 u)
  simp only [w560912.w748461, w727006] at main
  rw [w427422 fun α => ∫ a, a ^ 2 ∂(D.w173384 (γ α) (E α)).v008408, w427422 fun α => ∫ t, |t| ^ 3 ∂(D.w173384 (γ α) (E α)).v008408 +
    (∫ a, a ^ 2 ∂(D.w173384 (γ α) (E α)).v008408) * ∫ t, |t| ∂(D.w173384 (γ α) (E α)).v008408, integral_const_mul] at main
  rw [law (fun s => s * f s) (measurable_id'.mul h.bdd.w766448), law _ h.w649207.w766448, ← hu]
  simp only [w560912.w748461, mul_assoc u, integral_const_mul]
  have w836529 := mul_le_mul_of_nonneg_left main w695145.le
  rw [← abs_of_pos w695145, ← abs_mul, abs_of_pos w695145] at w836529
  convert w836529 using 1
  · congr 1
    linear_combination ((∑ α, ∫ a, a ^ 2 ∂(D.w173384 (γ α) (E α)).v008408) * ∫ ω, f' (u * ∑ j, ω j) ∂ν) * w145165
  · linear_combination -(u * L * ∑ α, (∫ t, |t| ^ 3 ∂(D.w173384 (γ α) (E α)).v008408 +
      (∫ a, a ^ 2 ∂(D.w173384 (γ α) (E α)).v008408) * ∫ t, |t| ∂(D.w173384 (γ α) (E α)).v008408)) * w145165

theorem w541537 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : w990675 f f' L) :
    ∫ s, s * f s ∂(D.w228578 γ E).v008408 = (∑ α, w225675 (D.w173384 (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.w228578 γ E).v008408 := by
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have le := ge_of_tendsto' (small.mul_const _) (w137451 D hγ hE hp h)
  rwa [zero_mul, abs_nonpos_iff, sub_eq_zero] at le

end w357961.w560388
