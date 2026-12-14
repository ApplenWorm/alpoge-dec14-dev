module

public import P.M60447

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (D : v873289 W)
namespace v873289
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, w485894 p (γ α))
  {E : σ → w131897 → ZMod p} (hE : w369767 fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {Φ : w560912.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.w173384 (γ α) (E α)))
include rep

omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
private theorem w325120 (j : σ) :
    Φ.Rep (fun ω => ∑ i, X i ω - X j ω) (D.w228578 (fun i : {i // i ≠ j} => γ i) fun i => E i) := by
  have e : ∀ ω, ∑ i, X i ω - X j ω = ∑ i : {i // i ≠ j}, X i ω := fun ω => by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, add_sub_cancel_left]
  simpa only [e, w228578] using w464872 (Φ := Φ) Finset.univ fun i : {i // i ≠ j} => rep i

private theorem w329819 (j : σ) : w972188 ν fun ω => ∑ i, X i ω - X j ω :=
  have w664351 := fun α => D.w376654 (hγ α) (hE.v122109 α) (rep α)
  (w972188.v078602 _ fun α _ => w664351 α).v121055 (w664351 j)

private theorem w243281 (j : σ) (n : ℕ) : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
  have w405995 := hE.v182645 (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.w298725 (fun i : {i // i ≠ j} => hγ i) w405995
  have w775305 := D.w939551 (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix
  exact D.w396899 (hγ j) (hE.v122109 j) w405995.1 fix fix w775305 w775305 (rep j) (D.w325120 rep j)
    (D.w325120 rep j) (F := fun q => q.1 ^ n) (by fun_prop)
    ((D.w376654 (hγ j) (hE.v122109 j) (rep j)).mul ((D.w329819 hγ hE rep j).pow n)).v425929

private theorem v319330 (hp : 3 ≤ p) (j : σ) (n : ℕ) : ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ n ∂ν =
    w225675 (D.w173384 (γ j) (E j)) ^ 2 * ∫ ω, (∑ i, X i ω - X j ω) ^ n ∂ν := by
  have others := (D.w329819 hγ hE rep j).pow n
  exact w560912.Flat.w668475 (rep j) (D.w325120 rep j) (fun a => D.w728205 (fun i : {i // i ≠ j} => hγ i)
    (hE.v182645 (Equiv.optionSubtypeNe j).injective) a hp (hγ j)) (F := fun t => t ^ n) (by fun_prop)
    (((D.w376654 (hγ j) (hE.v122109 j) (rep j)).pow 2).mul others).v425929 others.v425929

private theorem w021256 (hp : 3 ≤ p) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, w225675 (D.w173384 (γ j) (E j)) ^ 2) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ t, t ^ (2 * m + 2) ∂(D.w173384 (γ j) (E j)).v008408) := by
  simp only [fun j => w560912.Flat.w358507 (rep j) (F := fun t => t ^ (2 * m + 2)) (by fun_prop)]
  exact w341382 (fun α => D.w376654 (hγ α) (hE.v122109 α) (rep α)) (fun _ => sq_nonneg _) hδ m
    (D.w243281 hγ hE rep) fun j => D.v319330 hγ hE rep hp j _
end Flat

theorem w774343 (n : ℕ) : Integrable (fun t : ℝ => t ^ n) (D.w228578 γ E).v008408 := by
  obtain ⟨ν, _, Φ, rep⟩ := D.w079459 hE id γ hγ
  exact (w560912.Flat.w664658 (w464872 _ rep) (by fun_prop)).2
    ((w972188.v078602 _ fun α _ => D.w376654 (hγ α) (hE.v122109 α) (rep α)).pow n).v425929

theorem w934027 : ∑ α, w225675 (D.w173384 (γ α) (E α)) ^ 2 ≤ w225675 (D.w228578 γ E) ^ 2 := by
  rw [← w206583 (D.w228578 γ E)]
  refine (Finset.sum_le_sum fun α _ => ?_).trans (w667358 _ _ _)
  rw [w044525, ← w206583]
  refine le_trans ?_ (w667358 _ _ _)
  exact Finset.single_le_sum (f := fun β => w530770 (D.w173384 (γ α) (E α)) (D.w173384 (γ β) (E β))) (fun β _ =>
    w398690 (D.w228972 (hγ α)) (D.le (hγ α) (hγ α) fun _ _ => le_rfl) (hE.v122109 α) ((D.w858387 (hγ β) hE β).w982659 hE.1))
    (Finset.mem_univ α)

omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
private theorem w313218 (α : σ) {e e' : w131897 → ZMod p} (he : w369767 e) (w681963 : w369767 e') :
    (D.w173384 (γ α) e).v008408 = (D.w173384 (γ α) e').v008408 := by
  obtain ⟨g, rfl⟩ := conj' he.1 w681963.1 fun c => (he.2 c).trans (w681963.2 c).symm
  rw [← D.eqv _ (hγ α) g e he, (w099116 g _).1]

theorem w257442 (hp : 3 ≤ p) (m N : ℕ) {t : ℝ} (ht : t = ((p : ℝ) ^ N)⁻¹) :
    ∫ s, s ^ (2 * m + 2) ∂(D.w228578 γ E).v008408 ≤ (2 * m + 1) * ((1 + t) ^ (2 * m) *
      ((∑ α, w225675 (D.w173384 (γ α) (E α)) ^ 2) * ∫ s, s ^ (2 * m) ∂(D.w228578 γ E).v008408) +
        (t ^ 2 + t) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.w173384 (γ α) (E α)).v008408) := by
  have pos : 0 < p := (Fact.out : p.Prime).pos
  have tpos : 0 < t := by rw [ht]; positivity
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * (2 * N)) := ⟨_, rfl⟩
  have w150603 : (t ^ 2) ^ 2 * q = 1 := by
    rw [ht, hq, ← pow_mul, inv_pow, ← pow_mul, Nat.cast_pow, show N * (2 * 2) = 2 * (2 * N) by ring]
    exact inv_mul_cancel₀ (by positivity)
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = t ^ 2 := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, eq_inv_of_mul_eq_one_right w150603, Real.sqrt_inv,
      Real.sqrt_sq (sq_nonneg t), inv_inv]
  obtain ⟨E', w745764⟩ := w229916 p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ := D.v440608 (fun _ => q) (fun _ => hq ▸ pow_pos pos _) hE w745764
  obtain ⟨ν, _, Φ, rep⟩ := D.w079459 w745764 id (fun j => γ j.1) fun j => hγ j.1
  have left : w322504.w842033 φ hφ (w381257 Finset.univ fun α => x (α, ⟨γ α, hγ α⟩)) = D.w228578 γ E := by
    rw [w297091]
    exact congrArg _ (funext fun α => (hx α ⟨γ α, hγ α⟩).1)
  have right : Φ.Rep (fun ω => ∑ α, t ^ 2 * ∑ l, ω ⟨α, l⟩)
      (w322504.w842033 ψ hψ (w381257 Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))) := by
    rw [w297091]
    refine w464872 _ fun α => ?_
    simp only [(hx α ⟨γ α, hγ α⟩).2, D.w969973 (hγ α) (w745764.v122109 _) hq, ← root]
    exact Φ.smul _ (w464872 _ fun l => rep ⟨α, l⟩)
  have moment : ∀ n : ℕ, ∫ s, s ^ n ∂(D.w228578 γ E).v008408 = (t ^ 2) ^ n * ∫ ω, (∑ j, ω j) ^ n ∂ν := fun n => by
    rw [← left, w186187, ← w186187 ψ hψ, w560912.Flat.w358507 right (by fun_prop), ← integral_const_mul]
    simp only [← Finset.mul_sum, mul_pow, Fintype.sum_sigma]
  have w727006 : ∀ j : Σ _ : σ, Fin q, (D.w173384 (γ j.1) (E' j)).v008408 = (D.w173384 (γ j.1) (E j.1)).v008408 := fun j =>
    D.w313218 hγ j.1 (w745764.v122109 j) (hE.v122109 j.1)
  have main := D.w021256 (fun j => hγ j.1) w745764 rep hp tpos m
  simp only [w560912.w748461, w727006, Fintype.sum_sigma (fun j : Σ _ : σ, Fin q => ∫ s, _ ∂(D.w173384 (γ j.1) (E j.1)).v008408),
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at main
  rw [moment, moment]
  refine (mul_le_mul_of_nonneg_left main (by positivity)).trans_eq ?_
  have split : t ^ 2 + t = t ^ 2 * (1 + t⁻¹) := by field_simp
  simp only [w560912.w748461, split, mul_pow (t ^ 2), pow_add (t ^ 2)]
  linear_combination (2 * m + 1) * (t ^ 2) ^ (2 * m) * ((1 + t) ^ (2 * m) *
    ((∑ α, ∫ s, s ^ 2 ∂(D.w173384 (γ α) (E α)).v008408) * ∫ ω, (∑ j, ω j) ^ (2 * m) ∂ν) +
      (1 + t⁻¹) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.w173384 (γ α) (E α)).v008408) * w150603

theorem w651202 (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.w228578 γ E).v008408 ≤
    (2 * m + 1) * (w225675 (D.w228578 γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.w228578 γ E).v008408) := by
  set c := ∑ α, w225675 (D.w173384 (γ α) (E α)) ^ 2
  set M := ∫ s, s ^ (2 * m) ∂(D.w228578 γ E).v008408
  set R := ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.w173384 (γ α) (E α)).v008408
  have small : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (by omega))).inv_tendsto_atTop
  have cont : Continuous fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * (c * M) + (t ^ 2 + t) ^ (2 * m) * R) := by
    fun_prop
  have le := ge_of_tendsto' ((cont.tendsto 0).comp small) fun N => D.w257442 hγ hE hp m N rfl
  have hM : 0 ≤ M := integral_nonneg fun s => (even_two_mul m).pow_nonneg s
  simp only [add_zero, one_pow, one_mul, zero_pow two_ne_zero, zero_pow (mul_ne_zero two_ne_zero hm), zero_mul] at le
  exact le.trans (by gcongr; exact D.w934027 hγ hE)

theorem w275188 (hp : 3 ≤ p) : w523772 (D.w228578 γ E) := fun k => by
  refine ⟨D.w774343 hγ hE _, ?_⟩
  induction k with
  | zero => simpa using ((w560912.w501527 (D.w228578 γ E)).trans W.mass).le
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm
    · simp [w560912.w748461]
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
    refine (D.w651202 hγ hE hp hm).trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (sq_nonneg _)) (by positivity)).trans_eq ?_)
    rw [show 2 * (n + 1 + 1) - 1 = 2 * n + 1 + 2 by omega, show 2 * n.succ - 1 = 2 * n + 1 by omega,
      Nat.doubleFactorial_add_two]
    push_cast
    ring
end v873289

end w357961.w080701
