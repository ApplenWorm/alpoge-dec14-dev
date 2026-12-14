module

public import P.M01599

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w523772 w099116)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] (D : v873289 W)
namespace v873289
variable {σ : Type} [Fintype σ] [DecidableEq σ] {γ : σ → ℝ → ℝ≥0} (hγ : ∀ α, w485894 p (γ α))
  {E : σ → w131897 → ZMod p} (hE : w369767 fun ω α => E α ω)
include hγ hE

section Flat
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : w560912.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.w173384 (γ α) (E α)))
include rep
omit [W.IsDense] [IsFiniteMeasure ν] hγ hE in
private theorem w325120 (j : σ) :
    Φ.Rep (fun ω => ∑ i, X i ω - X j ω) (D.w228578 (fun i : {i // i ≠ j} => γ i) fun i => E i) := by
  have e : (fun ω => ∑ i, X i ω - X j ω) = fun ω => ∑ i : {i // i ≠ j}, X i ω := funext fun ω => by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ j)]
    exact Finset.sum_subtype _ (by simp) _
  rw [e]
  exact w464872 _ fun i => rep i
private theorem w329819 (j : σ) : w972188 ν fun ω => ∑ i, X i ω - X j ω :=
  (w972188.v078602 _ fun i _ => D.w376654 (hγ i) (hE.v122109 i) (rep i)).v121055
    (D.w376654 (hγ j) (hE.v122109 j) (rep j))
private theorem w243281 (j : σ) (n : ℕ) : ∫ ω, X j ω * (∑ i, X i ω - X j ω) ^ n ∂ν = 0 := by
  have hR := hE.v182645 (τ := {i // i ≠ j}) Subtype.val_injective
  have w971534 := D.w298725 (fun i : {i // i ≠ j} => hγ i) hR
  have w981868 := D.w939551 (hγ j) hE (i := Subtype.val) (fun t => t.2) w971534
  have r := D.w325120 rep j
  exact D.w396899 (hγ j) (hE.v122109 j) hR.1 w971534 w971534 w981868 w981868 (rep j) r r
    (F := (·.1 ^ n)) (by fun_prop)
    ((D.w376654 (hγ j) (hE.v122109 j) (rep j)).mul ((D.w329819 hγ hE rep j).pow n)).v425929
private theorem v319330 (hp : 3 ≤ p) (j : σ) (n : ℕ) :
    ∫ ω, X j ω ^ 2 * (∑ i, X i ω - X j ω) ^ n ∂ν =
    w225675 (D.w173384 (γ j) (E j)) ^ 2 * ∫ ω, (∑ i, X i ω - X j ω) ^ n ∂ν := by
  have hO := D.w329819 hγ hE rep j
  exact w560912.Flat.w668475 (rep j) (D.w325120 rep j) (fun a => D.w728205
    (fun i : {i // i ≠ j} => hγ i) (hE.v182645 (Equiv.optionSubtypeNe j).injective) a hp (hγ j))
    (F := (· ^ n)) (by fun_prop)
    (((D.w376654 (hγ j) (hE.v122109 j) (rep j)).pow 2).mul (hO.pow n)).v425929 (hO.pow n).v425929
private theorem w021256 (hp : 3 ≤ p) {δ : ℝ} (hδ : 0 < δ) (m : ℕ) :
    ∫ ω, (∑ i, X i ω) ^ (2 * m + 2) ∂ν ≤ (2 * m + 1) * ((1 + δ) ^ (2 * m) *
      ((∑ j, ∫ ω, X j ω ^ 2 ∂ν) * ∫ ω, (∑ i, X i ω) ^ (2 * m) ∂ν) +
        (1 + δ⁻¹) ^ (2 * m) * ∑ j, ∫ ω, X j ω ^ (2 * m + 2) ∂ν) :=
  w341382 (fun j => D.w376654 (hγ j) (hE.v122109 j) (rep j))
    (fun j => integral_nonneg fun ω => sq_nonneg _) hδ m (D.w243281 hγ hE rep) fun j =>
      w560912.Flat.w803044 (rep j) ▸ D.v319330 hγ hE rep hp j (2 * m)
end Flat

theorem w774343 (n : ℕ) : Integrable (fun t : ℝ => t ^ n) (D.w228578 γ E).v008408 := by
  obtain ⟨ν, _, Φ, rep⟩ := D.w079459 hE (·) γ hγ
  exact (w560912.Flat.w664658 (w464872 _ rep) (by fun_prop)).2
    ((w972188.v078602 _ fun i _ => D.w376654 (hγ i) (hE.v122109 i) (rep i)).pow n).v425929
theorem w934027 : ∑ α, w225675 (D.w173384 (γ α) (E α)) ^ 2 ≤ w225675 (D.w228578 γ E) ^ 2 := by
  obtain ⟨ν, _, Φ, rep⟩ := D.w079459 hE (·) γ hγ
  have hX := fun α => D.w376654 (hγ α) (hE.v122109 α) (rep α)
  have hU := w972188.v078602 Finset.univ fun α _ => hX α
  rw [w228578, w560912.Flat.w803044 (w464872 Finset.univ rep)]
  refine le_of_eq ?_
  calc ∑ α, w225675 (D.w173384 (γ α) (E α)) ^ 2 = ∑ α, ∫ ω, ω α * ∑ i, ω i ∂ν :=
        Finset.sum_congr rfl fun α _ => ?_
    _ = _ := by
      rw [← integral_finsetSum _ fun α _ => ((hX α).mul hU).v425929]
      simp only [← Finset.sum_mul, sq]
  rw [w560912.Flat.w803044 (rep α), eq_comm, ← sub_eq_zero,
    ← integral_sub ((hX α).mul hU).v425929 ((hX α).pow 2).v425929]
  simpa [mul_sub, sq] using D.w243281 hγ hE rep α 1
omit [W.IsDense] [Fintype σ] [DecidableEq σ] hE in
private theorem w313218 (α : σ) {e e' : w131897 → ZMod p} (he : w369767 e) (w681963 : w369767 e') :
    (D.w173384 (γ α) e).v008408 = (D.w173384 (γ α) e').v008408 := by
  obtain ⟨g, hg⟩ := conj' he.1 w681963.1 fun c => (he.2 c).trans (w681963.2 c).symm
  rw [← hg, ← D.eqv (γ α) (hγ α) g e he]
  exact (w099116 g _).1.symm
theorem w257442 (hp : 3 ≤ p) (m N : ℕ) {t : ℝ} (ht : t = ((p : ℝ) ^ N)⁻¹) :
    ∫ s, s ^ (2 * m + 2) ∂(D.w228578 γ E).v008408 ≤ (2 * m + 1) * ((1 + t) ^ (2 * m) *
      ((∑ α, w225675 (D.w173384 (γ α) (E α)) ^ 2) * ∫ s, s ^ (2 * m) ∂(D.w228578 γ E).v008408) +
        (t ^ 2 + t) ^ (2 * m) * ∑ α, ∫ s, s ^ (2 * m + 2) ∂(D.w173384 (γ α) (E α)).v008408) := by
  have u0 : (0 : ℝ) < (p : ℝ) ^ N := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) N
  have t0 : 0 < t := ht ▸ inv_pos.2 u0
  generalize hq : p ^ (4 * N) = q
  obtain ⟨E', w745764⟩ := w229916 p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ :=
    D.v440608 (fun _ => q) (fun _ => hq ▸ pow_pos (Fact.out : p.Prime).pos _) hE w745764
  generalize hc : (NNReal.sqrt q)⁻¹ = c
  have w729349 : (c : ℝ) = t ^ 2 := by
    rw [← hc, NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, ← hq, Nat.cast_pow, ht,
      show (p : ℝ) ^ (4 * N) = (((p : ℝ) ^ N) ^ 2) ^ 2 by ring, Real.sqrt_sq (by positivity),
      inv_pow]
  have e1 : (c : ℝ) ^ 2 * q = 1 := by
    rw [w729349, ht, ← hq, Nat.cast_pow, ← mul_inv_cancel₀ (pow_ne_zero 4 u0.ne')]
    ring
  have law := (w186187 φ hφ (w381257 Finset.univ fun α => x (α, ⟨γ α, hγ α⟩))).trans
    (w186187 ψ hψ _).symm
  simp only [w297091, hx, hc,
    D.w969973 (hγ _) (w745764.v122109 _) (n := 2 * N) (hq.symm.trans (by ring))] at law
  obtain ⟨ν, _, Φ, rep⟩ := D.w079459 w745764 (·) (fun j => γ j.1) fun j => hγ j.1
  have w664351 : ∀ k : ℕ, ∫ s, s ^ k ∂(D.w228578 γ E).v008408 = ∫ ω, (∑ j, (c : ℝ) * ω j) ^ k ∂ν := fun k => by
    rw [w228578, law, w560912.Flat.w358507
      (w464872 _ fun α => Φ.smul c (w464872 _ fun l => rep ⟨α, l⟩)) (F := (· ^ k)) (by fun_prop)]
    simp only [Fintype.sum_sigma, Finset.mul_sum]
  have w221899 : ∀ (j : Σ _ : σ, Fin q) k, ∫ ω, ((c : ℝ) * ω j) ^ k ∂ν =
      (c : ℝ) ^ k * ∫ s, s ^ k ∂(D.w173384 (γ j.1) (E j.1)).v008408 := fun j k => by
    rw [← D.w313218 hγ j.1 (w745764.v122109 j) (hE.v122109 j.1), w560912.Flat.w358507 (rep j) (F := (· ^ k))
      (by fun_prop), ← integral_const_mul]
    simp only [mul_pow]
  have key := D.w021256 (X := fun j (ω : _ → ℝ) => c * ω j) (fun j => (hγ j.1).smul c) w745764
    (fun j => by rw [D.smul (hγ j.1) (w745764.v122109 j) c]; exact Φ.smul c (rep j)) hp t0 m
  simp only [w221899, Fintype.sum_sigma, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at key
  rw [← mul_assoc ((c : ℝ) ^ 2), e1, one_mul, ← mul_assoc ((c : ℝ) ^ (2 * m + 2)), show (c : ℝ) ^
    (2 * m + 2) * q = c ^ (2 * m) by linear_combination (c : ℝ) ^ (2 * m) * e1] at key
  simp only [w664351, w560912.w748461, Fintype.sum_sigma, ← Finset.mul_sum]
  refine key.trans_eq ?_
  rw [show t ^ 2 + t = (1 + t⁻¹) * c by
    rw [w729349, add_mul, one_mul, sq, ← mul_assoc, inv_mul_cancel₀ t0.ne', one_mul], mul_pow]
  ring
theorem w651202 (hp : 3 ≤ p) {m : ℕ} (hm : m ≠ 0) : ∫ s, s ^ (2 * m + 2) ∂(D.w228578 γ E).v008408 ≤
    (2 * m + 1) * (w225675 (D.w228578 γ E) ^ 2 * ∫ s, s ^ (2 * m) ∂(D.w228578 γ E).v008408) := by
  have ht : Tendsto (fun N : ℕ => ((p : ℝ) ^ N)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))
  have key : ∀ a b r : ℝ, (∀ N : ℕ, a ≤ (fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * b +
      (t ^ 2 + t) ^ (2 * m) * r)) ((p : ℝ) ^ N)⁻¹) → a ≤ (2 * m + 1) * b := fun a b r h =>
    (ge_of_tendsto' (((by fun_prop : Continuous fun t : ℝ => (2 * m + 1) * ((1 + t) ^ (2 * m) * b +
      (t ^ 2 + t) ^ (2 * m) * r)).tendsto 0).comp ht) h).trans_eq (by simp [hm])
  exact (key _ _ _ fun N => D.w257442 hγ hE hp m N rfl).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (D.w934027 hγ hE)
      (integral_nonneg fun s => (even_two_mul m).pow_nonneg s)) (by positivity))
theorem w275188 (hp : 3 ≤ p) : w523772 (D.w228578 γ E) := fun k => ⟨D.w774343 hγ hE _, by
  induction k with
  | zero => simp [(w560912.w501527 (D.w228578 γ E)).trans W.mass]
  | succ k ih =>
    rcases k with _ | k
    · simp [w560912.w748461]
    refine (D.w651202 hγ hE hp k.succ_ne_zero).trans <| (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left ih (by positivity)) (by positivity)).trans_eq ?_
    rw [show 2 * (k + 1 + 1) - 1 = 2 * k + 1 + 2 by omega,
      show 2 * (k + 1) - 1 = 2 * k + 1 by omega, Nat.doubleFactorial_add_two]
    push_cast
    ring⟩
end v873289

end w357961.w534253.w357961.w080701
