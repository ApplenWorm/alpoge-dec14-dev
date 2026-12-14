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
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν]
  {Φ : w560912.Flat (W.M.Sub Unit) ν}
  {X : σ → Ω → ℝ} (rep : ∀ α, Φ.Rep (X α) (D.w173384 (γ α) (E α)))
include rep

private theorem w488932 (j : σ) {F : ℝ → ℝ} (hF : w666622 F) :
    ∫ ω, X j ω * F (∑ i, X i ω - X j ω) ∂ν = 0 := by
  have w405995 := hE.v182645 (Subtype.val_injective (p := (· ≠ j)))
  have fix := D.w298725 (fun i : {i // i ≠ j} => hγ i) w405995
  exact D.w396899 (hγ j) (hE.v122109 j) w405995.1 fix fix
    (D.w939551 (hγ j) hE (fun i : {i // i ≠ j} => i.2) fix)
    (D.w939551 (hγ j) hE (fun i => i.2) fix)
    (rep j) (D.w325120 rep j) (D.w325120 rep j) (F := fun z => F z.1)
    (hF.w766448.comp measurable_fst)
    (hF.v154376 (D.w376654 (hγ j) (hE.v122109 j) (rep j)).v425929
      (D.w329819 hγ hE rep j).w766448)
private theorem w061859 (hp : 3 ≤ p) (j : σ) {F : ℝ → ℝ} (hF : w666622 F) :
    ∫ ω, X j ω ^ 2 * F (∑ i, X i ω - X j ω) ∂ν =
      w225675 (D.w173384 (γ j) (E j)) ^ 2 * ∫ ω, F (∑ i, X i ω - X j ω) ∂ν := by
  have V := (D.w329819 hγ hE rep j).w766448
  refine w560912.Flat.w668475 (rep j) (D.w325120 rep j) (fun a => ?_) hF.w766448
    (hF.v154376 ((D.w376654 (hγ j) (hE.v122109 j) (rep j)).pow 2).v425929 V) (hF.v425929 V)
  exact D.w728205 (fun i : {i // i ≠ j} => hγ i)
    (hE.v182645 (Equiv.optionSubtypeNe j).injective) a hp (hγ j)
private theorem w253701 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : w990675 f f' L) :
    |∫ ω, (∑ i, X i ω) * f (∑ i, X i ω) ∂ν -
        (∑ j, w225675 (D.w173384 (γ j) (E j)) ^ 2) * ∫ ω, f' (∑ i, X i ω) ∂ν| ≤
      L * ∑ j, (∫ t, |t| ^ 3 ∂(D.w173384 (γ j) (E j)).v008408 +
        w225675 (D.w173384 (γ j) (E j)) ^ 2 * ∫ t, |t| ∂(D.w173384 (γ j) (E j)).v008408) := by
  have key := h.v812981 (fun α => D.w376654 (hγ α) (hE.v122109 α) (rep α)) (fun _ => sq_nonneg _)
    (fun j => w488932 D hγ hE rep j h.bdd) (fun j => w061859 D hγ hE rep hp j h.w649207)
  simpa only [fun j => w560912.Flat.w358507 (rep j) (F := fun t => |t| ^ 3) (by fun_prop),
    fun j => w560912.Flat.w358507 (rep j) (F := fun t => |t|) (by fun_prop)] using key
end Flat

private theorem w235487 {N q : ℕ} (hq : q = p ^ (2 * N)) :
    ∃ (E' : (Σ _ : σ, Fin q) → w131897 → ZMod p)
    (_ : w369767 fun ω j => E' j ω) (ν : Measure ((Σ _ : σ, Fin q) → ℝ)) (_ : IsFiniteMeasure ν)
    (Φ : w560912.Flat (W.M.Sub Unit) ν), (∀ j, Φ.Rep (fun ω => ω j) (D.w173384 (γ j.1) (E' j))) ∧
      ∀ F : ℝ → ℝ, Measurable F →
        ∫ s, F s ∂(D.w228578 γ E).v008408 = ∫ ω, F (((p : ℝ) ^ N)⁻¹ * ∑ j, ω j) ∂ν := by
  obtain ⟨E', w745764⟩ := w229916 p (Σ _ : σ, Fin q)
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', -, hx⟩ :=
    D.v440608 (fun _ => q) (fun _ => hq ▸ pow_pos (Fact.out : p.Prime).pos _) hE w745764
  obtain ⟨ν, fin, Φ, rep⟩ := D.w079459 w745764 id (fun j => γ j.1) fun j => hγ j.1
  have root : (((NNReal.sqrt q)⁻¹ : ℝ≥0) : ℝ) = ((p : ℝ) ^ N)⁻¹ := by
    rw [NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_natCast, hq, Nat.cast_pow, pow_mul',
      Real.sqrt_sq (by positivity)]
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
    |∫ s, s * f s ∂(D.w228578 γ E).v008408 -
        (∑ α, w225675 (D.w173384 (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.w228578 γ E).v008408| ≤
      ((p : ℝ) ^ N)⁻¹ * (L * ∑ α, (∫ t, |t| ^ 3 ∂(D.w173384 (γ α) (E α)).v008408 +
        w225675 (D.w173384 (γ α) (E α)) ^ 2 * ∫ t, |t| ∂(D.w173384 (γ α) (E α)).v008408)) := by
  obtain ⟨q, hq⟩ : ∃ q, q = p ^ (2 * N) := ⟨_, rfl⟩
  obtain ⟨E', w745764, ν, _, Φ, rep, law⟩ := w235487 D hγ hE hq
  set u : ℝ := ((p : ℝ) ^ N)⁻¹ with hu
  have hu0 : 0 ≤ u := by positivity
  have w145165 : u ^ 2 * q = 1 := by
    rw [hu, hq, inv_pow, ← pow_mul, Nat.cast_pow, mul_comm N 2]
    exact inv_mul_cancel₀ (by positivity)
  have w727006 : ∀ j : Σ _ : σ, Fin q, (D.w173384 (γ j.1) (E' j)).v008408 = (D.w173384 (γ j.1) (E j.1)).v008408 :=
    fun j => D.w313218 hγ j.1 (w745764.v122109 j) (hE.v122109 j.1)
  have hc : ∀ j : Σ _ : σ, Fin q,
      w225675 (D.w173384 (γ j.1) (E' j)) ^ 2 = w225675 (D.w173384 (γ j.1) (E j.1)) ^ 2 := fun j => by
    rw [w560912.w748461, w560912.w748461, w727006]
  have main := w253701 D (fun j => hγ j.1) w745764 rep hp (h.v563462 u)
  beta_reduce at main
  simp only [hc, w727006, Fintype.sum_sigma, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, integral_const_mul] at main
  rw [law (fun s => s * f s) (measurable_id.mul h.bdd.w766448), law _ h.w649207.w766448]
  simp only [mul_assoc, integral_const_mul, ← Finset.mul_sum, Fintype.sum_sigma] at main ⊢
  have fin : ∀ A B C R : ℝ, |A - q * (C * (u * B))| ≤ u ^ 2 * (L * (q * R)) →
      |u * A - C * B| ≤ u * (L * R) := fun A B C R hm => by
    have key : u * A - C * B = u * (A - q * (C * (u * B))) := by linear_combination (C * B) * w145165
    rw [key, abs_mul, abs_of_nonneg hu0]
    exact (mul_le_mul_of_nonneg_left hm hu0).trans_eq (by linear_combination u * L * R * w145165)
  exact fin _ _ _ _ main
theorem w541537 (hp : 3 ≤ p) {f f' : ℝ → ℝ} {L : ℝ} (h : w990675 f f' L) :
    ∫ s, s * f s ∂(D.w228578 γ E).v008408 =
      (∑ α, w225675 (D.w173384 (γ α) (E α)) ^ 2) * ∫ s, f' s ∂(D.w228578 γ E).v008408 := by
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' (x := atTop) ?_ fun N =>
    w137451 D hγ hE hp h N))
  have one : (1 : ℝ) < p := Nat.one_lt_cast.2 (by omega)
  convert (tendsto_pow_atTop_atTop_of_one_lt one).inv_tendsto_atTop.mul_const _ using 2
  simp
end w357961.w560388
