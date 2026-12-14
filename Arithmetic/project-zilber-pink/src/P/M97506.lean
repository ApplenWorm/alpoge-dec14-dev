module
public import P.M74610
public import P.M38030
public import P.M78575
public import P.M42796

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w904492 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem w453098 (w : w178017 L) (P : Nat.Primes) (hP : P ∈ w.w467740) (h7 : 7 ≤ (P : ℕ)) {n : ℕ}
    {T w139207 e₁ e : ℝ} (hT : 1 ≤ T) (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀]
    [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (w501155 : L ≃ₐ[ℚ] L)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) : ℝ) ≤ T)
    (b : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (hb : ∀ i, w849085 n (b i)) (w015969 : 1 ≤ w139207)
    (w536209 : ∀ i m μ, (b i m μ : ℝ) ≤ w139207) (hsupp : ∀ i m μ, b i m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j), w501155) m μ ≤ b (none, w501155) m μ ∧
      b (none, w501155) (m + 1) μ ≤ b (some (.inr j), w501155) m μ) {k : ℕ} (hk : 3 ≤ k)
    (w328243 : ∀ m μ, (b (none, w501155) m μ : ℝ) - b (some (.inr j), w501155) m μ ≠ 0 → μ ≤ w139207 ∧
      2 * μ / k ≤ (b (none, w501155) m μ : ℝ) - b (some (.inr j), w501155) m μ ∧
      (b (none, w501155) m μ : ℝ) - b (some (.inr j), w501155) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L) → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w369767 fun o i => E i o)
    (c : Fin k → ℤ) (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.W.M.F)
    (w833458 : ∀ v, dist (w.v040221 P (z v))
      (w.v886128.v896483 P n b (w026286 E (none, w501155) (some (.inr j), w501155) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (s : ℤ) (x : w.W.M.F)
    (hx : dist (w.v040221 P x)
      (w.v886128.v896483 P n b (w026286 E (none, w501155) (some (.inr j), w501155) (s : ZMod ((P : ℕ) ^ n)))) ≤ e) :
    dist (w512847 (P : ℕ) c (fun v => w.v040221 P (z v)) s) (w.v040221 P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * w139207 * T + k * e := by
  classical
  have := (w.core P).dense
  have w532320 : 0 < k := by omega
  have hij : ((none, w501155) : Option (σ₀ ⊕ σ₁) × (L ≃ₐ[ℚ] L)) ≠ (some (.inr j), w501155) := by simp
  set x' : ℤ → (w.core P).W'.M.F := w839212 (w.sys P h7) n b E (none, w501155) (some (.inr j), w501155) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have w814082 : OnePoint.infty ∉ N := by
    simp [hN]
  have w354103 : 0 < w139207 := by linarith
  have hw := w970150 (w.sys P h7) b N w.w012600 hT hn hij hcard hb w536209 hsupp hint w814082 (hNcard ▸ hk)
    (fun m μ hd => ⟨(w328243 m μ hd).1, by rw [hNcard]; exact (w328243 m μ hd).2.1, (w328243 m μ hd).2.2⟩) w354103 E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, w224301⟩ := hw
  have w645393 : Function.Injective fun i => (c i : AlgebraicClosure (ZMod P)) := by
    intro a a' h
    apply hc
    apply (algebraMap (ZMod P) (AlgebraicClosure (ZMod P))).injective
    simpa [map_intCast] using h
  have w266278 : ∀ t : ℤ, w.v886128.v896483 P n b (w026286 E (none, w501155) (some (.inr j), w501155) (t : ZMod ((P : ℕ) ^ n))) =
      (w.core P).v133105 (x' t) := by
    intro t
    rw [w883580.w178017.w190463 w.v886128 P h7]
    rfl
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (w833458 ⟨0, w532320⟩)
  have e1 : dist (w512847 (P : ℕ) c (fun v => w.v040221 P (z v)) s)
      (w512847 (P : ℕ) c (fun v => (w.core P).v133105 (x' (c v))) s) ≤ k * e₁ := by
    unfold w512847
    refine (w228926 _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P)))), e₁ := by
          apply Finset.sum_le_sum
          intro v w573381
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 w573381
          have hex : ∃ i', ((c i' : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) =
              ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) := ⟨i, rfl⟩
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          dsimp only
          rw [← w266278]
          exact w833458 _
      _ = (Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) :
            OnePoint (AlgebraicClosure (ZMod P))))).card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (w512847 (P : ℕ) c (fun v => (w.core P).v133105 (x' (c v))) s)
      ((w.core P).v133105 ((k : ℝ≥0) • x' s)) ≤ 2 * w139207 * T := by
    rw [← w233226 (w.core P) c w645393, (w.core P).w188693.dist_eq,
      w024930 c hc (fun v => x' (c v)) x' hcong (fun v => rfl) s]
    have h := w224301 s
    rwa [hNcard] at h
  have w694113 : dist ((w.core P).v133105 ((k : ℝ≥0) • x' s)) (w.v040221 P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).v133105 ((k : ℝ≥0) • x' s) = (k : ℝ≥0) • (w.core P).v133105 (x' s) := by
      simp only [Core.v133105]
      exact w322504.w919229 _ _ _ _
    rw [hi, w178017.w048352, w903466.v039638, dist_comm, ← w266278]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ dist (w512847 (P : ℕ) c (fun v => w.v040221 P (z v)) s) (w512847 (P : ℕ) c (fun v => (w.core P).v133105 (x' (c v))) s) +
        dist (w512847 (P : ℕ) c (fun v => (w.core P).v133105 (x' (c v))) s) ((w.core P).v133105 ((k : ℝ≥0) • x' s)) +
        dist ((w.core P).v133105 ((k : ℝ≥0) • x' s)) (w.v040221 P ((k : ℝ≥0) • x)) := dist_triangle4 _ _ _ _
    _ ≤ k * e₁ + 2 * w139207 * T + k * e := by linarith

end w883580.Field.v690086
