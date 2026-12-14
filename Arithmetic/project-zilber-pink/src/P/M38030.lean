module

public import P.M68164
public import P.M54430
public import P.M42384

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

open Classical in
theorem w024930 {p : ℕ} [Fact p.Prime] {W : w630197 p} {k : ℕ} (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod p)) (z : Fin k → W.M.F) (x : ℤ → W.M.F)
    (hx : ∀ s s' : ℤ, s ≡ s' [ZMOD p] → x s = x s') (hz : ∀ v, z v = x (c v)) (u : ℤ) :
    w512847 p c z u = v812354 p (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))) (w072395 x)
      ((u : ZMod p) : OnePoint (ZMod p)) := by
  have w645393 : Function.Injective (algebraMap (ZMod p) (w702044 p)) := (algebraMap (ZMod p) (w702044 p)).injective
  have hcast : ∀ n : ℤ, v343061 (K := w702044 p) p ((n : ZMod p) : OnePoint (ZMod p)) = ((n : w702044 p) : OnePoint (w702044 p)) := by
    intro n
    simp [v343061, map_intCast]
  unfold w512847 v812354
  rw [hcast u]
  have hN : (Finset.univ.image fun v => ((c v : ZMod p) : OnePoint (ZMod p))).map (v343061 (K := w702044 p) p) =
      Finset.univ.image fun v => ((c v : w702044 p) : OnePoint (w702044 p)) := by
    rw [Finset.map_eq_image, Finset.image_image]
    congr 1
  rw [hN]
  apply w771558
  intro v w573381
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 w573381
  have hex : ∃ i', ((c i' : w702044 p) : OnePoint (w702044 p)) = ((c i : w702044 p) : OnePoint (w702044 p)) := ⟨i, rfl⟩
  rw [dite_cond_eq_true (eq_true hex)]
  have hi : hex.choose = i := by
    apply hc
    have h2 : ((c hex.choose : w702044 p)) = (c i : w702044 p) := OnePoint.coe_injective hex.choose_spec
    apply w645393
    simpa [map_intCast] using h2
  rw [hi, hz i]
  have hinv : Function.invFun (v343061 (K := w702044 p) p) ((c i : w702044 p) : OnePoint (w702044 p)) =
      ((c i : ZMod p) : OnePoint (ZMod p)) := by
    rw [← hcast (c i)]
    exact Function.leftInverse_invFun (v343061 (K := w702044 p) p).injective _
  simp only [hinv, w072395, OnePoint.elim_some]
  apply hx
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  rw [ZMod.natCast_zmod_val]

theorem w175530 (w : w178017) (P : Nat.Primes) (h7 : 7 ≤ (P : ℕ)) {n : ℕ} {T w139207 e₁ e : ℝ} (hT : 1 ≤ T)
    (hn : n * Real.log P ≤ T) {σ₀ σ₁ : Type} [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
    (j : σ₁) (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0)
    (hb : ∀ α, w849085 n (b α)) (w015969 : 1 ≤ w139207) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < (P : ℕ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) {k : ℕ}
    (hk : 3 ≤ k) (w328243 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → μ ≤ w139207 ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n)) (hE : w369767 fun ω α => E α ω) (c : Fin k → ℤ)
    (hc : Function.Injective fun v => (c v : ZMod P)) (z : Fin k → w.A.M.F)
    (w833458 : ∀ v, dist (w.A.w420401 P (z v)) (w.v896483 P n b (w026286 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (u : ℤ) (x : w.A.M.F)
    (hx : dist (w.A.w420401 P x) (w.v896483 P n b (w026286 E none (some (.inr j)) (u : ZMod ((P : ℕ) ^ n)))) ≤ e) :
    dist (w512847 (P : ℕ) c (fun v => w.A.w420401 P (z v)) u) (w.A.w420401 P ((k : ℝ≥0) • x)) ≤ k * e₁ + 2 * w139207 * T + k * e := by
  classical
  have := (w.core P).dense
  have w532320 : 0 < k := by omega
  set x' : ℤ → (w.core P).W'.M.F := w839212 (w.sys P h7) n b E none (some (.inr j)) with hx'
  set N : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hN
  have hNcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hc (OnePoint.coe_injective h))]
    simp
  have w814082 : OnePoint.infty ∉ N := by
    simp [hN]
  have w521642 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → 1 ≤ μ := by
    intro m μ hd
    by_cases h0 : b none m μ = 0
    · have h1 : b (some (.inr j)) m μ ≠ 0 := by
        intro h1
        apply hd
        simp [h0, h1]
      exact (hsupp _ m μ h1).1.le
    · exact (hsupp _ m μ h0).1.le
  have hw := w159446 (w.sys P h7) j b N w.w012600 hT hn hcard hb w536209 hsupp hint w814082 (hNcard ▸ hk)
    (lo := 1) (hi := w139207) (fun m μ hd => ⟨⟨w521642 m μ hd, (w328243 m μ hd).1⟩, by rw [hNcard]; exact (w328243 m μ hd).2.1,
      (w328243 m μ hd).2.2⟩) one_pos w015969 le_rfl E hE
  dsimp only at hw
  obtain ⟨hcong, -, -, w224301⟩ := hw
  have w645393 : Function.Injective fun i => (c i : AlgebraicClosure (ZMod P)) := by
    intro a a' h
    apply hc
    apply (algebraMap (ZMod P) (AlgebraicClosure (ZMod P))).injective
    simpa [map_intCast] using h
  have w266278 : ∀ s : ℤ, w.v896483 P n b (w026286 E none (some (.inr j)) (s : ZMod ((P : ℕ) ^ n))) =
      (w.core P).v133105 (x' s) := by
    intro s
    rw [w178017.w190463 w P h7]
    rfl
  have he₁ : 0 ≤ e₁ := le_trans dist_nonneg (w833458 ⟨0, w532320⟩)
  have e1 : dist (w512847 (P : ℕ) c (fun v => w.A.w420401 P (z v)) u)
      (w512847 (P : ℕ) c (fun v => (w.core P).v133105 (x' (c v))) u) ≤ k * e₁ := by
    unfold w512847
    refine (w228926 _ _ _ _ _).trans ?_
    calc _ ≤ ∑ _v ∈ Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P)))), e₁ := by
          apply Finset.sum_le_sum
          intro v w573381
          obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 w573381
          have hex : ∃ i', ((c i' : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) =
              ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))) := ⟨i, rfl⟩
          rw [dite_cond_eq_true (eq_true hex), dite_cond_eq_true (eq_true hex)]
          dsimp only
          rw [← w266278]
          exact w833458 _
      _ = (Finset.univ.image (fun i => ((c i : AlgebraicClosure (ZMod P)) : OnePoint (AlgebraicClosure (ZMod P))))).card * e₁ := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ k * e₁ := by
          apply mul_le_mul_of_nonneg_right _ he₁
          exact_mod_cast (Finset.card_image_le.trans (by simp))
  have e2 : dist (w512847 (P : ℕ) c (fun v => (w.core P).v133105 (x' (c v))) u)
      ((w.core P).v133105 ((k : ℝ≥0) • x' u)) ≤ 2 * w139207 * T := by
    rw [← w233226 (w.core P) c w645393, (w.core P).w188693.dist_eq,
      w024930 c hc (fun v => x' (c v)) x' hcong (fun v => rfl) u]
    have h := w224301 u
    rwa [hNcard] at h
  have w694113 : dist ((w.core P).v133105 ((k : ℝ≥0) • x' u)) (w.A.w420401 P ((k : ℝ≥0) • x)) ≤ k * e := by
    have hi : (w.core P).v133105 ((k : ℝ≥0) • x' u) = (k : ℝ≥0) • (w.core P).v133105 (x' u) := by
      simp only [Core.v133105]
      exact w322504.w919229 _ _ _ _
    rw [hi, v746865.w817772, w903466.v039638, dist_comm, ← w266278]
    push_cast
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  calc _ ≤ dist (w512847 (P : ℕ) c (fun v => w.A.w420401 P (z v)) u) (w512847 (P : ℕ) c (fun v => (w.core P).v133105 (x' (c v))) u) +
        dist (w512847 (P : ℕ) c (fun v => (w.core P).v133105 (x' (c v))) u) ((w.core P).v133105 ((k : ℝ≥0) • x' u)) +
        dist ((w.core P).v133105 ((k : ℝ≥0) • x' u)) (w.A.w420401 P ((k : ℝ≥0) • x)) := dist_triangle4 _ _ _ _
    _ ≤ k * e₁ + 2 * w139207 * T + k * e := by linarith

end w883580
