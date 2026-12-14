module

public import P.M07498
public import P.M92177
public import P.M91008
public import P.M51302
public import P.M67128
public import P.M32195

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w357961.w080701 w903466 w904492

variable (w : w178017) {ω : v052466} {n : ℕ} {T w139207 lo hi w838590 τ w453407 ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → w131897 → ℤ) (c : Fin k → ℤ) (D : w904492.v999155 w.A.M k)

theorem w302474 (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, w849085 n (b α))
    (w342570 : 100 ≤ w139207) (w536209 : ∀ α m μ, (b α m μ : ℝ) ≤ w139207) (he₁ : e₁ ≤ w139207)
    (w065041 : w139207 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < w838590)
    (w884369 : ∀ P ∈ ω.S, w838590 ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (w328243 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ w139207) (hV : ∀ α, Loc (V α))
    (w058702 : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V)
    (hτ : 0 ≤ τ) (w727537 : τ ≤ w453407) (w052836 : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * w453407 ≤ 1 / 2)
    (hc : Function.Injective c) (w463900 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (w968356 : ω.w953472 ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = w320320 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.w152852 (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (w833458 : ∀ v, ω.w953472 ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → w131897 → ZMod ((P : ℕ) ^ n), w098394 τ E V →
      dist (w.A.w420401 P (D.z v)) (w.v896483 P n b (w026286 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {w743383 w700772 : Type} [Fintype w743383] [Fintype w700772] (X : w131897 → ZMod N) (T₀ : w131897 → w743383) (T₁ : w131897 → w700772)
    (w029736 : w369767 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (w796717 : (Fintype.card w743383 : ℝ) ≤ Real.exp T) (w882960 : (Fintype.card w700772 : ℝ) ≤ Real.exp T) (w693917 : V none = w136914 X)
    (w846249 : ∀ a, w704569 (V (some (.inl a))) T₀) (hV₁ : ∀ b', w704569 (V (some (.inr b'))) T₁) :
    ∃ y : w.A.M.F, w.A.w152852 y ∧ w327685 y (w280600 w139207 T) ∧
      dist y (hi.toNNReal • w851296 w.A.tow058570 T₁) ≤ 3 ∧
      w225675 y ^ 2 ≤ w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ∧
      ∀ w120109 : w904492.v999155 w.A.M (k + 1), (∀ v : Fin k, w120109.g v.castSucc = D.g v) →
        (∀ v : Fin k, w120109.z v.castSucc = D.z v) → (∀ v : Fin k, w120109.R v.castSucc = D.R v) →
        w120109.g (Fin.last k) = w004295 OnePoint.infty → w120109.z (Fin.last k) = y →
        w120109.R (Fin.last k) = w280600 w139207 T →
        2 * k * (hi * w501510 n (fun b' : σ₁ => b (some (.inr b'))) +
            w217650 n (b none) (b (some (.inr j)))) - w522369 w139207 T w453407 e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
          w225675 (w120109.v565840.v892529 (0, 1)) ^ 2 - w225675 (D.v565840.v892529 (0, 1)) ^ 2 := by
  classical
  have w857782 : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have w578897 : 1 ≤ k := by omega
  have hgi : w837720 ℚ !![(0 : ℤ), 1; -1, 0] = w004295 (OnePoint.infty : OnePoint ℚ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [w837720, w004295, Matrix.map_apply]
  have hdi : (!![(0 : ℤ), 1; -1, 0]).det = 1 := by simp [Matrix.det_fin_two]
  have hsi : (v232916 !![(0 : ℤ), 1; -1, 0] : ℝ) ≤ Real.exp (T ^ 2) := by
    have h1 : v232916 !![(0 : ℤ), 1; -1, 0] ≤ 1 := by
      unfold v232916
      refine Finset.sup_le fun q _ => ?_
      obtain ⟨a, b⟩ := q
      fin_cases a <;> fin_cases b <;> simp
    exact (by exact_mod_cast h1 : (v232916 !![(0 : ℤ), 1; -1, 0] : ℝ) ≤ 1).trans (Real.one_le_exp (sq_nonneg T))
  have hri : ∀ P : Nat.Primes, w377981 !![(0 : ℤ), 1; -1, 0] (w904492.v749107 (OnePoint.infty : OnePoint (w637941 P))) = 0 := by
    intro P; simp [w377981, w904492.v749107]
  have w924448 : ω.w953472 ε fun P => Function.Injective
      (Fin.snoc (α := fun _ => OnePoint (w637941 P)) (w642899.w332670 P c) OnePoint.infty) := by
    refine v052466.w953472.mono ω w968356 le_rfl fun P _ hP => ?_
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    intro u v huv
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => rfl
      | cast v => simp [w642899.w332670] at huv
    | cast u =>
      induction v using Fin.lastCases with
      | last => simp [w642899.w332670] at huv
      | cast v =>
        simp only [Fin.snoc_castSucc, w642899.w332670] at huv
        have h1 : (c u : w637941 P) = (c v : w637941 P) := OnePoint.coe_injective huv
        congr 1
        apply hP
        have hu : (c u : w637941 P) = algebraMap (ZMod P) (w637941 P) (c u : ZMod P) := by simp
        have w573381 : (c v : w637941 P) = algebraMap (ZMod P) (w637941 P) (c v : ZMod P) := by simp
        rw [hu, w573381] at h1
        exact (algebraMap (ZMod P) (w637941 P)).injective h1
  have w965185 := w022076 w b V none (some (.inr j)) c D w857782 w578897 w463900 hg hR hfin hD w058702 w833458 _ hdi hsi
    (fun _ => OnePoint.infty) hri w924448 hε hΛ
  clear hΛ
  have w942730 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have w532320 : 0 < k := by omega
  have w316566 : ε < 1 := by
    by_contra h
    push_neg at h
    have : (5 : ℝ) ≤ k + 2 := by linarith
    nlinarith
  have w446405 : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := v052466.w953472.exists ω (w833458 ⟨0, w532320⟩) w316566
    obtain ⟨E, hE⟩ := w058702 P hP
    exact dist_nonneg.trans (hQ E hE)
  have hB0 : 0 ≤ B := (w.d.w285291 (hfin ⟨0, w532320⟩)).trans (hD ⟨0, w532320⟩)
  have h3 := w029736.1
  have hT₁ : Loc T₁ := Loc.w966344 h3 fun ω ω' h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
  have w128625 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have w062715 : H T₁ ≤ 3 * T := by
    have h1 : H T₁ ≤ H (fun ω => (X ω, T₀ ω, T₁ ω)) :=
      w899499 h3 fun ω ω' h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
    rw [w369767.H w029736] at h1
    refine h1.trans ?_
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card w743383 * Fintype.card w700772)).eq_or_lt with h0 | h0
    · have : ((N : ℝ) * ((Fintype.card w743383 : ℝ) * Fintype.card w700772)) = 0 := by
        push_cast at h0; rw [← h0]; ring
      rw [this, Real.log_zero]; linarith
    · push_cast at h0
      have hpos : (0 : ℝ) < N * ((Fintype.card w743383 : ℝ) * Fintype.card w700772) := mul_pos w128625 h0
      rw [Real.log_le_iff_le_exp hpos]
      have w694113 : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [w694113]
      have w918091 : (0 : ℝ) ≤ Fintype.card w743383 := Nat.cast_nonneg _
      have w860464 : (0 : ℝ) ≤ Fintype.card w700772 := Nat.cast_nonneg _
      exact mul_le_mul hN (mul_le_mul w796717 w882960 w860464 (Real.exp_pos T).le) (mul_nonneg w918091 w860464) (Real.exp_pos T).le
  obtain ⟨y, hfy, w265220, w215061, hdy, w595624, hny⟩ :=
    w760089 w hT w342570 (hlo.trans hlh) hhi hT₁ (by linarith)
  have w404693 : 0 ≤ w400455 w139207 T w453407 (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold w400455 w176568; positivity
  refine ⟨y, hfy, w265220, hdy, ?_, ?_⟩
  · unfold w522369
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * w139207 * T := by positivity
    linarith
  intro w120109 w003901 w201816 w542852 hgl w147078 w428503
  have w872014 : (w120109.R (Fin.last k) : ℝ) ≤ R := by
    rw [w428503]; unfold w280600
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ w139207 ^ 2 * T ^ 2 by positivity)
    linarith only [h1, w065041]
  have w785565 : w.d.D (w120109.z (Fin.last k)) ≤ B + R := by
    rw [w147078]
    have w618193 : 10000 ≤ w139207 * T := by nlinarith only [w342570, hT]
    have h1 : hi * T ≤ w139207 * T := mul_le_mul_of_nonneg_right hhi (by linarith only [hT])
    have h2 : w139207 ≤ w139207 * T := by nlinarith only [w342570, hT]
    have h3 : 10000 * (w139207 * T) ≤ (w139207 * T) * (w139207 * T) :=
      mul_le_mul_of_nonneg_right w618193 (by linarith only [w618193])
    have h4 : (w139207 * T) * (w139207 * T) = w139207 ^ 2 * T ^ 2 := by ring
    linarith only [w215061, h1, h2, h3, h4, w618193, hhi, w065041, hB0]
  obtain ⟨P, w572634, w645393, w671181, w580464, w974735, w800715⟩ :=
    w965185 w120109 w003901 w201816 w542852 (hgl.trans hgi.symm) w872014 (by rw [w147078]; exact hfy) w785565
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hinj : Function.Injective fun v => (c v : ZMod P) := by
    intro u v huv
    have h1 : (c u : w637941 P) = (c v : w637941 P) := by
      have hu : (c u : w637941 P) = algebraMap (ZMod P) (w637941 P) (c u : ZMod P) := by simp
      have w573381 : (c v : w637941 P) = algebraMap (ZMod P) (w637941 P) (c v : ZMod P) := by simp
      rw [hu, w573381]; exact congrArg _ huv
    have h2 := w645393 (a₁ := u.castSucc) (a₂ := v.castSucc) (by simp [w642899.w332670, w471505, h1])
    exact Fin.castSucc_injective _ h2
  have hnd : w642899.w892694 P c =
      Fin.snoc (α := fun _ => OnePoint (w637941 P)) (w642899.w332670 P c) OnePoint.infty := by
    funext v
    induction v using Fin.lastCases with
    | last => simp [w642899.w892694]
    | cast v => simp [w642899.w892694]
  exact w642899.w523516 w j b V c D P w572634 hT (hn P w572634) hcard hb w342570 w536209 he₁ hsupp w884369 hint hk
    w328243 hlo hlh hhi hV w671181 hτ w727537 w052836 w446405 hinj w580464 X T₀ T₁ w029736 hN w796717 w882960 w693917 w846249 hV₁ y (w595624 P) w120109 w201816 w147078
    (fun z hz => by rw [hnd] at hz ⊢; exact w800715 z hz _) (fun z hz => w974735 z hz _)

end w883580
