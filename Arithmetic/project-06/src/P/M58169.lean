module
public import P.M89751
public import P.M06258
public import P.M49236

@[expose] public section

noncomputable section
namespace w439130.w777336
open w351061 NumberField Height MvPolynomial Module w439130.V w439130.V.w618655 w439130.V.w214750
open w439130.V.w618655.w450958
open w439130.w056610.w637777 (w968506 w557432 v939105 w958761)

namespace w695735

theorem w468602 {σ F : Type} [Field F] (w : σ → F) (y : F) (P : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ P).eval₂ (aeval w).toRingHom y = aeval (fun o => o.elim y w) P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [optionEquivLeft_C, Polynomial.eval₂_C]
    simp
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    congr 1
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem w765690 {K τ : Type} [Field K] [CharZero K] {y : τ → K} (hy : AlgebraicIndependent ℚ y)
    {c : MvPolynomial τ ℤ} (hc : c ≠ 0) : aeval y c ≠ 0 := by
  rw [← MvPolynomial.aeval_map_algebraMap ℚ]
  intro h
  apply hc
  have h₀ : MvPolynomial.map (algebraMap ℤ ℚ) c = 0 := hy (h.trans (map_zero _).symm)
  exact MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (h₀.trans (map_zero _).symm)

theorem w230112 {a : ℕ} {G G' : ℕ → ℕ} (hS : v155653 a G G') {g M n : ℕ} (hn : n ≤ a) (hM : M + 1 ≤ a) :
    (M + 1) * G^[4] g * (n + 1) ≤ G' g := by
  have hG := hS.1
  have a1 : 4 * ((M + 1) * G^[4] g + (M + 1) + G^[4] g + 1) ≤ G^[5] g :=
    hG.w522362 (by omega) (Nat.le_add_left _ _)
  have w317265 : (M + 1) * G^[4] g ≤ G^[5] g := by omega
  have h5 : n + 1 ≤ a + G^[5] g := by have := hG.w877084 5 g; omega
  have a2 : 4 * ((M + 1) * G^[4] g * (n + 1) + (M + 1) * G^[4] g + (n + 1) + 1) ≤ G^[6] g :=
    hG.w522362 (w317265.trans (Nat.le_add_left _ _)) h5
  have a2' : (M + 1) * G^[4] g * (n + 1) ≤ G^[6] g := by omega
  exact a2'.trans (hS.le (by norm_num) le_rfl)

end w695735

open w695735 in
theorem w665747 : w777336.w695735 := by
  intro a G G' hS g P T f hT hP hf hind F _ _ z hz
  classical
  have hG := hS.1
  set r : Fin P.n → P.K := fun i => f i.succ / f 0 with w350856
  have law := hG.field P.K P.n (P.x ∘ T) hT.1 hT.2.1
  have am := hG.w496484 ⟨P.K, Fin P.n, P.x ∘ T, hT.1.1⟩
  have hle : ∀ i, i ≤ 99 → G^[i] g ≤ G' g := fun i hi => hS.le hi le_rfl
  have hgi : ∀ i, g ≤ G^[i] g := fun i => hG.w016201 i g
  have w839725 : g ≤ G g := by simpa using hgi 1
  have hmem : ∀ i, i ≤ 99 → ∀ x, w854558 (G^[i] g) (P.x ∘ T) x → x ∈ z.A :=
    fun i hi x hx => hz _ (w968506 (hle i hi) hx)
  have w114572 : w854558 (G g) (P.x ∘ T) (f 0)⁻¹ := (am g (f 0) (f 0) (hf 0) (hf 0)).2.2.2.1
  have hr : ∀ l, w854558 (G^[2] g) (P.x ∘ T) (r l) := fun l => by
    have := (am (G g) (f l.succ) (f 0)⁻¹ (w968506 w839725 (hf l.succ)) w114572).2.1
    simpa [w350856, div_eq_mul_inv] using this
  have hbasis : IsTranscendenceBasis ℚ r :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite hT.1.cardinalMk_eq_trdeg.symm.le
  have halg : ∀ x : P.K, IsAlgebraic (Algebra.adjoin ℚ (Set.range r)) x := fun x => by
    haveI := hbasis.isAlgebraic
    exact Algebra.IsAlgebraic.isAlgebraic x
  have hcard : Fintype.card (Fin P.n) ≤ (a + 2) ^ 2 := by
    rw [Fintype.card_fin]
    have := hT.2.1
    exact (by omega : P.n ≤ a + 2).trans (Nat.le_self_pow (by norm_num) _)
  have w135205 : z.val 0 = 0 := by rw [w557432 z z.A.zero_mem]; exact map_zero z.φ
  have hd : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 Module.finrank_pos
  set w : Fin P.n → F := z.val ∘ r with w381514
  have w721131 : ∀ b, logHeight₁ (z.val (P.x b)) ≤ G^[4] g * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
    intro b
    have hxb : w854558 (G^[3] g) r (P.x b) :=
      law.base (G^[2] g) (Fin P.n) r (P.x b) hind hr (w968506 (hgi 2) (hP.2.2.1 b)) (halg _)
    obtain ⟨H, w152520, w954584, w528251⟩ := hxb
    set R := optionEquivLeft ℤ (Fin P.n) H with w726349
    have hRb : w596923 (G^[3] g) R := w670129 w954584
    have w221876 : R ≠ 0 := fun h => w152520 ((optionEquivLeft ℤ (Fin P.n)).injective (h.trans (map_zero _).symm))
    obtain ⟨k, hk⟩ : ∃ k, R.coeff k ≠ 0 := by
      by_contra w264725
      push_neg at w264725
      exact w221876 (Polynomial.ext fun k => by simp [w264725 k])
    have hq : w913216 (G^[3] g) r (aeval r (R.coeff k)) := by
      have w313712 : v992012 (G^[3] g) (1 : MvPolynomial (Fin P.n) ℤ) := by
        have := w191211 (σ := Fin P.n) (g := G^[3] g) (m := 1) (by simpa using Nat.one_le_two_pow)
        simpa using this
      exact ⟨R.coeff k, 1, hRb.2 k, w313712, by simp, by simp⟩
    have w970366 : w854558 (G^[4] g) (P.x ∘ T) (aeval r (R.coeff k)) :=
      law.quot (G^[3] g) (Fin P.n) r _ hcard (fun l => w968506 (hG.w496146 (by norm_num) le_rfl)
        (hr l)) hq
    have hc0 := w765690 hind hk
    have hcz := hG.v422543 hT.1.1 (hle 5 (by norm_num)) hz w970366 hc0
    have w207605 : ∀ l, r l ∈ z.A := fun l => hmem 2 (by norm_num) _ (hr l)
    obtain ⟨-, w144612⟩ := w958761 z r w207605 (R.coeff k)
    have w639332 : ∃ k, aeval w (R.coeff k) ≠ 0 := by
      refine ⟨k, ?_⟩
      intro h0
      have : z.val (aeval r (R.coeff k)) = 0 := by rw [w144612]; exact h0
      rw [this, zero_mul] at hcz
      exact zero_ne_one hcz
    have w544485 : ∀ o : Option (Fin P.n), o.elim (P.x b) r ∈ z.A := by
      rintro (_ | l)
      · exact hmem 0 (by norm_num) _ (hP.2.2.1 b)
      · exact w207605 l
    have w990265 : (fun o : Option (Fin P.n) => z.val (o.elim (P.x b) r)) = fun o => o.elim (z.val (P.x b)) w := by
      funext o
      cases o <;> rfl
    have w432456 : R.eval₂ (aeval w).toRingHom (z.val (P.x b)) = 0 := by
      rw [w468602, ← w990265]
      obtain ⟨-, w573381⟩ := w958761 z (fun o : Option (Fin P.n) => o.elim (P.x b) r) w544485 H
      rw [← w573381, w528251, w135205]
    have h := hG.root (G^[3] g) F (Fin P.n) w (z.val (P.x b)) R hRb w639332 w432456
    have w394784 : (0 : ℝ) ≤ G^[4] g := Nat.cast_nonneg _
    simp only [w351061.ht, ← Finset.sum_div] at h
    have h2 := mul_le_mul_of_nonneg_right h hd.le
    rw [div_mul_cancel₀ _ hd.ne'] at h2
    calc logHeight₁ (z.val (P.x b)) ≤ G (G^[3] g) * (1 + (∑ l, logHeight₁ (w l)) / finrank ℚ F) * finrank ℚ F := h2
      _ = G^[4] g * (finrank ℚ F + ∑ l, logHeight₁ (w l)) := by
        rw [show G (G^[3] g) = G^[4] g from rfl]
        field_simp
  have hw : ∀ l, logHeight₁ (w l) ≤ logHeight (z.val ∘ f) := fun l => by
    by_cases h0 : f 0 = 0
    · have : w l = 0 := by simp [w381514, w350856, h0, w135205]
      rw [this, logHeight₁_zero]
      exact logHeight_nonneg _
    · have w029106 := hG.v422543 hT.1.1 (hle 1 (by norm_num)) hz (hf 0) h0
      have hfA : ∀ i, f i ∈ z.A := fun i => hmem 0 (by norm_num) _ (hf i)
      have w983910 : (f 0)⁻¹ ∈ z.A := hmem 1 (by norm_num) _ w114572
      have hq : w l = z.val (f l.succ) / z.val (f 0) := by
        simp only [w381514, w350856, Function.comp_apply, div_eq_mul_inv]
        rw [v939105 z (hfA l.succ) w983910, eq_inv_of_mul_eq_one_right w029106]
      rw [hq, logHeight₁_div_eq_logHeight]
      have he : ![z.val (f l.succ), z.val (f 0)] = (z.val ∘ f) ∘ ![l.succ, 0] := by
        funext k
        fin_cases k <;> rfl
      rw [he]
      exact logHeight_comp_le _ _
  have hsum : ∑ l, logHeight₁ (w l) ≤ P.n * logHeight (z.val ∘ f) := by
    calc ∑ l, logHeight₁ (w l) ≤ ∑ _l : Fin P.n, logHeight (z.val ∘ f) := Finset.sum_le_sum fun l _ => hw l
      _ = P.n * logHeight (z.val ∘ f) := by simp
  set w810378 := logHeight (z.val ∘ f)
  set d : ℝ := (finrank ℚ F : ℝ)
  have w244673 : 0 ≤ w810378 := logHeight_nonneg _
  have w394784 : (0 : ℝ) ≤ G^[4] g := Nat.cast_nonneg _
  have w313712 : ∀ b, logHeight₁ (z.val (P.x b)) ≤ G^[4] g * (d + P.n * w810378) := fun b =>
    (w721131 b).trans (mul_le_mul_of_nonneg_left (by linarith) w394784)
  have w446516 : logHeight (z.val ∘ P.x) ≤ (P.M + 1) * (G^[4] g * (d + P.n * w810378)) := by
    calc logHeight (z.val ∘ P.x) ≤ ∑ b, logHeight₁ (z.val (P.x b)) := w439130.V.v992012.w243799 _
      _ ≤ ∑ _b : Fin (P.M + 1), G^[4] g * (d + P.n * w810378) := Finset.sum_le_sum fun b _ => w313712 b
      _ = (P.M + 1) * (G^[4] g * (d + P.n * w810378)) := by simp
  have w177481 := w230112 hS hT.2.1 hT.2.2 (g := g)
  have hC : ((P.M : ℝ) + 1) * G^[4] g * (P.n + 1) ≤ G' g := by exact_mod_cast w177481
  have w143865 : (0 : ℝ) ≤ P.n := Nat.cast_nonneg _
  have w646646 : (0 : ℝ) ≤ P.M + 1 := by positivity
  have w702439 : 0 ≤ d + w810378 := by linarith
  calc logHeight (z.val ∘ P.x) ≤ (P.M + 1) * (G^[4] g * (d + P.n * w810378)) := w446516
    _ ≤ ((P.M : ℝ) + 1) * G^[4] g * (P.n + 1) * (d + w810378) := by
      have : d + P.n * w810378 ≤ (P.n + 1) * (d + w810378) := by nlinarith
      have := mul_le_mul_of_nonneg_left this (mul_nonneg w646646 w394784)
      nlinarith
    _ ≤ G' g * (d + w810378) := mul_le_mul_of_nonneg_right hC w702439

end w439130.w777336
