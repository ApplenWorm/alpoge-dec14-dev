import P.M49271
import P.M65644

noncomputable section
namespace w439130.w906888.w487073.w451509
open w313156 NumberField Height MvPolynomial Module w439130.V w439130.V.v878938

namespace w787850

private theorem w424165 {G : ℕ → ℕ} (hG : w618655.w767388 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem w499395 {G G' : ℕ → ℕ} (h : w618655.Lift G G') (b : ℕ) : G b ≤ G' b := by
  refine le_trans ?_ (h.2 b)
  rw [Function.iterate_succ_apply']
  exact h.1.1 (Function.id_le_iterate_of_id_le (w424165 h.1) 98 b)

private def w165423 (S : System) (lead : S.B → S.σ) (ε : ℝ) (e : ℕ) (F : Type) [Field F] [NumberField F]
    (T : ℝ) : Prop :=
  ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.v724991 x v → S.w192684 lead x →
    S.w536890 e x ∨ logHeight (S.w349835 v) ≤ S.rhs ε 0 x + T

private def w552014 (S : System) (ε : ℝ) (e : ℕ) (F : Type) [Field F] [NumberField F] (T : ℝ) : Prop :=
  ∀ (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F), S.v724991 x v →
    S.w536890 e x ∨ logHeight (S.w349835 v) ≤ S.rhs ε 0 x + T

private theorem w068357 (S : System) (hσ : IsEmpty S.σ) {ε : ℝ} (hε : 0 < ε) (e : ℕ) (F : Type)
    [Field F] [NumberField F] {T : ℝ} (hT : 0 ≤ T) : w552014 S ε e F T := by
  intro x v _
  refine Or.inr ?_
  have : Subsingleton {I : S.σ → S.σ ⊕ S.ν // S.β ∘ I = S.β ∘ Sum.inl} :=
    ⟨fun a b => Subtype.ext (funext fun s => (hσ.false s).elim)⟩
  rw [logHeight_eq_zero_of_subsingleton]
  simp only [System.rhs, Finset.univ_eq_empty, Finset.sum_empty, zero_add, Pi.zero_apply, zero_mul, add_zero]
  exact add_nonneg (mul_nonneg hε.le (Finset.sum_nonneg fun b _ => logHeight_nonneg _)) hT

open w778159 in
private theorem w424637 (S : System) {ε : ℝ} (hε : 0 < ε) {e : ℕ} (he : 1 ≤ e) (F : Type) [Field F]
    [NumberField F] {T : ℝ} (hT : 0 ≤ T) (hN : ∀ lead, S.w892719 lead → w165423 S lead ε e F T) :
    w552014 S ε e F T := by
  by_cases hσ : IsEmpty S.σ
  · exact w068357 S hσ hε e F hT
  obtain ⟨s₀⟩ := not_isEmpty_iff.mp hσ
  have key : ∀ b, ∃ s, (∃ t, S.β (.inl t) = b) → S.β (.inl s) = b := fun b => by
    by_cases h : ∃ t, S.β (.inl t) = b
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨s₀, fun h' => absurd h' h⟩
  choose lead hlead using key
  have hL : S.w892719 lead := fun s => hlead _ ⟨s, rfl⟩
  have hB := hN lead hL
  intro x v hx
  by_cases hz : ∃ s, x (.inl s) = 0
  · obtain ⟨s, hs⟩ := hz
    exact Or.inl ⟨X s, X_ne_zero s, w354196 _ he s, by simp [hs]⟩
  push Not at hz
  set c : S.B → F := fun b => (x (.inl (lead b)))⁻¹ with w215133
  have hc : ∀ b, c b ≠ 0 := fun b => inv_ne_zero (hz _)
  choose k hk using S.homogeneous
  have w197245 : ∀ i l, aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
      (c (S.β l))⁻¹ * (w401155 c (k i) * aeval x (pderiv l (S.ρ i))) := fun i l =>
    (eq_inv_mul_iff_mul_eq₀ (hc _)).mpr (w277663 (hk i) c x l)
  obtain ⟨h1, h2, h3, h4⟩ := hx
  have w048444 : S.v724991 (fun l => c (S.β l) * x l) (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) := by
    refine ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩
    · rw [w044781 (hk i), h1, mul_zero]
    · have hM : (Matrix.of fun i j => aeval (fun l => c (S.β l) * x l) (pderiv (.inr j) (S.ρ i))) =
          Matrix.diagonal (fun i => w401155 c (k i)) * (Matrix.of fun i j => aeval x (pderiv (.inr j) (S.ρ i))) *
            Matrix.diagonal (fun j => (c (S.β (.inr j)))⁻¹) := by
        ext i j
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, w197245]
        ring
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
      exact mul_ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => w993378 hc _) h2)
        (Finset.prod_ne_zero_iff.mpr fun j _ => inv_ne_zero (hc _))
    · beta_reduce
      rw [h3]
      split_ifs with h
      · subst h
        simp [hc]
      · simp
    · beta_reduce
      have w220495 : ∀ l, c (S.β l) / c (S.β (.inl s)) * v s l * aeval (fun l => c (S.β l) * x l) (pderiv l (S.ρ i)) =
          ((c (S.β (.inl s)))⁻¹ * w401155 c (k i)) * (v s l * aeval x (pderiv l (S.ρ i))) := fun l => by
        rw [w197245]
        have := hc (S.β l)
        field_simp
      rw [Finset.sum_congr rfl fun l _ => w220495 l, ← Finset.mul_sum, h4, mul_zero]
  have w912555 : S.w192684 lead (fun l => c (S.β l) * x l) := by
    refine ⟨fun s => mul_ne_zero (hc _) (hz s), fun s => ?_⟩
    simp only [hL s, w215133]
    exact inv_mul_cancel₀ (hz _)
  rcases hB _ _ w048444 w912555 with hE | hle
  · obtain ⟨H, w152520, hHs, w387121⟩ := hE
    refine Or.inl ⟨H, w152520, hHs, ?_⟩
    obtain ⟨w093005, w121855⟩ := hHs.1
    have hs := w044781 (β := S.β ∘ Sum.inl) w121855 c (x ∘ Sum.inl)
    have hs' : aeval ((fun l => c (S.β l) * x l) ∘ Sum.inl) H = w401155 c w093005 * aeval (x ∘ Sum.inl) H := hs
    rw [w387121] at hs'
    exact (mul_eq_zero.mp hs'.symm).resolve_left (w993378 hc _)
  · right
    have hP : S.w349835 (fun s l => c (S.β l) / c (S.β (.inl s)) * v s l) = S.w349835 v := by
      funext I
      have hM : (Matrix.of fun s t => c (S.β (I.1 t)) / c (S.β (.inl s)) * v s (I.1 t)) =
          Matrix.diagonal (fun s => (c (S.β (.inl s)))⁻¹) * (Matrix.of fun s t => v s (I.1 t)) *
            Matrix.diagonal (fun t => c (S.β (.inl t))) := by
        ext s t
        have hI : S.β (I.1 t) = S.β (.inl t) := congrFun I.2 t
        simp only [Matrix.of_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hI]
        ring
      simp only [System.w349835]
      rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, mul_comm,
        ← mul_assoc, ← Finset.prod_mul_distrib]
      simp [hc]
    have hH : ∀ b, w485692 S.β (fun l => c (S.β l) * x l) b = w485692 S.β x b := fun b => by
      simp only [w485692]
      rw [show (fun l : {l // S.β l = b} => c (S.β l.1) * x l.1) = c b • fun l : {l // S.β l = b} => x l.1 from
        funext fun l => by simp [l.2]]
      exact logHeight_smul_eq_logHeight _ (hc b)
    have hR : S.rhs ε 0 (fun l => c (S.β l) * x l) = S.rhs ε 0 x := by
      simp only [System.rhs, hH]
    rw [← hP, ← hR]
    exact hle

end w787850

open w787850 in
theorem w785298 : w787850 := by
  intro hT G G' hL hN n σ ν B _ _ _ _ _ _ β ρ hn hρ F _ _ x v hx
  let S : System := { σ := σ, ν := ν, B := B, β := β, ρ := ρ, homogeneous := fun i => (hρ i).1 }
  have w285666 : 0 ≤ (finrank ℚ F : ℝ) * v088870 (G n) F :=
    mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ((hT F).2.2.1 _))
  have hB : w552014 S (1 / (n + 1)) (G n) F (finrank ℚ F * v088870 (G n) F) :=
    w424637 S (by positivity) ((Nat.one_le_pow _ _ (by omega)).trans (hL.1.2 n)) F w285666
      fun lead hlead x v hx hnorm => hN S lead n hlead hn hρ F x v hx hnorm
  rcases hB x v hx with ⟨H, hH, hs, hx0⟩ | hle
  · exact Or.inl ⟨H, hH, w358252 (w499395 hL n) hs, hx0⟩
  · refine Or.inr (hle.trans ?_)
    simp only [System.rhs, Pi.zero_apply, zero_mul, add_zero]
    gcongr
    exact (hT F).2.1 _ _ (w499395 hL n)

end w439130.w906888.w487073.w451509
