import P.M08416

open scoped BigOperators
noncomputable section
namespace w439130.Flat
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 w439130.w906888 Module

namespace w723718

def w366165 {σ : Type} (P : MvPolynomial σ ℤ) (b : ℕ) : Prop := ∀ m, |P.coeff m| ≤ b

variable {σ τ : Type}

theorem w778675 (s : σ) : w366165 (X s : MvPolynomial σ ℤ) 1 := fun m => by
  classical
  rw [coeff_X']; split_ifs <;> simp

theorem w366165.mono {P : MvPolynomial σ ℤ} {b c : ℕ} (h : w366165 P b) (hbc : b ≤ c) : w366165 P c :=
  fun m => (h m).trans (by exact_mod_cast hbc)

theorem w366165.add {P Q : MvPolynomial σ ℤ} {b c : ℕ} (hP : w366165 P b) (hQ : w366165 Q c) :
    w366165 (P + Q) (b + c) := fun m => by
  rw [MvPolynomial.coeff_add]; push_cast; exact (abs_add_le _ _).trans (add_le_add (hP m) (hQ m))

theorem w366165.v121055 {P Q : MvPolynomial σ ℤ} {b c : ℕ} (hP : w366165 P b) (hQ : w366165 Q c) :
    w366165 (P - Q) (b + c) := fun m => by
  rw [MvPolynomial.coeff_sub]; push_cast; exact (abs_sub _ _).trans (add_le_add (hP m) (hQ m))

theorem w366165.v626329 {P : MvPolynomial σ ℤ} {b : ℕ} (s : σ) (hP : w366165 P b) : w366165 (X s * P) b := fun m => by
  classical
  rw [coeff_X_mul']; split_ifs
  · exact hP _
  · simp

theorem w366165.v078602 {α : Type} (s : Finset α) (P : α → MvPolynomial σ ℤ) (b : ℕ) (h : ∀ i, w366165 (P i) b) :
    w366165 (∑ i ∈ s, P i) (s.card * b) := fun m => by
  rw [MvPolynomial.coeff_sum]
  calc |∑ i ∈ s, (P i).coeff m| ≤ ∑ i ∈ s, |(P i).coeff m| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, (b : ℤ) := Finset.sum_le_sum fun i _ => h i m
    _ = ((s.card * b : ℕ) : ℤ) := by simp

theorem w366165.rename {P : MvPolynomial σ ℤ} {b : ℕ} {f : σ → τ} (hf : Function.Injective f) (hP : w366165 P b) :
    w366165 (rename f P) b := fun m => by
  by_cases h : ∃ u ∈ P.support, u.mapDomain f = m
  · obtain ⟨u, -, rfl⟩ := h
    rw [coeff_rename_mapDomain f hf]
    exact hP u
  · push_neg at h
    rw [coeff_rename_eq_zero f P m fun u hu => by
      by_contra hc; exact h u (mem_support_iff.mpr hc) hu]
    simp

theorem w435151 {ι κ Φ Ψ : Type} [Fintype Φ] (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (hρ : ∀ i, w366165 (ρ i) (2 ^ k))
    (hΛ : ∀ f, w366165 (Λ f) (2 ^ k)) (hμ : ∀ f, ∀ ψ ∈ use f, w366165 (μ f ψ) (2 ^ k))
    (j : κ ⊕ Unit ⊕ Φ × Ψ × Bool) :
    w366165 (w782342 ρ Λ μ use j) ((2 * Fintype.card Φ + 3) * 2 ^ k) := by
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rcases j with i | u | ⟨f, ψ, b⟩
  · exact ((hρ i).rename Sum.inl_injective).mono (Nat.le_mul_of_pos_left _ (by omega))
  · simp only [w782342]
    have hs : ∀ b : Bool, w366165 (∑ f, X (Sum.inr (Sum.inr (Sum.inl (f, b)))) * rename Sum.inl (Λ f) :
        MvPolynomial (Ext ι Φ Ψ) ℤ) (Finset.univ.card * 2 ^ k) := fun b =>
      w366165.v078602 _ _ _ fun f => ((hΛ f).rename Sum.inl_injective).v626329 _
    refine ((((hs false).v626329 _).v121055 ((w778675 _).v626329 _)).v121055 (hs true)).mono ?_
    rw [Finset.card_univ]; nlinarith
  · cases b
    · simp only [w782342]
      split_ifs with hψ
      · rw [add_mul, one_mul, mul_assoc]
        refine (((w778675 _).add (((w778675 _).v626329 _).v626329 _)).v121055
          (((hμ f ψ hψ).rename Sum.inl_injective).v626329 _)).mono ?_
        nlinarith
      · exact fun m => by simp; positivity
    · simp only [w782342]
      split_ifs with hψ
      · refine ((((hμ f ψ hψ).rename Sum.inl_injective).v626329 _).v121055 ((w778675 _).v626329 _)).mono ?_
        nlinarith
      · exact fun m => by simp; positivity

theorem w639818 {P : MvPolynomial σ ℤ} {d : ℕ} (s : σ) (h : P.totalDegree ≤ d) :
    (X s * P).totalDegree ≤ d + 1 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X]; omega)

theorem w156087 {ι κ Φ Ψ : Type} [Fintype Φ] (k : ℕ) (ρ : κ → MvPolynomial ι ℤ) (Λ : Φ → MvPolynomial ι ℤ)
    (μ : Φ → Ψ → MvPolynomial ι ℤ) (use : Φ → Finset Ψ) (hρ : ∀ i, (ρ i).totalDegree ≤ k)
    (hΛ : ∀ f, (Λ f).totalDegree ≤ k) (hμ : ∀ f, ∀ ψ ∈ use f, (μ f ψ).totalDegree ≤ k)
    (j : κ ⊕ Unit ⊕ Φ × Ψ × Bool) : (w782342 ρ Λ μ use j).totalDegree ≤ k + 3 := by
  have w994600 : ∀ P : MvPolynomial ι ℤ, P.totalDegree ≤ k →
      (rename (Sum.inl : ι → Ext ι Φ Ψ) P).totalDegree ≤ k := fun P hP => (totalDegree_rename_le _ _).trans hP
  have w477127 : ∀ s t : Ext ι Φ Ψ, (X s * X t : MvPolynomial (Ext ι Φ Ψ) ℤ).totalDegree ≤ 2 := fun s t =>
    w639818 s (by rw [totalDegree_X])
  rcases j with i | u | ⟨f, ψ, b⟩
  · exact (w994600 _ (hρ i)).trans (by omega)
  · simp only [w782342]
    have hs : ∀ b : Bool, (∑ f, X (Sum.inr (Sum.inr (Sum.inl (f, b)))) * rename Sum.inl (Λ f) :
        MvPolynomial (Ext ι Φ Ψ) ℤ).totalDegree ≤ k + 1 := fun b =>
      (totalDegree_finset_sum _ _).trans (Finset.sup_le fun f _ => w639818 _ (w994600 _ (hΛ f)))
    refine (totalDegree_sub _ _).trans (max_le ((totalDegree_sub _ _).trans (max_le ?_ ?_)) ?_)
    · exact (w639818 _ (hs false)).trans (by omega)
    · exact (w477127 _ _).trans (by omega)
    · exact (hs true).trans (by omega)
  · cases b
    · simp only [w782342]
      split_ifs with hψ
      · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · rw [add_mul, one_mul, mul_assoc]
          refine (totalDegree_add _ _).trans (max_le ?_ ?_)
          · rw [totalDegree_X]; omega
          · exact (w639818 _ (w477127 _ _)).trans (by omega)
        · exact (w639818 _ (w994600 _ (hμ f ψ hψ))).trans (by omega)
      · simp
    · simp only [w782342]
      split_ifs with hψ
      · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
        · exact (w639818 _ (w994600 _ (hμ f ψ hψ))).trans (by omega)
        · exact (w477127 _ _).trans (by omega)
      · simp

theorem w850587 {c : ℤ} {b : ℕ} (hb : 1 ≤ b) (h : |c| ≤ b) : w439130.v023688 c ≤ Real.log b := by
  unfold w439130.v023688
  apply Real.log_le_log (by positivity)
  refine max_le (by exact_mod_cast hb) ?_
  rw [← Int.cast_abs]; exact_mod_cast h

theorem w262137 (k : ℕ) (hk : 3 ≤ k) : Real.log (((2 * k + 3) * 2 ^ k : ℕ) : ℝ) ≤ 4 * k := by
  push_cast
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 * k + 3 by positivity)
  have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  nlinarith

theorem w631422 (k Q : ℕ) (θ : ℝ) (hk : 3 ≤ k) (hθ : (((100 * w485973 k * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ θ)
    (q : ℕ) (hq : 2 ≤ q) (w768266 : (q : ℝ) ≤ 2 * ((w485973 k : ℝ) * θ) ^ 10) :
    Real.log q ≤ θ ∧ (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ w485973 k * θ := by
  set K : ℝ := ((w485973 k : ℕ) : ℝ) with hK
  have hK1 : (1000 : ℝ) * (k : ℝ) ^ 4 = K := by simp [hK, w485973]
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have w541066 : (81000 : ℝ) ≤ K := by rw [← hK1]; nlinarith [pow_le_pow_left₀ (by norm_num) hk' 4]
  set s : ℝ := 100 * K * (Q + 1) with hs
  have w425588 : s ^ 2 ≤ θ := by rw [hs, hK]; exact_mod_cast hθ
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hs1 : 100 * K ≤ s := by rw [hs]; nlinarith
  set r : ℝ := Real.sqrt θ with hr
  have w965683 : 0 ≤ θ := le_trans (sq_nonneg _) w425588
  have w367731 : r ^ 2 = θ := Real.sq_sqrt w965683
  have hsr : s ≤ r := Real.le_sqrt_of_sq_le w425588
  have hr0 : 0 < r := by linarith
  have w153682 : K * θ ≤ r ^ 3 := by rw [← w367731]; nlinarith
  have w190203 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have w463900 : Real.log q ≤ 31 * r := by
    have e1 : Real.log q ≤ Real.log (2 * (K * θ) ^ 10) := Real.log_le_log w190203 w768266
    have w380245 : 0 < K * θ := lt_of_lt_of_le (by positivity) (show K * θ ≥ K * s ^ 2 by
      exact mul_le_mul_of_nonneg_left w425588 (by linarith)) |>.trans_le' (by positivity)
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at e1
    have e2 : Real.log (K * θ) ≤ Real.log (r ^ 3) := Real.log_le_log w380245 w153682
    rw [Real.log_pow] at e2
    have w694113 := Real.log_le_sub_one_of_pos hr0
    have h2 : Real.log 2 ≤ 1 := (Real.log_two_lt_d9).le.trans (by norm_num)
    push_cast at e1 e2
    nlinarith
  constructor
  · nlinarith
  · have w341115 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have w809222 : (20 : ℝ) * k ^ 3 * 31 ≤ 100 * K * K := by
      nlinarith
    have : (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ Q * (20 * k ^ 3 * (31 * r)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w463900 (by positivity)) hQ
    have w669174 : (Q : ℝ) * (100 * K) ≤ r := by nlinarith
    have w197184 : (0 : ℝ) ≤ Q * r := by positivity
    calc (Q : ℝ) * (20 * k ^ 3 * Real.log q) ≤ Q * (20 * k ^ 3 * (31 * r)) := this
      _ = (20 * k ^ 3 * 31) * (Q * r) := by ring
      _ ≤ (100 * K * K) * (Q * r) := mul_le_mul_of_nonneg_right w809222 w197184
      _ = K * r * ((Q : ℝ) * (100 * K)) := by ring
      _ ≤ K * r * r := mul_le_mul_of_nonneg_left w669174 (by positivity)
      _ = K * θ := by rw [← w367731]; ring

end w723718
end w439130.Flat
