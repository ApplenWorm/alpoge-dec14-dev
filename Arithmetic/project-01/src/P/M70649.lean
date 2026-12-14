import Mathlib
set_option autoImplicit false

noncomputable section
open MvPolynomial NumberField Module
namespace w341306.w618655.w919206
variable {σ ν F : Type} [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Field F]
omit [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] in
theorem inj (k : ν) : Function.Injective fun o : Option σ => (o.elim (.inr k) .inl : σ ⊕ ν) := by
  rintro (_ | a) (_ | b) h <;> simp_all
theorem v833398 {τ : σ → F} {u : ν → F} {v : σ → ν → F} {R : ν → MvPolynomial (Option σ) ℤ} (h : ∀ k, aeval (fun o : Option σ => o.elim (u k) τ) (R k) = 0 ∧
    aeval (fun o : Option σ => o.elim (u k) τ) (pderiv none (R k)) ≠ 0 ∧ ∀ a, aeval (fun o : Option σ => o.elim (u k) τ) (pderiv (some a) (R k)) +
      v a k * aeval (fun o : Option σ => o.elim (u k) τ) (pderiv none (R k)) = 0) {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (e : ∀ k, ρ k = rename (fun o : Option σ => o.elim (.inr k) .inl) (R k)) :
    (∀ i, aeval (Sum.elim τ u) (ρ i) = 0) ∧ (Matrix.of fun i j => aeval (Sum.elim τ u) (pderiv (.inr j) (ρ i))).det ≠ 0 ∧
      ∀ s i, ∑ l, Sum.elim (fun t => if s = t then 1 else 0) (v s) l * aeval (Sum.elim τ u) (pderiv l (ρ i)) = 0 := by
  have a : ∀ k (Q : MvPolynomial (Option σ) ℤ), aeval (Sum.elim τ u) (rename (fun o : Option σ => (o.elim (.inr k) .inl : σ ⊕ ν)) Q) = aeval (fun o : Option σ => o.elim (u k) τ) Q :=
    fun k Q => (aeval_rename _ _ Q).trans (congrArg (aeval · Q) (funext fun o => by cases o <;> rfl))
  have b : ∀ k (o : Option σ), aeval (Sum.elim τ u) (pderiv (o.elim (.inr k) .inl) (ρ k)) = aeval (fun o : Option σ => o.elim (u k) τ) (pderiv o (R k)) := fun k o => by
    rw [e, ← a, ← pderiv_rename (inj k)]
  have c : ∀ i j, j ≠ i → aeval (Sum.elim τ u) (pderiv (.inr j) (ρ i)) = 0 := fun i j n => by
    rw [e, pderiv_eq_zero_of_notMem_vars fun m => ?_, map_zero]
    obtain ⟨_ | _, -, o⟩ := mem_vars_rename _ _ m <;> simp_all
  refine ⟨fun i => by rw [e, a, (h i).1], ?_, fun s i => ?_⟩
  · rw [← (show (Matrix.of fun i j => aeval (Sum.elim τ u) (pderiv (.inr j) (ρ i))).IsDiag from fun i j n => c i j n.symm).diagonal_diag, Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.2 fun i _ => (b i none).trans_ne (h i).2.1
  · rw [Fintype.sum_sum_type, Finset.sum_eq_single_of_mem s (Finset.mem_univ s) fun t _ n => by simp [n.symm],
      Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ n => mul_eq_zero_of_right _ (c i j n), ← (h i).2.2 s, ← b, ← b]
    simp
theorem small (b : ℕ) : (b + 2) * (b + 1) ≤ 2 * (b + 1) ^ 5 :=
  calc _ ≤ 2 * (b + 1) ^ 2 := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right b.succ_pos (by omega))
theorem w375114 {α β : Type} {f : α → β} (i : Function.Injective f) {P : MvPolynomial α ℤ} {b p g : ℕ} (l : p ≤ b + 1) (k : (b + 2) * (b + 1) ≤ g) (d : P.totalDegree ≤ b)
    (s : ∑ a ∈ P.support, (P.coeff a).natAbs ≤ b * (p + 1) ^ b) :
    (rename f P).totalDegree ≤ 2 ^ 2 ^ g ∧ ∑ a ∈ (rename f P).support, ((rename f P).coeff a).natAbs ≤ 2 ^ 2 ^ 2 ^ g := by
  classical
  have t := k.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
  refine ⟨(totalDegree_rename_le f P).trans (d.trans (le_trans (by nlinarith) t)), ?_⟩
  rw [support_rename_of_injective i, Finset.sum_image (Finsupp.mapDomain_injective i).injOn]
  simp only [coeff_rename_mapDomain f i]
  refine s.trans (le_trans ?_ (Nat.pow_le_pow_right two_pos t))
  have : b + 2 ≤ 2 ^ (b + 2) := Nat.lt_two_pow_self.le
  rw [pow_mul, pow_succ' _ b]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) b)
theorem v111333 {α : Type} {P : MvPolynomial α ℤ} {e : ℕ} (s : ∑ a ∈ P.support, (P.coeff a).natAbs ≤ e) (a : α →₀ ℕ) : (P.coeff a).natAbs ≤ e := by
  by_cases m : a ∈ P.support
  · exact (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) m).trans s
  · simp [notMem_support_iff.1 m]
theorem w072863 (ad : ∀ f g : ℕ → ℕ, Primrec f → Primrec g → Primrec fun σ => f σ ^ g σ) (k : ℕ) :
    (Primrec fun g : ℕ => 2 ^ 2 ^ 2 ^ (k * (g + 1) ^ 5)) ∧ Monotone fun g : ℕ => 2 ^ 2 ^ 2 ^ (k * (g + 1) ^ 5) :=
  ⟨ad _ _ (.const 2) (ad _ _ (.const 2) (ad _ _ (.const 2) (Primrec.nat_mul.comp (.const k) (ad _ _ .succ (.const 5))))), fun _ _ h => Nat.pow_le_pow_right two_pos
    (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left k (Nat.pow_le_pow_left (Nat.succ_le_succ h) 5))))⟩
theorem w220534 (ad : ∀ f g : ℕ → ℕ, Primrec f → Primrec g → Primrec fun σ => f σ ^ g σ) {T : ℕ → ℕ} (p : Primrec T) (m : Monotone T) :
    (Primrec fun b => 2 ^ T (2 * (b + 1) ^ 5)) ∧ ∃ c, Computable c ∧ ∀ σ b, b ≤ σ → 2 * (1 + b * T (2 * (b + 1) ^ 5) + (b + 3) ^ 3) + T (2 * (b + 1) ^ 5) + 1 ≤ c σ := by
  have q : Primrec fun b => T (2 * (b + 1) ^ 5) := p.comp (Primrec.nat_mul.comp (.const 2) (ad _ _ .succ (.const 5)))
  refine ⟨ad _ _ (.const 2) q, fun b => 2 * (1 + b * T (2 * (b + 1) ^ 5) + (b + 3) ^ 3) + T (2 * (b + 1) ^ 5) + 1, (Primrec.succ.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2)
    (Primrec.nat_add.comp (Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp .id q)) (ad _ _ (Primrec.nat_add.comp .id (.const 3)) (.const 3)))) q)).to_comp, fun σ b h => ?_⟩
  have := m (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) 5))
  beta_reduce
  gcongr
theorem v341924 (F : Type) [Field F] [NumberField F] : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
theorem w668957 (B : ℕ) (F : Type) [Field F] [NumberField F] : finrank ℚ F * (B * ((1 + Real.log (finrank ℚ F)) ^ B + Real.log |(discr F : ℝ)| / finrank ℚ F)) ≤
    B * (finrank ℚ F : ℝ) ^ (B + 1) * (1 + Real.log |(discr F : ℝ)|) := by
  have d1 : (1 : ℝ) ≤ finrank ℚ F := Nat.one_le_cast.2 finrank_pos
  have d0 : (0 : ℝ) < finrank ℚ F := by linarith
  have h1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg d1))
    (show 1 + Real.log (finrank ℚ F : ℝ) ≤ finrank ℚ F by linarith [Real.log_le_sub_one_of_pos d0]) B) d0.le
  have h2 := le_mul_of_one_le_left (v341924 F) (one_le_pow₀ (n := B + 1) d1)
  rw [mul_left_comm, mul_assoc, mul_add, mul_div_cancel₀ _ d0.ne']
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [pow_succ] at h2 ⊢
  linarith
theorem v078602 [Height.AdmissibleAbsValues F] {b c p : ℕ} {τ : Fin p → F} {u : Fin c × Fin p → F} {h r : ℝ} (w246440 : c ≤ b) (pb : p ≤ b) (h0 : 0 ≤ h) (w575353 : 0 ≤ r) (a : ∀ i, Height.logHeight₁ (τ i) ≤ h)
    (k : ∀ l, Height.logHeight₁ (u l) ≤ b * ∑ i, Height.logHeight₁ (τ i) + r * (b * (Fintype.card (Fin p) + 4))) :
    ∑ l, Height.logHeight₁ (Sum.elim τ u l) ≤ b * h + b * b * (b * (b * h) + r * (b * (b + 4))) := by
  have s : ∑ i, Height.logHeight₁ (τ i) ≤ b * h := (Finset.sum_le_card_nsmul _ _ _ fun i _ => a i).trans (by
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; gcongr)
  rw [Fintype.sum_sum_type]
  refine add_le_add s ((Finset.sum_le_card_nsmul _ _ (b * (b * h) + r * (b * (b + 4))) fun l _ => (k l).trans ?_).trans ?_)
  · rw [Fintype.card_fin]; gcongr
  · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]; gcongr
theorem v122109 [Height.AdmissibleAbsValues F] {p : ℕ} (τ : Fin p → F) (i : Fin p) : Height.logHeight₁ (τ i) ≤ Height.logHeight (Fin.cons 1 τ : Fin (p + 1) → F) :=
  (Height.logHeight₁_eq_logHeight _).trans_le ((Height.logHeight_comp_le ![i.succ, 0] _).trans_eq' (congrArg _ (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))))
theorem v952775 {b m T C : ℕ} {r h S A n d : ℝ} (w841755 : m ≤ b) (r1 : 1 ≤ r) (h0 : 0 ≤ h) (n0 : 0 ≤ n) (d0 : 0 ≤ d) (hC : 2 * (1 + b * T + (b + 3) ^ 3) + T + 1 ≤ C)
    (a : h ≤ m * A + r * (b + 3) ^ 3 * (1 + n)) (f : A ≤ 1 / ((2 * (b + 1) ^ 5 : ℕ) + 1) * S + T * r ^ (T + 1) * (1 + d))
    (s : S ≤ b * h + b * b * (b * (b * h) + r * (b * (b + 4)))) : h ≤ (2 * r) ^ C * (1 + n + d) := by
  have k : b * (1 / ((2 * (b + 1) ^ 5 : ℕ) + 1) * (b * h + b * b * (b * (b * h) + r * (b * (b + 4))))) ≤ h / 2 + r := by
    rw [mul_left_comm, one_div, inv_mul_le_iff₀ (by positivity), ← sub_nonneg]
    push_cast
    ring_nf
    positivity
  have R : r ≤ r ^ (T + 1) := le_self_pow₀ r1 T.succ_ne_zero
  have t : ((2 * (1 + b * T + (b + 3) ^ 3) : ℕ) : ℝ) * r ^ (T + 1) ≤ (2 * r) ^ C := by
    rw [mul_pow]
    refine mul_le_mul ?_ (pow_le_pow_right₀ r1 (by omega)) (by positivity) (by positivity)
    exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right t (by positivity))
  have : m * A ≤ b * (1 / ((2 * (b + 1) ^ 5 : ℕ) + 1) * (b * h + b * b * (b * (b * h) + r * (b * (b + 4)))) + T * r ^ (T + 1) * (1 + n + d)) :=
    (mul_le_mul_of_nonneg_left (f.trans (by gcongr; linarith)) m.cast_nonneg).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 w841755) (by positivity))
  have u : r * (b + 3) ^ 3 * (1 + n) ≤ r ^ (T + 1) * (b + 3) ^ 3 * (1 + n + d) :=
    mul_le_mul (mul_le_mul_of_nonneg_right R (by positivity)) (le_add_of_nonneg_right d0) (by positivity) (by positivity)
  have w := R.trans (le_mul_of_one_le_right (b := 1 + n + d) (by positivity) (by linarith))
  rw [mul_add] at this
  push_cast at k this ⊢
  linarith
end w341306.w618655.w919206
