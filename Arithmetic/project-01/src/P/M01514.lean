import Mathlib
set_option autoImplicit false

namespace w456828.C.w816339
open MvPolynomial Height Finset
open Module (finrank)
noncomputable section
variable {γ K L ι κ : Type} [Field K] [Field L]

def v642264 (c : γ → K) : MvPolynomial (Option γ) ℤ →ₐ[ℤ] Polynomial K := aeval fun o => o.elim .X fun j => .C (c j)
variable {c : γ → K} {μ : MvPolynomial (Option γ) ℤ}
theorem w384744 [Algebra K L] (a : L) :
    Polynomial.aeval a (v642264 c μ) = aeval (fun o => o.elim a fun j => algebraMap K L (c j)) μ :=
  AlgHom.congr_fun (MvPolynomial.algHom_ext (f := ((Polynomial.aeval a).restrictScalars ℤ).comp (v642264 c)) fun o => by
    cases o <;> simp [v642264]) μ
theorem w191094 {A B : Type} [CommRing A] [CommRing B] [Algebra ℤ A] [Algebra ℤ B] (φ : A →+* B) (x : γ → A)
    (p : MvPolynomial γ ℤ) : φ (aeval x p) = aeval (fun i => φ (x i)) p :=
  (map_aeval x φ p).trans (eval₂Hom_congr (RingHom.ext_int _ _) rfl rfl)
theorem w554614 (f : K →+* L) : (v642264 c μ).map f = v642264 (f ∘ c) μ :=
  (w191094 (Polynomial.mapRingHom f) _ μ).trans (congrArg (aeval · μ) (funext fun o => by cases o <;> simp))
theorem w970074 (c : γ → K) (p : MvPolynomial γ ℤ) :
    (C (aeval c p) : MvPolynomial ι K) = aeval (Sum.elim X fun j => C (c j)) (rename .inr p) := by
  rw [aeval_rename]; exact w191094 C c p
theorem w249719 {σ τ : Type} {f : σ → τ} (h : Function.Injective f) (p : MvPolynomial σ ℤ) :
    ∑ a ∈ (rename f p).support, ((rename f p).coeff a).natAbs = ∑ a ∈ p.support, (p.coeff a).natAbs := by
  classical
  rw [support_rename_of_injective h, sum_image (Finsupp.mapDomain_injective h).injOn]
  simp only [coeff_rename_mapDomain _ h]
theorem w079519 [CharZero L] [Algebra K L] {q : Polynomial K} (h : q ≠ 0) {e : ℕ} (d : q.natDegree ≤ e) :
    ∃ n : Fin (e + 1), Polynomial.aeval ((n : ℕ) : L) q ≠ 0 := by_contra fun z =>
  Polynomial.map_ne_zero (f := algebraMap K L) h (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun n : Fin (e + 1) => ((n : ℕ) : L)) (Nat.cast_injective.comp Fin.val_injective)
    (fun n => (Polynomial.eval_map_algebraMap _ _).trans (not_not.1 fun u => z ⟨n, u⟩)) (by simpa [Nat.lt_succ_iff]))
variable [Fintype γ]
theorem w551854 : v642264 c μ = ∑ m ∈ μ.support, Polynomial.monomial (m none) (μ.coeff m * ∏ j, c j ^ m (some j)) := by
  rw [v642264, aeval_def, eval₂_eq']
  refine sum_congr rfl fun m _ => ?_
  simp [Fintype.prod_option, ← Polynomial.C_mul_X_pow_eq_monomial, map_prod, mul_assoc, mul_comm]
theorem w592832 : (v642264 c μ).natDegree ≤ μ.totalDegree := by
  rw [w551854]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun m h => (Polynomial.natDegree_monomial_le _).trans
    ((monomial_le_degreeOf none h).trans (degreeOf_le_totalDegree _ _))

variable [NumberField K] [Fintype ι] [Fintype κ]
theorem mono (z : γ → K) (d : ℕ) (m : κ → γ → ℕ) (h : ∀ k s, m k s ≤ d) :
    logHeight (fun k => ∏ s, z s ^ m k s) ≤ d * ∑ s, logHeight ![1, z s] := by
  classical
  have := logHeight_fun_prod_eq (K := K) (α := γ × Fin d) (ι := fun _ => Fin 2) (x := fun a => ![1, z a.1]) fun _ e =>
    one_ne_zero (congrFun e 0)
  simp only [Fintype.sum_prod_type_right, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  rw [← this]
  refine le_of_eq_of_le (congrArg _ (funext fun k => ?_)) (logHeight_comp_le (fun k a => if a.2 < m k a.1 then 1 else 0) _)
  rw [Function.comp_apply, Fintype.prod_prod_type]
  refine prod_congr rfl fun s _ => ?_
  simp only [apply_ite ![1, z s], Matrix.cons_val_one, Matrix.cons_val_zero]
  rw [prod_ite, prod_const_one, prod_const, mul_one, Fin.card_filter_val_lt, min_eq_right (h k s)]
theorem v957874 [Nonempty κ] {ν : Type} [Fintype ν] {w : ν → K} (A : ι → κ → K) (h : ∀ j k, A j k = 0 ∨ ∃ b, A j k = w b ∨ A j k = -w b)
    (w579066 : w ≠ 0) (x : κ → K) : logHeight (fun j => ∑ k, A j k * x k) ≤ finrank ℚ K * Fintype.card κ + logHeight w + logHeight x := by
  have : ∀ a : ι × κ, ∃ s : Fin 2 × ν ⊕ Unit, A a.1 a.2 = Sum.elim (fun p => ![-1, 1] p.1 * w p.2) (0 : Unit → K) s := fun a => by
    rcases h a.1 a.2 with h | ⟨b, h | h⟩
    exacts [⟨.inr (), h⟩, ⟨.inl (1, b), by simpa using h⟩, ⟨.inl (0, b), by simpa using h⟩]
  choose g hg using this
  have a := logHeight_linearMap_apply_le (fun a : ι × κ => A a.1 a.2) x
  have b := ((congrArg logHeight (funext hg)).trans_le (logHeight_comp_le g _)).trans ((logHeight_sumElim_zero_eq _).trans
    (logHeight_fun_mul_eq (x := ![(-1 : K), 1]) (fun e => one_ne_zero (congrFun e 1)) w579066)).le
  rw [← logHeight₁_eq_logHeight, logHeight₁_neg, logHeight₁_one] at b
  rw [NumberField.totalWeight_eq_finrank, Nat.card_eq_fintype_card] at a
  linarith [mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg (Fintype.card κ))) (finrank ℚ K).cast_nonneg]
theorem v485831 {e B : ℕ} (d : μ.totalDegree ≤ e) (b : ∑ a ∈ μ.support, (μ.coeff a).natAbs ≤ B) (n : v642264 c μ ≠ 0) {a : K}
    (h : (v642264 c μ).eval a = 0) : logHeight ![1, a] ≤ finrank ℚ K * (e + B) + e * ∑ j, logHeight ![1, c j] := by
  classical
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root n h)).ne'
  have l : (v642264 c μ).coeff (r + 1) ≠ 0 := (congrArg _ hr).symm.trans_ne (Polynomial.leadingCoeff_ne_zero.2 n)
  have r1 : (r + 1 : ℝ) ≤ e := by exact_mod_cast hr.symm.trans_le (w592832.trans d)
  obtain ⟨m, m0⟩ := support_nonempty.2 fun z : μ = 0 => n (z ▸ map_zero _)
  have : Nonempty (Σ m : μ.support, Fin (μ.coeff m).natAbs) := ⟨⟨m, m0⟩, 0, Int.natAbs_pos.2 (mem_support_iff.1 m0)⟩
  have u := v957874 (w := fun _ : Unit => (1 : K)) (fun (i : Fin (r + 2)) (k : Σ m : μ.support, Fin (μ.coeff m).natAbs) =>
    if k.1.1 none = i then ((μ.coeff k.1).sign : K) else 0) (fun i k => by
      split_ifs
      · rcases Int.sign_trichotomy (μ.coeff k.1) with e | e | e <;> simp [e]
      · simp) (fun e => one_ne_zero (congrFun e ())) fun k => ∏ j, c j ^ k.1.1 (some j)
  have v := v957874 (w := fun i : Fin (r + 2) => (v642264 c μ).coeff i) ![fun i : Fin (r + 1) => if i = 0 then (v642264 c μ).coeff (r + 1) else 0,
    fun i => -(v642264 c μ).coeff i] (Fin.forall_fin_two.2 ⟨fun k => by
      by_cases e : k = 0
      exacts [.inr ⟨Fin.last _, .inl (ite_eq_left e)⟩, .inl (ite_eq_right e)], fun k => .inr ⟨k.castSucc, .inr rfl⟩⟩)
    (fun e => l (congrFun e (Fin.last _))) fun i => ∏ _ : Unit, a ^ i.1
  have u' := mono c e (fun (k : Σ m : μ.support, Fin (μ.coeff m).natAbs) j => k.1.1 (some j)) fun k j =>
    (monomial_le_degreeOf _ k.1.2).trans ((degreeOf_le_totalDegree _ _).trans d)
  have v' := mono (fun _ : Unit => a) r (fun (i : Fin (r + 1)) _ => i) fun i _ => i.is_le
  rw [Polynomial.eval_eq_sum_range, hr, sum_range_succ, sum_range, add_comm, add_eq_zero_iff_eq_neg, ← sum_neg_distrib] at h
  rw [show (fun _ => ∑ _, _) = (v642264 c μ).coeff (r + 1) • ![1, a] ^ (r + 1) from funext (Fin.forall_fin_two.2
    ⟨by simp, by simpa using h.symm⟩), logHeight_smul_eq_logHeight _ l, logHeight_pow] at v
  rw [show (fun _ => ∑ _, _) = fun i : Fin (r + 2) => (v642264 c μ).coeff i from funext fun i => by
    rw [w551854, Polynomial.finsetSum_coeff, ← sum_coe_sort μ.support, Fintype.sum_sigma]
    refine sum_congr rfl fun m _ => ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Polynomial.coeff_monomial]
    split_ifs
    · rw [← mul_assoc, mul_comm (_ : K) (Int.cast _), ← Int.cast_natCast, ← Int.cast_mul, Int.sign_mul_natAbs]
    · simp, logHeight_eq_zero_of_subsingleton (fun _ : Unit => _), Fintype.card_sigma] at u
  simp only [Fintype.card_fin, sum_coe_sort μ.support fun m => (μ.coeff m).natAbs] at u
  simp only [Fintype.card_fin, Fintype.sum_unique, Nat.cast_succ] at v v'
  nlinarith [(Nat.cast_le (α := ℝ)).2 b, (finrank ℚ K).cast_nonneg (α := ℝ)]
theorem w863812 (n : ℕ) : logHeight ![1, (n : K)] ≤ finrank ℚ K * (n + 1) := by
  have := v957874 (w := fun _ : Unit => (1 : K)) ![fun k : Option (Fin n) => k.elim 1 0, fun k => k.elim 0 1]
    (Fin.forall_fin_two.2 ⟨fun k => by cases k <;> simp, fun k => by cases k <;> simp⟩) (fun e => one_ne_zero (congrFun e ())) 1
  rw [show (fun _ => ∑ _, _) = ![1, (n : K)] from funext (Fin.forall_fin_two.2 ⟨by simp, by simp⟩),
    logHeight_eq_zero_of_subsingleton (fun _ : Unit => _), logHeight_one] at this
  simpa using this
theorem w553143 (z : γ → K) : logHeight z ≤ ∑ s, logHeight ![1, z s] := by
  classical
  simpa [pow_ite] using mono z 1 (fun k s => if s = k then 1 else 0) fun _ _ => by split_ifs <;> simp
theorem w159455 {F : ι → MvPolynomial γ K} {d : ℕ} {B : ℝ} (h : ∀ i, (F i).totalDegree ≤ d)
    (b : ∀ i α, logHeight ![1, (F i).coeff α] ≤ B) (x : γ → K) : logHeight (fun i => eval x (F i)) ≤
      (finrank ℚ K + Fintype.card ι * B) * (d + 1) ^ Fintype.card γ + d * ∑ s, logHeight ![1, x s] := by
  classical
  obtain ⟨e, he⟩ : ∃ e : (γ → Fin (d + 1)) → γ →₀ ℕ, ∀ k s, e k s = k s := ⟨fun k => Finsupp.equivFunOnFinite.symm fun s => k s,
    fun _ _ => rfl⟩
  have a := logHeight_linearMap_apply_le (fun p : ι × (γ → Fin (d + 1)) => (F p.1).coeff (e p.2)) fun k => ∏ s, x s ^ e k s
  have u := (w553143 fun p : ι × (γ → Fin (d + 1)) => (F p.1).coeff (e p.2)).trans (sum_le_card_nsmul _ _ B fun p _ => b _ _)
  have v := mono x d (fun k => e k) fun k s => (he k s).trans_le (k s).is_le
  rw [show (fun _ => ∑ _, _) = fun i => eval x (F i) from funext fun i => ((eval_eq' x _).trans ((sum_subset
    (s₂ := univ.image e) (fun m c => mem_image.2 ⟨fun s => ⟨m s, Nat.lt_succ_of_le ((monomial_le_degreeOf s c).trans
      ((degreeOf_le_totalDegree _ _).trans (h i)))⟩, mem_univ _, Finsupp.ext (he _)⟩) fun m _ c => by
        rw [notMem_support_iff.1 c, zero_mul]).trans (sum_image fun k _ l _ c => funext fun s =>
          Fin.ext (by rw [← he, c, he])))).symm, NumberField.totalWeight_eq_finrank] at a
  replace a := a.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)) u) v)
  simpa [add_mul, mul_right_comm] using a
def w265480 (γ K : Type) [Field K] (k : ℕ) : Set (γ → K) := {x | ∀ i, ∃ n ≤ k, x i = (n + 1 : ℕ)}
theorem w697794 {k : ℕ} {G : MvPolynomial γ K} (d : G.totalDegree ≤ k) (h : ∀ x ∈ w265480 γ K k, eval x G = 0) : G = 0 := by
  classical
  refine eq_zero_of_eval_zero_at_prod_finset G (fun _ => (range (k + 1)).image fun n => ((n + 1 : ℕ) : K)) (fun i => ?_)
    fun x m => h x fun i => (mem_image.1 (m i)).imp fun n a => ⟨mem_range_succ_iff.1 a.1, a.2.symm⟩
  rw [card_image_of_injective _ fun a b e => by simpa using e, card_range]
  exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ _).trans d)
theorem w654159 {F : Fin 3 → MvPolynomial (Fin 3) K} {d k : ℕ} {H : ℝ} (H1 : 1 ≤ H) (h : ∀ i, (F i).IsHomogeneous d)
    (b : ∀ i α, logHeight ![1, (F i).coeff α] ≤ finrank ℚ K * H) {x : Fin 3 → K} (m : x ∈ w265480 (Fin 3) K k) {U : ℝ}
    (hU : U = (4 * (d + 1) ^ 3 + (d + 1) * (3 * (k + 2)) : ℕ) * H) :
    (x ≠ 0 ∧ logHeight x / finrank ℚ K ≤ U) ∧ logHeight (fun i => eval x (F i)) / finrank ℚ K ≤ U := by
  have p : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 Module.finrank_pos
  have s : ∑ i, logHeight ![1, x i] ≤ 3 * (finrank ℚ K * (k + 2) * H) := (sum_le_card_nsmul _ _ (finrank ℚ K * (k + 2) * H) fun i _ => by
    obtain ⟨n, a, e⟩ := m i
    rw [e]
    exact (w863812 _).trans ((mul_le_mul_of_nonneg_left (by norm_cast; omega) p.le).trans
      (le_mul_of_one_le_right (by positivity) H1))).trans_eq (by simp)
  have a := w159455 (fun i => (h i).totalDegree_le) b x
  have c := mul_le_mul_of_nonneg_left s d.cast_nonneg
  have q : (0 : ℝ) ≤ finrank ℚ K * (d + 1) ^ 3 := by positivity
  have r : (0 : ℝ) ≤ finrank ℚ K * (k + 2) * H := by positivity
  rw [div_le_iff₀ p, div_le_iff₀ p, hU]
  simp only [Fintype.card_fin] at a
  push_cast at a ⊢
  refine ⟨⟨fun z => (m 0).elim fun n a => Nat.cast_ne_zero.2 n.succ_ne_zero (a.2.symm.trans (congrFun z 0)), ?_⟩, ?_⟩
  · linarith [w553143 x, mul_nonneg q (zero_le_one.trans H1), mul_nonneg d.cast_nonneg r]
  linarith [mul_le_mul_of_nonneg_left H1 q]
omit [NumberField K] [Fintype γ] [Fintype ι]
theorem lift (f : K →+* L) {P : MvPolynomial γ L} (h : ∀ α ∈ P.support, ∃ a, f a = P.coeff α) : ∃ Q, map f Q = P :=
  P.as_sum ▸ (map f).range.sum_mem fun α m => (h α m).elim fun a e => ⟨monomial α a, by rw [map_monomial, e]⟩
theorem nz [IsAlgClosed L] [Algebra K L] {F : ι → MvPolynomial γ K}
    (h : ∀ y : γ → L, (∀ i, eval y (map (algebraMap K L) (F i)) = 0) → y = 0) {E : Type} [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] (x : γ → E) (z : ∀ i, aeval x (F i) = 0) : x = 0 := by
  have j : E →ₐ[K] L := IsAlgClosed.lift
  exact funext fun s => (map_eq_zero j).1 (congrFun (h (fun s => j (x s)) fun i => by
    rw [eval_map, ← aeval_def, ← comp_aeval_apply, z, map_zero]) s)
theorem w059429 {u : ℕ → ℝ} {m n : ℕ} {c : ℝ} (l : m < n) (e : u n = u m) (h : ∀ k, 2 * u k ≤ u (k + 1) + c) : u 0 ≤ c := by
  obtain ⟨k, a, b⟩ := exists_max_image (range n) u ⟨m, mem_range.2 l⟩
  have : u (k + 1) ≤ u k := (Nat.succ_le_of_lt (mem_range.1 a)).eq_or_lt.elim
    (fun z => ((congrArg u z).trans e).trans_le (b m (mem_range.2 l))) fun z => b _ (mem_range.2 z)
  linarith [h k, b 0 (mem_range.2 (Nat.zero_lt_of_lt l))]

end
end w456828.C.w816339
