import P.M14261
import P.M58029

set_option autoImplicit false
noncomputable section
namespace w056784.w023567
open w810138.w250134 MvPolynomial Height
open w299695 (w524132 w731930 Le)
open w228282.w642562 (w870640 ht)
open w228282.w642562.w231710 (w877789 w307508 w100778 w711638)
variable {ι σ γ ν F : Type} [Fintype ι] [Fintype σ] [Field F] {X Y Z : ℕ} {z : ι → F} {I : σ → ι}
  {P : ι → MvPolynomial (Option σ) ℤ}

omit [Fintype ι] [Fintype σ] in
theorem w151962.mono (h : w151962 X Z z I P) (l : X ≤ Y) : w151962 Y Z z I P := ⟨h.ind, fun j => (h.sz j).mono l, h.root, h.sep, h.free⟩
omit [Fintype ι] in
theorem w151962.map {K : Type} [Field K] (h : w151962 X Z z I P) (φ : F →+* K) : w151962 X Z (φ ∘ z) I P :=
  ⟨fun f s e => h.ind f s ((map_eq_zero φ).1 ((w632286 (v := 0) φ f).1.trans e)), h.sz,
    fun j => (w632286 (v := 0) φ _).1.symm.trans ((map_eq_zero φ).2 (h.root j)),
    fun j e => h.sep j ((map_eq_zero φ).1 ((w632286 (v := 0) φ _).1.trans e)), h.free⟩
theorem w704169 (δ : Derivation ℤ F F) (f : MvPolynomial ι ℤ) : δ (aeval z f) = w269440 z (fun l => δ (z l)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [w396567]; simp
  | add p q hp hq => rw [map_add, map_add, w493598, hp, hq]
  | mul_X p i hp => rw [map_mul, Derivation.leibniz, w837436, hp, aeval_X, w724294]; rfl
theorem w936875 (sep : ∀ j, aeval (z ∘ w802353 I j) (pderiv none (P j)) ≠ 0) {v : ι → F}
    (h : ∀ j, w269440 z v (rename (w802353 I j) (P j)) = 0) (j : ι) : v j = ∑ s, v (I s) * v054026 z I P s j := by
  simp only [v054026, ← mul_div_assoc, ← Finset.sum_div, mul_neg, Finset.sum_neg_distrib]
  exact eq_div_of_mul_eq (sep j) (eq_neg_of_add_eq_zero_left ((w195039 v I j _).symm.trans (h j)))
omit [Fintype ι] [Fintype σ] in
theorem w245323 [DecidableEq σ] (h : ∀ s, P (I s) = MvPolynomial.X none - MvPolynomial.X (some s)) (s t : σ) :
    v054026 z I P s (I t) = if s = t then 1 else 0 := by
  by_cases e : s = t <;> simp [v054026, h, e, Pi.single_apply, eq_comm]

theorem w070002 : w802107 := by
  intro ι σ F _ _ _ _ Y Z z I P h hY m w512847
  classical
  obtain ⟨K, _, _, ⟨φ⟩⟩ : ∃ (K : Type) (_ : Field K) (_ : IsAlgClosed K), Nonempty (F →+* K) :=
    ⟨AlgebraicClosure F, _, inferInstance, ⟨algebraMap _ _⟩⟩
  have : CharZero K := charZero_of_injective_ringHom φ.injective
  obtain ⟨L, _, _, _, ζ, hT, a, b⟩ := w704880 (h.map φ) hY m w512847
  have e : ∀ f : MvPolynomial ι ℤ, aeval (φ ∘ z) f = 0 ↔ aeval z f = 0 := fun f => by
    rw [← (w632286 (v := 0) φ f).1, map_eq_zero]
  simp only [e] at a b
  have sep : ∀ j, aeval (ζ ∘ w802353 I j) (pderiv none (P j)) ≠ 0 := fun j e => h.sep j (by
    rw [← aeval_rename] at e ⊢; exact a _ e)
  have key : ∀ v : ι → L, (∀ j, v j = ∑ s, v (I s) * v054026 ζ I P s j) → ∀ f, aeval ζ f = 0 → w269440 ζ v f = 0 := fun v w573381 f e => by
    obtain ⟨δ, hδ⟩ := w632775.w066388 _ L _ hT (v ∘ I)
    have : v = fun l => δ (ζ l) := funext fun j => by
      have := w936875 sep (v := fun l => δ (ζ l)) (fun i => by
        rw [← w704169, b _ (w100780 (h.sz i) _) (by rw [aeval_rename, h.root]), map_zero]) j
      simp only [Function.comp_apply] at hδ
      simp only [hδ] at this
      rw [w573381 j, this]
    rw [this, ← w704169, e, map_zero]
  refine ⟨{f | aeval ζ f = 0}, a, b, fun 𝒟 w438711 f e => (w633594 _ _).trans
    (key _ (w936875 sep fun j => (w633594 _ _).symm.trans (w438711 j)) f e), fun s f e => ?_⟩
  have ev : ∀ (K : Type) [Field K] (y : ι → K), (∀ j, aeval (y ∘ w802353 I j) (pderiv none (P j)) ≠ 0) →
      aeval y (w269440 MvPolynomial.X (fun l => -rename (w802353 I l) (pderiv (some s) (P l)) *
        ∏ i ∈ Finset.univ.erase l, rename (w802353 I i) (pderiv none (P i))) f) =
      (∏ j, aeval (y ∘ w802353 I j) (pderiv none (P j))) * w269440 y (v054026 y I P s) f := fun K _ y hy => by
    rw [w633594, w269440, w269440, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have := hy l
    simp only [map_mul, map_neg, map_prod, aeval_rename, v054026, ← Finset.mul_prod_erase _ _ (Finset.mem_univ l)]
    field_simp
  exact ⟨_, (ev L ζ sep).trans (mul_eq_zero_of_right _ (key _ (fun j => by simp [w245323 h.free]) f e)), ev⟩

variable [CharZero F]

theorem w151962.w546301 (h : w151962 Y Z z I P) (hY : w524132 Y) (m : Fintype.card ι ≤ Y) (w512847 : w731930 20 Y ≤ Z) (s : σ) :
    v054026 z I P s ∈ w040741 Y z := fun f sf e => by
  obtain ⟨q, a, b, -, c⟩ := w070002 _ _ _ _ _ _ _ _ h hY m w512847
  obtain ⟨f', h1, h2⟩ := c s f (b f sf e)
  exact (mul_eq_zero.1 ((h2 F z h.sep).symm.trans (a f' h1))).resolve_left (Finset.prod_ne_zero_iff.2 fun j _ => h.sep j)

theorem v568754.w961102 [Fintype γ] (h : v568754 X Y z) (c : γ → ι) : ∃ (ρ n : ℕ) (J : Fin ρ → ι) (I : Fin n → γ) (P : _) (Q : _),
    w151962 (w731930 4 X) (w731930 40 Y) z (Sum.elim J (c ∘ I)) P ∧ w151962 (w731930 4 X) (w731930 40 Y) (z ∘ c) I Q ∧
      ∀ a, ∃ v ∈ w040741 Y z, v ∘ Sum.elim J (c ∘ I) = a := by
  have l : X ≤ Y := (w299695.w765902 4 X).trans h.le
  obtain ⟨ρ, n, J, I, P, Q, a, b⟩ := w023567.w961102 h.w006465 (le_trans (by norm_num) h.w641148) (l.trans (w299695.w765902 40 Y)) c
  have e : X + X * X ≤ w731930 4 X := (show Le 4 X (X + X * X) by with_reducible_and_instances repeat' first | exact .v570375 le_rfl | exact .v570375 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .lit (by omega)) h.w641148
  refine ⟨ρ, n, J, I, P, Q, a.mono e, b.mono e, fun w => ⟨∑ s, w s • v054026 z _ P s, Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ ((a.mono (e.trans h.le)).w546301 (h.w641148.mono l) (h.card.trans l)
      (w299695.w249048 (by norm_num) Y) s), funext fun t => ?_⟩⟩
  simp only [Function.comp_apply, Finset.sum_apply, Pi.smul_apply, w245323 a.free]
  simp

theorem v568754.lift [Fintype γ] (h : v568754 X Y z) (e : γ → ι) {w : γ → F} (hw : w ∈ w040741 (w731930 4 X) (z ∘ e)) :
    ∃ v ∈ w040741 Y z, v ∘ e = w := by
  obtain ⟨ρ, n, J, I, P, Q, -, b, c⟩ := h.w961102 e
  obtain ⟨v, h1, h2⟩ := c (Sum.elim 0 (w ∘ I))
  exact ⟨v, h1, sub_eq_zero.1 (b.v584265 (sub_mem (w506208 (w829952 h.le h1) e) hw)
    (funext fun s => sub_eq_zero.2 (congrFun h2 (.inr s))))⟩

theorem v568754.w870749 {Φ : Type} [Fintype γ] [Fintype ν] [Fintype Φ] {κ : γ → F} {x w : ν → F} {y : Φ → F}
    (h : v568754 X Y (Sum.elim κ (Sum.elim x y))) (hw : w ∈ w978905 (w731930 4 X) κ x) : ∃ φ, Sum.elim w φ ∈ w978905 Y κ (Sum.elim x y) := by
  obtain ⟨v, h1, h2⟩ := h.lift (Sum.map id .inl) (w := Sum.elim 0 w) (by rw [Sum.elim_comp_map]; exact hw)
  refine ⟨v ∘ .inr ∘ .inr, w920107.2 ?_⟩
  convert h1 using 1
  exact funext (Sum.rec (fun i => (congrFun h2 (.inl i)).symm) (Sum.rec (fun i => (congrFun h2 (.inr i)).symm) fun _ => rfl))

section
variable {k : w870640} [NumberField k]
theorem v778051 : (0 : ℝ) < Module.finrank ℚ k := Nat.cast_pos.2 Module.finrank_pos
theorem w846707 (x : ι → k) : 0 ≤ ht x := (w711638 x).symm ▸ Finset.sum_nonneg fun i _ => w307508 _
theorem w449148 (x : ι → k) {e : σ → ι} (h : Function.Injective e) : ht (x ∘ e) ≤ ht x := by
  rw [w711638, w711638]
  exact (Finset.sum_map Finset.univ ⟨e, h⟩ fun i => w877789 (x i)).ge.trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => w307508 _)
theorem w796040 (x : ι → k) (y : σ → k) : ht (Sum.elim x y) = ht x + ht y := by
  simp only [w711638, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
theorem w111191 {α : Type} (s : Finset α) (x : α → k) : w877789 (∑ a ∈ s, x a) ≤ s.card + ∑ a ∈ s, w877789 (x a) := by
  have := logHeight₁_sum_le s x
  rw [NumberField.totalWeight_eq_finrank] at this
  simp only [w877789, ← Finset.sum_div]
  rw [div_le_iff₀ v778051, add_mul, div_mul_cancel₀ _ v778051.ne', mul_comm]
  exact this.trans (add_le_add_left (mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg _)) v778051.le) _)
theorem w296455 (x y : k) : w877789 (x * y) ≤ w877789 x + w877789 y :=
  (div_le_div_of_nonneg_right (logHeight₁_mul_le x y) v778051.le).trans_eq (add_div _ _ _)
theorem w015237 (n : ℤ) : w877789 (n : k) ≤ |(n : ℝ)| := by
  have : ∀ n : ℕ, w877789 (n : k) ≤ n := fun n => by simpa [w877789] using w111191 (Finset.range n) fun _ => (1 : k)
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa [w877789, logHeight₁_neg] using this n
theorem w612622 (t : σ → k) {f : MvPolynomial σ ℤ} (h : w943200 X f) :
    w877789 (aeval t f) ≤ ((X + 1) ^ Fintype.card σ * (2 ^ X + 1 + X) : ℕ) * (ht t + 1) := by
  obtain ⟨h1, h2⟩ := w172155.v527400 _ _ _ _ h
  have t0 := w846707 t
  rw [f.as_sum, map_sum]
  refine (w111191 _ _).trans ((add_le_add_right (Finset.sum_le_card_nsmul _ _ (2 ^ X + X * ht t) fun μ hμ => ?_) _).trans ?_)
  · rw [w270506, eq_intCast]
    refine (w296455 _ _).trans (add_le_add ((w015237 _).trans (h2 μ)) ((w228282.w642562.w231710.w721555 _).trans ?_))
    rw [w711638, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [w877789, logHeight₁_pow, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (((monomial_le_degreeOf i hμ).trans
      (degreeOf_le_totalDegree f i)).trans h1)) (w307508 _)
  · rw [nsmul_eq_mul, ← mul_one_add, Nat.cast_mul, mul_assoc]
    refine mul_le_mul (Nat.cast_le.2 (w919638 h1)) ?_ (by positivity) (Nat.cast_nonneg _)
    have : (0 : ℝ) ≤ 2 ^ X * ht t + X := by positivity
    push_cast; nlinarith

theorem w151962.ht {z : ι → k} (h : w151962 X Z z I P) (hX : w524132 X) (m : Fintype.card ι ≤ X) (m' : Fintype.card σ ≤ X) :
    ht z ≤ w731930 12 X * (w228282.w642562.ht (z ∘ I) + 1) := by
  have t0 := w846707 (z ∘ I)
  obtain ⟨K, hK⟩ : ∃ K, K = (X + 1) ^ Fintype.card σ * (2 ^ X + 1 + X) := ⟨_, rfl⟩
  have b : Fintype.card ι * (X + X * (2 * K)) ≤ w731930 12 X := (show Le 12 X _ by rw [hK]; with_reducible_and_instances repeat' first | exact .v570375 le_rfl | exact .v570375 ‹_› | apply Le.add | apply Le.mul | apply Le.pow | exact .v458496 (by omega)) hX
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by linarith))
  rw [w711638, Nat.cast_mul, mul_assoc, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j _ => ?_
  have c : ∀ i, w877789 (((U (P j)).map (w059768 (z ∘ I))).coeff i) ≤ K * (w228282.w642562.ht (z ∘ I) + 1) := fun i => by
    rw [Polynomial.coeff_map, hK]; exact w612622 _ (w839864 (h.sz j) i)
  have r := (Polynomial.eval_map _ _).trans ((w698297 (z ∘ w802353 I j) _).symm.trans (h.root j))
  have s := h.sep j
  rw [w698297, w236568, ← Polynomial.eval_map, ← Polynomial.derivative_map] at s
  have d := (Polynomial.natDegree_map_le (f := w059768 (z ∘ I))).trans (w575865 (h.sz j))
  change ((U (P j)).map (w059768 (z ∘ I))).eval (z j) = 0 at r
  change (Polynomial.derivative ((U (P j)).map (w059768 (z ∘ I)))).eval (z j) ≠ 0 at s
  generalize (U (P j)).map (w059768 (z ∘ I)) = q at c r s d
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (n := q.natDegree) fun e => s (by
    rw [Polynomial.derivative_of_natDegree_zero e, Polynomial.eval_zero])
  rw [Nat.succ_eq_add_one] at hn
  have w702372 : q.coeff (n + 1) ≠ 0 := hn ▸ Polynomial.leadingCoeff_ne_zero.2 (by rintro rfl; simp at hn)
  rw [Polynomial.eval_eq_sum_range, hn, Finset.sum_range_succ] at r
  have := div_le_div_of_nonneg_right (w228282.w642562.K.w525377 (x := z j) (n := n) (c := fun i => (q.coeff (n + 1))⁻¹ * q.coeff i) (by
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_left r, mul_neg, inv_mul_cancel_left₀ w702372, neg_add_cancel])) (v778051 (k := k)).le
  rw [add_div, mul_div_cancel_right₀ _ v778051.ne', Finset.sum_div] at this
  have e := Finset.sum_le_card_nsmul (Finset.range (n + 1)) _ _ fun i _ => (w296455 (q.coeff (n + 1))⁻¹ (q.coeff i)).trans
    (add_le_add ((congrArg (· / _) (logHeight₁_inv _)).trans_le (c (n + 1))) (c i))
  rw [Finset.card_range, nsmul_eq_mul] at e
  have n1 : ((n + 1 : ℕ) : ℝ) ≤ X := Nat.cast_le.2 (hn ▸ d)
  have a1 := mul_le_mul_of_nonneg_right n1 (show 0 ≤ K * (w228282.w642562.ht (z ∘ I) + 1) by positivity)
  have a2 := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) (Real.log_two_lt_d9.le.trans (by norm_num : _ ≤ (1 : ℝ)))
  have a3 : 0 ≤ X * w228282.w642562.ht (z ∘ I) := by positivity
  refine (this.trans (add_le_add_right e _)).trans ?_
  push_cast at n1 a1 ⊢
  linarith

theorem v568754.ht [Fintype γ] {z : ι → k} (h : v568754 X Y z) (c : γ → ι) (h0 : ∀ v ∈ w040741 Y z, v ∘ c = 0 → v = 0) :
    ht z ≤ w731930 16 X * (w228282.w642562.ht (z ∘ c) + 1) := by
  obtain ⟨ρ, n, J, I, P, Q, a, b, e⟩ := h.w961102 c
  have one : 1 ≤ w731930 40 Y := le_trans (by norm_num) (((h.w641148.w731930 4).mono h.le).w731930 40)
  have m := h.card.trans (w299695.w765902 4 X)
  have := a.ht (h.w641148.w731930 4) m ((Fintype.card_le_of_injective _ (w017588 a.ind one)).trans m)
  obtain ⟨v, h1, h2⟩ := e (Sum.elim 1 0)
  rw [h0 v h1 (b.v584265 (w506208 (w829952 h.le h1) c) (funext fun s => congrFun h2 (.inr s)))] at h2
  have em : IsEmpty (Fin ρ) := ⟨fun i => zero_ne_one (congrFun h2 (.inl i))⟩
  rw [w299695.w506559, Sum.comp_elim, w796040, w711638 (z ∘ J), Finset.sum_of_isEmpty, zero_add] at this
  exact this.trans (mul_le_mul_of_nonneg_left (add_le_add_left (w449148 (z ∘ c) (w017588 b.ind one)) 1) (Nat.cast_nonneg _))
end

end w056784.w023567
