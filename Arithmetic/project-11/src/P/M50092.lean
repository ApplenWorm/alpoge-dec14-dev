import P.M28137
import P.M58801
import P.M14500

noncomputable section

namespace w403962.w846893

open w357961.w560388.w846893 MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K] {ω : ι → ℝ}

omit [Fact p.Prime] in
theorem w412098 (ω : ι → ℝ) (a : v174850 dep) :
    v957260 p ω a = ∑ v ∈ a.support, (a v : ℝ) * (ω v.1.1 * w269440 p v) := by
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul]

theorem w282860 {x y : ℝ} {Q : v129527 K dep} (hQ : Q ∈ w271546 p dep K ω x) (h : x ≤ y) :
    Q ∈ w271546 p dep K ω y :=
  w606670.2 fun a ha => (w606670.1 hQ a ha).trans h

theorem w579604 {x y : ℝ} (h : x ≤ y) : w271546 p dep K ω x ≤ w271546 p dep K ω y :=
  fun _ hQ => w282860 hQ h

theorem w860551 : (1 : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  simpa using w539713 (Submodule.zero_mem (w271546 p dep K ω 0)) 0

theorem w062064 (x y : ℝ) :
    w271546 p dep K ω x * w271546 p dep K ω y ≤ w271546 p dep K ω (x + y) :=
  Submodule.mul_le.2 fun _ ha _ hb => w294710 ha hb

theorem w923681 {α : Type} (S : Finset α) (f : α → v129527 K dep) (c : α → ℝ)
    (h : ∀ i ∈ S, f i ∈ w271546 p dep K ω (c i)) : ∏ i ∈ S, f i ∈ w271546 p dep K ω (∑ i ∈ S, c i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using w860551
  | insert j S hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    exact w294710 (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w200781 (M : Submodule K (v129527 K dep)) {x y : ℝ} {P : v129527 K dep}
    (hP : P ∈ M * w271546 p dep K ω x) (h : x ≤ y) : P ∈ M * w271546 p dep K ω y :=
  mul_le_mul' le_rfl (w579604 h) hP

theorem w665658 (M : Submodule K (v129527 K dep)) {P : v129527 K dep} (hP : P ∈ M) :
    P ∈ M * w271546 p dep K ω 0 :=
  mul_one P ▸ Submodule.mul_mem_mul hP w860551

theorem w622983 (M : Submodule K (v129527 K dep)) {x y : ℝ} {P Q : v129527 K dep}
    (hP : P ∈ M * w271546 p dep K ω x) (hQ : Q ∈ w271546 p dep K ω y) :
    P * Q ∈ M * w271546 p dep K ω (x + y) := by
  have h1 : P * Q ∈ M * w271546 p dep K ω x * w271546 p dep K ω y := Submodule.mul_mem_mul hP hQ
  rw [mul_assoc] at h1
  exact mul_le_mul' le_rfl (w062064 x y) h1

theorem w120390 (M : Submodule K (v129527 K dep)) {x y : ℝ} {P Q : v129527 K dep}
    (hP : P ∈ w271546 p dep K ω x) (hQ : Q ∈ M * w271546 p dep K ω y) :
    P * Q ∈ M * w271546 p dep K ω (y + x) := by
  rw [mul_comm P Q]
  exact w622983 M hQ hP

theorem w619949 (A B : Submodule K (v129527 K dep)) {x y : ℝ} {P Q : v129527 K dep}
    (hP : P ∈ A * w271546 p dep K ω x) (hQ : Q ∈ B * w271546 p dep K ω y) :
    P * Q ∈ (A * B) * w271546 p dep K ω (x + y) := by
  have h1 : P * Q ∈ A * w271546 p dep K ω x * (B * w271546 p dep K ω y) := Submodule.mul_mem_mul hP hQ
  rw [mul_mul_mul_comm] at h1
  exact mul_le_mul' le_rfl (w062064 x y) h1

theorem w999174 {α : Type} (M : Submodule K (v129527 K dep))
    (A : α → Submodule K (v129527 K dep)) (y : α → v129527 K dep) {a b c e β : ℝ} (w195375 : e + a ≤ β)
    (w117257 : b ≤ β) (w877520 : c ≤ β) (hA : ∀ i, A i ≤ w271546 p dep K ω e)
    (hy : ∀ i, y i ∈ A i * w271546 p dep K ω a ⊔ M * w271546 p dep K ω b)
    (hc : ∀ i, y i ∈ w271546 p dep K ω c) (S : Finset α) :
    (∏ i ∈ S, A i ≤ w271546 p dep K ω (S.card * e)) ∧
      ∏ i ∈ S, y i ∈ (∏ i ∈ S, A i) * w271546 p dep K ω (S.card * a) ⊔
        M * w271546 p dep K ω (S.card * β) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact ⟨Submodule.one_le.2 w860551,
      Submodule.mem_sup_left (w665658 1 (Submodule.one_le.1 le_rfl))⟩
  | insert j S hj ih =>
    obtain ⟨w615803, ihy⟩ := ih
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.card_insert_of_notMem hj]
    have hn : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    refine ⟨(mul_le_mul' (hA j) w615803).trans ((w062064 _ _).trans (w579604 ?_)), ?_⟩
    · push_cast
      linarith
    obtain ⟨x1, hx1, w838305, hx2, hxx⟩ := Submodule.mem_sup.1 ihy
    rw [← hxx]
    obtain ⟨w223984, hy1, y2, hy2, w315725⟩ := Submodule.mem_sup.1 (hy j)
    have w442253 : x1 ∈ w271546 p dep K ω (S.card * e + S.card * a) :=
      (mul_le_mul' w615803 le_rfl).trans (w062064 _ _) hx1
    have e1 : y j * (x1 + w838305) = w223984 * x1 + y2 * x1 + y j * w838305 := by rw [← w315725]; ring
    rw [e1]
    refine add_mem (add_mem (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_))
      (Submodule.mem_sup_right ?_)
    · exact w200781 _ (w619949 _ _ hy1 hx1) (by push_cast; linarith)
    · exact w200781 _ (w622983 M hy2 w442253)
        (by push_cast; nlinarith [mul_le_mul_of_nonneg_left w195375 hn])
    · exact w200781 _ (w120390 M (hc j) hx2) (by push_cast; nlinarith)

private theorem w741668 (U : Fin 2 → v129527 K dep) (s : Fin 2 →₀ ℕ) (c : K) :
    aeval U (monomial s c) = c • (U 0 ^ s 0 * U 1 ^ s 1) := by
  rw [aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two,
    Algebra.smul_def]

private theorem w198534 {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.totalDegree ≤ δ)
    {s : Fin 2 →₀ ℕ} (hs : s ∈ h.support) : s 0 + s 1 ≤ δ := by
  have := le_totalDegree hs
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at this
  omega

private theorem w615887 (M : Submodule K (v129527 K dep)) {e : ℝ} (he : 0 ≤ e) {u u' : v129527 K dep}
    (hu : u ∈ w271546 p dep K ω e) (hu' : u' ∈ w271546 p dep K ω e) (hd : u - u' ∈ M * w271546 p dep K ω 0)
    (n : ℕ) : u ^ n - u' ^ n ∈ M * w271546 p dep K ω (n * e) := by
  have hs : ∑ i ∈ Finset.range n, u ^ i * u' ^ (n - 1 - i) ∈ w271546 p dep K ω (n * e) := by
    refine Submodule.sum_mem _ fun i hi => w282860 (w294710 (w539713 hu i) (w539713 hu' _)) ?_
    have h1 : ((i : ℕ) : ℝ) + ((n - 1 - i : ℕ) : ℝ) ≤ n := by
      have := Finset.mem_range.1 hi
      exact_mod_cast (by omega : i + (n - 1 - i) ≤ n)
    nlinarith [mul_le_mul_of_nonneg_right h1 he]
  rw [← geom_sum₂_mul, mul_comm _ (u - u')]
  simpa using w622983 M hd hs

theorem w206469 {e : ℝ} (he : 0 ≤ e) (U : Fin 2 → v129527 K dep)
    (hU : ∀ i, U i ∈ w271546 p dep K ω e) (h : MvPolynomial (Fin 2) K) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) : aeval U h ∈ w271546 p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [w741668]
  refine Submodule.smul_mem _ _ (w282860 (w294710 (w539713 (hU 0) _) (w539713 (hU 1) _)) ?_)
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast w198534 hh hs
  nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem w755583 (M : Submodule K (v129527 K dep)) {e : ℝ} (he : 0 ≤ e)
    (U U' : Fin 2 → v129527 K dep) (hU : ∀ i, U i ∈ w271546 p dep K ω e) (hU' : ∀ i, U' i ∈ w271546 p dep K ω e)
    (hd : ∀ i, U i - U' i ∈ M * w271546 p dep K ω 0) (h : MvPolynomial (Fin 2) K) (δ : ℕ)
    (hh : h.totalDegree ≤ δ) : aeval U h - aeval U' h ∈ M * w271546 p dep K ω (δ * e) := by
  rw [h.as_sum, map_sum, map_sum, ← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [w741668, w741668, ← smul_sub]
  refine Submodule.smul_mem _ _ ?_
  rw [show U 0 ^ s 0 * U 1 ^ s 1 - U' 0 ^ s 0 * U' 1 ^ s 1 =
      (U 0 ^ s 0 - U' 0 ^ s 0) * U 1 ^ s 1 + U' 0 ^ s 0 * (U 1 ^ s 1 - U' 1 ^ s 1) by ring]
  have h2 : ((s 0 : ℕ) : ℝ) + s 1 ≤ δ := by exact_mod_cast w198534 hh hs
  refine add_mem (w200781 M (w622983 M
      (w615887 M he (hU 0) (hU' 0) (hd 0) _) (w539713 (hU 1) _)) ?_)
    (w200781 M (w120390 M (w539713 (hU' 0) _)
      (w615887 M he (hU 1) (hU' 1) (hd 1) _)) ?_) <;>
    nlinarith [mul_le_mul_of_nonneg_right h2 he]

theorem w280786 {σ : Type} (φ : MvPolynomial σ K →ₐ[K] v129527 K dep) {M : ℝ}
    (hX : ∀ i, φ (X i) ∈ w271546 p dep K ω M) {f : MvPolynomial σ K} {δ : ℕ}
    (hf : f.IsHomogeneous δ) : φ f ∈ w271546 p dep K ω (δ * M) := by
  classical
  rw [f.as_sum, map_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have w795580 : ∑ i ∈ a.support, (a i : ℝ) = δ := by
    have h1 := hf (mem_support_iff.1 ha)
    simp only [Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, Pi.one_apply, mul_one] at h1
    exact_mod_cast h1
  rw [monomial_eq, map_mul, algHom_C, Finsupp.prod, map_prod, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul, ← w795580, Finset.sum_mul]
  exact Submodule.smul_mem _ _
    (w923681 _ _ _ fun i _ => by rw [map_pow]; exact w539713 (hX i) _)

private theorem w786542 {l : ι} (hl : 1 ≤ dep l) : w199037 p dep K (X l) ∈ w271546 p dep K 1 1 := by
  rw [w199037, aeval_X, w711854.w181528 hl, X_pow_eq_monomial]
  refine w606670.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), v957260, Finsupp.weight_single,
    nsmul_eq_mul]
  obtain ⟨k, hk⟩ : ∃ k, dep l = k + 1 := ⟨dep l - 1, by omega⟩
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp only [w269440, w711854.v538665, Pi.one_apply, one_mul, hk, Nat.add_sub_cancel, Nat.cast_pow,
    zero_add, pow_one]
  field_simp
  exact (pow_succ (p : ℝ) k).ge

theorem w811878 (h0 : ∀ l, 1 ≤ dep l)
    {f : MvPolynomial ι K} {δ : ℕ} (hf : f.IsHomogeneous δ) : w199037 p dep K f ∈ w271546 p dep K 1 δ := by
  simpa using w280786 (w199037 p dep K) (fun l => w786542 (h0 l)) hf

end w403962.w846893

end
