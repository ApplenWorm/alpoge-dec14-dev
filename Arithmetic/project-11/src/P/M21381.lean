import P.M44798

noncomputable section
namespace w403962.w089526
open w357961 MvPolynomial

section Height

private theorem w805544 {a : ℤ} (h : |(a : ℝ)| ≤ 1) : w439130.v023688 a = 0 := by
  rw [w439130.v023688, max_eq_left h, Real.log_one]

private theorem w061215 (a b : ℤ) : w439130.v023688 (a + b) ≤ w439130.v023688 a + w439130.v023688 b + Real.log 2 := by
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' := le_max_right 1 |(a : ℝ)|
  have hb' := le_max_right 1 |(b : ℝ)|
  unfold w439130.v023688
  rw [← Real.log_mul (by positivity) (by positivity), ← Real.log_mul (by positivity) two_ne_zero]
  refine Real.log_le_log (by positivity) (max_le (by nlinarith) ?_)
  push_cast
  calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
    _ ≤ _ := by nlinarith

private theorem w342962 (a b : ℤ) : w439130.v023688 (a - b) ≤ w439130.v023688 a + w439130.v023688 b + Real.log 2 := by
  have h : w439130.v023688 (-b) = w439130.v023688 b := by rw [w439130.v023688, w439130.v023688, Int.cast_neg, abs_neg]
  rw [sub_eq_add_neg, ← h]
  exact w061215 a (-b)

variable {σ : Type}

private theorem w399173 (i j : σ) (m : σ →₀ ℕ) :
    w439130.v023688 ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply w805544
  rw [coeff_mul_X', coeff_X]
  split_ifs <;> simp

private theorem w871095 (m : σ →₀ ℕ) : w439130.v023688 ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply w805544
  rw [coeff_one]
  split_ifs <;> simp

private theorem w384948 (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    w439130.v023688 ((F - X i * X j).coeff m) ≤ w439130.v023688 (F.coeff m) + Real.log 2 := by
  have h := w342962 (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [w399173, add_zero] at h
  rwa [coeff_sub]

private theorem w785889 (a b c d : σ) (m : σ →₀ ℕ) :
    w439130.v023688 ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  have h1 := w342962 ((X a * X b + X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := w061215 ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d).coeff m)
  rw [w399173, w399173] at h2
  rw [w871095] at h1
  rw [coeff_sub]
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply] at h1 ⊢
  linarith

private theorem w230066 (i j : σ) :
    (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

end Height

section Homogenize
variable {ι φ : Type} {s : ℕ}

private theorem w614895 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    v089293 (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X w189267 ^ (E - Finsupp.weight w a) := by
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

private theorem w007233 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (m : w443265 ι φ s →₀ ℕ) :
    (v089293 w E U).coeff m = 0 ∨ ∃ a, (v089293 w E U).coeff m = U.coeff a := by
  classical
  unfold v089293
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support, Finsupp.mapDomain Sum.inl a +
      Finsupp.single (w189267 : w443265 ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, (Finset.sum_eq_single a (fun b _ hba => ite_eq_right fun h => hba ?_)
      (fun h => absurd ha h)).trans (ite_eq_left rfl)⟩
    ext i
    simpa [Finsupp.mapDomain_apply, Sum.inl_injective, w189267, Finsupp.single_apply] using
      congrArg (fun m => m (Sum.inl i)) h
  · exact Or.inl (Finset.sum_eq_zero fun a ha => ite_eq_right fun h => hm ⟨a, ha, h⟩)

private theorem w207495 {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : (v089293 (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [w614895]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _

private theorem w232990 {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ)
    (hU : U.totalDegree ≤ d) : w940087 w U ≤ B * d := by
  refine Finset.sup_le fun a ha =>
    le_trans ?_ (Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU))
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl

private theorem w559202 {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ)
    (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) =
      aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply,
    Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul, Finset.prod_pow_eq_pow_sum,
    mul_comm (w _)]
  ring

private theorem w631035 {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι ℤ) (x : w443265 ι φ s → R) (y : ι → R)
    (hx : ∀ i, x (Sum.inl i) = y i * x w189267 ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (v089293 (φ := φ) (s := s) w E U) = x w189267 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x w189267 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [w614895, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, w559202, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Homogenize

private theorem w432439 {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on <;> simp [*]

private theorem w540645 {ι : Type} {n k : ℕ} {τ : ι → ℝ} (hτ : ∀ l, τ l ≤ 1 / 4)
    (l : ι) :
    w445442 n k τ l ≤ (n + 1) * k ^ 2 := by
  rw [w445442, Nat.ceil_le, w283026]
  push_cast
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith [hτ l]

section Values

private theorem w705255 (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (w986091 : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (w986091 : ℚ) -
      (w986091 : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm,
    mul_comm (w986091 : ℚ) ((q : ℚ) ^ b), mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring

private theorem w707593 (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (w986091 : ℤ) (hu : w986091 ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % w986091 : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) *
        (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1) - (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) % w986091) / w986091 : ℤ) : ℚ) /
        (q : ℚ) ^ (a + 1) * ((w986091 : ℚ) / (q : ℚ) ^ b) - 1 = 0 := by
  generalize hA : (q : ℤ) ^ a * (q : ℤ) ^ (b + 1) = A
  have w665042 : (A : ℚ) = (q : ℚ) ^ a * (q : ℚ) ^ (b + 1) := by
    rw [← hA]
    push_cast
    ring
  rw [Int.emod_def, sub_sub_cancel, Int.mul_ediv_cancel_left _ hu]
  generalize A / w986091 = B
  push_cast
  rw [w665042]
  field_simp
  ring

end Values

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

omit [Fintype ι] [Fintype κ] in
private theorem w121244 {w993658 Q' : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (w686241 : (Q' : ℝ) ≤ J) (hQ : Q' ≤ w993658)
    (hC : w439130.w949381.w776062 s k w993658 J z ρ u g τ γ) (i : w866719 κ φ s) :
    w439130.v665907 (w871630 k) Q' (w330807 k * J) (w290052 n k τ ρ u i) := by
  have w307765 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have w463900 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have w772153 : 3 * J ≤ (w330807 k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [w330807]
    push_cast
    nlinarith
  have w757490 : (Q' : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left w463900 w307765).trans (by linarith)
  have w376869 : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have w795580 : k + (n + 1) * k ^ 2 * k ≤ w871630 k := by
    have : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
      calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
        _ = 2 * k ^ 4 := by ring
    rw [w871630]
    omega
  have h2 : 2 ≤ w871630 k := by
    rw [w871630]
    have := Nat.one_le_pow 8 k hk
    omega
  have hhom : ∀ P : MvPolynomial ι ℤ, w439130.v665907 k w993658 J P →
      w439130.v665907 (w871630 k) Q' J (v089293 (φ := φ) (s := s) (w445442 n k τ)
        (w940087 (w445442 n k τ) P) P) := fun P hP =>
    ⟨(w207495 _ _ _ hP.1).trans <| (Nat.add_le_add_left
      (w232990 _ (w540645 fun l => (hC.1 l).2) _ hP.1) k).trans w795580,
      fun m => by
        rcases w007233 (w445442 n k τ) (w940087 (w445442 n k τ) P) P m
          with h | ⟨a, h⟩
        · rw [h, w805544 (by simp), mul_zero]
          exact w307765.trans w686241
        · rw [h]
          exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (Real.log_nonneg
            (le_max_left _ _))).trans (hP.2 a)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · change w439130.v665907 _ _ _ (v089293 _ _ (u j f) - X (w829441 j f 0) * X (w829441
        j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((w230066 _ _).trans h2)),
        fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (w384948 (v089293 (φ := φ) (s := s)
        (w445442 n k τ) (w940087 (w445442 n k τ) (u j f)) (u j f))
        (w829441 j f 0) (w829441 j f 1) m) w307765
      have := hc m
      nlinarith
    · change w439130.v665907 _ _ _ (X (w829441 j f 2) * X w189267 +
        X (w829441 j f 3) * X (w829441 j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((w230066 _ _).trans h2) ((w230066 _ _).trans h2)))
        (by rw [totalDegree_one]; exact Nat.zero_le _)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (w785889
        (w829441 j f 2 : w443265 ι φ s) w189267 (w829441 j f 3) (w829441 j f 0) m)
        w307765
      nlinarith

omit [Fintype ι] [Fintype κ] in
private theorem w674205 {w993658 : ℕ} {J : ℝ} {z : ι → ℤ}
    {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ}
    {γ : ℕ → ℝ} {q : ℕ} (hq : q ≠ 0) (hC : w439130.w949381.w776062 s k w993658 J z ρ u g τ γ)
    (i : w866719 κ φ s) :
    aeval (fun l => (w797591 n k q J z u l : ℚ) / (q : ℚ) ^ w706992 n k q J τ z u l)
      (w290052 n k τ ρ u i) = 0 := by
  have w190203 : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  set x : w443265 ι φ s → ℚ :=
    fun l => (w797591 n k q J z u l : ℚ) / (q : ℚ) ^ w706992 n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x w189267 ^ w445442 n k τ i := fun i => by
    change (z i : ℚ) / (q : ℚ) ^ (w005506 n k q J * w445442 n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ w005506 n k q J) ^ w445442 n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  have hU := fun U => w631035 (φ := φ) (s := s) (w445442 n k τ)
    (w940087 (w445442 n k τ) U) U x (fun i => (z i : ℚ)) hx
    (fun a ha => Finset.le_sup (f := fun a => Finsupp.weight _ a) ha)
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · change aeval x (v089293 _ _ (ρ i)) = 0
    rw [hU, w432439, (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · fin_cases a
    · change aeval x (v089293 _ _ (u j f) - X (w829441 j f 0) * X (w829441 j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X, hU, w432439]
      exact w705255 q _ _ _ w190203 _
    · change aeval x (X (w829441 j f 2) * X w189267 +
        X (w829441 j f 3) * X (w829441 j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact w707593 q _ _ w190203 _ ((hC.2.2 j j.isLt).1 f).2.2.1.ne'

theorem w191178 (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k)
    (hφ : Fintype.card φ ≤ k) (hn : 0 < n) (hnk : n ≤ k) (hs : s ≤ k) {w993658 Q' : ℕ} {J : ℝ}
    {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ}
    {τ : ι → ℝ} {γ : ℕ → ℝ} {q : ℕ} (w513829 : ((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) ≤ J)
    (hQ : Q' + 1 ≤ w993658) (hC : w439130.w949381.w776062 s k w993658 J z ρ u g τ γ) (hq : q.Prime)
    (w768266 : (q : ℝ) ≤ 2 * (w330807 k * J) ^ 10) (i : w866719 κ φ s) :
    w439130.v665907 (w871630 k) Q' (w330807 k * J) (w290052 n k τ ρ u i) ∧
      aeval (fun l => (w797591 n k q J z u l : ℚ) / (q : ℚ) ^ w706992 n k q J τ z u l)
        (w290052 n k τ ρ u i) = 0 := by
  have hk : 0 < k := by omega
  have hN : Q' ≤ (10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 :=
    (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans
      (Nat.le_self_pow two_ne_zero _))
  exact ⟨w121244 hk hnk (le_trans (by exact_mod_cast hN) w513829) (by omega) hC i,
    w674205 hq.ne_zero hC i⟩

omit [Fintype ι] [Fintype κ] [Fintype φ] in
theorem w140996 {q : ℕ} {J : ℝ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {j : ℕ} (hj : j < s) (f : φ) :
    w797591 n k q J z u (w495231 s j f) = eval z (u j f) := by
  simp only [w495231, hj, ↓reduceDIte]
  rfl

end w403962.w089526
