import P.M51124

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w735106
open w357961 MvPolynomial

section Height

theorem w796135 (a : ℤ) : 0 ≤ v023688 a := Real.log_nonneg (le_max_left _ _)

theorem w805544 {a : ℤ} (h : |(a : ℝ)| ≤ 1) : v023688 a = 0 := by
  unfold v023688
  rw [max_eq_left h, Real.log_one]

theorem w521199 (a : ℤ) : v023688 (-a) = v023688 a := by
  unfold v023688
  rw [Int.cast_neg, abs_neg]

theorem w061215 (a b : ℤ) : v023688 (a + b) ≤ v023688 a + v023688 b + Real.log 2 := by
  unfold v023688
  have ha : (1 : ℝ) ≤ max 1 |(a : ℝ)| := le_max_left _ _
  have hb : (1 : ℝ) ≤ max 1 |(b : ℝ)| := le_max_left _ _
  have ha' : |(a : ℝ)| ≤ max 1 |(a : ℝ)| := le_max_right _ _
  have hb' : |(b : ℝ)| ≤ max 1 |(b : ℝ)| := le_max_right _ _
  have key : max 1 |((a + b : ℤ) : ℝ)| ≤ max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2 := by
    rw [Int.cast_add]
    refine max_le (by nlinarith) ?_
    calc |(a : ℝ) + b| ≤ |(a : ℝ)| + |(b : ℝ)| := abs_add_le _ _
      _ ≤ _ := by nlinarith
  have hpa : (0 : ℝ) < max 1 |(a : ℝ)| := lt_of_lt_of_le one_pos ha
  have hpb : (0 : ℝ) < max 1 |(b : ℝ)| := lt_of_lt_of_le one_pos hb
  calc Real.log (max 1 |((a + b : ℤ) : ℝ)|) ≤ Real.log (max 1 |(a : ℝ)| * max 1 |(b : ℝ)| * 2) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) key
    _ = _ := by
        rw [Real.log_mul (mul_pos hpa hpb).ne' (by norm_num), Real.log_mul hpa.ne' hpb.ne']

theorem w342962 (a b : ℤ) : v023688 (a - b) ≤ v023688 a + v023688 b + Real.log 2 := by
  rw [sub_eq_add_neg, ← w521199 b]
  exact w061215 a (-b)

theorem w399173 {σ : Type} (i j : σ) (m : σ →₀ ℕ) : v023688 ((X i * X j : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply w805544
  rw [coeff_mul_X', coeff_X']
  split_ifs <;> simp

theorem w871095 {σ : Type} (m : σ →₀ ℕ) : v023688 ((1 : MvPolynomial σ ℤ).coeff m) = 0 := by
  classical
  apply w805544
  rw [coeff_one]
  split_ifs <;> simp

theorem w384948 {σ : Type} (F : MvPolynomial σ ℤ) (i j : σ) (m : σ →₀ ℕ) :
    v023688 ((F - X i * X j).coeff m) ≤ v023688 (F.coeff m) + Real.log 2 := by
  rw [coeff_sub]
  have h := w342962 (F.coeff m) ((X i * X j : MvPolynomial σ ℤ).coeff m)
  rw [w399173] at h
  linarith

theorem w785889 {σ : Type} (a b c d : σ) (m : σ →₀ ℕ) :
    v023688 ((X a * X b + X c * X d - 1 : MvPolynomial σ ℤ).coeff m) ≤ 2 * Real.log 2 := by
  rw [coeff_sub, MvPolynomial.coeff_add]
  have h1 := w342962 ((X a * X b : MvPolynomial σ ℤ).coeff m + (X c * X d : MvPolynomial σ ℤ).coeff m)
    ((1 : MvPolynomial σ ℤ).coeff m)
  have h2 := w061215 ((X a * X b : MvPolynomial σ ℤ).coeff m) ((X c * X d : MvPolynomial σ ℤ).coeff m)
  rw [w399173, w399173] at h2
  rw [w871095] at h1
  linarith

theorem w230066 {σ : Type} (i j : σ) : (X i * X j : MvPolynomial σ ℤ).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (by rw [totalDegree_X, totalDegree_X])

end Height

section Hom
variable {ι φ : Type} {s : ℕ}

theorem w718071 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) :
    hom (φ := φ) (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X (w568198 : w056039 ι φ s) ^ (E - Finsupp.weight w a) := by
  unfold hom
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul, mul_one]

theorem w365025 (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : Finsupp.mapDomain Sum.inl a + Finsupp.single (w568198 : w056039 ι φ s) (E - Finsupp.weight w a) =
      Finsupp.mapDomain Sum.inl b + Finsupp.single (w568198 : w056039 ι φ s) (E - Finsupp.weight w b)) : a = b := by
  ext i
  have := congrArg (fun m => m (Sum.inl i)) h
  simpa [Finsupp.mapDomain_apply, Sum.inl_injective, w568198, Finsupp.single_apply] using this

theorem w366344 (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (m : w056039 ι φ s →₀ ℕ) :
    (hom (φ := φ) (s := s) w E U).coeff m = 0 ∨ ∃ a, (hom (φ := φ) (s := s) w E U).coeff m = U.coeff a := by
  classical
  unfold hom
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ a ∈ U.support,
      Finsupp.mapDomain Sum.inl a + Finsupp.single (w568198 : w056039 ι φ s) (E - Finsupp.weight w a) = m
  · obtain ⟨a, ha, rfl⟩ := hm
    refine Or.inr ⟨a, ?_⟩
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hba
      rw [if_neg]
      intro h
      exact hba (w365025 w E h)
    · intro h
      exact absurd ha h
  · refine Or.inl (Finset.sum_eq_zero fun a ha => ?_)
    rw [if_neg]
    intro h
    exact hm ⟨a, ha, h⟩

theorem w335982 {Q : ℕ} {J : ℝ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (w513829 : 0 ≤ J)
    (hU : ∀ a, (Q : ℝ) * v023688 (U.coeff a) ≤ J) (m : w056039 ι φ s →₀ ℕ) :
    (Q : ℝ) * v023688 ((hom (φ := φ) (s := s) w E U).coeff m) ≤ J := by
  rcases w366344 w E U m with h | ⟨a, h⟩
  · rw [h, w805544 (by simp), mul_zero]
    exact w513829
  · rw [h]
    exact hU a

theorem w783905 {d : ℕ} (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    (hom (φ := φ) (s := s) w E U).totalDegree ≤ d + E := by
  rw [w718071]
  refine (totalDegree_finset_sum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_mul _ _).trans (add_le_add ?_ ?_)
  · refine (totalDegree_rename_le _ _).trans ?_
    rw [totalDegree_monomial _ (mem_support_iff.mp ha)]
    exact (le_totalDegree ha).trans hU
  · rw [totalDegree_X_pow]
    exact Nat.sub_le _ _

theorem w035558 {B : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ B * a.sum (fun _ e => e) := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [smul_eq_mul, mul_comm]
  exact Nat.mul_le_mul (hw i) le_rfl

theorem w427881 (w : ι → ℕ) (U : MvPolynomial ι ℤ) {a : ι →₀ ℕ} (ha : a ∈ U.support) :
    Finsupp.weight w a ≤ w110935 w U :=
  Finset.le_sup (f := fun a => Finsupp.weight w a) ha

theorem w697835 {B d : ℕ} (w : ι → ℕ) (hw : ∀ i, w i ≤ B) (U : MvPolynomial ι ℤ) (hU : U.totalDegree ≤ d) :
    w110935 w U ≤ B * d := by
  unfold w110935
  refine Finset.sup_le fun a ha => (w035558 w hw a).trans ?_
  exact Nat.mul_le_mul le_rfl ((le_totalDegree ha).trans hU)

theorem w559202 {R : Type} [CommRing R] (x : ι → R) (T : R) (w : ι → ℕ) (a : ι →₀ ℕ) (c : ℤ) :
    aeval (fun i => x i * T ^ w i) (monomial a c) = aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem w734370 {R : Type} [CommRing R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι ℤ) (x : w056039 ι φ s → R)
    (y : ι → R) (hx : ∀ i, x (Sum.inl i) = y i * x w568198 ^ w i) (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (hom (φ := φ) (s := s) w E U) = x w568198 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x w568198 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [w718071, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, w559202, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

theorem w432439 {ι : Type} (z : ι → ℤ) (U : MvPolynomial ι ℤ) :
    aeval (fun i => (z i : ℚ)) U = ((eval z U : ℤ) : ℚ) := by
  induction U using MvPolynomial.induction_on
  · simp
  · simp [*]
  · simp [*]

section w626514

theorem w002612 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, τ l ≤ 1 / 4) (l : ι) :
    w927159 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold w927159
  rw [Nat.ceil_le]
  unfold w582906
  push_cast
  have h := hτ l
  have h0 : (0 : ℝ) ≤ 4 * ((n : ℝ) + 1) * (k : ℝ) ^ 2 := by positivity
  nlinarith

theorem w457414 {n k : ℕ} (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ w093005 k := by
  unfold w093005
  have h1 : k ≤ k ^ 8 := by
    calc k = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h4 : k ^ 4 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h3 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 4 := by
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
  linarith

theorem w363447 {k : ℕ} (hk : 1 ≤ k) : 2 ≤ w093005 k := by
  unfold w093005
  have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  linarith

end w626514

section Values

theorem w875678 (q a b E : ℕ) (hq : (q : ℚ) ≠ 0) (w986091 : ℤ) :
    (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) ^ E * (w986091 : ℚ) -
      (w986091 : ℚ) / (q : ℚ) ^ b * ((((q : ℤ) ^ b : ℤ) : ℚ) / (q : ℚ) ^ (a * E)) = 0 := by
  have hb : (q : ℚ) ^ b ≠ 0 := pow_ne_zero _ hq
  rw [Int.cast_one, Int.cast_pow, Int.cast_natCast, div_mul_div_comm, mul_comm (w986091 : ℚ) ((q : ℚ) ^ b),
    mul_div_mul_left _ _ hb, div_pow, one_pow, ← pow_mul]
  ring

theorem w458387 (q a b : ℕ) (hq : (q : ℚ) ≠ 0) (w986091 : ℤ) (hu : w986091 ≠ 0) :
    ((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % w986091 : ℤ) : ℚ) / (q : ℚ) ^ (b + 1) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ a) +
      (((((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) - ((q : ℤ) ^ a * (q : ℤ) ^ (b + 1)) % w986091) / w986091 : ℤ) : ℚ) /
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
  try ring

end Values

section Main
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ]

theorem w376069 {n s k w993658 Q' : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ}
    (hk : 1 ≤ k) (hnk : n ≤ k) (w686241 : (Q' : ℝ) ≤ J) (hQ : Q' ≤ w993658)
    (hC : w949381.w776062 s k w993658 J z ρ u g τ γ) (i : w844196 κ φ s) :
    v665907 (w093005 k) Q' (w885182 k * J) (w913770 n k τ ρ u i) := by
  have w307765 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have w632629 : 0 ≤ J := w307765.trans w686241
  have w463900 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have w823810 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have w772153 : 3 * J ≤ (w885182 k : ℝ) * J := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    unfold w885182
    push_cast
    nlinarith
  have w757490 : (Q' : ℝ) * Real.log 2 ≤ J := (mul_le_mul_of_nonneg_left w463900 w307765).trans (by linarith)
  have w528198 : ∀ l, w927159 n k τ l ≤ (n + 1) * k ^ 2 := w002612 n k τ (fun l => (hC.1 l).2)
  have w795580 := w457414 hk hnk
  have h2 := w363447 hk
  have w639332 : ∀ P : MvPolynomial ι ℤ, v665907 k w993658 J P → ∀ a, (Q' : ℝ) * v023688 (P.coeff a) ≤ J := fun P hP a =>
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (w796135 _)).trans (hP.2 a)
  have hhom : ∀ P : MvPolynomial ι ℤ, v665907 k w993658 J P →
      (hom (φ := φ) (s := s) (w927159 n k τ) (w110935 (w927159 n k τ) P) P).totalDegree ≤ w093005 k ∧
      ∀ m, (Q' : ℝ) * v023688 ((hom (φ := φ) (s := s) (w927159 n k τ) (w110935 (w927159 n k τ) P) P).coeff m) ≤ J :=
    fun P hP => ⟨(w783905 _ _ _ hP.1).trans ((Nat.add_le_add_left (w697835 _ w528198 _ hP.1) k).trans w795580),
      w335982 _ _ _ w632629 (w639332 P hP)⟩
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · obtain ⟨hd, hc⟩ := hhom _ (hC.2.1 i).1
    exact ⟨hd, fun m => (hc m).trans (by linarith)⟩
  · obtain ⟨hd, hc⟩ := hhom _ ((hC.2.2 j j.isLt).1 f).1
    fin_cases a
    · show v665907 (w093005 k) Q' (w885182 k * J)
        (hom (w927159 n k τ) (w110935 (w927159 n k τ) (u j f)) (u j f) - X (w147868 j f 0) * X (w147868 j f 1))
      refine ⟨(totalDegree_sub _ _).trans (max_le hd ((w230066 _ _).trans h2)), fun m => ?_⟩
      have h1 := mul_le_mul_of_nonneg_left (w384948
        (hom (φ := φ) (s := s) (w927159 n k τ) (w110935 (w927159 n k τ) (u j f)) (u j f)) (w147868 j f 0) (w147868 j f 1) m) w307765
      have h4 := hc m
      nlinarith
    · show v665907 (w093005 k) Q' (w885182 k * J) (X (w147868 j f 2) * X w568198 + X (w147868 j f 3) * X (w147868 j f 0) - 1)
      refine ⟨(totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le ((w230066 _ _).trans h2) ((w230066 _ _).trans h2))) ?_), fun m => ?_⟩
      · rw [totalDegree_one]
        exact Nat.zero_le _
      · have h1 := mul_le_mul_of_nonneg_left (w785889
          (w147868 j f 2 : w056039 ι φ s) w568198 (w147868 j f 3) (w147868 j f 0) m) w307765
        nlinarith

theorem w737599 {n s k w993658 : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (q : ℕ) (hq : q.Prime)
    (hC : w949381.w776062 s k w993658 J z ρ u g τ γ) (i : w844196 κ φ s) :
    aeval (fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l) (w913770 n k τ ρ u i) = 0 := by
  have w190203 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne_zero
  set x : w056039 ι φ s → ℚ := fun l => (y' n k q J z u l : ℚ) / (q : ℚ) ^ e' n k q J τ z u l
  have hx : ∀ i, x (Sum.inl i) = (z i : ℚ) * x w568198 ^ w927159 n k τ i := by
    intro i
    show (z i : ℚ) / (q : ℚ) ^ (w529005 n k q J * w927159 n k τ i) =
      (z i : ℚ) * (((1 : ℤ) : ℚ) / (q : ℚ) ^ w529005 n k q J) ^ w927159 n k τ i
    rw [pow_mul, Int.cast_one, div_pow, one_pow, mul_one_div]
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show aeval x (hom (w927159 n k τ) (w110935 (w927159 n k τ) (ρ i)) (ρ i)) = 0
    rw [w734370 _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => w427881 _ _ ha), w432439,
      (hC.2.1 i).2, Int.cast_zero, mul_zero]
  · have hu := ((hC.2.2 j j.isLt).1 f).2.2.1
    fin_cases a
    · show aeval x (hom (w927159 n k τ) (w110935 (w927159 n k τ) (u j f)) (u j f) - X (w147868 j f 0) * X (w147868 j f 1)) = 0
      rw [map_sub, map_mul, aeval_X, aeval_X,
        w734370 _ _ _ x (fun i => (z i : ℚ)) hx (fun a ha => w427881 _ _ ha), w432439]
      exact w875678 q (w529005 n k q J) (w842588 q z u j f) (w110935 (w927159 n k τ) (u j f)) w190203 _
    · show aeval x (X (w147868 j f 2) * X w568198 + X (w147868 j f 3) * X (w147868 j f 0) - 1) = 0
      rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one]
      exact w458387 q (w529005 n k q J) (w842588 q z u j f) w190203 _ hu.ne'

theorem w237604 {n k q : ℕ} {J : ℝ} {s : ℕ} (z : ι → ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) {j : ℕ} (hj : j < s)
    (f : φ) : y' (s := s) n k q J z u (w024830 s j f) = eval z (u j f) := by
  rw [w024830, dif_pos hj]
  rfl

end Main

theorem w698618 : w079255 := by
  intro ι κ φ _ _ _ n s k _ _ _ hn hnk _ w993658 Q' J z ρ u g τ γ q w513829 w894379 hC hq _
  have hk : 1 ≤ k := by omega
  have hN : Q' ≤ (10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 := by
    have h1 : Q' + 1 ≤ 10 ^ 4 * k ^ 8 * (Q' + 1) := Nat.le_mul_of_pos_left _ (by positivity)
    exact (Nat.le_succ _).trans (h1.trans (Nat.le_self_pow two_ne_zero _))
  have w686241 : (Q' : ℝ) ≤ J := le_trans (by exact_mod_cast hN) w513829
  exact ⟨fun i => ⟨w376069 hk hnk w686241 (by omega) hC i, w737599 q hq hC i⟩,
    fun j hj f => w237604 z u hj f⟩

end w439130.E.w735106
