import P.M47438

noncomputable section
namespace w439130.D
open MvPolynomial w357961.w560388.w846893

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

theorem w282860 {ω : ι → ℝ} {x y : ℝ} {Q : v129527 K dep} (h : Q ∈ w271546 p dep K ω x) (hxy : x ≤ y) :
    Q ∈ w271546 p dep K ω y :=
  w606670.2 fun a ha => (w606670.1 h a ha).trans hxy

theorem w879107 (ω : ι → ℝ) (c : K) : (C c : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  classical
  refine w606670.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · subst h
    simp [w357961.w560388.w846893.v957260]
  · exact absurd rfl ha

theorem w192249 (v : v973332 dep) (e : ℕ) : (X v ^ e : v129527 K dep) ∈ w548977 p dep K 1 (e * w357961.w560388.w846893.w269440 p v) := by
  classical
  refine w423200.2 fun a ha => ?_
  simp only [X_pow_eq_monomial, support_monomial, one_ne_zero, ↓reduceIte, Finset.mem_singleton] at ha
  subst ha
  rw [w357961.w560388.w846893.v957260, Finsupp.weight_single, nsmul_eq_mul]
  simp

theorem w272397 (v : v973332 dep) : (X v : v129527 K dep) ∈ w271546 p dep K 1 (w357961.w560388.w846893.w269440 p v) := by
  have h := w192249 (p := p) (K := K) v 1
  rw [pow_one, Nat.cast_one, one_mul] at h
  exact w606670.2 fun a ha => (w423200.1 h a ha).le

theorem w285005 {σ : Type} (f : σ → v129527 K dep) {γ : ℝ} (hf : ∀ i, f i ∈ w271546 p dep K 1 γ)
    (S : Finset σ) (e : σ → ℕ) : ∏ i ∈ S, f i ^ e i ∈ w271546 p dep K 1 (∑ i ∈ S, (e i : ℝ) * γ) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, ← C_1]
    exact w879107 1 1
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w294710 (w539713 (hf i) _) ih

theorem w206469 {σ : Type} (f : σ → v129527 K dep) {γ : ℝ} (hf : ∀ i, f i ∈ w271546 p dep K 1 γ)
    {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) : aeval f F ∈ w271546 p dep K 1 (d * γ) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have hd : (d : ℝ) = ∑ i ∈ s.support, (s i : ℝ) := by
    rw [← hF (mem_support_iff.1 hs)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [Finsupp.prod, hd, Finset.sum_mul]
  exact w285005 f hf s.support s

end degrees


section w071617
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem w955528 (x : ℕ) : ((p * x : ℕ) : ℝ) * (1 / p) = x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [Nat.cast_mul, mul_comm, ← mul_assoc, one_div_mul_cancel hp0, one_mul]

theorem w327393 (l : Fin 5) : (X (w074208 l 0) : v129527 K w184290) ∈ w271546 p w184290 K 1 (1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := w272397 (p := p) (K := K) (w074208 l 0)
  have w573381 : w357961.w560388.w846893.w269440 p (w074208 l 0) = 1 / p := by
    simp only [w357961.w560388.w846893.w269440, w074208, w184290, Fin.val_zero, zero_add, pow_one]
    rw [div_eq_div_iff (pow_ne_zero 2 hp0) hp0]
    ring
  rwa [w573381] at h

omit [Fact p.Prime] in
theorem w321828 : w199037 p w184290 K (X 0) = X (w074208 0 0) ^ p := by
  rw [w199037, aeval_X]
  simp [w317477, w074208, WittVector.coeff_mk]

theorem w881218 (r : Fin 2 → WittVector p (v129527 K w184290)) {k : ℕ} (hk : 1 ≤ k)
    (v : v973332 (fun _ : Fin 2 => 2)) (e : ℕ) (he : (e : ℝ) * w357961.w560388.w846893.w269440 p v = 1) :
    (r v.1.1).coeff v.1.2 ^ e ∈ w783971 p K 2 k r := by
  have h := w192249 (p := p) (K := K) v e
  rw [he] at h
  rw [w783971, Submodule.mem_map]
  refine ⟨X v ^ e, Submodule.mem_inf.2 ⟨w910113.2 fun a ha => (w423200.1 h a ha).ge,
    w606670.2 fun a ha => (w423200.1 h a ha).trans_le (by exact_mod_cast hk)⟩, ?_⟩
  simp [ev]

theorem w743988 (r : Fin 2 → WittVector p (v129527 K w184290)) {k : ℕ} (hk : 1 ≤ k) (q : Fin 2) :
    (r q).coeff 0 ^ p ∈ w783971 p K 2 k r ∧ (r q).coeff 1 ∈ w783971 p K 2 k r := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  refine ⟨w881218 r hk ⟨(q, 0), by norm_num⟩ p ?_, ?_⟩
  · simp only [w357961.w560388.w846893.w269440, zero_add, pow_one]
    rw [sq, mul_div_assoc', div_self (mul_ne_zero hp0 hp0)]
  · have := w881218 r hk ⟨(q, 1), by norm_num⟩ 1 (by
      simp only [w357961.w560388.w846893.w269440, Nat.cast_one, one_mul]
      exact div_self (pow_ne_zero _ hp0))
    simpa using this


theorem w923646 (hS : w183784) {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ} (hΔ : Δ.IsHomogeneous δ)
    (w254759 : MvPolynomial.eval ![0, 1] Δ ≠ 0) {i j : ℕ} (hij : i + j = p * (T * δ + n + 1)) :
    ∃ a b : v129527 K w184290, X (w074208 0 0) ^ i * X (w074208 2 0) ^ j =
      a * aeval ![X (w074208 0 0), X (w074208 2 0)] Δ ^ (p * T) + b * w199037 p w184290 K (X 0) ^ (n + 1) ∧
      a ∈ w271546 p w184290 K 1 ((n + 1 : ℕ) : ℝ) ∧ b ∈ w271546 p w184290 K 1 ((T * δ : ℕ) : ℝ) := by
  have hp := (Fact.out : p.Prime)
  have h1 : 1 ≤ p * (n + 1) := Nat.mul_pos hp.pos n.succ_pos
  have hle : p * T * δ + (p * (n + 1) - 1) ≤ p * (T * δ + n + 1) :=
    calc p * T * δ + (p * (n + 1) - 1) ≤ p * T * δ + p * (n + 1) := Nat.add_le_add_left (Nat.sub_le _ _) _
      _ = p * (T * δ + n + 1) := by ring
  have hF : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).IsHomogeneous (p * (T * δ + n + 1)) := by
    rw [← hij]
    exact (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)
  obtain ⟨A, B, hAB, hA, hB⟩ := hS K Δ δ (p * T) (p * (n + 1) - 1) (p * (T * δ + n + 1)) hΔ w254759 hle _ hF
  rw [Nat.sub_add_cancel h1] at hAB hB
  have eA : p * (T * δ + n + 1) - p * T * δ = p * (n + 1) := Nat.sub_eq_of_eq_add (by ring)
  have eB : p * (T * δ + n + 1) - p * (n + 1) = p * (T * δ) := Nat.sub_eq_of_eq_add (by ring)
  rw [eA] at hA
  rw [eB] at hB
  have hf : ∀ l, (![X (w074208 0 0), X (w074208 2 0)] : Fin 2 → v129527 K w184290) l ∈ w271546 p w184290 K 1 (1 / p) := by
    intro l
    fin_cases l
    · simpa using w327393 (p := p) (K := K) 0
    · simpa using w327393 (p := p) (K := K) 2
  refine ⟨aeval ![X (w074208 0 0), X (w074208 2 0)] A, aeval ![X (w074208 0 0), X (w074208 2 0)] B, ?_, ?_, ?_⟩
  · have := congrArg (aeval ![X (w074208 0 0), X (w074208 2 0)] : MvPolynomial (Fin 2) K →ₐ[K] v129527 K w184290) hAB
    simp only [map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rw [this, w321828, ← pow_mul]
  · have := w206469 _ hf hA
    rwa [w955528] at this
  · have := w206469 _ hf hB
    rwa [w955528] at this


theorem w814579 (hS : w183784) {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ} (hΔ : Δ.IsHomogeneous δ)
    (w254759 : MvPolynomial.eval ![0, 1] Δ ≠ 0) :
    ∃ a b : v129527 K w184290, (X (w074208 3 0) * X (w074208 0 0) + X (w074208 4 0) * X (w074208 2 0)) ^ (p * (T * δ + n + 1)) =
      a * aeval ![X (w074208 0 0), X (w074208 2 0)] Δ ^ (p * T) + b * w199037 p w184290 K (X 0) ^ (n + 1) ∧
      a ∈ w271546 p w184290 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ w271546 p w184290 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ)) := by
  rw [add_pow]
  refine Finset.sum_induction _ (fun y => ∃ a b : v129527 K w184290,
      y = a * aeval ![X (w074208 0 0), X (w074208 2 0)] Δ ^ (p * T) + b * w199037 p w184290 K (X 0) ^ (n + 1) ∧
      a ∈ w271546 p w184290 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ w271546 p w184290 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ))) ?_ ?_ ?_
  · rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    exact ⟨a + a', b + b', by ring, add_mem ha ha', add_mem hb hb'⟩
  · exact ⟨0, 0, by ring, zero_mem _, zero_mem _⟩
  · intro i hi
    have hi' : i ≤ p * (T * δ + n + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨a, b, hab, ha, hb⟩ := w923646 (p := p) hS hΔ w254759 (Nat.add_sub_of_le hi')
    have hch : (((p * (T * δ + n + 1)).choose i : ℕ) : v129527 K w184290) ∈ w271546 p w184290 K 1 0 := by
      rw [← map_natCast (C : K →+* v129527 K w184290)]
      exact w879107 1 _
    have hc := w294710 (w294710 hch (w539713 (w327393 (p := p) (K := K) 3) i))
      (w539713 (w327393 (p := p) (K := K) 4) (p * (T * δ + n + 1) - i))
    rw [zero_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi', w955528] at hc
    refine ⟨_ * a, _ * b, ?_, w294710 hc ha, w294710 hc hb⟩
    linear_combination ((((p * (T * δ + n + 1)).choose i : ℕ) : v129527 K w184290) * X (w074208 3 0) ^ i *
      X (w074208 4 0) ^ (p * (T * δ + n + 1) - i)) * hab

theorem w815844 (m : K) (L : ℕ) :
    ∑ i ∈ Finset.range L, ((C m : v129527 K w184290) ^ p) ^ i *
      ((X (w074208 3 0) * X (w074208 0 0) + X (w074208 4 0) * X (w074208 2 0)) ^ p) ^ (L - 1 - i) ∈
      w271546 p w184290 K 1 (2 * (L : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hη : (X (w074208 3 0) * X (w074208 0 0) + X (w074208 4 0) * X (w074208 2 0) : v129527 K w184290) ∈
      w271546 p w184290 K 1 (1 / p + 1 / p) :=
    add_mem (w294710 (w327393 3) (w327393 0))
      (w294710 (w327393 4) (w327393 2))
  have h2 : (p : ℝ) * (1 / p + 1 / p) = 2 := by
    rw [mul_add, mul_one_div_cancel hp0]
    norm_num
  refine Submodule.sum_mem _ fun i hi => ?_
  have hm : ((C m : v129527 K w184290) ^ p) ^ i ∈ w271546 p w184290 K 1 0 := by
    rw [← map_pow, ← map_pow]
    exact w879107 1 _
  have h := w294710 hm (w539713 (w539713 hη p) (L - 1 - i))
  rw [h2] at h
  refine w282860 h ?_
  have : ((L - 1 - i : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (by omega)
  linarith

theorem w087964 {R : Type} [CommRing R] {M H P A E₀ E₁ D x w₀ w₁ e g a b : R} (hM : M = H + e * g)
    (hH : H = a * D + b * x) (hP : D * P = A * x + E₀ * w₀ + E₁ * w₁) :
    M * P = x * (a * A + b * P) + w₀ * (a * E₀) + w₁ * (a * E₁) + e * (g * P) := by
  linear_combination P * hM + P * hH + a * hP

end w071617

theorem w250179 : w980542 := by
  intro p hp K hK w344882 r m Δ P A w465394 w926895 δ T n c k hS hm hr1 hΔ w254759 hP hA w076856 w400209 hrel w578897 hk
  have hL := w814579 (p := p) (K := K) hS hΔ w254759 (T := T) (n := n)
  obtain ⟨a, b, hη, ha, hb⟩ := hL
  have hg := w815844 (p := p) m (T * δ + n + 1)
  have h1 : (C m : v129527 K w184290) ^ p - (X (w074208 3 0) * X (w074208 0 0) + X (w074208 4 0) * X (w074208 2 0)) ^ p =
      (r 1).coeff 0 ^ p := by
    rw [hr1, sub_pow_char]
  have h2 := geom_sum₂_mul ((C m : v129527 K w184290) ^ p)
    ((X (w074208 3 0) * X (w074208 0 0) + X (w074208 4 0) * X (w074208 2 0)) ^ p) (T * δ + n + 1)
  have w354342 : (C m : v129527 K w184290) ^ (p * (T * δ + n + 1)) =
      (X (w074208 3 0) * X (w074208 0 0) + X (w074208 4 0) * X (w074208 2 0)) ^ (p * (T * δ + n + 1)) +
      (r 1).coeff 0 ^ p * ∑ i ∈ Finset.range (T * δ + n + 1), ((C m : v129527 K w184290) ^ p) ^ i *
        ((X (w074208 3 0) * X (w074208 0 0) + X (w074208 4 0) * X (w074208 2 0)) ^ p) ^ (T * δ + n + 1 - 1 - i) := by
    rw [pow_mul, pow_mul]
    linear_combination (-1 : v129527 K w184290) * h2 + (∑ i ∈ Finset.range (T * δ + n + 1), ((C m : v129527 K w184290) ^ p) ^ i *
      ((X (w074208 3 0) * X (w074208 0 0) + X (w074208 4 0) * X (w074208 2 0)) ^ p) ^ (T * δ + n + 1 - 1 - i)) * h1
  have w759487 := w087964 w354342 hη hrel
  have hk' : 2 * ((T * δ : ℕ) : ℝ) + 3 * n + 2 + c ≤ k := by
    have := hk
    rw [mul_assoc] at this
    exact_mod_cast this
  have hLr : ((T * δ + n + 1 : ℕ) : ℝ) = ((T * δ : ℕ) : ℝ) + n + 1 := by push_cast; ring
  have w271105 : ((n + 1 : ℕ) : ℝ) = n + 1 := by push_cast; ring
  have ht : (0 : ℝ) ≤ ((T * δ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  obtain ⟨hw0, hw1⟩ := w743988 r w578897 0
  have he := (w743988 r w578897 1).1
  have hmem : (C m : v129527 K w184290) ^ (p * (T * δ + n + 1)) * P ∈
      (Submodule.span K {w199037 p w184290 K (X 0) ^ (n + 1)} ⊔ w783971 p K 2 k r) * w271546 p w184290 K 1 k := by
    rw [w759487]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)) ?_
      refine add_mem (w282860 (w294710 ha hA) ?_) (w282860 (w294710 hb hP) ?_) <;> linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0) (w282860 (w294710 ha w076856) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1) (w282860 (w294710 ha w400209) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right he) (w282860 (w294710 hg hP) (by linarith))
  have hu : (m ^ (p * (T * δ + n + 1)))⁻¹ • ((C m : v129527 K w184290) ^ (p * (T * δ + n + 1)) * P) = P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one, one_mul]
  rw [← hu]
  exact Submodule.smul_mem _ _ hmem

end w439130.D
