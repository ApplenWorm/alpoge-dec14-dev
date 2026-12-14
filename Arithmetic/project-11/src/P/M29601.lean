import P.M31156
import P.M98036

noncomputable section
namespace w403962.w897473
open MvPolynomial w357961.w560388.w846893

section degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι : Type} {dep : ι → ℕ}

private theorem w282860 {ω : ι → ℝ} {x y : ℝ} {Q : v129527 K dep} (h : Q ∈ w271546 p dep K ω x)
    (hxy : x ≤ y) : Q ∈ w271546 p dep K ω y :=
  w606670.2 fun a ha => (w606670.1 h a ha).trans hxy

private theorem w879107 (ω : ι → ℝ) (c : K) : (C c : v129527 K dep) ∈ w271546 p dep K ω 0 := by
  classical
  refine w606670.2 fun a ha => ?_
  rw [mem_support_iff, coeff_C] at ha
  split_ifs at ha with h
  · simp [← h, v957260]
  · exact absurd rfl ha

private theorem w192249 (v : v973332 dep) (e : ℕ) :
    (X v ^ e : v129527 K dep) ∈ w548977 p dep K 1 (e * w269440 p v) := by
  refine w423200.2 fun a ha => ?_
  rw [X_pow_eq_monomial] at ha
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), v957260,
    Finsupp.weight_single, nsmul_eq_mul, Pi.one_apply, one_mul]

private theorem w206469 {σ : Type} (f : σ → v129527 K dep) {γ : ℝ}
    (hf : ∀ i, f i ∈ w271546 p dep K 1 γ) {F : MvPolynomial σ K} {d : ℕ} (hF : F.IsHomogeneous d) :
    aeval f F ∈ w271546 p dep K 1 (d * γ) := by
  classical
  rw [F.as_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => ?_
  rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  refine Submodule.smul_mem _ _ ?_
  have hd : (d : ℝ) = ∑ i ∈ s.support, (s i : ℝ) := by
    rw [← hF (mem_support_iff.1 hs)]
    simp [Finsupp.weight_apply, Finsupp.sum]
  rw [Finsupp.prod, hd, Finset.sum_mul]
  induction s.support using Finset.induction_on with
  | empty => simpa using w879107 (p := p) (dep := dep) 1 (1 : K)
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact w294710 (w539713 (hf i) _) ih

end degrees

section w515110
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem w444795 (l : Fin 5) :
    (X (w076321 l 0) : v129527 K w501759) ∈ w271546 p w501759 K 1 (1 / p) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h := w192249 (p := p) (K := K) (w076321 l 0) 1
  refine w606670.2 fun a ha => (w423200.1 (by simpa using h) a ha).le.trans_eq ?_
  simp only [w269440, w076321, w501759, Fin.val_zero, zero_add, pow_one]
  field_simp

private theorem w955528 (x : ℕ) : ((p * x : ℕ) : ℝ) * (1 / p) = x := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  field_simp

omit [Fact p.Prime] in
private theorem w805154 :
    w199037 p w501759 K (X 0) = X (w076321 0 0) ^ p := by
  simp [w199037, w317477, w076321, WittVector.coeff_mk]

private theorem w921894 (r : Fin 2 → WittVector p (v129527 K w501759)) {k : ℕ} (hk : 1 ≤ k)
    (q : Fin 2) :
    (r q).coeff 0 ^ p ∈ w439130.w783971 p K 2 k r ∧ (r q).coeff 1 ∈ w439130.w783971 p K 2 k r :=
        by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have key : ∀ (v : v973332 (fun _ : Fin 2 => 2)) (e : ℕ), (e : ℝ) * w269440 p v = 1 →
      (r v.1.1).coeff v.1.2 ^ e ∈ w439130.w783971 p K 2 k r := by
    intro v e he
    have h := w192249 (p := p) (K := K) v e
    rw [he] at h
    rw [w439130.w783971, Submodule.mem_map]
    refine ⟨X v ^ e, Submodule.mem_inf.2 ⟨w910113.2 fun a ha => (w423200.1 h a ha).ge,
      w606670.2 fun a ha => (w423200.1 h a ha).trans_le (by exact_mod_cast hk)⟩, ?_⟩
    simp [ev]
  refine ⟨key ⟨(q, 0), by norm_num⟩ p ?_, ?_⟩
  · simp only [w269440, zero_add, pow_one]
    field_simp
  · simpa using key ⟨(q, 1), by norm_num⟩ 1 (by simp [w269440, hp0])

private theorem w567383 {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (w254759 : eval ![0, 1] Δ ≠ 0) {i j : ℕ}
    (hij : i + j = p * (T * δ + n + 1)) :
    ∃ a b : v129527 K w501759, X (w076321 0 0) ^ i * X (w076321 2 0) ^ j =
      a * aeval ![X (w076321 0 0), X (w076321 2 0)] Δ ^ (p * T) +
        b * w199037 p w501759 K (X 0) ^ (n + 1) ∧
      a ∈ w271546 p w501759 K 1 ((n + 1 : ℕ) : ℝ) ∧ b ∈ w271546 p w501759 K 1 ((T * δ : ℕ) : ℝ) := by
  have h1 : 1 ≤ p * (n + 1) := Nat.mul_pos (Fact.out : p.Prime).pos n.succ_pos
  have hF : (X 0 ^ i * X 1 ^ j : MvPolynomial (Fin 2) K).IsHomogeneous (p * (T * δ + n + 1)) :=
    hij ▸ (isHomogeneous_X_pow 0 i).mul (isHomogeneous_X_pow 1 j)
  obtain ⟨A, B, hAB, hA, hB⟩ := w403962.w396353 (T := p * T)
    (n := p * (n + 1) - 1) hΔ w254759 ((Nat.add_le_add_left (Nat.sub_le _ 1) _).trans_eq (by ring)) hF
  rw [Nat.sub_add_cancel h1] at hAB hB
  have eA : p * (T * δ + n + 1) - p * T * δ = p * (n + 1) := Nat.sub_eq_of_eq_add (by ring)
  have eB : p * (T * δ + n + 1) - p * (n + 1) = p * (T * δ) := Nat.sub_eq_of_eq_add (by ring)
  rw [eA] at hA
  rw [eB] at hB
  have hf : ∀ l, (![X (w076321 0 0), X (w076321 2 0)] : Fin 2 → v129527 K w501759) l ∈
      w271546 p w501759 K 1 (1 / p) := by
    intro l
    fin_cases l <;> exact w444795 _
  refine ⟨aeval ![X (w076321 0 0), X (w076321 2 0)] A,
    aeval ![X (w076321 0 0), X (w076321 2 0)] B, ?_, ?_, ?_⟩
  · have := congrArg (aeval ![X (w076321 0 0), X (w076321 2 0)] :
      MvPolynomial (Fin 2) K →ₐ[K] v129527 K w501759) hAB
    simp only [map_mul, map_pow, map_add, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one] at this
    rw [this, w805154, ← pow_mul]
  · exact w955528 (p := p) (n + 1) ▸ w206469 _ hf hA
  · exact w955528 (p := p) (T * δ) ▸ w206469 _ hf hB

private theorem w686830 {Δ : MvPolynomial (Fin 2) K} {δ T n : ℕ}
    (hΔ : Δ.IsHomogeneous δ) (w254759 : eval ![0, 1] Δ ≠ 0) :
    ∃ a b : v129527 K w501759, (X (w076321 3 0) * X (w076321 0 0) +
        X (w076321 4 0) * X (w076321 2 0)) ^ (p * (T * δ + n + 1)) =
      a * aeval ![X (w076321 0 0), X (w076321 2 0)] Δ ^ (p * T) +
        b * w199037 p w501759 K (X 0) ^ (n + 1) ∧
      a ∈ w271546 p w501759 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ w271546 p w501759 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ)) := by
  rw [add_pow]
  refine Finset.sum_induction _ (fun y => ∃ a b : v129527 K w501759,
      y = a * aeval ![X (w076321 0 0), X (w076321 2 0)] Δ ^ (p * T) +
        b * w199037 p w501759 K (X 0) ^ (n + 1) ∧
      a ∈ w271546 p w501759 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) ∧
      b ∈ w271546 p w501759 K 1 (((T * δ + n + 1 : ℕ) : ℝ) + ((T * δ : ℕ) : ℝ))) ?_ ?_ ?_
  · rintro _ _ ⟨a, b, rfl, ha, hb⟩ ⟨a', b', rfl, ha', hb'⟩
    exact ⟨a + a', b + b', by ring, add_mem ha ha', add_mem hb hb'⟩
  · exact ⟨0, 0, by ring, zero_mem _, zero_mem _⟩
  · intro i hi
    have hi' : i ≤ p * (T * δ + n + 1) := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    obtain ⟨a, b, hab, ha, hb⟩ := w567383 (p := p) hΔ w254759 (Nat.add_sub_of_le hi')
    have hch : (((p * (T * δ + n + 1)).choose i : ℕ) : v129527 K w501759) ∈ w271546 p w501759 K 1 0 := by
      rw [← map_natCast (C : K →+* v129527 K w501759)]
      exact w879107 1 _
    have hc := w294710 (w294710 hch (w539713 (w444795 (p := p) (K := K) 3) i))
      (w539713 (w444795 (p := p) (K := K) 4) (p * (T * δ + n + 1) - i))
    rw [zero_add, ← add_mul, ← Nat.cast_add, Nat.add_sub_of_le hi', w955528] at hc
    refine ⟨_ * a, _ * b, ?_, w294710 hc ha, w294710 hc hb⟩
    linear_combination ((((p * (T * δ + n + 1)).choose i : ℕ) : v129527 K w501759) *
      X (w076321 3 0) ^ i * X (w076321 4 0) ^ (p * (T * δ + n + 1) - i)) * hab

private theorem w260279 (m : K) (L : ℕ) :
    ∑ i ∈ Finset.range L, ((C m : v129527 K w501759) ^ p) ^ i *
      ((X (w076321 3 0) * X (w076321 0 0) +
        X (w076321 4 0) * X (w076321 2 0)) ^ p) ^ (L - 1 - i) ∈
      w271546 p w501759 K 1 (2 * (L : ℝ)) := by
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hη : (X (w076321 3 0) * X (w076321 0 0) +
      X (w076321 4 0) * X (w076321 2 0) : v129527 K w501759) ∈
      w271546 p w501759 K 1 (1 / p + 1 / p) :=
    add_mem (w294710 (w444795 3) (w444795 0))
      (w294710 (w444795 4) (w444795 2))
  refine Submodule.sum_mem _ fun i hi => ?_
  have hm : ((C m : v129527 K w501759) ^ p) ^ i ∈ w271546 p w501759 K 1 0 := by
    rw [← map_pow, ← map_pow]
    exact w879107 1 _
  refine w282860 (w294710 hm (w539713 (w539713 hη p) (L - 1 - i))) ?_
  have : ((L - 1 - i : ℕ) : ℝ) ≤ L := Nat.cast_le.2 (by omega)
  have h2 : (p : ℝ) * (1 / p + 1 / p) = 2 := by field_simp; ring
  rw [h2]
  linarith

end w515110

theorem w253607 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [CharP K p]
    {r : Fin 2 → WittVector p (v129527 K w501759)} {m : K} {Δ : MvPolynomial (Fin 2) K}
    {P A w465394 w926895 : v129527 K w501759} {δ T n c k : ℕ} (hm : m ≠ 0)
    (hr : (r 1).coeff 0 = MvPolynomial.C m - (MvPolynomial.X (w076321 3 0) *
      MvPolynomial.X (w076321 0 0) + MvPolynomial.X (w076321 4 0) *
        MvPolynomial.X (w076321 2 0)))
    (hΔ : Δ.IsHomogeneous δ) (w254759 : MvPolynomial.eval ![0, 1] Δ ≠ 0)
    (hP : P ∈ w271546 p w501759 K 1 n) (hA : A ∈ w271546 p w501759 K 1 c)
    (w076856 : w465394 ∈ w271546 p w501759 K 1 c) (w400209 : w926895 ∈ w271546 p w501759 K 1 c)
    (heq : MvPolynomial.aeval ![MvPolynomial.X (w076321 0 0),
        MvPolynomial.X (w076321 2 0)] Δ ^ (p * T) * P =
      A * w199037 p w501759 K (MvPolynomial.X 0) ^ (n + 1) + w465394 * (r 0).coeff 0 ^ p +
        w926895 * (r 0).coeff 1)
    (hk : 1 ≤ k) (w999132 : 2 * T * δ + 3 * n + 2 + c ≤ k) :
    P ∈ (Submodule.span K {w199037 p w501759 K (MvPolynomial.X 0) ^ (n + 1)} ⊔ w439130.w783971 p K 2
        k r) *
      w271546 p w501759 K 1 k := by
  obtain ⟨a, b, hη, ha, hb⟩ := w686830 (p := p) (K := K) (T := T) (n := n) hΔ w254759
  have hg := w260279 (p := p) m (T * δ + n + 1)
  set η : v129527 K w501759 := X (w076321 3 0) * X (w076321 0 0) +
    X (w076321 4 0) * X (w076321 2 0)
  set g := ∑ i ∈ Finset.range (T * δ + n + 1), ((C m : v129527 K w501759) ^ p) ^ i *
    (η ^ p) ^ (T * δ + n + 1 - 1 - i)
  have w354342 : (C m : v129527 K w501759) ^ (p * (T * δ + n + 1)) =
      η ^ (p * (T * δ + n + 1)) + (r 1).coeff 0 ^ p * g := by
    rw [pow_mul, pow_mul, hr, sub_pow_char]
    linear_combination -geom_sum₂_mul ((C m : v129527 K w501759) ^ p) (η ^ p) (T * δ + n + 1)
  have w759487 : (C m : v129527 K w501759) ^ (p * (T * δ + n + 1)) * P =
      w199037 p w501759 K (X 0) ^ (n + 1) * (a * A + b * P) + (r 0).coeff 0 ^ p * (a * w465394) +
        (r 0).coeff 1 * (a * w926895) + (r 1).coeff 0 ^ p * (g * P) := by
    linear_combination P * w354342 + P * hη + a * heq
  have hk' : 2 * ((T * δ : ℕ) : ℝ) + 3 * n + 2 + c ≤ k := by
    rw [mul_assoc] at w999132
    exact_mod_cast w999132
  have : (0 : ℝ) ≤ ((T * δ : ℕ) : ℝ) := Nat.cast_nonneg _
  push_cast at ha hb hg hk' this
  obtain ⟨hw0, hw1⟩ := w921894 r hk 0
  have hmem : (C m : v129527 K w501759) ^ (p * (T * δ + n + 1)) * P ∈
      (Submodule.span K {w199037 p w501759 K (X 0) ^ (n + 1)} ⊔ w439130.w783971 p K 2 k r) *
        w271546 p w501759 K 1 k := by
    rw [w759487]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_
    · refine Submodule.mul_mem_mul (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))
        (add_mem (w282860 (w294710 ha hA) ?_) (w282860 (w294710 hb hP) ?_)) <;>
      linarith
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw0)
        (w282860 (w294710 ha w076856) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right hw1)
        (w282860 (w294710 ha w400209) (by linarith))
    · exact Submodule.mul_mem_mul (Submodule.mem_sup_right (w921894 r hk 1).1)
        (w282860 (w294710 hg hP) (by linarith))
  have hu : (m ^ (p * (T * δ + n + 1)))⁻¹ • ((C m : v129527 K w501759) ^ (p * (T * δ + n + 1)) * P) =
      P := by
    rw [← C_mul', ← mul_assoc, ← map_pow, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hm), map_one,
      one_mul]
  exact hu ▸ Submodule.smul_mem _ _ hmem

end w403962.w897473
