import P.M07462

section

namespace w403962.w494645

open w357961 w357961.w560388.w846893

private theorem w810217 {p : ℕ} {ι : Type} {dep : ι → ℕ} (w : v973332 dep) (e : ℕ) :
    v957260 p (1 : ι → ℝ) (Finsupp.single w e) = e * w269440 p w := by
  simp [v957260, Finsupp.weight_apply, Finsupp.sum_single_index]

private theorem w893224 {p : ℕ} {K : Type} [Field K] {ι S : Type} [CommRing S]
    [Algebra K S] {dep : ι → ℕ} (z : ι → WittVector p S) (w : v973332 dep) (e : ℕ) (a : v174850 dep) :
    ev K dep z (MvPolynomial.monomial (Finsupp.single w e + a) 1) =
      (z w.1.1).coeff w.1.2 ^ e * ev K dep z (MvPolynomial.monomial a 1) := by
  rw [MvPolynomial.monomial_single_add, map_mul, map_pow]
  simp [ev]

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ} {η S : Type} [CommRing S]
  [Algebra K S]

private theorem w258834 (x : η → WittVector p S) {v u : S} {c : ℕ}
    (hvu : v * u = 1) (w573381 : v ∈ w714333 p K n x (c * (p / p ^ n))) (a : v174850 fun _ : Option η => n)
    (N : ℕ) (hN : v957260 p 1 a ≤ N * (p / p ^ n)) :
    v ^ N * ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
        (MvPolynomial.monomial a 1) ∈ w714333 p K n x (c * N * (p / p ^ n) + v957260 p 1 a) := by
  have hq : (0 : ℝ) < p / p ^ n := by have := (Fact.out : p.Prime).pos; positivity
  induction a using Finsupp.induction generalizing N with
  | zero =>
    have h := w115614 w573381 N
    rw [show (N : ℝ) * (c * (p / p ^ n)) = c * N * (p / p ^ n) by ring] at h
    simpa [v957260] using h
  | single_add w e a _ he ih =>
    rw [w893224]
    rw [w763942, w810217] at hN ⊢
    have ha : 0 ≤ v957260 p 1 a := w073840 (fun _ => zero_le_one) a
    obtain ⟨⟨_ | l, j⟩, hj⟩ := w
    · obtain rfl | hj0 := j.eq_zero_or_pos
      swap
      · simp [WittVector.teichmuller_coeff_pos (p := p) u j hj0, zero_pow he]
      have w672845 : w269440 (dep := fun _ : Option η => n) p ⟨(none, 0), hj⟩ = p / p ^ n := by simp [w269440]
      rw [w672845] at hN ⊢
      have heN : (e : ℝ) * (p / p ^ n) ≤ N * (p / p ^ n) := by linarith
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le (by exact_mod_cast le_of_mul_le_mul_right heN hq)
      simp only [Option.elim_none, WittVector.teichmuller_coeff_zero]
      rw [pow_add, mul_mul_mul_comm, ← mul_pow, hvu, one_pow, one_mul]
      refine w251555 p K n x ?_ (ih N (by push_cast at hN; linarith))
      have : 0 ≤ (c : ℝ) * e * (p / p ^ n) + e * (p / p ^ n) := by positivity
      push_cast
      linarith
    · have w672845 : w269440 (dep := fun _ : η => n) p ⟨(l, j), hj⟩ =
          w269440 (dep := fun _ : Option η => n) p ⟨(some l, j), hj⟩ := rfl
      have := w267481 (dep := fun _ : η => n) (p := p) ⟨(l, j), hj⟩
      have hx := w115614 (w890910 K x (⟨(l, j), hj⟩ : v973332 fun _ : η => n)) e
      rw [mul_left_comm]
      convert w346921 hx (ih N (by nlinarith)) using 2
      · rw [w672845]
        ring
      · rfl

variable (p K n) in
theorem w628448 (x : η → WittVector p S) (u : S) (a : v174850 fun _ : Option η => n) :
    ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
        (MvPolynomial.monomial a 1) = 0 ∨
      ∃ (m : ℕ) (b : v174850 fun _ : η => n),
        ev K _ (fun o : Option η => o.elim (WittVector.teichmuller p u) x)
            (MvPolynomial.monomial a 1) = u ^ m * ev K _ x (MvPolynomial.monomial b 1) ∧
        v957260 p 1 a = m * ((p : ℝ) / p ^ n) + v957260 p 1 b := by
  induction a using Finsupp.induction with
  | zero => exact Or.inr ⟨0, 0, by simp, by simp [v957260]⟩
  | single_add w e a _ he ih =>
    rw [w893224, w763942, w810217]
    rcases ih with h | ⟨m, b, h, hd⟩
    · exact Or.inl (by rw [h, mul_zero])
    obtain ⟨⟨_ | l, j⟩, hj⟩ := w
    · obtain rfl | hpos := j.eq_zero_or_pos
      · refine Or.inr ⟨e + m, b, ?_, ?_⟩
        · simp only [Option.elim_none, WittVector.teichmuller_coeff_zero]
          rw [h]
          ring
        · have w672845 : w269440 (dep := fun _ : Option η => n) p ⟨(none, 0), hj⟩ = p / p ^ n := by
            simp [w269440]
          rw [w672845, hd]
          push_cast
          ring
      · left
        simp [WittVector.teichmuller_coeff_pos (p := p) u j hpos, zero_pow he]
    · have hj' : j < n := hj
      let w : v973332 fun _ : η => n := ⟨(l, j), hj'⟩
      refine Or.inr ⟨m, Finsupp.single w e + b, ?_, ?_⟩
      · calc _ = (x l).coeff j ^ e * (u ^ m * ev K _ x (MvPolynomial.monomial b 1)) :=
              congrArg (fun t => (x l).coeff j ^ e * t) h
          _ = u ^ m * ((x l).coeff j ^ e * ev K _ x (MvPolynomial.monomial b 1)) := by ring
          _ = _ := congrArg (fun t => u ^ m * t) (w893224 x w e b).symm
      · rw [w763942, w810217, hd]
        have w672845 : w269440 p w = w269440 (dep := fun _ : Option η => n) p ⟨(some l, j), hj⟩ := rfl
        rw [w672845]
        ring

theorem w135057 : w823928 := by
  intro p _ K _ _ n η S _ _ x v u c k hn hvu w573381 y hy
  obtain ⟨Q, hQ, rfl⟩ := Submodule.mem_map.1 hy
  have w961853 : v ∈ w714333 p K n x (c * (p / p ^ n)) := by simpa [mul_div_assoc] using w573381 0 hn
  have hk : ((k * p ^ (n - 1) : ℕ) : ℝ) * (p / p ^ n) = k := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hn
    have := (Fact.out : p.Prime).pos
    rw [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, pow_succ]
    field_simp
  rw [AlgHom.toLinearMap_apply, ← Q.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
  refine Submodule.sum_mem _ fun a ha => ?_
  have w795580 : v957260 p 1 a ≤ k := w606670.1 hQ a ha
  rw [show MvPolynomial.monomial a (Q.coeff a) = Q.coeff a • MvPolynomial.monomial a 1 by
    rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one], map_smul, mul_smul_comm]
  refine Submodule.smul_mem _ _ (w251555 p K n x ?_ (w258834 x hvu w961853 a
    (k * p ^ (n - 1)) (by rwa [hk])))
  rw [mul_assoc, hk]
  push_cast
  linarith

end w403962.w494645
