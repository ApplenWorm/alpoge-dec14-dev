import P.M09754

namespace w439130.w824234

namespace w506876

open MvPolynomial

theorem w899999 {σ : Type} (p : MvPolynomial σ ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ q : MvPolynomial σ ℤ, map (algebraMap ℤ ℚ) q = (d : MvPolynomial σ ℚ) * p := by
  refine MvPolynomial.induction_on' p (fun s a => ?_) (fun p q hp hq => ?_)
  · refine ⟨a.den, a.den_pos, monomial s a.num, ?_⟩
    rw [map_monomial, ← map_natCast (C : ℚ →+* MvPolynomial σ ℚ), C_mul_monomial, Rat.den_mul_eq_num]
    simp
  · obtain ⟨d₁, h₁, q₁, e₁⟩ := hp
    obtain ⟨d₂, h₂, q₂, e₂⟩ := hq
    refine ⟨d₁ * d₂, Nat.mul_pos h₁ h₂, (d₂ : MvPolynomial σ ℤ) * q₁ + (d₁ : MvPolynomial σ ℤ) * q₂, ?_⟩
    rw [map_add, map_mul, map_mul, map_natCast, map_natCast, e₁, e₂]
    push_cast
    ring

theorem w243847 {σ : Type} {m : ℕ} (c : Fin m → MvPolynomial σ ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ q : Fin m → MvPolynomial σ ℤ,
      ∀ i, map (algebraMap ℤ ℚ) (q i) = (d : MvPolynomial σ ℚ) * c i := by
  choose d hd q hq using fun i => w899999 (c i)
  refine ⟨∏ i, d i, Finset.prod_pos fun i _ => hd i,
    fun i => ((∏ j ∈ Finset.univ.erase i, d j : ℕ) : MvPolynomial σ ℤ) * q i, fun i => ?_⟩
  rw [map_mul, map_natCast, hq, ← mul_assoc, ← Nat.cast_mul,
    Finset.prod_erase_mul _ _ (Finset.mem_univ i)]

theorem w199731 {m : ℕ} (F : Fin m → MvPolynomial ℕ ℤ) (h : ∀ z : ℕ → ℂ, ∃ i, aeval z (F i) ≠ 0) :
    ∃ d : ℕ, 0 < d ∧ ∃ g : Fin m → MvPolynomial ℕ ℤ, ∑ i, g i * F i = d := by
  obtain ⟨N, hN⟩ : ∃ N, ∀ i, ∀ v ∈ (F i).vars, v < N :=
    ⟨(Finset.univ.sup fun i => (F i).vars).sup id + 1, fun i v w573381 => Nat.lt_succ_of_le
      (Finset.le_sup (f := id) (Finset.mem_sup.2 ⟨i, Finset.mem_univ _, w573381⟩))⟩
  have hF : ∀ i, ∃ q : MvPolynomial (Fin N) ℤ, rename Fin.val q = F i := fun i =>
    exists_rename_eq_of_vars_subset_range _ _ Fin.val_injective fun v w573381 => ⟨⟨v, hN i v w573381⟩, rfl⟩
  choose F' hF' using hF
  have h1 : (1 : MvPolynomial (Fin N) ℚ) ∈
      Ideal.span (Set.range fun i => map (algebraMap ℤ ℚ) (F' i)) := by
    by_contra w713276
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ ((Ideal.ne_top_iff_one _).2 w713276)
    let _ : Field (MvPolynomial (Fin N) ℚ ⧸ M) := Ideal.Quotient.field M
    have : Algebra.IsIntegral ℚ (MvPolynomial (Fin N) ℚ ⧸ M) :=
      ⟨fun x => comp_C_integral_of_surjective_of_isJacobsonRing (Ideal.Quotient.mk M)
        Ideal.Quotient.mk_surjective x⟩
    let φ := IsAlgClosed.lift (R := ℚ) (S := MvPolynomial (Fin N) ℚ ⧸ M) (M := ℂ)
    let w : Fin N → ℂ := fun j => φ (Ideal.Quotient.mk M (X j))
    have hw : ∀ p, aeval w p = φ (Ideal.Quotient.mk M p) := by
      intro p
      have e : φ.comp (Ideal.Quotient.mkₐ ℚ M) = aeval w := MvPolynomial.algHom_ext fun j => by
        simp [w]
      rw [← e]
      rfl
    obtain ⟨i, hi⟩ := h fun n => if hn : n < N then w ⟨n, hn⟩ else 0
    apply hi
    rw [← hF' i, aeval_rename]
    have hzw : ((fun n => if hn : n < N then w ⟨n, hn⟩ else 0) ∘ Fin.val) = w :=
      funext fun j => by simp [j.isLt]
    rw [hzw, ← aeval_map_algebraMap ℚ w (F' i), hw,
      Ideal.Quotient.eq_zero_iff_mem.2 (hle (Ideal.subset_span ⟨i, rfl⟩)), map_zero]
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 h1
  obtain ⟨d, hd, q, hq⟩ := w243847 c
  refine ⟨d, hd, fun i => rename Fin.val (q i), ?_⟩
  have hsum : ∑ i, q i * F' i = d := by
    apply MvPolynomial.map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
    simp only [map_sum, map_mul, hq, map_natCast, mul_assoc, ← Finset.mul_sum]
    simp only [smul_eq_mul] at hc
    rw [hc, mul_one]
  simp_rw [← hF', ← map_mul, ← map_sum, hsum, map_natCast]

end w506876

end w439130.w824234
