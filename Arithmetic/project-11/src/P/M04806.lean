import P.M00775
import P.M29515

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

private theorem w725456 (r n : ℕ) : Fintype.card (v973332 (w158898 r n)) = r * n := by
  let e : v973332 (w158898 r n) ≃ Fin r × Fin n :=
    { toFun := fun v => (v.1.1, ⟨v.1.2, v.2⟩)
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private theorem w743196 (p : ℕ) [Fact p.Prime] {r m : ℕ} (a : v174850 (w158898 r (m + 1))) :
    (weight (fun v : v973332 (w158898 r (m + 1)) => p ^ v.1.2) a : ℝ) = v957260 p 1 a * (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [v957260, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_mul, smul_eq_mul,
    nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, w269440, Pi.one_apply, one_mul, w158898]
  refine Finset.sum_congr rfl fun v _ => ?_
  field_simp
  ring

theorem w025775 : w906296 := by
  intro w095070 w007366 low p _ K _ _ _ r m N Q γ hN hp hQ hγ w054075
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have w036682 : (r * m).factorial * (N + 1) ^ (r * m) ≤ p := by
    refine le_of_lt (lt_of_le_of_lt ?_ hp)
    unfold w858573
    have h1 : 1 ≤ (r * (m + 1) + 2) * N := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc (r * m).factorial * (N + 1) ^ (r * m) = 1 * ((r * m).factorial * (N + 1) ^ (r * m)) := (one_mul _).symm
      _ ≤ (r * (m + 1) + 2) * N * ((r * m).factorial * (N + 1) ^ (r * m)) := Nat.mul_le_mul_right _ h1
      _ = _ := by ring
  have w227398 : Q ∈ w271546 p _ K 1 (N : ℕ) := w606670.2 fun a ha => (w423200.1 hγ a ha).le.trans w054075
  obtain ⟨ρ, R, hρ, w221876, hRs, w806785, w551013⟩ :=
    w095070 p K r m Q N 1 (N + 1) hQ w227398 Nat.one_pos hN (by rw [mul_one]) w036682
  set w : v973332 (w158898 r (m + 1)) → ℕ := fun v => p ^ v.1.2 with hw
  set c : ℕ := N * (r * m).factorial * (N + 1) ^ (r * m) * p ^ m with hc
  have w675626 : w548576 w R (c * ρ) := by
    intro a ha
    have h1 := w606670.1 w551013 a ha
    have h2 := w743196 p a
    have h3 : (weight w a : ℝ) ≤ ((c * ρ : ℕ) : ℝ) := by
      rw [h2, hc]
      push_cast at h1 ⊢
      nlinarith
    exact_mod_cast h3
  obtain ⟨G, w736210, w391614, w852667, w089497⟩ := w007366 p (v973332 (w158898 r (m + 1))) K w _ _ R ρ c hρ w221876 hRs w806785 w675626
  have w944467 : ∀ a ∈ G.support, v957260 p 1 a ≤ w858573 r m N := by
    intro a ha
    have h1 : (weight w a : ℝ) ≤ (((Fintype.card (v973332 (w158898 r (m + 1))) + 2) * c : ℕ) : ℝ) :=
      Nat.cast_le.2 (w089497 a ha)
    rw [w743196 p a, w725456, hc] at h1
    unfold w858573
    push_cast at h1 ⊢
    have h2 : v957260 p 1 a * (p : ℝ) ^ m ≤
        ((r * (m + 1) + 2) * N * (r * m).factorial * (N + 1) ^ (r * m)) * (p : ℝ) ^ m := by
      linarith
    exact le_of_mul_le_mul_right h2 hp0
  obtain ⟨a₀, ha₀⟩ := MvPolynomial.support_nonempty.2 w736210
  set G' := w846084.comp p _ K (v957260 p 1 a₀) G with hG'
  have hcoeff : ∀ a, G'.coeff a = if v957260 p 1 a = v957260 p 1 a₀ then G.coeff a else 0 := fun a => by
    rw [hG', w846084.comp, coeff_weightedHomogeneousComponent]
    rfl
  have w369139 : G' ≠ 0 := by
    intro h
    have h1 : G'.coeff a₀ = G.coeff a₀ := by simp [hcoeff]
    rw [h] at h1
    exact MvPolynomial.mem_support_iff.1 ha₀ (by simpa using h1.symm)
  have w141829 : G' ∈ w548977 p _ K 1 (v957260 p 1 a₀) := by
    refine w423200.2 fun a ha => ?_
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    by_contra h
    exact this (by simp [h])
  have hsupp : G'.support ⊆ G.support := fun a ha => by
    have := MvPolynomial.mem_support_iff.1 ha
    rw [hcoeff] at this
    split_ifs at this
    · exact MvPolynomial.mem_support_iff.2 this
    · exact absurd rfl this
  have w327009 : G' ∈ supported K {v : v973332 (w158898 r (m + 1)) | v.1.2 = 0} := by
    rw [MvPolynomial.mem_supported] at w391614 ⊢
    intro v w573381
    obtain ⟨d, hd, w624778⟩ := (mem_vars_iff_mem_support v).1 w573381
    exact w391614 ((mem_vars_iff_mem_support v).2 ⟨d, hsupp hd, w624778⟩)
  have w368741 : G' ∈ w652669 p ((2 * (r * m) + 1) * (1 : ℕ)) Q := by
    have h := w846084.w495690 (δ := v957260 p 1 a₀) hγ w852667 1
    rw [mul_one] at h
    refine (Submodule.span_le (p := (w652669 p _ Q).restrictScalars K)).2 ?_ h
    rintro _ ⟨I, hI, A, -, rfl⟩
    exact Ideal.mul_mem_right _ _ (w846084.w588131 hI Q)
  obtain ⟨I, h, δ, hI, hh, hhom, hδ, w640775⟩ := low p K r m G' (v957260 p 1 a₀) w369139 w327009 w141829
  refine ⟨h, δ, hh, hhom, ?_, ?_⟩
  · exact_mod_cast hδ.trans (w944467 a₀ ha₀)
  · rw [w640775]
    refine w846084.w531450 ?_ Q (w846084.w850731 w368741 I)
    push_cast
    linarith

end w439130.w846084
