import P.M12584

namespace w974679

open w313156 MvPolynomial NumberField Height Module Function Set

variable {α τ F : Type} [Field F] [CharZero F] {a : ℕ}

private theorem w495874 (H : MvPolynomial (α ⊕ τ) ℤ) (β : α →₀ ℕ) (γ : τ →₀ ℕ) :
    ((v288850 (X : α → MvPolynomial α ℤ) H).coeff γ).coeff β = H.coeff (β.sumElim γ) := by
  classical
  induction H using MvPolynomial.induction_on' with
  | add p q hp hq => simp [← hp, ← hq, v288850]
  | monomial m c =>
    obtain ⟨β', γ', rfl⟩ : ∃ (β' : α →₀ ℕ) (γ' : τ →₀ ℕ), m = β'.sumElim γ' :=
      ⟨_, _, (Finsupp.comapDomain_sumElim_comapDomain m).symm⟩
    have e : v288850 (X : α → MvPolynomial α ℤ) (monomial (β'.sumElim γ') c) = monomial γ' (monomial β' c) := by
      rw [v288850, aeval_monomial, Finsupp.prod_sumElim, monomial_eq, monomial_eq, map_mul, map_finsuppProd, mul_assoc]
      simp [comp_def]
    have i : β'.sumElim γ' = β.sumElim γ ↔ β' = β ∧ γ' = γ := by simp [Finsupp.ext_iff]
    simp only [e, coeff_monomial, i]
    by_cases hγ : γ' = γ <;> simp [hγ, coeff_monomial]

omit [CharZero F] in
private theorem w093066 (z : α → F) (H : MvPolynomial (α ⊕ τ) ℤ) (γ : τ →₀ ℕ) :
    (v288850 z H).coeff γ = aeval z ((v288850 (X : α → MvPolynomial α ℤ) H).coeff γ) := by
  have e : v288850 z H =
      map (aeval z : MvPolynomial α ℤ →ₐ[ℤ] F).toRingHom (v288850 (X : α → MvPolynomial α ℤ) H) := by
    induction H using MvPolynomial.induction_on with
    | C c => simp [v288850]
    | add p q hp hq => simp only [v288850, map_add] at hp hq ⊢; rw [hp, hq]
    | mul_X p l hp =>
      simp only [v288850, map_mul] at hp ⊢
      rw [hp]
      cases l <;> simp
  rw [e, coeff_map]
  rfl

private theorem w174194 {z : α → F} (k : ℕ) (hk : k ≤ a) {b : ℕ} {G : MvPolynomial α ℤ} (h0 : G ≠ 0)
    (hG : G.IsHomogeneous k) (hb : ∀ m, (G.coeff m).natAbs ≤ b) (hz : aeval z G = 0) :
    ∃ (j : ℕ) (G' : MvPolynomial α ℤ), j ≤ k ∧ G'.IsHomogeneous j ∧ (∀ m, (G'.coeff m).natAbs ≤ b * a ^ k) ∧
      aeval z G' = 0 ∧ ∃ s, aeval z (pderiv s G') ≠ 0 := by
  classical
  induction k generalizing b G with
  | zero =>
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hG
    rw [hG, aeval_C, eq_intCast, Int.cast_eq_zero] at hz
    exact absurd (by rw [hG, hz, map_zero]) h0
  | succ k ih =>
    by_cases h : ∃ s, aeval z (pderiv s G) ≠ 0
    · exact ⟨_, G, le_rfl, hG, fun m => (hb m).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)), hz, h⟩
    obtain ⟨m, hm⟩ := exists_coeff_ne_zero h0
    have hd : m.degree = k + 1 := by_contra fun n => hm (hG.coeff_eq_zero n)
    obtain ⟨s, hs⟩ : ∃ s, m s ≠ 0 := by
      by_contra! n
      simp [show m = 0 from Finsupp.ext n] at hd
    have e : m - Finsupp.single s 1 + Finsupp.single s 1 = m :=
      tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hs))
    have h1 : pderiv s G ≠ 0 := fun n => by
      have := coeff_pderiv (i := s) G (m - Finsupp.single s 1)
      rw [n, e] at this
      exact mul_ne_zero hm (by positivity) this.symm
    have h2 (n) : ((pderiv s G).coeff n).natAbs ≤ b * a := by
      rw [coeff_pderiv, Int.natAbs_mul]
      by_cases hn : G.coeff (n + Finsupp.single s 1) = 0
      · simp [hn]
      · have d : (n + Finsupp.single s 1).degree = k + 1 := by_contra fun d => hn (hG.coeff_eq_zero d)
        have := Finsupp.le_degree s (n + Finsupp.single s 1)
        rw [Finsupp.add_apply, Finsupp.single_eq_same] at this
        exact Nat.mul_le_mul (hb _) (by omega)
    obtain ⟨j, G', hj, r₁, r₂, r₃⟩ := ih (by omega) h1 hG.pderiv h2 (not_not.1 fun n => h ⟨s, n⟩)
    exact ⟨j, G', by omega, r₁, fun n => (r₂ n).trans_eq (by ring), r₃⟩

omit [CharZero F] in
theorem w124884 {z : α → F} {H : MvPolynomial (α ⊕ τ) ℤ} (h0 : H ≠ 0) (hs : v721114 (fun _ => ()) a H)
    (hz : v288850 z H = 0) : ∃ G : MvPolynomial α ℤ, G ≠ 0 ∧ v721114 (fun _ => ()) a G ∧ aeval z G = 0 := by
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero h0
  obtain ⟨β, γ, rfl⟩ : ∃ (β : α →₀ ℕ) (γ : τ →₀ ℕ), m = β.sumElim γ :=
    ⟨_, _, (Finsupp.comapDomain_sumElim_comapDomain m).symm⟩
  obtain ⟨k, hk⟩ := w975325.1 hs.1
  have deg (n : α →₀ ℕ) : (n.sumElim γ).degree = n.degree + γ.degree := by
    simp [Finsupp.sumElim_eq_add]
  have hom : ((v288850 (X : α → MvPolynomial α ℤ) H).coeff γ).IsHomogeneous β.degree := fun n hn => by
    rw [w495874] at hn
    have h₁ : (n.sumElim γ).degree = k := by_contra fun d => hn (hk.coeff_eq_zero d)
    have h₂ : (β.sumElim γ).degree = k := by_contra fun d => hm (hk.coeff_eq_zero d)
    rw [deg] at h₁ h₂
    exact (DFunLike.congr_fun Finsupp.degree_eq_weight_one n).symm.trans (by omega)
  refine ⟨(v288850 X H).coeff γ, fun n => hm (by rw [← w495874, n]; rfl),
    ⟨w975325.2 ⟨_, hom⟩, hom.totalDegree_le.trans ?_, fun n => ?_⟩, by rw [← w093066, hz]; rfl⟩
  · have h₂ : (β.sumElim γ).degree = k := by_contra fun d => hm (hk.coeff_eq_zero d)
    have := hs.2.1
    rw [hk.totalDegree h0, ← h₂, deg] at this
    omega
  · rw [w495874]
    exact hs.2.2 _

theorem w677534 {z : α → F} {G : MvPolynomial α ℤ} (h0 : G ≠ 0) (hs : v721114 (fun _ => ()) a G)
    (hz : aeval z G = 0) : ∃ G' : MvPolynomial α ℤ, v721114 (fun _ => ()) (a ^ (a + 1)) G' ∧ aeval z G' = 0 ∧
      ∃ s, aeval z (pderiv s G') ≠ 0 := by
  obtain ⟨k, hk⟩ := w975325.1 hs.1
  have w488808 : k ≤ a := hk.totalDegree h0 ▸ hs.2.1
  obtain ⟨m, hm⟩ := exists_coeff_ne_zero h0
  have a1 : 0 < a := (Int.natAbs_pos.2 hm).trans_le (hs.2.2 m)
  obtain ⟨j, G', hj, r₁, r₂, r₃⟩ := w174194 k w488808 h0 hk hs.2.2 hz
  refine ⟨G', ⟨w975325.2 ⟨j, r₁⟩, r₁.totalDegree_le.trans ((hj.trans w488808).trans ?_), fun n => (r₂ n).trans ?_⟩, r₃⟩
  · exact Nat.le_self_pow (Nat.succ_ne_zero a) a
  · rw [← pow_succ']
    exact Nat.pow_le_pow_right a1 (by omega)

end w974679
