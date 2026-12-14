module
public import P.M05195

@[expose] public section

noncomputable section
namespace w387988.w430892.w146430
open MvPolynomial w939290

theorem w684927 {Γ : Type} {s : Set Γ} (hs : s.Finite) {N : ℕ} (h : s.encard ≤ N) :
    hs.toFinset.card ≤ N := by
  rw [hs.encard_eq_coe_toFinset_card] at h
  exact_mod_cast h

theorem w833515 {S : w192698} {O : ValuationSubring S.E} (R : v775962 S O)
    (hunit : O.valuation (R.n : S.E) = 1) (p : ℕ) (hp : p.Prime) (w710571 : O.valuation (p : S.E) < 1)
    (I : Set (S.E ≃ₐ[S.k] S.E))
    (hI : ∀ τ ∈ I, (∀ l m, τ ((R.f l).coeff m) = (R.f l).coeff m) ∧ ∀ l, τ (R.e l) = R.e l)
    (w794032 : w402338 O p I) (w : S.G.v294081 S.E) (a : ℕ) (hG : w ∈ R.G₀) (hw : R.v721114 w)
        (hpa : p ^ a • w = 0)
    (hτ : ∀ τ ∈ I, S.v089970 τ w - w ∈ R.S₀) : (R.n * p ^ w794032.toFinset.card) • w ∈ R.S₀ := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hpn : ¬ p ∣ R.n := by
    rintro ⟨t, ht⟩
    have h : O.valuation (R.n : S.E) < 1 := by
      rw [ht, Nat.cast_mul, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (w965853 O t)) w710571
    rw [hunit] at h
    exact lt_irrefl _ h
  set X : ℕ → S.G.v294081 S.E := fun i => p ^ i • w with w836095
  have w162600 : ∀ i, X i ∈ R.G₀ := fun i => R.G₀.nsmul_mem hG _
  have hXs : ∀ i, R.v721114 (X i) := fun i => (w289150.v721114.v246168 _ hw _).1
  have w537674 : ∀ i, X (i + 1) = p • X i := fun i => by
    simp only [w836095, pow_succ, smul_smul, mul_comm]
  have w041117 : ∀ i, ∀ τ ∈ I, S.v089970 τ (X i) - X i ∈ R.S₀ := fun i τ w517240 => by
    simp only [w836095, map_nsmul, ← nsmul_sub]
    exact R.S₀.nsmul_mem (hτ τ w517240) _
  obtain ⟨t, ht⟩ : p ^ a ∣ R.n ^ (p ^ a).totient - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ R.n_ne_zero))).1
      (Nat.ModEq.pow_totient (Nat.Coprime.pow_right a
        (Nat.coprime_comm.1 (hp.coprime_iff_not_dvd.2 hpn)))).symm
  have hj : (p ^ a).totient ≠ 0 := (Nat.totient_pos.2 (pow_pos hp.pos a)).ne'
  have hper : ∀ i, (R.n ^ (p ^ a).totient) • X i = X i := fun i => by
    have h1 : R.n ^ (p ^ a).totient = p ^ a * t + 1 := by
      have := Nat.one_le_iff_ne_zero.2 (pow_ne_zero (p ^ a).totient R.n_ne_zero)
      omega
    rw [h1, add_nsmul, one_nsmul, mul_comm, ← smul_smul, w836095]
    simp only [smul_comm (p ^ a) (p ^ i) w, hpa, smul_zero, zero_add]
  set V : ℕ → O.ValueGroup := fun i => R.w938749 (X i) with w885043
  have hn : ∀ i, R.w938749 (R.n • X i) = R.w938749 (X i) := fun i => R.w870165 (hXs i) (w162600 i) hj
      (hper i)
  have w424931 : ∀ i, V (i + 1) ≤ max (O.valuation (p : S.E)) (V i) * V i := fun i => by
    have h := R.w638253 (hXs i) (w162600 i) p
    rw [← w537674, hn (i + 1)] at h
    exact h
  have w242314 : ∀ i, V i < 1 := fun i => lt_of_le_of_lt (R.w250139 (hXs i) (w162600 i)) (hXs i).w689032
  have w554030 : ∀ i, V i ≠ 0 → V (i + 1) < V i := fun i h0 =>
    lt_of_le_of_lt (w424931 i) (by
      simpa using mul_lt_mul_of_pos_right (max_lt w710571 (w242314 i)) (zero_lt_iff.2 h0))
  have hz : ∀ i, V i = 0 → V (i + 1) = 0 := fun i h0 =>
    le_antisymm (by simpa [h0] using w424931 i) zero_le
  have w890221 : ∀ i, a ≤ i → V i = 0 := fun i hi => by
    have w966046 : X i = 0 := by
      simp only [w836095]
      rw [show p ^ i = p ^ (i - a) * p ^ a by rw [← pow_add, Nat.sub_add_cancel hi], ← smul_smul,
          hpa,
        smul_zero]
    simp only [w885043, w966046, R.w404466]
  have w155991 : O.valuation (p : S.E) ≠ 0 := by
    rw [Ne, map_eq_zero]
    exact_mod_cast hp.ne_zero
  have w800715 : ∀ i, V i ≠ 0 → O.valuation (p : S.E) ≤ V i := by
    intro i h0
    by_contra hcon
    push Not at hcon
    have key : ∀ k, V (i + k) ≠ 0 ∧ V (i + k) < O.valuation (p : S.E) := by
      intro k
      induction k with
      | zero => exact ⟨h0, hcon⟩
      | succ k ih =>
        have hl := R.w430577 (hXs (i + k)) (w162600 (i + k)) p (hn (i + k)) ih.2
        rw [← w537674, hn (i + k + 1)] at hl
        refine ⟨fun w333658 => ?_, lt_trans (w554030 _ ih.1) ih.2⟩
        have : O.valuation (p : S.E) * V (i + k) = 0 := le_antisymm (w333658 ▸ hl) zero_le
        rcases mul_eq_zero.1 this with h | h
        · exact w155991 h
        · exact ih.1 h
    exact (key a).1 (w890221 (i + a) (by omega))
  have hmem : ∀ i, V i ≠ 0 → V i ∈ {γ | O.valuation (p : S.E) ≤ γ ∧ γ ≤ 1 ∧
      ∃ a, (∀ τ ∈ I, τ a = a) ∧ O.valuation a = γ} := fun i h0 =>
    ⟨w800715 i h0, (w242314 i).le, R.w928693 I hI (hXs i) (w162600 i) (w041117 i)⟩
  have hK := v799644 V _ w794032 hmem w554030 hz
  set K := w794032.toFinset.card
  have hps := R.w399480 (hXs K) (w162600 K)
  have h0 : R.v034202 (X K) = 0 := w289150.v721114.w378058 _ hps.1 hK
  have h := (R.w520605 (hXs K) (w162600 K)).2
  rw [h0, zero_sub, neg_mem_iff] at h
  rw [← smul_smul]
  exact h

end w387988.w430892.w146430
