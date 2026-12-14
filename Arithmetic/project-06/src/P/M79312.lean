module
public import P.M74179
public import P.M72143
public import P.M68309

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
variable {p : ℕ} [Fact p.Prime] {v : HeightOneSpectrum (𝓞 F)} {P : HeightOneSpectrum (𝓞 L)}
  {u : L} {W : WeierstrassCurve L}
  {e : open Classical in (Fin 2 → ZMod p) →+ W.toAffine.Point} {ρ : Option (ZMod p) → F}

private lemma w752493 (c : Option (ZMod p)) : w939541 p c ≠ 0 := by
  intro h
  cases c with
  | none =>
    have h1 := congrFun h 1
    simp [w939541] at h1
  | some t =>
    have h0 := congrFun h 0
    simp [w939541] at h0

private lemma w760205 {a : Fin 2 → ZMod p} (ha : a ≠ 0) {k : ℕ}
    (hk : k ∈ Finset.Ico 1 p) : k • a ≠ 0 := by
  rw [Finset.mem_Ico] at hk
  have hkp : (k : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => (Nat.le_of_dvd (by omega) hd).not_gt hk.2
  rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
  exact smul_ne_zero hkp ha

theorem w124814 (hD : w939033 p v P u W e ρ)
    (h : ∃ σ ∈ w591027 F P, σ u = u ∧ ∃ c : ZMod p, c ≠ 0 ∧ c ≠ 1 ∧ c ≠ -1 ∧
      ∀ a, σ ((e a).xRep 0) = (e (c • a)).xRep 0) :
    (p : ℤ) + 1 ≤ 12 * w698702 v (p : F) := by
  classical
  obtain ⟨σ, hσ, -, c, hc0, hc1, w009678, w617200⟩ := h
  have w441061 := w483124 hD.good e hD.injective c hc0 hc1 w009678
    (fun a ha => by rw [← w617200 a]; exact (hσ _ ha).1)
  have hneg : ∀ c' : Option (ZMod p), w698702 v (ρ c') ≤ -1 := by
    intro c'
    have hx : ∀ k ∈ Finset.Ico 1 p,
        1 < P.valuation L ((k • e (w939541 p c')).xRep 0) := by
      intro k hk
      have w713276 : e (k • w939541 p c') ≠ 0 := by
        rw [← map_zero e]
        exact hD.injective.ne (w760205 (w752493 c') hk)
      rw [← map_nsmul]
      rcases w441061 _ (w760205 (w752493 c') hk) with h0 | h1
      · exact absurd h0 w713276
      · exact h1
    have hp1 : 1 ∈ Finset.Ico 1 p := Finset.mem_Ico.2 ⟨le_rfl, (Fact.out : p.Prime).one_lt⟩
    have w107972 : 1 < P.valuation L (algebraMap F L (ρ c')) := by
      rw [hD.ratio, w523735 hD.good hx,
        Finset.one_lt_prod_iff_of_one_le (fun k hk => one_le_pow_of_one_le' (hx k hk).le 6)]
      exact ⟨1, hp1, one_lt_pow' (hx 1 hp1) (by norm_num)⟩
    have hP : w698702 P (algebraMap F L (ρ c')) < 0 := by
      have h0 : (0 : ℤ) < WithZero.log (P.valuation L (algebraMap F L (ρ c'))) :=
        WithZero.lt_log_of_exp_lt (by simpa using w107972)
      simp only [w698702]
      omega
    rw [hD.w134930] at hP
    have := neg_of_mul_neg_right hP (Int.natCast_nonneg _)
    omega
  have hsum : ∑ c' : Option (ZMod p), w698702 v (ρ c') ≤ ∑ _c' : Option (ZMod p), (-1 : ℤ) :=
    Finset.sum_le_sum fun c' _ => hneg c'
  rw [hD.w033390, Finset.sum_const, Finset.card_univ, Fintype.card_option, ZMod.card] at hsum
  simp only [nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_neg, mul_one] at hsum
  omega

end w387988
