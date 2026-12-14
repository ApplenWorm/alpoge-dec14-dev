module

public import P.M35235
public import P.M07518

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w953319

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w735938 (h : v166225 L) (w809109 c : ℝ) (cp : v916385 h.toExt) : Prop :=
  ∀ (p : v921748 L) (ι : Type) [Fintype ι] (ℓ : ι → h.W.M.F × h.W.M.F) (A : ℝ≥0) (R B ρ o E : ℝ),
    1 ≤ A → 2 ≤ ρ → 0 < o → o ≤ ρ⁻¹ →
    (∀ i, h.IsRat (ℓ i).1 R B ∧ h.IsRat (ℓ i).2 R B) →
    (∀ i, w225675 (w962033 (ℓ i).1) ≤ o ∧ w225675 (w962033 (ℓ i).2) ≤ o) →
    (∀ i, w225675 (ℓ i).1 ≤ ρ / 2 ∧ w225675 (ℓ i).2 ≤ ρ / 2) →
    2 ≤ E → (Fintype.card ι : ℝ) ≤ Real.exp E → R ≤ Real.exp E → B ≤ Real.exp E →
    (A : ℝ) ≤ Real.exp E → ρ ≤ Real.exp E → o⁻¹ ≤ Real.exp E → w809109 ≤ Real.exp E →
    ∃ S : w379801 h cp p, S.len ≤ Real.exp (E ^ c * c) ∧ Indep S (w038703 h.toExt ℓ o) A ρ (c * w809109 * ρ ^ 2 * o)

theorem w427040 (hR : w597149 L) : ∃ c : ℝ, 1 ≤ c ∧ ∀ (h : v166225 L) (w809109 : ℝ) (m0 : ℕ),
    v602443 h w809109 m0 → ∃ cp : v916385 h.toExt, w735938 h w809109 c cp := hR

theorem w948915 {h : v166225 L} {cp : v916385 h.toExt} {p : v921748 L} {S : w379801 h cp p}
    {𝒢 𝒢' : Set (h.W.M.F × h.W.M.F)} {A : ℝ≥0} {ρ γ γ' : ℝ} (hI : Indep S 𝒢 A ρ γ) (hsub : 𝒢' ⊆ 𝒢)
    (hγ : γ ≤ γ') : Indep S 𝒢' A ρ γ' := by
  have hA : (0 : ℝ) ≤ A := A.2
  have w655964 : (A : ℝ) * γ ≤ A * γ' := mul_le_mul_of_nonneg_left hγ hA
  refine ⟨fun y u hy => hI.size y u (hsub hy), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y u hy z hz hap m hm hd
    linarith [hI.sup y u (hsub hy) z hz hap m hm hd]
  · intro y u hy z hz hap o ho hr
    linarith [hI.w775305 y u (hsub hy) z hz hap o ho hr]
  · intro y u hy z v hz w573381 hap
    exact (hI.w341588 y u (hsub hy) z v hz w573381 hap).trans w655964
  · intro y u hy z v hz w573381 hap
    exact (hI.drop y u (hsub hy) z v hz w573381 hap).trans w655964
  · intro y u hy z v hz w573381 hap
    linarith [hI.sub y u (hsub hy) z v hz w573381 hap]
  · intro y u hy z v hz w573381 hap o ho hr
    linarith [hI.strip y u (hsub hy) z v hz w573381 hap o ho hr]

theorem w221966 {h : v166225 L} {w809109 c : ℝ} {cp : v916385 h.toExt} (hs : w735938 h w809109 c cp) (p : v921748 L) :
    Nonempty (w379801 h cp p) := by
  have w238992 : (2 : ℝ) ≤ max 2 w809109 + 2 := by have := le_max_left (2 : ℝ) w809109; linarith
  have w076856 : (0 : ℝ) ≤ max 2 w809109 + 2 := by linarith
  have w354342 : max 2 w809109 + 2 + 1 ≤ Real.exp (max 2 w809109 + 2) := Real.add_one_le_exp _
  have h1 : (1 : ℝ) ≤ Real.exp (max 2 w809109 + 2) := Real.one_le_exp w076856
  obtain ⟨S, -, -⟩ := hs p Empty (fun i => i.elim) 1 0 0 2 (1 / 2) (max 2 w809109 + 2) le_rfl le_rfl
    (by norm_num) (by norm_num) (fun i => i.elim) (fun i => i.elim) (fun i => i.elim) w238992
    (by rw [Fintype.card_eq_zero, Nat.cast_zero]; exact (Real.exp_pos _).le)
    (Real.exp_pos _).le (Real.exp_pos _).le (by exact_mod_cast h1) (by linarith)
    (by rw [one_div, inv_inv]; linarith) (by linarith [le_max_right (2 : ℝ) w809109])
  exact ⟨S⟩

theorem w794629 {w : w883580.Field.v690086.w178017 L} {sc : w816080} {w229224 : ℕ} {B' : ℝ} (ℛ : v476373 w sc w229224 B') {c : ℝ}
    (hc : 1 ≤ c) {cp : v916385 w.toExt} (hs : w735938 w.tov166225 w.w809109 c cp) (p : v921748 L) (g : w566519) (Z : ℝ)
    (hcR : 4 ≤ w229224) (w887478 : (w229224 : ℝ) ≤ sc.T) (he : sc.e = (sc.T ^ w229224)⁻¹) (hY : sc.lo ≤ sc.Y)
    (hg : w.w451918 w229224 sc g) (hB : g.β * sc.T ≤ B') (hA : 1 ≤ g.β * Z) (w120795 : g.β * Z ≤ Real.exp (sc.T ^ 5))
    (hG : sc.G ≤ Real.exp (sc.T ^ 5)) (w916902 : w.w809109 ≤ Real.exp (sc.T ^ 5)) :
    ∃ S : w379801 w.tov166225 cp p, S.len ≤ Real.exp ((sc.T ^ 5) ^ c * c) ∧
      Indep S (w156205 ℛ g) (g.β * Z).toNNReal sc.T (c * max w.w809109 1 * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2))) := by
  obtain ⟨ι, hι, ℓ, hcard, hℓ, hmem⟩ :=
    w920300.v476373.w970688 ℛ g (by omega) (by omega) he.ge hY hg hB
  have hT : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have he0 : 0 < sc.e := sc.w126749
  have w094430 : (0 : ℝ) < sc.T ^ w229224 := by positivity
  have he1 : sc.e * sc.T ^ w229224 = 1 := by rw [he]; exact inv_mul_cancel₀ w094430.ne'
  have h4 : sc.T ^ 4 ≤ sc.T ^ w229224 := pow_le_pow_right₀ w857782 hcR
  have hP : 10 * sc.T ^ 3 ≤ sc.T ^ w229224 := by
    have w954857 : sc.T ^ 4 = sc.T * sc.T ^ 3 := by ring
    have := mul_le_mul_of_nonneg_right hT (pow_pos w404670 3).le
    nlinarith [pow_pos w404670 3]
  have w798747 : sc.T ≤ sc.T ^ 5 := le_self_pow₀ w857782 (by norm_num)
  have w044125 : sc.T ^ 4 ≤ sc.T ^ 5 := pow_le_pow_right₀ w857782 (by norm_num)
  have w980951 : sc.T ^ 2 ≤ sc.T ^ 5 := pow_le_pow_right₀ w857782 (by norm_num)
  have w589637 : sc.T ^ 5 + 1 ≤ Real.exp (sc.T ^ 5) := Real.add_one_le_exp _
  have ho : 0 < 10 * (sc.e * sc.T ^ 2) := by positivity
  have w939206 : 10 * (sc.e * sc.T ^ 2) ≤ sc.T⁻¹ := by
    rw [← one_div, le_div_iff₀ w404670]
    calc 10 * (sc.e * sc.T ^ 2) * sc.T = sc.e * (10 * sc.T ^ 3) := by ring
      _ ≤ sc.e * sc.T ^ w229224 := mul_le_mul_of_nonneg_left hP he0.le
      _ = 1 := he1
  have w217047 : (10 * (sc.e * sc.T ^ 2))⁻¹ ≤ Real.exp (sc.T ^ 5) := by
    have w944431 : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ w857782
    have hinv : (10 * (sc.e * sc.T ^ 2))⁻¹ ≤ sc.T ^ w229224 := by
      rw [inv_le_comm₀ ho w094430, ← he]
      nlinarith [mul_le_mul_of_nonneg_left w944431 he0.le]
    have w865228 : sc.T ^ w229224 ≤ Real.exp (sc.T ^ 5) := by
      have w706548 : sc.T ≤ Real.exp sc.T := by linarith [Real.add_one_le_exp sc.T]
      calc sc.T ^ w229224 ≤ Real.exp sc.T ^ w229224 := pow_le_pow_left₀ w404670.le w706548 w229224
        _ = Real.exp (w229224 * sc.T) := (Real.exp_nat_mul sc.T w229224).symm
        _ ≤ Real.exp (sc.T ^ 5) := by
          apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_right w887478 w404670.le
          nlinarith
    exact hinv.trans w865228
  have w306050 : ((g.β * Z).toNNReal : ℝ) = g.β * Z := Real.coe_toNNReal _ (by linarith)
  obtain ⟨S, hlen, hI⟩ := hs p ι ℓ (g.β * Z).toNNReal sc.G sc.G sc.T (10 * (sc.e * sc.T ^ 2)) (sc.T ^ 5)
    (by rw [← NNReal.coe_le_coe, NNReal.coe_one, w306050]; exact hA) (by linarith) ho w939206
    (fun i => ⟨(hℓ i).1, (hℓ i).2.1⟩) (fun i => ⟨(hℓ i).2.2.2.2.1, (hℓ i).2.2.2.2.2⟩)
    (fun i => ⟨(hℓ i).2.2.1, (hℓ i).2.2.2.1⟩) (by nlinarith)
    (hcard.trans (Real.exp_le_exp.mpr w044125)) hG hG (by rw [w306050]; exact w120795) (by linarith) w217047 w916902
  have hsub : w156205 ℛ g ⊆ w038703 w.toExt ℓ (10 * (sc.e * sc.T ^ 2)) := by
    intro y hy
    obtain ⟨m, q, hq, a, a', X, hm1, hmn, ha, ha', hadm, hX, rfl⟩ := hy
    exact @hmem m q hq a a' X hm1 hmn ha ha' hadm hX
  have hγ : c * w.w809109 * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2)) ≤
      c * max w.w809109 1 * sc.T ^ 2 * (10 * (sc.e * sc.T ^ 2)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)) (by positivity)) ho.le
  exact ⟨S, hlen, w948915 hI hsub hγ⟩

end w920300.w953319
