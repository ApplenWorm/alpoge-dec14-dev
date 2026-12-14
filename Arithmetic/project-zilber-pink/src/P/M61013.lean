module
public import P.M62768
public import P.M69409
public import P.M68529
public import P.M40604
public import P.M71657

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {w255117 : κ → ℕ} [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734]

theorem w424142 {β T X : ℝ} (hβ : 0 ≤ β) (hT : 0 < T) (hX : 4 * T ≤ X) :
    β / X ≤ 3 * β / T / 4 := by
  have w966046 : 0 < X := by linarith
  rw [div_div, div_le_div_iff₀ w966046 (by positivity)]
  nlinarith

theorem w660342 {T : ℝ} (hT : 2 ≤ T) {m : ℕ} (hm : 3 ≤ m) : 4 * T ≤ T ^ m := by
  have h3 : T ^ 3 ≤ T ^ m := pow_le_pow_right₀ (by linarith) hm
  have h4 : 4 ≤ T * T := by nlinarith
  have : 4 * T ≤ T ^ 3 := by
    calc 4 * T ≤ (T * T) * T := by nlinarith
      _ = T ^ 3 := by ring
  linarith

theorem w930217 {T : ℝ} (hT : 2 ≤ T) {k : ℕ} (hk : 4 ≤ k) : 2 * T ^ 2 ≤ T ^ k := by
  have h4 : T ^ 4 ≤ T ^ k := pow_le_pow_right₀ (by linarith) hk
  have h2 : 4 ≤ T ^ 2 := by nlinarith
  have e : T ^ 4 = T ^ 2 * T ^ 2 := by ring
  nlinarith

theorem w664166 {c w591178 k c₁ : ℕ} (hc : 1000 * (w591178 + 2) * (k + 2) * (c₁ + 2) ≤ c) : 200 * k ≤ c := by
  have h1 : 1 ≤ (w591178 + 2) * (c₁ + 2) := by nlinarith
  nlinarith

theorem w159680 {Qs : Finset Nat.Primes} {T : ℝ} (hT : 1 ≤ T)
    (hQ : ∀ Q ∈ Qs, ((Q : ℕ) : ℝ) ≤ T) : Real.log ((∏ Q ∈ Qs, (Q : ℕ) : ℕ) : ℝ) ≤ T ^ 2 := by
  have hcard : (Qs.card : ℝ) ≤ T := by
    have h1 : Qs.card ≤ (Finset.Icc 1 ⌊T⌋₊).card := by
      apply Finset.card_le_card_of_injOn (fun Q : Nat.Primes => (Q : ℕ))
      · intro Q hQs
        simp only [Finset.coe_Icc, Set.mem_Icc, Finset.mem_Icc, Finset.mem_coe]
        exact ⟨Q.2.one_lt.le, Nat.le_floor (hQ Q hQs)⟩
      · intro a _ b _ h
        exact Subtype.ext h
    rw [Nat.card_Icc] at h1
    have h2 : (Qs.card : ℝ) ≤ (⌊T⌋₊ : ℝ) := by exact_mod_cast (by omega : Qs.card ≤ ⌊T⌋₊)
    exact h2.trans (Nat.floor_le (by linarith))
  rw [Nat.cast_prod, Real.log_prod (fun Q _ => by exact_mod_cast Q.2.ne_zero)]
  calc ∑ Q ∈ Qs, Real.log ((Q : ℕ) : ℝ) ≤ ∑ _Q ∈ Qs, T := by
        refine Finset.sum_le_sum fun Q hQs => ?_
        have hpos : (0 : ℝ) < ((Q : ℕ) : ℝ) := by exact_mod_cast Q.2.pos
        linarith [Real.log_le_sub_one_of_pos hpos, hQ Q hQs]
    _ = Qs.card * T := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ T * T := mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = T ^ 2 := by ring

namespace w656129
variable (D : w656129 w c c₁ k κ w255117 w875734)

set_option maxHeartbeats 800000 in
open Classical in
theorem w392269 {w591178 : ℕ} (w772902 : w591178 ≤ c₁) (hk : 20 * c₁ + 2 ≤ k) (hc : 1000 * (w591178 + 2) * (k + 2) * (c₁ + 2) ≤ c)
    {w731930 B₁ B₂ δ κ' ρ E₀ : ℝ} (hδ : δ = (D.w454187.T ^ 20)⁻¹) (hκ' : κ' = (D.w454187.T ^ 20)⁻¹)
    (hρ : D.w454187.T ^ 10 ≤ ρ) (w851138 : 0 ≤ B₁) (hB₁ : B₁ ≤ (D.N * D.w454187.T) ^ (c₁ + 2)) (w200415 : 0 ≤ B₂)
    (hB₂ : B₂ ≤ (D.N * D.w454187.T) ^ (c₁ + 2)) (w160990 : 0 ≤ E₀)
    (w636585 : E₀ ≤ (D.w454187.T ^ 5)⁻¹ * Real.sqrt (Fintype.card κ * D.N)) (w888312 : 0 ≤ w731930)
    (w895881 : w731930 ≤ ∑ p ∈ D.Ps ∪ D.P₂, w.w866283 p * (min (D.w037696 p) (D.g.β * D.sc.T) *
      Real.sqrt (Fintype.card κ * D.N * D.z)))
    (hG' : Real.log (D.g.β * D.sc'.G) ≤ D.sc'.T)
    (w961836 : ∀ p ∈ D.P₂, ∀ α, (1 - D.g.η) * (D.g.β * Real.exp (D.w563421 α * D.g.η) - D.g.β * Real.exp (D.iA α * D.g.η)) ≤
        (D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) ∧
      0 ≤ ((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ))
    (hP₂ : ∑ p ∈ D.P₂, w.w866283 p = Real.log D.N₀) (hdisj : Disjoint D.Ps D.P₂) (hc₁ : 100 ≤ c₁) {w452652 w053045 : ℝ}
    (w875345 : 1 ≤ w452652) (hRs : w452652 ≤ (D.N * D.R * D.sc'.T) ^ w591178 + D.w454187.T ^ (c₁ + 110)) (w491672 : 0 ≤ w053045)
    (hBs : w053045 ≤ D.N * D.sc.G + (D.N * D.R * D.sc'.T) ^ w591178 + D.g.β * D.w454187.T ^ c₁) :
    let m₁ := (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ w591178
    let E := 4 * w.w809109 * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N)
    let R' := 22 * w452652 + 56
    let B' := 2 * w053045 + 2 * B₁ + 100 * w.w809109 * w452652 * Real.log (100 * w452652 / δ)
    let hi : κ → ℝ := fun α => D.g.β * Real.exp (D.iA α * D.g.η)
    let top : κ → ℝ := fun α => D.g.β * Real.exp (D.w563421 α * D.g.η)
    let w194787 : v921748 L → ℝ := fun p => D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z
    0 ≤ (D.N * (D.w231127 - ∑ p ∈ D.Ps ∪ D.P₂, w.w866283 p * ∑ α,
          ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (top α) (D.w392112 α p) (p.1.P : ℕ) - w194787 p)) + m₁) +
        (D.N * (D.w183586 - ∑ p ∈ D.Ps ∪ D.P₂, w.w866283 p * ∑ α,
          (((D.w785716 α).w924992 (D.iA α)).w464261 (hi α) (D.w392112 α p) (p.1.P : ℕ) - w194787 p)) + m₁) +
        2 * B₁ + B₂ + 100 * w.w809109 * w452652 * Real.log (100 * w452652 / δ) + 30 * δ * w731930 +
        ∑ p ∈ D.Ps, w.w866283 p * (∑ i : κ × Fin D.N, (D.s i.1 p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) +
          200 * D.sc.n * Real.log (D.g.β * D.w454187.T) * hi i.1 / (p.1.P : ℕ)) + D.g.β / D.w454187.T) +
        ∑ p ∈ D.P₂, w.w866283 p * (D.a₂ * (Fintype.card κ * D.N / D.w454187.T + D.w454187.T ^ 9 / (2 * ρ))) +
        100 * w.w809109 ^ 3 * R' * Real.log (100 * w.w809109 * R' * (B' + B₂ + 3) / κ') ^ 2 +
        10 * w.w809109 * (2 * E + 30 * δ + E₀ + κ') * w731930 →
    ∑ p ∈ D.Ps, w.w866283 p * ∑ α,
        ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (top α) (D.s α p) p.1.P +
          ((D.w785716 α).w924992 (D.iA α)).w464261 (hi α) (D.s α p) p.1.P - D.s α p * Real.log (p.1.P : ℕ)) ≤
      D.w231127 + D.w183586 - (1 - D.g.η) * Real.log (∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) * ∑ α, (top α - hi α) +
        ∑ p ∈ D.Ps, w.w866283 p * ∑ α, (3 * D.g.β / D.sc.T +
          10 ^ 4 * w.w809109 ^ 2 * D.ε * D.w282358 p * Real.sqrt D.z + 3 * D.g.η * D.s α p +
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * hi α / (p.1.P : ℕ)) +
        Fintype.card κ * (10 ^ 4 * w.w809109 ^ 2 * D.ε * D.a₂ * Real.sqrt D.z *
          Real.log (∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) + D.a₂ + 10 * D.g.β) := by
  dsimp only
  subst hδ hκ'
  obtain ⟨-, -, -, -, hT', -, -, -, -, -, w633919, w465659, -⟩ := D.inner'
  obtain ⟨-, -, -, -, hT'', -, -, -, -, -, -, -, -⟩ := D.w717015
  obtain ⟨⟨-, ⟨-, -, w813904, -⟩⟩, ⟨-, ⟨-, -, m₀, -, -, h0, hm, -⟩, w798550⟩⟩ := D.w654594
  have hq₀ : (2 : ℝ) ≤ ((D.q₀ : ℕ) : ℝ) := by exact_mod_cast D.q₀.2.two_le
  have w944431 : (2 : ℝ) ≤ D.sc.T := hq₀.trans D.w993878
  have w857782 : (1 : ℝ) ≤ D.sc.T := by linarith
  have w404670 : (0 : ℝ) < D.sc.T := by linarith
  have w336675 : (1 : ℝ) ≤ w.w809109 := by
    have : (1 : ℝ) ≤ m₀ := by exact_mod_cast h0
    linarith
  have w069836 : w.w809109 ≤ w.w809109 ^ 2 := by nlinarith only [w336675]
  have w195375 : (1 : ℝ) ≤ D.g.β := (one_le_pow₀ w857782).trans w813904
  have w814361 : (0 : ℝ) < D.g.β := by linarith
  have hN1 : (1 : ℝ) ≤ (D.N : ℝ) := by exact_mod_cast D.w161285
  have w595136 : (0 : ℝ) < (D.N : ℝ) := by linarith
  have w963490 : 4 ≤ k := by omega
  have w783926 : (1 : ℝ) ≤ D.sc'.T := by rw [hT']; exact one_le_pow₀ w857782
  have w975595 : 4 * D.sc.T ≤ D.sc'.T := by rw [hT']; exact w660342 w944431 (by norm_num)
  have w341119 : 4 * D.sc.T ≤ D.w454187.T := by rw [hT'']; exact w660342 w944431 (by omega)
  have w422312 : 4 * D.sc.T ≤ D.sc.T ^ 3 := w660342 w944431 (by norm_num)
  have w796124 : 0 < D.w454187.T := by linarith
  have w388132 : 0 < D.sc'.T := by linarith
  have w256397 : D.sc.T ^ 2 ≤ D.sc'.T := by rw [hT']; exact pow_le_pow_right₀ w857782 (by norm_num)
  have w365620 : 2 * D.sc.T ^ 2 ≤ D.w454187.T := by rw [hT'']; exact w930217 w944431 w963490
  have w333658 : 0 ≤ D.z := by
    have h1 : (1 : ℝ) ≤ (w875734 : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne w875734)
    have := D.w664846
    have : 0 ≤ (Fintype.card w.D : ℝ) * Real.log w875734 := mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg h1)
    linarith
  have hwt : ∀ p, 0 ≤ w.w866283 p := fun p => by
    unfold Ext.w866283
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast (p.1.P).2.one_lt.le)) (Nat.cast_nonneg _)
  have w902466 : 0 ≤ D.a₂ := le_trans (div_nonneg w814361.le w404670.le) D.w232772
  have w055395 : ∀ p, 0 ≤ D.w037696 p := fun p => by
    unfold w656129.w037696
    split_ifs
    · exact D.w509979 p
    · exact w902466
    · exact le_rfl
  have w160814 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) ≤ D.sc.T ^ 2 := w159680 w857782 fun Q hQ => (D.w552826 Q hQ).2.2.1
  have w048902 : 0 ≤ Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := by
    apply Real.log_nonneg
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun (Q : Nat.Primes) _ => Q.2.ne_zero)
  have w882816 : ∑ p ∈ D.P₂, w.w866283 p = Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) := hP₂
  rcases Nat.eq_zero_or_pos (Fintype.card κ) with w336326 | w498617
  · intro _
    haveI : IsEmpty κ := Fintype.card_eq_zero_iff.mp w336326
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, w336326, Nat.cast_zero, zero_mul,
      sub_zero, add_zero, Finset.sum_const_zero, le_refl]
    linarith [w839363.v479103 w D.w751102, w839363.v479103 w D.w926647]
  have w328224 : (1 : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast w498617
  have w623204 : (0 : ℝ) ≤ (Fintype.card κ : ℝ) := by linarith
  have w732275 : 1 ≤ D.sc'.G := (one_le_pow₀ (one_le_mul_of_one_le_of_one_le w195375 w783926)).trans w465659
  have w912953 : D.sc.G ≤ D.sc'.G := by
    rcases le_or_gt D.sc.G 0 with h | h
    · linarith
    · have h1 : 1 ≤ D.sc'.T ^ c₁ := one_le_pow₀ w783926
      nlinarith only [h, h1, w633919]
  have w729679 : (D.N : ℝ) ≤ (D.sc.T ^ 20) ^ c₁ + 1 := by rw [← hT']; exact D.w880545
  have w850115 : Real.log (D.g.β * D.sc'.G) ≤ D.sc.T ^ 20 := by rw [← hT']; exact hG'
  have w907017 : B₁ ≤ ((D.N : ℝ) * D.sc.T ^ k) ^ (c₁ + 2) := by rw [← hT'']; exact hB₁
  have w461569 : B₂ ≤ ((D.N : ℝ) * D.sc.T ^ k) ^ (c₁ + 2) := by rw [← hT'']; exact hB₂
  have w538211 : w452652 ≤ ((D.N : ℝ) * D.R * D.sc.T ^ 20) ^ w591178 + (D.sc.T ^ k) ^ (c₁ + 110) := by
    rw [← hT', ← hT'']; exact hRs
  have w219747 : w053045 ≤ (D.N : ℝ) * D.sc'.G + ((D.N : ℝ) * D.R * D.sc.T ^ 20) ^ w591178 + D.g.β * (D.sc.T ^ k) ^ c₁ := by
    have := mul_le_mul_of_nonneg_left w912953 w595136.le
    rw [← hT', ← hT'']
    linarith
  have hM := w451492.w937378 w944431 w336675 w798550 w813904 D.w374580 D.w386130 hN1 w729679 w732275 w850115 w772902 hk hc
    hc₁ w851138 w907017 w200415 w461569 w875345 w538211 w491672 w219747
  rw [← hT'', ← hT'] at hM
  rw [hT''] at w636585
  have w600426 := w186795.w007666 (D.Ps ∪ D.P₂) w.w866283 D.w037696 w944431 w336675 w798550 w814361.le w963490 hN1 w328224 w333658
    D.w687568 D.w130531 (fun p _ => hwt p) (fun p _ => w055395 p) w160990 w636585 w888312 w895881
  rw [← hT'', ← hT', Finset.sum_union hdisj] at w600426
  have w303364 : ∀ p ∈ D.P₂, D.w037696 p = D.a₂ := fun p hp => by
    simp [w656129.w037696, hp, Finset.disjoint_right.mp hdisj hp]
  have w841786 : ∀ p ∈ D.P₂, ∀ α, D.w392112 α p = D.a₂ := fun p hp α => by
    simp [w656129.w392112, hp, Finset.disjoint_right.mp hdisj hp]
  have w235662 : (∑ p ∈ D.P₂, w.w866283 p * ((Fintype.card κ : ℝ) * (80 * w.w809109 ^ 2 * D.ε * D.w037696 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) = Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.w809109 ^ 2 * D.ε * D.a₂ * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) := by
    rw [← w882816, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p hp => by rw [w303364 p hp]
  have w556976 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.w563421 α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.a₂ * Real.sqrt D.z)) ≤ (∑ p ∈ D.P₂, w.w866283 p * (∑ α, ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z)))) := by
    rw [← w882816, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p)
    rw [w303364 p hp]
    calc (1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.w563421 α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.a₂ * Real.sqrt D.z)
        = ∑ α, ((1 - D.g.η) * ((D.g.β * Real.exp (D.w563421 α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.a₂ * Real.sqrt D.z)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] <;> ring
      _ ≤ ∑ α, ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.a₂ * Real.sqrt D.z)) := Finset.sum_le_sum fun α _ => by
          linarith [(w961836 p hp α).1]
  have w290141 : -(Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.a₂ * Real.sqrt D.z))) ≤ (∑ p ∈ D.P₂, w.w866283 p * (∑ α, (((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z)))) := by
    rw [← w882816, neg_mul_eq_mul_neg, Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hwt p)
    rw [w303364 p hp]
    calc -((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.a₂ * Real.sqrt D.z)) = ∑ α, (0 - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.a₂ * Real.sqrt D.z)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_const_zero, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul] <;> ring
      _ ≤ ∑ α, (((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.a₂ * Real.sqrt D.z)) := Finset.sum_le_sum fun α _ => by
          linarith [(w961836 p hp α).2]
  have w951023 := mul_le_mul_of_nonneg_left w556976 w595136.le
  have w966270 := mul_le_mul_of_nonneg_left w290141 w595136.le
  have w099026 : (∑ p ∈ D.P₂, w.w866283 p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.w454187.T + D.w454187.T ^ 9 / (2 * ρ)))) ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * D.a₂) := by
    rw [← Finset.sum_mul, w882816]
    have w401770 : 0 < ρ := lt_of_lt_of_le (pow_pos w796124 10) hρ
    have hX1 : (Fintype.card κ : ℝ) * (D.N : ℝ) / D.w454187.T ≤ (Fintype.card κ : ℝ) * (D.N : ℝ) / (2 * D.sc.T ^ 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) w365620
    have hX2 : D.w454187.T ^ 9 / (2 * ρ) ≤ 1 / (2 * D.sc.T ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have w750955 : D.sc.T ^ 2 ≤ D.w454187.T := by linarith only [w365620, sq_nonneg D.sc.T]
      have w004267 := mul_le_mul_of_nonneg_left w750955 (pow_pos w796124 9).le
      have e : D.w454187.T ^ 9 * D.w454187.T = D.w454187.T ^ 10 := by ring
      linarith only [w004267, e, hρ]
    have hY : (Fintype.card κ : ℝ) * (D.N : ℝ) / D.w454187.T + D.w454187.T ^ 9 / (2 * ρ) ≤ ((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / (2 * D.sc.T ^ 2) := by
      rw [add_div]; linarith
    have hnN : 1 ≤ (Fintype.card κ : ℝ) * (D.N : ℝ) := one_le_mul_of_one_le_of_one_le w328224 hN1
    calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.w454187.T + D.w454187.T ^ 9 / (2 * ρ)))
        ≤ D.sc.T ^ 2 * (D.a₂ * (((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / (2 * D.sc.T ^ 2))) :=
          mul_le_mul w160814 (mul_le_mul_of_nonneg_left hY w902466) (mul_nonneg w902466 (by positivity)) (by positivity)
      _ = D.a₂ * (((Fintype.card κ : ℝ) * (D.N : ℝ) + 1) / 2) := by field_simp
      _ ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * D.a₂) := by nlinarith only [hnN, w902466]
  have w674138 : 2 * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.a₂ * Real.sqrt D.z))) + D.g.β +
      Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.w809109 ^ 2 * D.ε * D.a₂ * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) + (Fintype.card κ : ℝ) * D.a₂ ≤
      (Fintype.card κ : ℝ) * (10 ^ 4 * w.w809109 ^ 2 * D.ε * D.a₂ * Real.sqrt D.z * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) + D.a₂ + 10 * D.g.β) := by
    have f1 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc'.T) ≤ D.g.β := by
      calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc'.T) ≤ D.sc'.T * (D.g.β / D.sc'.T) :=
            mul_le_mul_of_nonneg_right (w160814.trans w256397) (div_nonneg w814361.le w388132.le)
        _ = D.g.β := by field_simp
    have f2 : Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc.T ^ 3) ≤ D.g.β := by
      have : D.sc.T ^ 2 ≤ D.sc.T ^ 3 := pow_le_pow_right₀ w857782 (by norm_num)
      calc Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (D.g.β / D.sc.T ^ 3) ≤ D.sc.T ^ 3 * (D.g.β / D.sc.T ^ 3) :=
            mul_le_mul_of_nonneg_right (w160814.trans this) (div_nonneg w814361.le (by positivity))
        _ = D.g.β := by field_simp
    have hQ : 0 ≤ Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (Fintype.card κ : ℝ) * D.ε * D.a₂ * Real.sqrt D.z := by
      have := D.w130531
      positivity
    have w207706 := mul_le_mul_of_nonneg_right w069836 hQ
    have w816711 := mul_le_mul_of_nonneg_left f1 w623204
    have w337210 := mul_le_mul_of_nonneg_left f2 w623204
    have w182488 : D.g.β ≤ (Fintype.card κ : ℝ) * D.g.β := by
      have := mul_le_mul_of_nonneg_right w328224 w814361.le
      linarith only [this]
    have w544219 : 0 ≤ (Fintype.card κ : ℝ) * D.g.β := mul_nonneg w623204 w814361.le
    have w075745 : 0 ≤ w.w809109 ^ 2 * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * (Fintype.card κ : ℝ) * D.ε * D.a₂ * Real.sqrt D.z) := mul_nonneg (by positivity) hQ
    linarith only [w207706, w816711, w337210, w182488, w544219, w075745]
  have w415327 := mul_le_mul_of_nonneg_left w674138 w595136.le
  have hper : ∀ p ∈ D.Ps, (D.N : ℝ) * (∑ α, ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ))) + (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.w454187.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.w454187.T) + (D.N : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.w809109 ^ 2 * D.ε * D.w037696 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)) ≤
      (D.N : ℝ) * (∑ α, ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.w809109 ^ 2 * D.ε * D.w282358 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ))) := by
    intro p hp
    have w036893 : ∀ α, D.w392112 α p = D.s α p := fun α => by simp [w656129.w392112, hp]
    have w630804 : D.w037696 p = D.w282358 p := by simp [w656129.w037696, hp]
    simp only [w036893, w630804]
    have hP0 : (0 : ℝ) < ((p.1.P : ℕ) : ℝ) := by exact_mod_cast (p.1.P).2.pos
    have w108663 : 2 * (D.g.β / D.sc'.T) + D.g.β / D.sc.T ^ 3 + D.g.β / D.w454187.T ≤ 3 * D.g.β / D.sc.T := by
      have a1 := w424142 w814361.le w404670 w975595
      have a2 := w424142 w814361.le w404670 w422312
      have a3 := w424142 w814361.le w404670 w341119
      linarith
    have w354415 : 2 * (400 * w.w809109 * D.ε * D.w282358 p * Real.sqrt D.z) + 80 * w.w809109 ^ 2 * D.ε * D.w282358 p * Real.sqrt D.z ≤
        10 ^ 4 * w.w809109 ^ 2 * D.ε * D.w282358 p * Real.sqrt D.z := by
      have hQ : 0 ≤ D.ε * D.w282358 p * Real.sqrt D.z :=
        mul_nonneg (mul_nonneg D.w130531 (D.w509979 p)) (Real.sqrt_nonneg _)
      have := mul_le_mul_of_nonneg_right w069836 hQ
      have h2 : 0 ≤ w.w809109 ^ 2 * (D.ε * D.w282358 p * Real.sqrt D.z) := mul_nonneg (by positivity) hQ
      linarith only [this, h2]
    have hL : 200 * Real.log (D.g.β * D.w454187.T) ≤ (c : ℝ) * Real.log (D.g.β * D.sc.T) := by
      have w321437 : 200 * k ≤ c := w664166 hc
      have w337730 : (200 : ℝ) * k ≤ c := by exact_mod_cast w321437
      have hlb : 0 ≤ Real.log D.g.β := Real.log_nonneg w195375
      have w180663 : 0 ≤ Real.log D.sc.T := Real.log_nonneg w857782
      have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      rw [hT'', Real.log_mul w814361.ne' (by positivity), Real.log_pow, Real.log_mul w814361.ne' w404670.ne']
      nlinarith only [w337730, hlb, w180663, w578897]
    have hα : ∀ α ∈ (Finset.univ : Finset κ),
        2 * (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w282358 p * Real.sqrt D.z) + (80 * w.w809109 ^ 2 * D.ε * D.w282358 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3) +
          D.g.β / D.w454187.T + 3 * D.g.η * D.s α p +
          200 * D.sc.n * Real.log (D.g.β * D.w454187.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) ≤
        3 * D.g.β / D.sc.T + 10 ^ 4 * w.w809109 ^ 2 * D.ε * D.w282358 p * Real.sqrt D.z + 3 * D.g.η * D.s α p +
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by
      intro α _
      have w274705 : 0 ≤ (D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ) :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg w814361.le (Real.exp_pos _).le)) hP0.le
      have h2 : 200 * D.sc.n * Real.log (D.g.β * D.w454187.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) ≤
          c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by
        calc 200 * D.sc.n * Real.log (D.g.β * D.w454187.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)
            = (200 * Real.log (D.g.β * D.w454187.T)) * ((D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ)) := by ring
          _ ≤ ((c : ℝ) * Real.log (D.g.β * D.sc.T)) * ((D.sc.n : ℝ) * (D.g.β * Real.exp (D.iA α * D.g.η)) / ((p.1.P : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hL w274705
          _ = c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ) := by ring
      linarith
    have hsum := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hα) w595136.le
    have w621846 : D.g.β / D.w454187.T ≤ (D.N : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.w454187.T)) := by
      have w918091 : 0 ≤ D.g.β / D.w454187.T := div_nonneg w814361.le w796124.le
      have : 1 ≤ (D.N : ℝ) * (Fintype.card κ : ℝ) := one_le_mul_of_one_le_of_one_le hN1 w328224
      nlinarith only [this, w918091]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_add, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_div] at hsum ⊢
    linarith only [hsum, w621846]
  have hW := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (hper p hp) (hwt p)
  have e1 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.w866283 p * (∑ α, ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) + (∑ p ∈ D.Ps, w.w866283 p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.w454187.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.w454187.T)) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.w866283 p * ((Fintype.card κ : ℝ) * (80 * w.w809109 ^ 2 * D.ε * D.w037696 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) =
      ∑ p ∈ D.Ps, w.w866283 p * ((D.N : ℝ) * (∑ α, ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ))) + (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.w454187.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.w454187.T) + (D.N : ℝ) * ((Fintype.card κ : ℝ) * (80 * w.w809109 ^ 2 * D.ε * D.w037696 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have e2 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.w866283 p * (∑ α, ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.w866283 p * (∑ α, (((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.w866283 p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.w809109 ^ 2 * D.ε * D.w282358 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) =
      ∑ p ∈ D.Ps, w.w866283 p * ((D.N : ℝ) * (∑ α, ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z))) + (D.N : ℝ) * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.w809109 ^ 2 * D.ε * D.w282358 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  intro w365566
  simp only [Finset.sum_union hdisj, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul] at w365566
  have w201820 : 0 ≤ ((D.N : ℝ) * (D.w231127 - ((∑ p ∈ D.Ps, w.w866283 p * (∑ α, ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z)))) + (∑ p ∈ D.P₂, w.w866283 p * (∑ α, ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z)))))) + ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ w591178) +
        ((D.N : ℝ) * (D.w183586 - ((∑ p ∈ D.Ps, w.w866283 p * (∑ α, (((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z)))) + (∑ p ∈ D.P₂, w.w866283 p * (∑ α, (((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z)))))) + ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ w591178) +
        2 * B₁ + B₂ + 100 * w.w809109 * w452652 * Real.log (100 * w452652 / (D.w454187.T ^ 20)⁻¹) + 30 * (D.w454187.T ^ 20)⁻¹ * w731930 +
        (∑ p ∈ D.Ps, w.w866283 p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.w454187.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.w454187.T)) + (∑ p ∈ D.P₂, w.w866283 p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.w454187.T + D.w454187.T ^ 9 / (2 * ρ)))) +
        100 * w.w809109 ^ 3 * (22 * w452652 + 56) * Real.log (100 * w.w809109 * (22 * w452652 + 56) * (2 * w053045 + 2 * B₁ +
          100 * w.w809109 * w452652 * Real.log (100 * w452652 / (D.w454187.T ^ 20)⁻¹) + B₂ + 3) / (D.w454187.T ^ 20)⁻¹) ^ 2 +
        10 * w.w809109 * (2 * (4 * w.w809109 * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) + 30 * (D.w454187.T ^ 20)⁻¹ + E₀ + (D.w454187.T ^ 20)⁻¹) * w731930 := w365566
  have hM' : 2 * ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ w591178 + 2 * B₁ + B₂ + 100 * w.w809109 * w452652 * Real.log (100 * w452652 / (D.w454187.T ^ 20)⁻¹) +
      100 * w.w809109 ^ 3 * (22 * w452652 + 56) * Real.log (100 * w.w809109 * (22 * w452652 + 56) * (2 * w053045 + 2 * B₁ +
          100 * w.w809109 * w452652 * Real.log (100 * w452652 / (D.w454187.T ^ 20)⁻¹) + B₂ + 3) / (D.w454187.T ^ 20)⁻¹) ^ 2 ≤ (D.N : ℝ) * D.g.β := hM
  have w748181 : 30 * (D.w454187.T ^ 20)⁻¹ * w731930 + 10 * w.w809109 * (2 * (4 * w.w809109 * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) +
      30 * (D.w454187.T ^ 20)⁻¹ + E₀ + (D.w454187.T ^ 20)⁻¹) * w731930 ≤ (D.N : ℝ) * ((∑ p ∈ D.Ps, w.w866283 p * ((Fintype.card κ : ℝ) * (80 * w.w809109 ^ 2 * D.ε * D.w037696 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) + (∑ p ∈ D.P₂, w.w866283 p * ((Fintype.card κ : ℝ) * (80 * w.w809109 ^ 2 * D.ε * D.w037696 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3)))) := w600426
  have w586911 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.w866283 p * (∑ α, ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) ≤ (D.N : ℝ) * (∑ p ∈ D.Ps, w.w866283 p * (∑ α, ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.w866283 p * (∑ α, (((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.w866283 p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.w809109 ^ 2 * D.ε * D.w282358 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) -
      (∑ p ∈ D.Ps, w.w866283 p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.w454187.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.w454187.T)) - (D.N : ℝ) * (∑ p ∈ D.Ps, w.w866283 p * ((Fintype.card κ : ℝ) * (80 * w.w809109 ^ 2 * D.ε * D.w037696 p * Real.sqrt D.z + D.g.β / D.sc.T ^ 3))) := by linarith only [hW, e1, e2]
  have w651658 : (D.N : ℝ) * (∑ p ∈ D.Ps, w.w866283 p * (∑ α, ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z)))) + (D.N : ℝ) * (∑ p ∈ D.Ps, w.w866283 p * (∑ α, (((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z)))) ≤ (D.N : ℝ) * D.w231127 + (D.N : ℝ) * D.w183586 -
      (D.N : ℝ) * (∑ p ∈ D.P₂, w.w866283 p * (∑ α, ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z)))) - (D.N : ℝ) * (∑ p ∈ D.P₂, w.w866283 p * (∑ α, (((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z)))) + (2 * ((D.N : ℝ) * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ w591178 + 2 * B₁ + B₂ + 100 * w.w809109 * w452652 * Real.log (100 * w452652 / (D.w454187.T ^ 20)⁻¹) +
      100 * w.w809109 ^ 3 * (22 * w452652 + 56) * Real.log (100 * w.w809109 * (22 * w452652 + 56) * (2 * w053045 + 2 * B₁ +
          100 * w.w809109 * w452652 * Real.log (100 * w452652 / (D.w454187.T ^ 20)⁻¹) + B₂ + 3) / (D.w454187.T ^ 20)⁻¹) ^ 2) + (30 * (D.w454187.T ^ 20)⁻¹ * w731930 + 10 * w.w809109 * (2 * (4 * w.w809109 * (D.ε + 1 / D.sc'.T) * Real.sqrt ((Fintype.card κ : ℝ) * (D.N : ℝ))) +
      30 * (D.w454187.T ^ 20)⁻¹ + E₀ + (D.w454187.T ^ 20)⁻¹) * w731930) + (∑ p ∈ D.Ps, w.w866283 p * (∑ α, (D.N : ℝ) * (D.s α p * (Real.log (p.1.P : ℕ) + 3 * D.g.η) + 200 * D.sc.n * Real.log (D.g.β * D.w454187.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)) + D.g.β / D.w454187.T)) + (∑ p ∈ D.P₂, w.w866283 p * (D.a₂ * ((Fintype.card κ : ℝ) * (D.N : ℝ) / D.w454187.T + D.w454187.T ^ 9 / (2 * ρ)))) := by
    linarith only [w201820]
  have step3 : -((D.N : ℝ) * (∑ p ∈ D.P₂, w.w866283 p * (∑ α, ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z))))) - (D.N : ℝ) * (∑ p ∈ D.P₂, w.w866283 p * (∑ α, (((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) - (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z)))) ≤
      -((D.N : ℝ) * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((1 - D.g.η) * ∑ α, ((D.g.β * Real.exp (D.w563421 α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η)))))) + 2 * ((D.N : ℝ) * (Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ((Fintype.card κ : ℝ) * (D.g.β / D.sc'.T + 400 * w.w809109 * D.ε * D.a₂ * Real.sqrt D.z)))) := by
    linarith only [w951023, w966270]
  refine le_of_mul_le_mul_left ?_ w595136
  show (D.N : ℝ) * (∑ p ∈ D.Ps, w.w866283 p * (∑ α, ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.s α p) (p.1.P : ℕ) + ((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.s α p) (p.1.P : ℕ) - D.s α p * Real.log (p.1.P : ℕ)))) ≤ (D.N : ℝ) * (D.w231127 + D.w183586 - (1 - D.g.η) * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) * ∑ α, ((D.g.β * Real.exp (D.w563421 α * D.g.η)) - (D.g.β * Real.exp (D.iA α * D.g.η))) + (∑ p ∈ D.Ps, w.w866283 p * (∑ α, (3 * D.g.β / D.sc.T + 10 ^ 4 * w.w809109 ^ 2 * D.ε * D.w282358 p * Real.sqrt D.z + 3 * D.g.η * D.s α p + c * D.sc.n * Real.log (D.g.β * D.sc.T) * (D.g.β * Real.exp (D.iA α * D.g.η)) / (p.1.P : ℕ)))) +
    (Fintype.card κ : ℝ) * (10 ^ 4 * w.w809109 ^ 2 * D.ε * D.a₂ * Real.sqrt D.z * Real.log ((∏ Q ∈ D.Qs, (Q : ℕ) : ℕ) : ℝ) + D.a₂ + 10 * D.g.β))
  rw [w235662] at w748181
  linarith only [w651658, step3, hM', w748181, w099026, w415327, w586911]

end w656129
end w883580.Field.v690086
