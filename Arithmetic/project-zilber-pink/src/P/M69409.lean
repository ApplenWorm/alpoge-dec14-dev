module
public import P.M73080
public import P.M51206
public import P.M71675
public import P.M35818
public import P.M02033
public import P.M42796
public import P.M68529

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace w883580.Field.v690086
open w357961 w357961.w080701 w903466 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w656129

open Classical in
theorem w838481 (hC : w354439 L) :
    ∃ w591178 : ℕ, ∀ {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {w255117 : κ → ℕ}
      [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734] (D : w656129 w c c₁ k κ w255117 w875734), w591178 ≤ c₁ → 20 * c₁ + 1 ≤ c →
    ∀ X : κ × Fin D.N → w131897 → w778835 w.D w875734, w369767 (fun o i => X i o) →
    let R₁ := (D.N * D.R * D.sc'.T) ^ w591178
    let m₁ := (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ w591178
    ∃ w989778 w201393 : w.W.M.F,
      w.IsRat w989778 R₁ (D.N * D.w231127 + R₁) ∧
      dist w989778 (w.v377735 (fun i : κ × Fin D.N => D.w412579 i.1) (fun i o => w035907 (w255117 i.1) (X i o))) ≤
        4 * w.w809109 * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) ∧
      w.w664959 (D.ν X) w989778 ≤ D.N * (D.w231127 - ∑ p ∈ D.Ps ∪ D.P₂, w.w866283 p * ∑ α,
        ((D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) -
          D.g.β / D.sc'.T - 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z)) + m₁ ∧
      w.IsRat w201393 R₁ (D.N * D.w183586 + R₁) ∧
      dist w201393 (w.v377735 (fun i : κ × Fin D.N => D.JB i.1) X) ≤
        4 * w.w809109 * (D.ε + 1 / D.sc'.T) * Real.sqrt (Fintype.card κ * D.N) ∧
      w.w664959 (D.ν X) w201393 ≤ D.N * (D.w183586 - ∑ p ∈ D.Ps ∪ D.P₂, w.w866283 p * ∑ α,
        (((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) -
          D.g.β / D.sc'.T - 400 * w.w809109 * D.ε * D.w037696 p * Real.sqrt D.z)) + m₁ := by

  obtain ⟨c0, hS⟩ := hC
  refine ⟨c0 + 1, ?_⟩
  intro w c c₁ k κ _ _ w255117 _ w875734 _ D w772902 hc X hX R₁ m₁
  obtain ⟨w399353, hn', w888618, hY', hT', hτ', w002486, -, -, w681963, hG', w199666, w611030⟩ := D.inner'
  have w879478 : (100 : ℝ) ≤ D.sc.T := D.sc.w487912
  have w857782 : (1 : ℝ) ≤ D.sc.T := by linarith only [w879478]
  have w404670 : (0 : ℝ) < D.sc.T := by linarith only [w879478]
  have hTT' : D.sc.T ≤ D.sc'.T := by rw [hT']; exact le_self_pow₀ w857782 (by norm_num)
  have w783926 : (1 : ℝ) ≤ D.sc'.T := le_trans w857782 hTT'
  have w388132 : (0 : ℝ) < D.sc'.T := by linarith only [w783926]
  have w971392 : D.sc.T ^ c ≤ D.g.β := D.w654594.1.2.2.2.1
  have w195375 : (1 : ℝ) ≤ D.g.β := le_trans (one_le_pow₀ w857782) w971392
  have w814361 : (0 : ℝ) < D.g.β := by linarith only [w195375]
  have w813904 : (1 : ℝ) ≤ D.g.β * D.sc.T := one_le_mul_of_one_le_of_one_le w195375 w857782
  have hc1 : 1 ≤ c₁ := by omega
  have w722820 : (1 : ℝ) ≤ D.sc.Y := by linarith only [D.sc.w581903]
  have w597482 : (0 : ℝ) ≤ D.sc.Y := by linarith only [w722820]
  have w736210 : (0 : ℝ) ≤ D.sc.G := by linarith only [D.sc.w935568, w879478]
  have hee : D.sc.e ≤ D.sc'.e := le_trans (le_mul_of_one_le_left D.sc.w126749.le (one_le_pow₀ w783926)) w681963
  have w633919 : D.sc.G ≤ D.sc'.G := le_trans (le_mul_of_one_le_left w736210 (one_le_pow₀ w783926)) hG'
  have w951789 : (Fintype.card w.D : ℝ) ≤ w.w809109 := w.w949725.w242273
  have w387251 : (100 : ℝ) ≤ w.w809109 := w.w949725.hundred
  have w958299 : (Fintype.card w.D : ℝ) ≤ D.sc.T := by
    have w754179 : w.w809109 ^ 10 ≤ D.sc.T := D.w654594.2.2.2
    have : w.w809109 ≤ w.w809109 ^ 10 := le_self_pow₀ (by linarith only [w387251]) (by norm_num)
    linarith only [w951789, this, w754179]
  have w110546 : (1 : ℝ) ≤ (Fintype.card w.D : ℝ) := by exact_mod_cast w.v304463
  have w598897 : D.N₀ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun Q _ => Q.2.ne_zero
  have w299320 : w.m0 ≠ 0 := w.w949725.w768198.ne'
  have w073011 : (1 : ℝ) ≤ D.v₁ := le_trans (one_le_pow₀ w857782) D.w534654
  have w424446 : D.v₁ ≠ 0 := by
    intro h; rw [h] at w073011; norm_num at w073011
  have w916748 : ∀ α, w255117 α = w.m0 * D.N₀ * D.u α * D.v₁ := D.w387922
  have hu0 : ∀ α, D.u α ≠ 0 := fun α h => NeZero.ne (w255117 α) (by rw [w916748 α, h]; ring)
  have w619794 : ∀ α, D.v' α ≠ 0 := fun α h => NeZero.ne w875734 (by rw [D.w228705 α, h, mul_zero])
  haveI : NeZero w.m0 := ⟨w299320⟩
  haveI : NeZero D.v₁ := ⟨w424446⟩
  haveI w229801 : ∀ α, NeZero (D.M α) := fun α => ⟨mul_ne_zero w598897 (hu0 α)⟩
  haveI w647391 : ∀ α, NeZero (D.v' α) := fun α => ⟨w619794 α⟩
  have w742908 : ∀ α, w255117 α = D.Ω α * D.v₁ := fun α => by
    rw [w916748 α]; simp only [w656129.Ω, w656129.M]; ring
  have w225238 : ∀ α, 1 ≤ D.Ω α := fun α => Nat.one_le_iff_ne_zero.mpr
    (mul_ne_zero w299320 (mul_ne_zero w598897 (hu0 α)))
  have w607947 : ∀ α, (D.N₀ : ℝ) ≤ w255117 α := fun α => by
    have : D.N₀ ≤ w255117 α := by
      rw [w916748 α]
      calc D.N₀ ≤ w.m0 * D.N₀ := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero w299320)
        _ ≤ w.m0 * D.N₀ * D.u α := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (hu0 α))
        _ ≤ w.m0 * D.N₀ * D.u α * D.v₁ := Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero w424446)
    exact_mod_cast this
  have w329899 : ∀ α, (w255117 α : ℝ) ≤ w875734 := fun α => by
    have : w255117 α ≤ w875734 := by rw [D.w228705 α]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (w619794 α))
    exact_mod_cast this
  have w619423 : D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ c ≤ (D.N₀ : ℝ) := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w813904 ?_) (pow_nonneg w597482 _)) D.w890196
    exact Nat.le_mul_of_pos_right _ (by omega)
  have w515559 : D.sc.Y ≤ D.sc.Y ^ D.sc.n := le_self_pow₀ w722820 (by have := D.sc.w098468; omega)
  have w237152 : (D.g.β * D.sc'.T) ^ c0 ≤ (D.g.β * D.sc.T) ^ c := by
    rw [hT']
    have hb20 : D.g.β * D.sc.T ^ 20 ≤ (D.g.β * D.sc.T) ^ 20 := by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_right (le_self_pow₀ w195375 (by norm_num)) (by positivity)
    exact le_trans (pow_le_pow_left₀ (by positivity) hb20 c0)
      (by rw [← pow_mul]; exact pow_le_pow_right₀ w813904 (by omega))
  have w056306 : D.sc'.T ^ c0 ≤ D.sc.T ^ c := by
    rw [hT', ← pow_mul]; exact pow_le_pow_right₀ w857782 (by omega)
  have w754179 : (10 : ℝ) * Fintype.card w.D * D.g.β ≤ (D.g.β * D.sc.T) ^ c := by
    have h2 : (D.g.β * D.sc.T) ^ 2 ≤ (D.g.β * D.sc.T) ^ c := pow_le_pow_right₀ w813904 (by omega)
    have h3 : 10 * Fintype.card w.D * D.g.β ≤ (D.g.β * D.sc.T) ^ 2 := by
      have h4 : (10 : ℝ) * Fintype.card w.D * D.g.β ≤ 10 * D.sc.T * D.g.β := by gcongr
      have h5 : D.sc.T ≤ D.g.β * D.sc.T := le_mul_of_one_le_left w404670.le w195375
      have w911673 : 10 * (D.g.β * D.sc.T) ≤ (D.g.β * D.sc.T) * (D.g.β * D.sc.T) :=
        mul_le_mul_of_nonneg_right (by linarith only [h5, w879478]) (by positivity)
      calc (10 : ℝ) * Fintype.card w.D * D.g.β ≤ 10 * D.sc.T * D.g.β := h4
        _ = 10 * (D.g.β * D.sc.T) := by ring
        _ ≤ (D.g.β * D.sc.T) ^ 2 := by rw [sq]; exact w911673
    linarith only [h2, h3]
  have w710847 : ∀ x : ℝ, (D.N₀ : ℝ) ≤ x → 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n ≤ D.sc'.τ * x := by
    intro x hx
    have w332909 : 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β ≤ x := by
      refine le_trans ?_ (le_trans w619423 hx)
      calc 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β = D.sc.Y ^ D.sc.n * (10 * Fintype.card w.D * D.g.β) := by
            ring
        _ ≤ D.sc.Y ^ D.sc.n * (D.g.β * D.sc.T) ^ c := mul_le_mul_of_nonneg_left w754179 (pow_nonneg w597482 D.sc.n)
    calc 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n
          = D.g.β⁻¹ * (10 * Fintype.card w.D * D.sc.Y ^ D.sc.n * D.g.β) := by field_simp
      _ ≤ D.sc'.τ * x := mul_le_mul w002486 w332909 (by positivity) (le_trans (by positivity) w002486)
  have hA' : ∀ α, ∃ J' : w.w514595 D.w080718 1 (w255117 α) (D.g.w368565 (D.iA α) (D.w563421 α)).w321324, J'.Y = (D.w412579 α).Y := by
    intro α
    obtain ⟨J₁, hJ₁⟩ := w178017.w514595.v746314 w (D.w412579 α) (sc' := D.w080718)
      (D.ω₁'.trans (w399353.trans D.ω₁.symm)) (D.n₁'.trans D.n₁.symm) (D.w200092.trans (w888618.trans D.lo₁.symm))
      (D.Y₁'.trans (hY'.trans D.Y₁.symm)) (by rw [D.T₁, D.T₁']; exact hTT') (by rw [D.e₁, D.e₁']; exact hee)
      (by rw [D.G₁, D.w315772]; exact w633919) (by rw [D.τ₁, D.τ₁']; exact hτ')
      (by
        rw [D.Y₁', D.n₁', D.τ₁', hY']
        have := w710847 (w255117 α) (w607947 α)
        have w275508 : 10 * (Fintype.card w.D : ℝ) * D.sc.Y ^ 1 ≤ 10 * Fintype.card w.D * D.sc.Y ^ D.sc.n := by
          rw [pow_one]; gcongr
        linarith only [this, w275508])
    obtain ⟨J₂, w328581⟩ := w178017.w514595.w763895 w J₁ (D.g.w858808 (D.tiles α).2.2).symm
    exact ⟨J₂, w328581.trans hJ₁⟩
  choose w824892 w436411 using hA'
  have hB' : ∀ α, ∃ J' : w.w514595 D.sc' D.σ w875734 ((D.w785716 α).w924992 (D.iA α)).w321324, J'.Y = (D.JB α).Y := by
    intro α
    obtain ⟨J₁, hJ₁⟩ := w178017.w514595.v746314 w (D.JB α) (sc' := D.sc') w399353 hn' w888618 hY' hTT' hee w633919 hτ'
      (by rw [hY', hn']; exact w710847 w875734 (le_trans (w607947 α) (w329899 α)))
    obtain ⟨J₂, w328581⟩ := w178017.w514595.w763895 w J₁
      ((D.w785716 α).w469412 (le_trans (D.tiles α).2.1 (D.tiles α).2.2)).symm
    exact ⟨J₂, w328581.trans hJ₁⟩
  choose w343306 w080586 using hB'
  have w868703 : w.w451918 c0 D.w080718 D.g :=
    w178017.w451918.mono w (by omega) (w178017.w451918.w235050 w w611030 D.ω₁' D.T₁' D.e₁' D.τ₁' D.w200092 D.Y₁')
  have w648903 : w.w451918 c0 D.sc' D.g := w178017.w451918.mono w (by omega) w611030
  have w889387 : D.R ≤ D.sc'.G := by
    calc D.R ≤ D.R ^ c := le_self_pow₀ D.w374580 (by omega)
      _ ≤ D.g.β := D.w386130
      _ ≤ D.g.β * D.sc'.T := le_mul_of_one_le_right w814361.le w783926
      _ ≤ (D.g.β * D.sc'.T) ^ c₁ := le_self_pow₀ (one_le_mul_of_one_le_of_one_le w195375 w783926) (by omega)
      _ ≤ D.sc'.G := w199666
  have w118144 : D.z ≤ D.sc'.T := le_trans D.w687568 hTT'
  have w961026 : (1 : ℝ) ≤ w875734 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne w875734)
  have w333658 : 0 ≤ D.z := le_trans (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg w961026)) D.w664846
  have w439582 : (Fintype.card κ : ℝ) ≤ D.sc'.T := le_trans D.card_le hTT'
  have w162129 : ∀ α, (D.Ω α : ℝ) * D.sc'.T ^ c0 ≤ w255117 α := fun α => by
    rw [w742908 α]; push_cast
    exact mul_le_mul_of_nonneg_left (le_trans w056306 D.w534654) (Nat.cast_nonneg _)
  have w436051 : ∀ α, (D.Ω α : ℝ) * D.sc'.T ^ c0 ≤ w875734 := fun α => le_trans (w162129 α) (w329899 α)
  have hPs : ∀ p ∈ D.Ps ∪ D.P₂, ((p.1.P : ℕ) : ℝ) ≤ D.sc'.T := by
    intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · have h1 : (1 : ℝ) ≤ ((p.1.P : ℕ) : ℝ) := by exact_mod_cast p.1.P.2.one_lt.le
      exact le_trans (le_self_pow₀ h1 w.v598649.ne') (le_trans (D.w890233 p hp).2.2.1 hTT')
    · exact le_trans ((D.w552826 _ ((w178594 D.Qs p).1 hp)).2.2.1) hTT'
  obtain ⟨π, hπ⟩ := D.w455671 hc
  have hπ' : ∀ p ∈ D.Ps ∪ D.P₂, p.1.ι (π p) = 0 ∧ π p ≠ 0 ∧
      NumberField.house ((π p : 𝓞 L) : L) ≤ D.sc'.T ∧ NumberField.house ((π p : L)⁻¹) ≤ D.sc'.T ∧
      D.w663594 p ≠ ⊥ ∧ D.w663594 p ≤ Ideal.span {π p} ∧
      ∀ α, D.sc'.T ^ c0 * ((Ideal.absNorm (D.w663594 p) : ℝ)) ^ ((1 : ℝ) / Fintype.card w.D) ≤ D.Ω α := by
    intro p hp
    obtain ⟨h1, h2, h3, h4, h5, w911673, h7⟩ := hπ p hp
    refine ⟨h1, h2, h3, h4, h5, w911673, fun α => le_trans ?_ (h7 α)⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ w783926 (by omega))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have w036893 : ∀ α p, D.w392112 α p = 0 ∨ D.g.β / D.sc'.T ≤ D.w392112 α p ∧ D.w392112 α p ≤ D.g.β * D.sc'.T := by
    intro α p
    have w157548 : D.g.β / D.sc'.T ≤ D.g.β / D.sc.T := div_le_div_of_nonneg_left w814361.le w404670 hTT'
    have hmul : D.g.β * D.sc.T ≤ D.g.β * D.sc'.T := mul_le_mul_of_nonneg_left hTT' w814361.le
    unfold w656129.w392112
    split_ifs
    · rcases D.w196681 α p with h | ⟨h3, h4⟩
      · exact Or.inl h
      · exact Or.inr ⟨le_trans w157548 h3, le_trans h4 hmul⟩
    · exact Or.inr ⟨le_trans w157548 D.w232772, le_trans D.w628292 hmul⟩
    · exact Or.inl rfl
  have w377699 : ∀ α p, D.w392112 α p ≤ D.w037696 p := by
    intro α p
    unfold w656129.w392112 w656129.w037696
    split_ifs
    · exact D.w042251 α p
    · exact le_rfl
    · exact le_rfl
  have w055395 : ∀ p, 0 ≤ D.w037696 p := by
    intro p
    unfold w656129.w037696
    split_ifs
    · exact D.w509979 p
    · exact le_trans (div_nonneg w814361.le w404670.le) D.w232772
    · exact le_rfl
  have w690640 : D.sc'.T ^ c0 ≤ D.N := le_trans (pow_le_pow_right₀ w783926 (by omega)) D.w265841
  have w205049 : (D.N : ℝ) ≤ D.g.β := by
    have h1 : D.sc'.T ^ c₁ + 1 ≤ D.sc.T ^ c := by
      rw [hT', ← pow_mul]
      have h2 : (1 : ℝ) ≤ D.sc.T ^ (20 * c₁) := one_le_pow₀ w857782
      have h3 : D.sc.T ^ (20 * c₁ + 1) ≤ D.sc.T ^ c := pow_le_pow_right₀ w857782 hc
      have h4 : D.sc.T ^ (20 * c₁ + 1) = D.sc.T ^ (20 * c₁) * D.sc.T := pow_succ _ _
      nlinarith only [h2, h3, h4, w879478]
    linarith only [D.w880545, h1, w971392]
  have w508348 : ∀ α, Real.log (Fintype.card (w.D → ZMod (D.v' α))) ≤ D.z := by
    intro α
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) D.w664846
    have hv1 : (1 : ℝ) ≤ D.v' α := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (w619794 α)
    refine Real.log_le_log (by linarith only [hv1]) ?_
    have : D.v' α ≤ w875734 :=
      le_trans (Nat.le_mul_of_pos_left _ (NeZero.pos (w255117 α))) (D.w228705 α).symm.le
    exact_mod_cast this
  have w613116 : ∀ _ : κ, Real.log (Fintype.card Unit) ≤ D.z := fun _ => by simp [w333658]
  have w826553 : ∀ α, (Fintype.card w.D : ℝ) * Real.log (w255117 α) ≤ D.z := fun α =>
    le_trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast NeZero.pos (w255117 α)) (w329899 α))
      (Nat.cast_nonneg _)) D.w664846
  have w837082 : ∀ _ : κ, (Fintype.card w.D : ℝ) * Real.log w875734 ≤ D.z := fun _ => D.w664846
  have w556763 : ∀ α, D.w080718.Y ^ D.w080718.n * (D.g.β * D.w080718.T) ^ c0 ≤ w255117 α := by
    intro α
    rw [D.Y₁', D.n₁', D.T₁', hY', pow_one]
    exact le_trans (mul_le_mul w515559 w237152 (by positivity) (pow_nonneg w597482 _)) (le_trans w619423 (w607947 α))
  have w908358 : ∀ _ : κ, D.sc'.Y ^ D.sc'.n * (D.g.β * D.sc'.T) ^ c0 ≤ w875734 := by
    intro α
    rw [hY', hn']
    exact le_trans (mul_le_mul_of_nonneg_left w237152 (pow_nonneg w597482 _))
      (le_trans w619423 (le_trans (w607947 α) (w329899 α)))
  have hfA : ∀ α i, (D.g.w368565 (D.iA α) (D.w563421 α)).f i ≤ D.w080718.n := by
    intro α i; rw [D.n₁']; simp only [w566519.w368565]; split_ifs <;> omega
  have hfB : ∀ α i, ((D.w785716 α).w924992 (D.iA α)).f i ≤ D.sc'.n := by
    intro α i
    rw [hn']
    simp only [v298554.w924992, v298554.w721853]
    split_ifs
    · exact le_trans (Nat.sub_le _ _) (le_trans ((D.w785716 α).anti (Nat.zero_le i)) (D.w111066 α))
    · exact Nat.zero_le _
  have w458028 : ∀ α, (D.g.w368565 (D.iA α) (D.w563421 α)).w098372 (D.g.β * Real.exp (D.w563421 α * D.g.η)) := by
    intro α i _ _ hf
    simp only [w566519.w368565] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * D.g.η ≤ (D.w563421 α : ℝ) * D.g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi.2) D.g.w890138.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) w814361.le
    · exact absurd rfl hf
  have w506134 : ∀ α, ((D.w785716 α).w924992 (D.iA α)).w098372 (D.g.β * Real.exp (D.iA α * D.g.η)) := by
    intro α i _ _ hf
    simp only [v298554.w924992] at hf
    split_ifs at hf with hi
    · have : ((i : ℝ) + 1) * D.g.η ≤ (D.iA α : ℝ) * D.g.η :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hi) D.g.w890138.le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by exact_mod_cast this)) w814361.le
    · exact absurd rfl hf
  have w767853 : w369767 fun o (k : κ × Fin D.N) =>
      ((fun k o => w035907 (w255117 k.1) (X k o)) k o, (fun k o => w625435 (w255117 k.1) (D.v' k.1) (X k o)) k o) :=
    w122653 (m0 := w.m0) (v₁ := D.v₁) (M := fun k : κ × Fin D.N => D.M k.1)
      (v' := fun k : κ × Fin D.N => D.v' k.1) (w255117 := fun k : κ × Fin D.N => w255117 k.1)
      (fun k => by rw [w916748 k.1]; simp only [w656129.M]; ring) (fun k => D.w228705 k.1) hX
  have w109544 : w369767 fun o (k : κ × Fin D.N) => (X k o, (fun (_ : κ × Fin D.N) (_ : w131897) => ()) k o) :=
    w357961.w080701.w063112.w523873 hX
      (Equiv.piCongrRight fun _ : κ × Fin D.N => (Equiv.prodPUnit (w778835 w.D w875734)).symm)
  have hsupp : (D.ν X).supp = D.Ps ∪ D.P₂ := w137198 _ _
  have hnA : ∀ p ∈ D.Ps ∪ D.P₂, (D.ν X).n p = (w.v485645 p).v885041 (w381257 Finset.univ fun k : κ × Fin D.N =>
      (D.w392112 k.1 p).toNNReal • w851296 w.W (fun o => (Ideal.Quotient.mk (D.w663594 p)
        (w.w623945 1 (fun o => w035907 (w255117 k.1) (X k o)) o), w847494 (D.Ω k.1) (w035907 (w255117 k.1) (X k o)),
          w625435 (w255117 k.1) (D.v' k.1) (X k o)))) := by
    intro p hp
    rw [w656129.ν, w768452 _ hp]
    exact congrArg _ (D.w672788 hX hp).symm
  have hnB : ∀ p ∈ D.Ps ∪ D.P₂, (D.ν X).n p = (w.v485645 p).v885041 (w381257 Finset.univ fun k : κ × Fin D.N =>
      (D.w392112 k.1 p).toNNReal • w851296 w.W (fun o => (Ideal.Quotient.mk (D.w663594 p) (w.w623945 D.σ (X k) o),
        w847494 (D.Ω k.1) (X k o), ()))) := by
    intro p hp
    rw [w656129.ν, w768452 _ hp]
    exact congrArg _ (D.w623035 hX hp).symm
  obtain ⟨w989778, w532136, w450458, w313391⟩ := hS w D.w080718 D.g w868703 1 κ (by rw [D.T₁']; exact w439582)
    (fun α => D.g.w368565 (D.iA α) (D.w563421 α)) hfA (fun α => D.g.β * Real.exp (D.w563421 α * D.g.η)) w458028
    w255117 D.z w556763 w826553 (by rw [D.T₁']; exact w118144) w824892 D.R D.w231127 D.ε (w839363.w991359 w w436411 D.w751102)
    D.w374580 (by rw [D.w315772]; exact w889387) (by rw [D.w315772]; exact le_trans D.w734692 w633919) D.w130531 D.w421817
    D.Ω w225238 (by rw [D.T₁']; exact w162129) (D.Ps ∪ D.P₂) (by rw [D.T₁']; exact hPs) π D.w663594
    (by rw [D.T₁']; exact hπ') D.w392112 D.w037696 (by rw [D.T₁']; exact w036893) w377699 w055395 D.N
    (by rw [D.T₁']; exact w690640) w205049 (fun α => w.D → ZMod (D.v' α)) w508348
    (fun k o => w035907 (w255117 k.1) (X k o)) (fun k o => w625435 (w255117 k.1) (D.v' k.1) (X k o)) w767853 (D.ν X) hsupp hnA
  obtain ⟨w201393, w518648, w191712, w848404⟩ := hS w D.sc' D.g w648903 D.σ κ w439582
    (fun α => (D.w785716 α).w924992 (D.iA α)) hfB (fun α => D.g.β * Real.exp (D.iA α * D.g.η)) w506134
    (fun _ => w875734) D.z w908358 w837082 w118144 w343306 D.R D.w183586 D.ε (w839363.w991359 w w080586 D.w926647)
    D.w374580 w889387 (le_trans D.w533884 w633919) D.w130531 D.w421817
    D.Ω w225238 w436051 (D.Ps ∪ D.P₂) hPs π D.w663594 hπ' D.w392112 D.w037696 w036893 w377699 w055395 D.N w690640 w205049
    (fun _ => Unit) w613116 X (fun _ _ => ()) w109544 (D.ν X) hsupp hnB
  have w170916 : (1 : ℝ) ≤ D.N * D.R * D.sc'.T := by
    have hN1 : (1 : ℝ) ≤ D.N := by exact_mod_cast D.w161285
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN1 D.w374580) w783926
  have hR₁ : (D.N * D.R * D.sc'.T) ^ c0 ≤ R₁ := pow_le_pow_right₀ w170916 (Nat.le_succ _)
  have w502370 : (1 : ℝ) ≤ Real.log (D.g.β * D.sc'.G) := by
    have w005050 : (100 : ℝ) ≤ D.sc'.G := le_trans (le_trans w879478 hTT') D.sc'.w935568
    rw [Real.le_log_iff_exp_le (by positivity)]
    have := Real.exp_one_lt_d9
    nlinarith only [this, w005050, w195375]
  have hm₁ : (D.N * D.R * D.sc'.T * Real.log (D.g.β * D.sc'.G)) ^ c0 ≤ m₁ :=
    pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le w170916 w502370) (Nat.le_succ _)
  have w595570 : w.v377735 (fun k : κ × Fin D.N => w824892 k.1) (fun k o => w035907 (w255117 k.1) (X k o)) =
      w.v377735 (fun i : κ × Fin D.N => D.w412579 i.1) (fun i o => w035907 (w255117 i.1) (X i o)) := by
    simp only [w178017.v377735, w436411]
  have w146810 : w.v377735 (fun k : κ × Fin D.N => w343306 k.1) X = w.v377735 (fun i : κ × Fin D.N => D.JB i.1) X := by
    simp only [w178017.v377735, w080586]
  rw [D.T₁'] at w532136 w450458 w313391
  rw [D.w315772] at w313391
  rw [w595570] at w450458
  rw [w146810] at w191712
  exact ⟨w989778, w201393, Ext.IsRat.mono w532136 hR₁ (add_le_add le_rfl hR₁), w450458, le_trans w313391 (add_le_add le_rfl hm₁),
    Ext.IsRat.mono w518648 hR₁ (add_le_add le_rfl hR₁), w191712, le_trans w848404 (add_le_add le_rfl hm₁)⟩

theorem w145845 {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {w255117 : κ → ℕ}
    [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734] (D : w656129 w c c₁ k κ w255117 w875734) {p : v921748 L} (hp : p ∈ D.P₂) (α : κ) :
    (1 - D.g.η) * (D.g.β * Real.exp (D.w563421 α * D.g.η) - D.g.β * Real.exp (D.iA α * D.g.η)) ≤
        (D.g.w368565 (D.iA α) (D.w563421 α)).w464261 (D.g.β * Real.exp (D.w563421 α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) ∧
      0 ≤ ((D.w785716 α).w924992 (D.iA α)).w464261 (D.g.β * Real.exp (D.iA α * D.g.η)) (D.w392112 α p) (p.1.P : ℕ) := by
  have hnot : p ∉ D.Ps := fun h => Finset.disjoint_left.mp D.w810595 h hp
  have w036893 : D.w392112 α p = D.a₂ := by simp only [w392112, if_neg hnot, if_pos hp]
  have hQ : p.1.P ∈ D.Qs := (w178594 D.Qs p).1 hp
  have w404670 : (0 : ℝ) < D.sc.T := by linarith only [D.sc.w487912]
  have ha : 0 ≤ D.a₂ := le_trans (div_nonneg D.g.w751549.le w404670.le) D.w232772
  rw [w036893]
  refine ⟨(w222467 D.g (D.tiles α).2.2 ((D.w552826 _ hQ).2.2.2 α) (D.w066515 α)).1, ?_⟩
  unfold v088177.w464261
  refine Finset.sum_nonneg fun i _ => ?_
  exact mul_nonneg (mul_nonneg D.g.w890138.le (NNReal.coe_nonneg _))
    (le_min (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg D.g.w751549.le (Real.exp_pos _).le)) ha)

end w656129
end w883580.Field.v690086
