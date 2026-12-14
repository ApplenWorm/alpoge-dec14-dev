module
public import P.M25680
public import P.M06080
public import P.M58017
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

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {w255117 : κ → ℕ} [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734]

namespace w600696

namespace w107402

theorem w731650 (hH : w416668 L) (hR : w327258 L) :
    ∃ cF : ℕ, ∀ {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {w255117 : κ → ℕ}
      [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734] (D : w656129 w c c₁ k κ w255117 w875734), cF ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : w816080, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.w454187.T → w.w451918 cF s D.g →
    ∀ (J : ∀ α, w.w464112 s (D.M α) (fun τ' => (w148808 D.σ (D.g.w368565 (D.iA α) (D.w563421 α)) ((D.w785716 α).w924992 (D.iA α)) τ').w321324)) (α : κ) (Y : w131897 → w778835 w.D (D.M α)), w369767 Y →
      w530770 (w.w713064 (J α) Y) (w851296 w.W fun o => w909024 (w.v072991 1) D.N₀ (w.w623945 1 Y o)) ≤ 1 / s.T := by
  obtain ⟨cf, hcf⟩ := w883580.Field.v690086.v169393 hH hR
  refine ⟨cf, ?_⟩
  intro w c c₁ k κ _ _ w255117 _ w875734 _ D hcF hk hc s hsn hsY w941848 w080981 J α Y w388665
  have w857782 : (1 : ℝ) ≤ D.sc.T := le_trans (by norm_num) D.sc.w487912
  have w404670 : (0 : ℝ) < D.sc.T := lt_of_lt_of_le (by norm_num) D.sc.w487912
  have w293186 : s.T = D.sc.T ^ k := w941848.trans D.w717015.2.2.2.2.1
  have w438916 : D.sc.T ≤ s.T := by rw [w293186]; exact le_self_pow₀ w857782 (by omega)
  have w860707 : k * cf ≤ c := le_trans (Nat.mul_le_mul_left k hcF) (le_trans (Nat.le_succ _) hc)
  obtain ⟨⟨⟨_, _⟩, _, _, w874779, _⟩, _⟩ := D.w654594
  have w195375 : 1 ≤ D.g.β := le_trans (one_le_pow₀ w857782) w874779
  have w813904 : 1 ≤ D.g.β * D.sc.T := by nlinarith
  have w094685 : (1 : ℝ) ≤ (D.q₀ : ℕ) := by exact_mod_cast D.q₀.2.one_lt.le
  have hu1 : (1 : ℝ) ≤ D.u α := by
    refine le_trans ?_ (D.w990192 α)
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ w857782)
      (Real.one_le_rpow w094685 (div_nonneg (by positivity) (Nat.cast_nonneg _)))
  obtain ⟨w467514, w571671, w858620⟩ := D.tiles α
  obtain ⟨C, hC⟩ := w063380 (D.w785716 α) D.σ (n := s.n) D.w755441 w467514 w571671 w858620 (D.w148122 α) (D.w467817 α)
    (by rw [hsn]; exact D.w111066 α) s.w098468
  have w370961 : Real.exp ((D.Lp : ℝ) * D.g.η) ≤ ((D.p₀.1.P : ℕ) : ℝ) * (1 - 1 / s.T) := by
    rw [D.w238391]
    refine D.w614845.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
    have : 1 / s.T ≤ 1 / D.sc.T := one_div_le_one_div_of_le w404670 w438916
    linarith
  have hst : ∀ τ', (w148808 D.σ (D.g.w368565 (D.iA α) (D.w563421 α)) ((D.w785716 α).w924992 (D.iA α)) τ').w321324 =
      (C.S ((D.w785716 α).n + 1) τ').w321324 := by
    intro τ'
    funext m μ
    unfold v088177.w321324
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hC τ', C.w514851]
    rfl
  have : NeZero (D.N₀ * D.u α) := w978705 D α
  let J' : w.w464112 s (D.N₀ * D.u α) (fun τ' => ((C.mono w370961).S ((D.w785716 α).n + 1) τ').w321324) :=
    fun τ' => Classical.choose (w883580.Field.v690086.w178017.w514595.w763895 w (J α τ') (hst τ'))
  have hJ' : ∀ τ', (J' τ').Y = (J α τ').Y := fun τ' =>
    Classical.choose_spec (w883580.Field.v690086.w178017.w514595.w763895 w (J α τ') (hst τ'))
  have w638761 : w.w713064 J' Y = w.w713064 (J α) Y := by
    unfold w178017.w713064
    simp only [hJ']
  rw [← w638761]
  refine hcf w s D.g w080981 D.p₀ ?_ ?_ ((D.w785716 α).n + 1) 1 D.σ ?_ (C.mono w370961) D.N₀ (D.u α) ?_ ?_ ?_ ?_ ?_ J' Y w388665
  · rw [D.w238391]; exact D.w116731
  · rw [D.w238391]; exact D.w993878.trans w438916
  · have := D.w111066 α
    omega
  · show 1 ≤ ∏ Q ∈ D.Qs, (Q : ℕ)
    exact Nat.succ_le_of_lt (Finset.prod_pos fun (Q : Nat.Primes) _ => Q.2.pos)
  · rw [D.w238391]
    show Nat.Coprime (∏ Q ∈ D.Qs, (Q : ℕ)) _
    exact Nat.Coprime.prod_left fun Q hQ =>
      (Nat.coprime_primes Q.2 D.q₀.2).2 fun h => (D.w552826 Q hQ).2.1 (Subtype.ext h)
  · rw [D.w238391]
    refine le_trans ?_ (D.w990192 α)
    push_cast
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    rw [w293186, ← pow_mul]
    exact pow_le_pow_right₀ w857782 w860707
  · rw [hsY, hsn, w293186]
    have h0 := D.w890196
    have w424931 : (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2)) ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) := by
      calc (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2))
          ≤ ((D.g.β * D.sc.T) ^ k) ^ (cf * (D.sc.n + 2)) := by
            refine pow_le_pow_left₀ (mul_nonneg D.g.w751549.le (pow_nonneg w404670.le _)) ?_ _
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_right (le_self_pow₀ w195375 (by omega)) (pow_nonneg w404670.le _)
        _ = (D.g.β * D.sc.T) ^ (k * (cf * (D.sc.n + 2))) := by rw [← pow_mul]
        _ ≤ (D.g.β * D.sc.T) ^ (c * (D.sc.n + 2)) :=
            pow_le_pow_right₀ w813904 (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ w860707)
    have hN : ((D.N₀ : ℕ) : ℝ) ≤ ((D.N₀ * D.u α : ℕ) : ℝ) := by
      push_cast
      exact le_mul_of_one_le_right (Nat.cast_nonneg _) hu1
    have hA : 0 ≤ (D.g.β * D.sc.T ^ k) ^ (cf * (D.sc.n + 2)) :=
      pow_nonneg (mul_nonneg D.g.w751549.le (pow_nonneg w404670.le _)) _
    rcases le_or_gt 0 (D.sc.Y ^ D.sc.n) with hY | hY
    · exact le_trans (mul_le_mul_of_nonneg_left w424931 hY) (le_trans h0 hN)
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hY.le hA) (Nat.cast_nonneg _)
  · have hm0 : 1 ≤ w.m0 := Nat.one_le_iff_ne_zero.2 (w106523 D).out
    have hv₁ : 1 ≤ D.v₁ := Nat.one_le_iff_ne_zero.2 (w890193 D).out
    have hv' : 1 ≤ D.v' α := Nat.one_le_iff_ne_zero.2 (w092832 D α).out
    have e : w875734 = w.m0 * (∏ Q ∈ D.Qs, (Q : ℕ)) * D.u α * D.v₁ * D.v' α :=
      (D.w228705 α).trans (congrArg (· * D.v' α) (D.w387922 α))
    have hle : D.N₀ * D.u α ≤ w875734 := by
      refine le_of_le_of_eq ?_ e.symm
      calc D.N₀ * D.u α = 1 * D.N₀ * D.u α * 1 * 1 := by ring
        _ ≤ w.m0 * D.N₀ * D.u α * D.v₁ * D.v' α :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hm0 le_rfl) le_rfl) hv₁) hv'
    have hpos : (0 : ℝ) < ((D.N₀ * D.u α : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    have w463900 : Real.log ((D.N₀ * D.u α : ℕ) : ℝ) ≤ Real.log (w875734 : ℝ) :=
      Real.log_le_log hpos (by exact_mod_cast hle)
    calc (Fintype.card w.D : ℝ) * Real.log ((D.N₀ * D.u α : ℕ) : ℝ)
        ≤ (Fintype.card w.D : ℝ) * Real.log (w875734 : ℝ) := mul_le_mul_of_nonneg_left w463900 (Nat.cast_nonneg _)
      _ ≤ D.z := D.w664846
      _ ≤ D.sc.T := D.w687568
      _ ≤ s.T := w438916


theorem w724630 (D : w656129 w c c₁ k κ w255117 w875734) (X : κ × Fin D.N → w131897 → w778835 w.D w875734)
    (hX : w369767 (fun o i => X i o)) (i : κ × Fin D.N) : w369767 (w998654 D X i) := by
  haveI := w106523 D
  have hA : ∀ j : κ × Fin D.N, w255117 j.1 = w.m0 * D.M j.1 * D.v₁ := fun j => by
    rw [D.w387922 j.1]
    show _ = w.m0 * ((∏ Q ∈ D.Qs, (Q : ℕ)) * D.u j.1) * D.v₁
    ring
  have hq : ∀ j : κ × Fin D.N, w875734 = w255117 j.1 * D.v' j.1 := fun j => D.w228705 j.1
  have ht := w883580.Field.w978678 (M := fun j : κ × Fin D.N => D.M j.1)
    (v' := fun j : κ × Fin D.N => D.v' j.1) (w255117 := fun j : κ × Fin D.N => w255117 j.1) hA hq hX
  have hi := (w834876.1 ht).1 i
  exact (w250976 (E := w998654 D X i)
    (E' := fun o => w521362 w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o))).1 hi |>.1

end w107402

theorem w532879 (hH : w416668 L) (hR : w327258 L) :
    ∃ cF : ℕ, ∀ {w : w178017 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ] {w255117 : κ → ℕ}
      [∀ α, NeZero (w255117 α)] {w875734 : ℕ} [NeZero w875734] (D : w656129 w c c₁ k κ w255117 w875734), cF ≤ c₁ → 20 * c₁ + 2 ≤ k →
      k * c₁ + 1 ≤ c → ∀ s : w816080, s.n = D.sc.n → s.Y = D.sc.Y → s.T = D.w454187.T → w.w451918 cF s D.g →
    ∀ (J : ∀ α, w.w464112 s (D.M α) (fun τ' => (w148808 D.σ (D.g.w368565 (D.iA α) (D.w563421 α)) ((D.w785716 α).w924992 (D.iA α)) τ').w321324)) (X : κ × Fin D.N → w131897 → w778835 w.D w875734), w369767 (fun o i => X i o) →
    ∀ i : κ × Fin D.N,
      w530770 (w.w713064 (J i.1) (w998654 D X i)) (w851296 w.W fun o => w909024 (w.v072991 1) D.N₀ (w.w623945 1 (w998654 D X i) o)) ≤ 1 / s.T := by
  obtain ⟨cf, hcf⟩ := w107402.w731650 hH hR
  refine ⟨cf, ?_⟩
  intro w c c₁ k κ _ _ w255117 _ w875734 _ D hcF hk hc s hsn hsY w941848 w080981 J X hX i
  exact hcf D hcF hk hc s hsn hsY w941848 w080981 J i.1 (w998654 D X i) (w107402.w724630 D X hX i)

end w600696
end w883580.Field.v690086
