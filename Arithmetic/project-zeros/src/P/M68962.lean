module

public import P.M78906
public import P.M72443
public import P.M85243
public import P.M68732
public import P.M48366
public import P.M54249
public import P.M04769
public import P.M45505

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w243482

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

theorem w837374 {P : w189047} {m n : ℕ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η) (w387727 : η ≤ 1 / 50)
    (hmn : m ≤ n) (hP : P.v364617 m 0 (w771498.w355499 η)) : w081091 n (P.w321324 h η) (P.w321324 h η) ≤ m := by
  have w592256 : w081091 n (P.w321324 h η) (P.w321324 h η) = w081091 m (P.w321324 h η) (P.w321324 h η) := by
    unfold w081091
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : m ≤ j := by simpa using hj
    have hz : ∀ μ, P.w321324 h η j μ = 0 := by
      intro μ
      unfold w189047.w321324
      split_ifs
      · exact hP.2.2.1 j _ hj'
      · rfl
    simp [hz]
  rw [w592256]
  let g : w883580.w566519 := ⟨h, η, (w771498.w355499 η).toNat, hh, hη, w387727⟩
  have w782733 : g.w616240 (P.w321324 h η) := w189047.w744601 hP g le_rfl (Int.self_le_toNat _)
  have h1 : ∀ j μ, P.w321324 h η j μ ≤ 1 := by
    intro j μ
    unfold w189047.w321324
    split_ifs
    · exact hP.2.1 _ _
    · exact zero_le_one
  have hmeas := (w189047.w984150 hP h η).1
  refine (w796912 w782733 h1 hmeas).trans ?_
  have h0 : 0 ≤ Real.log 1.8 / η := div_nonneg (Real.log_nonneg (by norm_num)) hη.le
  have hK : ((w771498.w355499 η).toNat : ℝ) < Real.log 1.8 / η + 1 := by
    unfold w771498.w355499
    rw [Int.ceil_toNat]
    exact Nat.ceil_lt_add_one h0
  have hl : Real.log 1.8 ≤ 1.8 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have w491383 : ((w771498.w355499 η).toNat : ℝ) * η ≤ 1 := by
    have e1 : (Real.log 1.8 / η + 1) * η = Real.log 1.8 + η := by
      field_simp
    have := mul_lt_mul_of_pos_right hK hη
    rw [e1] at this
    linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  show (m : ℝ) * (((w771498.w355499 η).toNat : ℝ) * η) ≤ m
  nlinarith

theorem w781025 {sc : w816080} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {a : σ → w189047} {m : ℕ} (hT : 1 ≤ sc.T) (hh : 0 < h) (hη : 0 < η) (w387727 : η ≤ 1 / 50) (hmn : m ≤ sc.n)
    (ha : ∀ α, (a α).v364617 m 0 (w771498.w355499 η)) (ζ : ∀ α, w551197 w sc q ((a α).w321324 h η))
    (hζ : ∀ α, w648824.w464626 (ζ α)) (X : w131897 → ∀ _ : σ, ZMod q) (hX : w369767 X) :
    w225675 ((w889322.v361912 fun α => (ζ α).tow889322).Y X) ^ 2 ≤ (m + 1) * Fintype.card σ := by
  have hBc := (w834876 (E := fun α ω => X ω α)).1 hX
  have w359042 : ∀ α, (ζ α).Y (fun o => X o α) ∈ w816920 w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (hBc.1 α), (ζ α).mean _ (hBc.1 α)⟩
  have P : w225675 ((w889322.v361912 fun α => (ζ α).tow889322).Y X) ^ 2 = ∑ α, w225675 ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← w206583]
    simp only [← w206583]
    exact w648824.w662499.w448256 hBc.2 w359042 w359042
  have w857782 : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hT
  have w038678 : ∀ α, w225675 ((ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
    intro α
    have e1 := (abs_le.1 ((hζ α).w803044 _ (hBc.1 α))).2
    have e2 := w837374 (n := sc.n) hh hη w387727 hmn (ha α)
    linarith
  rw [P]
  calc ∑ α, w225675 ((ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => w038678 α
    _ = (m + 1) * Fintype.card σ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end w920300.v599355.w243482
