module
public import P.M45973

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w771498.w361931
open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w665743 w920300.w771498


namespace w562040

theorem w305351 (η : ℝ) (T : ℕ) :
    ∑ k ∈ Finset.Ico (0 : ℤ) T, (Real.exp ((k + 1) * η) - Real.exp (k * η)) = Real.exp (T * η) - 1 := by
  have hI : Finset.Ico (0 : ℤ) T = (Finset.range T).map Nat.castEmbedding := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, Nat.castEmbedding_apply]
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := Int.toNat_of_nonneg h1
      exact ⟨k.toNat, by omega, h3⟩
    · rintro ⟨a, ha, rfl⟩
      omega
  rw [hI, Finset.sum_map]
  simp only [Nat.castEmbedding_apply, Int.cast_natCast]
  have h := Finset.sum_range_sub (fun i : ℕ => Real.exp (i * η)) T
  push_cast at h
  simpa using h

theorem w129420 {η : ℝ} (hη : 0 < η) : 0 ≤ w355499 η := by
  unfold w355499
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem w100122 {η : ℝ} (hη : 0 < η) (w387727 : η ≤ 1 / 100) : Real.exp (w355499 η * η) ≤ 2 := by
  have hc : ((w355499 η : ℤ) : ℝ) < Real.log 1.8 / η + 1 := by
    unfold w355499
    exact Int.ceil_lt_add_one _
  have h1 : (w355499 η : ℝ) * η < Real.log 1.8 + η := by
    have := mul_lt_mul_of_pos_right hc hη
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h2 : Real.log 1.8 = Real.log 2 + Real.log (9 / 10) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have h3 : Real.log (9 / 10) ≤ 9 / 10 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : (w355499 η : ℝ) * η ≤ Real.log 2 := by linarith
  calc Real.exp (w355499 η * η) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h4
    _ = 2 := Real.exp_log (by norm_num)

theorem w772725 (P : w189047) {η : ℝ} (hη : 0 < η) (m : ℕ) (k₀ k₁ : ℤ) : 0 ≤ P.wt η m k₀ k₁ := by
  unfold w189047.wt
  refine Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (NNReal.coe_nonneg _) ?_
  rw [sub_nonneg, Real.exp_le_exp]
  nlinarith

theorem w197878 (d : ℤ → ℕ) : ∀ j k, w189047.w225257 d j k ≤ 1 := by
  intro j k
  unfold w189047.w225257
  split_ifs <;> simp

theorem w574082 (P : w189047) {η : ℝ} (hη : 0 < η) (w387727 : η ≤ 1 / 100) (m : ℕ) (hP : ∀ j k, P j k ≤ 1) :
    P.wt η m 0 (w355499 η) ≤ m := by
  have hlen : ∀ k : ℤ, 0 ≤ Real.exp ((k + 1) * η) - Real.exp (k * η) := fun k =>
    sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))
  have h1 : P.wt η m 0 (w355499 η) ≤ ∑ _j ∈ Finset.range m, ∑ k ∈ Finset.Ico (0 : ℤ) (w355499 η),
      (Real.exp ((k + 1) * η) - Real.exp (k * η)) := by
    unfold w189047.wt
    refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
    have h' : (P j k : ℝ) ≤ 1 := by exact_mod_cast hP j k
    exact mul_le_of_le_one_left (hlen k) h'
  have h2 : ∑ k ∈ Finset.Ico (0 : ℤ) (w355499 η), (Real.exp ((k + 1) * η) - Real.exp (k * η)) ≤ 1 := by
    obtain ⟨T, hT⟩ : ∃ T : ℕ, w355499 η = T := ⟨_, (Int.toNat_of_nonneg (w129420 hη)).symm⟩
    have he := w100122 hη w387727
    rw [hT] at he ⊢
    rw [w305351]
    push_cast at he
    linarith
  calc P.wt η m 0 (w355499 η) ≤ _ := h1
    _ ≤ ∑ _j ∈ Finset.range m, (1 : ℝ) := Finset.sum_le_sum fun j _ => h2
    _ = m := by simp

theorem w786223 (η : ℝ) (m : ℕ) {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (g : ℕ → ℝ) :
    ∑ α : Λ × Fin (m + 1), w189047.wt (w323308 m f α) η m 0 (w355499 η) * g α.2 =
      ∑ s ∈ Finset.range (m + 1), w807021 η m f s * g s := by
  have h1 : ∀ i : Fin (m + 1), ∑ ℓ : Λ, w189047.wt (w323308 m f (ℓ, i)) η m 0 (w355499 η) * g (ℓ, i).2 =
      w807021 η m f i * g i := by
    intro i
    rw [w807021, Finset.sum_mul]
    rfl
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine (Finset.sum_congr rfl fun i _ => h1 i).trans ?_
  exact Fin.sum_univ_eq_sum_range (fun s => w807021 η m f s * g s) (m + 1)

end w562040

theorem w344647 {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] {f : Λ → ℤ → ℕ} {e e' : ℕ → ℕ} {E Θ : ℝ}
    (hh : 0 ≤ h) (hη : 0 < η) (w387727 : η ≤ 1 / 100) (w054873 : w875043 η f) (hf : ∀ ℓ k, f ℓ k ≤ m)
    (hee : ∀ s ≤ m, e s ≤ e' s) (w681963 : ∀ s ≤ m, (e' s : ℝ) ≤ Θ) (w076856 : 0 ≤ E) (hE : E ≤ Θ) (hΘ : 1 ≤ Θ)
    (w394628 : (m : ℝ) ≤ Θ) :
    w330231 h η m f e E + h * Real.log 2 * ∑ s ∈ Finset.range (m + 1), w807021 η m f s * ((e' s : ℝ) - e s) =
      w330231 h η m f e' E ∧
    0 ≤ w330231 h η m f e E ∧
    w330231 h η m f e' E ≤ 2 * h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 ∧
    (∀ s, 0 ≤ w807021 η m f s) ∧ ∀ s, w807021 η m f s ≤ (Fintype.card Λ : ℝ) * m := by
  have hw : ∀ α : Λ × Fin (m + 1), 0 ≤ w189047.wt (w323308 m f α) η m 0 (w355499 η) := fun α =>
    w562040.w772725 _ hη m 0 (w355499 η)
  have hw1 : ∀ α : Λ × Fin (m + 1), w189047.wt (w323308 m f α) η m 0 (w355499 η) ≤ m := fun α =>
    w562040.w574082 _ hη w387727 m (w562040.w197878 _)
  have w667311 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have w308160 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc : (0 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := Nat.cast_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have key : ∑ s ∈ Finset.range (m + 1), w807021 η m f s * ((e' s : ℝ) - e s) =
        ∑ α : Λ × Fin (m + 1), w189047.wt (w323308 m f α) η m 0 (w355499 η) * ((e' α.2 : ℝ) - e α.2) :=
      (w562040.w786223 η m f fun s => (e' s : ℝ) - e s).symm
    have split : ∑ α : Λ × Fin (m + 1), w189047.wt (w323308 m f α) η m 0 (w355499 η) * (e' α.2 : ℝ) * Real.log 2 =
        ∑ α : Λ × Fin (m + 1), w189047.wt (w323308 m f α) η m 0 (w355499 η) * (e α.2 : ℝ) * Real.log 2 +
          Real.log 2 * ∑ α : Λ × Fin (m + 1),
            w189047.wt (w323308 m f α) η m 0 (w355499 η) * ((e' α.2 : ℝ) - e α.2) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun α _ => by ring
    rw [key]
    unfold w330231
    rw [split]
    ring
  · have hs : 0 ≤ ∑ α : Λ × Fin (m + 1), w189047.wt (w323308 m f α) η m 0 (w355499 η) * (e α.2 : ℝ) * Real.log 2 :=
      Finset.sum_nonneg fun α _ => mul_nonneg (mul_nonneg (hw α) (Nat.cast_nonneg _)) w308160
    unfold w330231
    have h1 := mul_nonneg hh hs
    have h2 := mul_nonneg (mul_nonneg hh hc) w076856
    linarith
  · have w220495 : ∀ α : Λ × Fin (m + 1),
        w189047.wt (w323308 m f α) η m 0 (w355499 η) * (e' α.2 : ℝ) * Real.log 2 ≤ Θ ^ 2 := by
      intro α
      have hα : (α.2 : ℕ) ≤ m := Nat.lt_succ_iff.mp α.2.isLt
      have h1 : w189047.wt (w323308 m f α) η m 0 (w355499 η) * (e' α.2 : ℝ) ≤ Θ * Θ :=
        mul_le_mul ((hw1 α).trans w394628) (w681963 _ hα) (Nat.cast_nonneg _) (by linarith)
      have h2 : 0 ≤ w189047.wt (w323308 m f α) η m 0 (w355499 η) * (e' α.2 : ℝ) :=
        mul_nonneg (hw α) (Nat.cast_nonneg _)
      nlinarith
    have hsum : ∑ α : Λ × Fin (m + 1), w189047.wt (w323308 m f α) η m 0 (w355499 η) * (e' α.2 : ℝ) * Real.log 2 ≤
        (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 := by
      calc _ ≤ ∑ _α : Λ × Fin (m + 1), Θ ^ 2 := Finset.sum_le_sum fun α _ => w220495 α
        _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have w238992 : E ≤ Θ ^ 2 := by nlinarith
    have h3 : h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * E ≤ h * (Fintype.card (Λ × Fin (m + 1)) : ℝ) * Θ ^ 2 :=
      mul_le_mul_of_nonneg_left w238992 (mul_nonneg hh hc)
    have h4 := mul_le_mul_of_nonneg_left hsum hh
    unfold w330231
    linarith
  · intro s
    exact Finset.sum_nonneg fun ℓ _ => w562040.w772725 _ hη m 0 (w355499 η)
  · intro s
    calc w807021 η m f s ≤ ∑ w543357 : Λ, (m : ℝ) :=
          Finset.sum_le_sum fun ℓ _ => w562040.w574082 _ hη w387727 m (w562040.w197878 _)
      _ = (Fintype.card Λ : ℝ) * m := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

end w920300.w771498.w361931
