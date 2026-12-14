module

public import P.M20223
public import P.M71440
public import P.M92805
public import P.M06661
public import P.M55327
public import P.M04769

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w134335

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w502244 w920300.w771498 w920300.v599355

open Classical

theorem w473274 {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) (e : ℕ → ℕ) {E : ℝ} (hh : 0 ≤ h)
    (hη : 0 < η) (hE : 0 ≤ E) : 0 ≤ w330231 h η m f e E := by
  have hw : ∀ α : Λ × Fin (m + 1), 0 ≤ w189047.wt (w323308 m f α) η m 0 (w355499 η) := fun α =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  unfold w330231
  refine add_nonneg (mul_nonneg hh (Finset.sum_nonneg fun α _ => ?_)) (mul_nonneg (mul_nonneg hh (Nat.cast_nonneg _)) hE)
  exact mul_nonneg (mul_nonneg (hw α) (Nat.cast_nonneg _)) (Real.log_nonneg (by norm_num))

theorem w559618 {h η : ℝ} {m r : ℕ} {Λ : Type} [Fintype Λ] [DecidableEq Λ] (f : Λ → ℤ → ℕ) (e₀ side : ℕ)
    (E : ℝ) (hf : ∀ ℓ k, f ℓ k ≤ m) (hr : r < m) :
    w330231 h η m f (fun s => if s = 0 then e₀ else side) E =
      h * (∑ α : w761229 m r Λ, w189047.wt (w189047.w225257 (w285698 f α)) η m 0 (w355499 η)) * (side * Real.log 2) +
        h * (∑ i : w908730 m r Λ, w189047.wt (w189047.w225257 (w154837 f (Sum.inr i))) η m 0 (w355499 η)) *
          (side * Real.log 2) +
        h * Fintype.card (Λ × Fin (m + 1)) * E := by
  have w557973 : ∀ α : Λ × Fin (m + 1), w189047.wt (w323308 m f α) η m 0 (w355499 η) *
      ((if (α.2 : ℕ) = 0 then e₀ else side : ℕ) : ℝ) * Real.log 2 =
      (if m ≤ (α.2 : ℕ) + r then w189047.wt (w323308 m f α) η m 0 (w355499 η) * (side * Real.log 2) else 0) +
      (if 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m then
        w189047.wt (w323308 m f α) η m 0 (w355499 η) * (side * Real.log 2) else 0) := by
    intro α
    by_cases h0 : (α.2 : ℕ) = 0
    · have hd : ∀ k, w928885 m f α k = 0 := fun k => by
        simp only [w928885]
        have := hf α.1 k
        omega
      have hz : w189047.wt (w323308 m f α) η m 0 (w355499 η) = 0 := by
        unfold w323308
        simp only [w189047.wt, w189047.w225257, hd]
        simp
      rw [hz]
      simp
    · rw [if_neg h0]
      by_cases hk : m ≤ (α.2 : ℕ) + r
      · rw [if_pos hk, if_neg (by omega)]
        ring
      · rw [if_neg hk, if_pos (by omega)]
        ring
  have hK : ∑ α ∈ Finset.univ.filter (fun α : Λ × Fin (m + 1) => m ≤ (α.2 : ℕ) + r),
      w189047.wt (w323308 m f α) η m 0 (w355499 η) * (side * Real.log 2) =
      (∑ α : w761229 m r Λ, w189047.wt (w189047.w225257 (w285698 f α)) η m 0 (w355499 η)) * (side * Real.log 2) := by
    rw [Finset.sum_mul, Finset.sum_subtype (p := fun α : Λ × Fin (m + 1) => m ≤ (α.2 : ℕ) + r) _
      (fun α => by simp)]
    rfl
  have hD : ∑ α ∈ Finset.univ.filter (fun α : Λ × Fin (m + 1) => 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m),
      w189047.wt (w323308 m f α) η m 0 (w355499 η) * (side * Real.log 2) =
      (∑ i : w908730 m r Λ, w189047.wt (w189047.w225257 (w154837 f (Sum.inr i))) η m 0 (w355499 η)) * (side * Real.log 2) := by
    rw [Finset.sum_mul, Finset.sum_subtype (p := fun α : Λ × Fin (m + 1) => 1 ≤ (α.2 : ℕ) ∧ (α.2 : ℕ) + r < m) _
      (fun α => by simp)]
    rfl
  have hsum : ∑ α : Λ × Fin (m + 1), w189047.wt (w323308 m f α) η m 0 (w355499 η) *
      ((if (α.2 : ℕ) = 0 then e₀ else side : ℕ) : ℝ) * Real.log 2 =
      (∑ α : w761229 m r Λ, w189047.wt (w189047.w225257 (w285698 f α)) η m 0 (w355499 η)) * (side * Real.log 2) +
      (∑ i : w908730 m r Λ, w189047.wt (w189047.w225257 (w154837 f (Sum.inr i))) η m 0 (w355499 η)) * (side * Real.log 2) := by
    rw [Finset.sum_congr rfl (fun α _ => w557973 α), Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter, hK, hD]
  unfold w330231
  rw [hsum]
  ring

theorem w506811 (m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ] :
    Fintype.card (w761229 m r Λ ⊕ w908730 m r Λ) ≤ Fintype.card (Λ × Fin (m + 1)) := by
  refine Fintype.card_le_of_injective (Sum.elim Subtype.val Subtype.val) ?_
  rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) hab <;> simp only [Sum.elim_inl, Sum.elim_inr] at hab
  · subst hab
    rfl
  · subst hab
    omega
  · subst hab
    omega
  · subst hab
    rfl

theorem w272788 {cp : ℝ} (hcp : 0 < cp) {m r : ℕ} (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (hm : cp * m ≤ 3 * r) (hr : r < m) :
    (Fintype.card (w761229 m r Λ ⊕ w908730 m r Λ) : ℝ) ≤ 3 / cp * Fintype.card (w761229 m r Λ) := by
  have hL : (0 : ℝ) ≤ Fintype.card Λ := Nat.cast_nonneg _
  have h1 : (Fintype.card (w761229 m r Λ ⊕ w908730 m r Λ) : ℝ) ≤ (m + 1) * Fintype.card Λ := by
    have h := w506811 m r Λ
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    have h' : (Fintype.card (w761229 m r Λ ⊕ w908730 m r Λ) : ℝ) ≤ ((Fintype.card Λ * (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    linarith
  have h2 : ((r : ℝ) + 1) * Fintype.card Λ ≤ Fintype.card (w761229 m r Λ) := by
    have hinj : Function.Injective (fun p : Λ × Fin (r + 1) =>
        (⟨(p.1, ⟨m - r + p.2, by have := p.2.isLt; omega⟩), by
          show m ≤ m - r + (p.2 : ℕ) + r
          omega⟩ : w761229 m r Λ)) := by
      intro p q h
      have h1 := congrArg (fun x : w761229 m r Λ => x.1.1) h
      have h2 := congrArg (fun x : w761229 m r Λ => (x.1.2 : ℕ)) h
      simp only at h1 h2
      exact Prod.ext h1 (Fin.ext (by omega))
    have h := Fintype.card_le_of_injective _ hinj
    simp only [Fintype.card_prod, Fintype.card_fin] at h
    have h' : ((Fintype.card Λ * (r + 1) : ℕ) : ℝ) ≤ Fintype.card (w761229 m r Λ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hrm : (r : ℝ) < m := by exact_mod_cast hr
  have w313830 : cp < 3 := by
    by_contra hc
    push_neg at hc
    have := mul_le_mul_of_nonneg_right hc hm0.le
    linarith
  have h3 : cp * ((m + 1) * Fintype.card Λ) ≤ 3 * ((r + 1) * Fintype.card Λ) := by
    have h4 : cp * (m + 1) ≤ 3 * (r + 1) := by linarith
    have := mul_le_mul_of_nonneg_right h4 hL
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hcp]
  have h5 := mul_le_mul_of_nonneg_right h1 hcp.le
  linarith

end w920300.v599355.w134335
