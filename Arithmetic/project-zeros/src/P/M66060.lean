module

public import P.M67794

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace w920300.v493898.w827452

open w883580 w883580.Field w883580.Field.v690086 w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w257088 (w : w178017 L) {κ : Type} {r : ℕ} (q₂ m q₃ : ℕ) (v : ℤ) (Z : κ × Fin (r + 1) → w131897 → w778835 w.D q₂)
    (U : κ × Fin (r + 1) → w131897 → w778835 w.D m) : κ × Fin (r + 1) × w.D → w131897 → ZMod q₃ :=
  fun ν o => w047857.w786356 (v : ZMod q₃)
    (fun l => ((((Z (ν.1, l) o ν.2.2).val + q₂ * (U (ν.1, l) o ν.2.2).val : ℕ)) : ZMod q₃)) ν.2.1

theorem w606594 (w : w178017 L) {κ : Type} [Fintype κ] [DecidableEq κ] {r : ℕ} {q₂ m q₃ : ℕ} [NeZero q₂]
    [NeZero m] [NeZero q₃] (w339513 : q₃ = q₂ * m) (v : ℤ) (Z : κ × Fin (r + 1) → w131897 → w778835 w.D q₂)
    (U : κ × Fin (r + 1) → w131897 → w778835 w.D m) (hZU : w369767 (v908891 (fun o ν => Z ν o) fun o ν => U ν o)) :
    w369767 fun o ν => w257088 w q₂ m q₃ v Z U ν o := by
  classical
  subst w339513
  have w423175 : 0 < q₂ := Nat.pos_of_ne_zero (NeZero.ne q₂)
  have w430034 : Function.Injective fun w085426 : ZMod q₂ × ZMod m =>
      (((w085426.1.val + q₂ * w085426.2.val : ℕ)) : ZMod (q₂ * m)) := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    simp only at h
    have ha := ZMod.val_lt a
    have hb := ZMod.val_lt b
    have ha' := ZMod.val_lt a'
    have hb' := ZMod.val_lt b'
    have hlt : a.val + q₂ * b.val < q₂ * m := by nlinarith
    have hlt' : a'.val + q₂ * b'.val < q₂ * m := by nlinarith
    have h2 := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt'] at h2
    have e1 : a.val = a'.val := by
      have h3 := congrArg (· % q₂) h2
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at h3
      exact h3
    have e2 : b.val = b'.val := by
      rw [e1] at h2
      exact Nat.eq_of_mul_eq_mul_left w423175 (Nat.add_left_cancel h2)
    exact Prod.ext (ZMod.val_injective _ e1) (ZMod.val_injective _ e2)
  have w352566 : Function.Injective (w047857.w786356 (r := r) ((v : ℤ) : ZMod (q₂ * m))) := by
    have w557112 : (w047857.w846005 r ((v : ℤ) : ZMod (q₂ * m))).det = 1 := by
      rw [Matrix.det_of_upperTriangular]
      · simp [w047857.w846005]
      · intro i j hij
        simp [w047857.w846005, Nat.choose_eq_zero_of_lt (show (j : ℕ) < i from hij)]
    intro x y hxy
    unfold w047857.w786356 at hxy
    have hinv : (w047857.w846005 r ((v : ℤ) : ZMod (q₂ * m)))⁻¹ * w047857.w846005 r ((v : ℤ) : ZMod (q₂ * m)) = 1 :=
      Matrix.nonsing_inv_mul _ (by rw [w557112]; exact isUnit_one)
    calc x = ((w047857.w846005 r ((v : ℤ) : ZMod (q₂ * m)))⁻¹ * w047857.w846005 r ((v : ℤ) : ZMod (q₂ * m))).mulVec x := by
          rw [hinv, Matrix.one_mulVec]
      _ = ((w047857.w846005 r ((v : ℤ) : ZMod (q₂ * m)))⁻¹ * w047857.w846005 r ((v : ℤ) : ZMod (q₂ * m))).mulVec y := by
          rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
      _ = y := by rw [hinv, Matrix.one_mulVec]
  let Φ : ((κ × Fin (r + 1) → w778835 w.D q₂) × (κ × Fin (r + 1) → w778835 w.D m)) →
      (κ × Fin (r + 1) × w.D → ZMod (q₂ * m)) := fun w872534 ν =>
    w047857.w786356 ((v : ℤ) : ZMod (q₂ * m))
      (fun l => (((w872534.1 (ν.1, l) ν.2.2).val + q₂ * (w872534.2 (ν.1, l) ν.2.2).val : ℕ) : ZMod (q₂ * m))) ν.2.1
  have hΦ : Function.Injective Φ := by
    rintro ⟨z, u⟩ ⟨z', u'⟩ h
    have key : ∀ β ι l, z (β, l) ι = z' (β, l) ι ∧ u (β, l) ι = u' (β, l) ι := by
      intro β ι l
      have h1 := w352566 (a₁ := fun l => (((z (β, l) ι).val + q₂ * (u (β, l) ι).val : ℕ) : ZMod (q₂ * m)))
        (a₂ := fun l => (((z' (β, l) ι).val + q₂ * (u' (β, l) ι).val : ℕ) : ZMod (q₂ * m)))
        (funext fun i => congrFun h (β, i, ι))
      have h2 := w430034 (a₁ := (z (β, l) ι, u (β, l) ι)) (a₂ := (z' (β, l) ι, u' (β, l) ι)) (congrFun h1 l)
      exact ⟨(Prod.ext_iff.mp h2).1, (Prod.ext_iff.mp h2).2⟩
    simp only [Prod.mk.injEq]
    exact ⟨funext fun ν => funext fun ι => (key ν.1 ι ν.2).1, funext fun ν => funext fun ι => (key ν.1 ι ν.2).2⟩
  have hcard : Fintype.card ((κ × Fin (r + 1) → w778835 w.D q₂) × (κ × Fin (r + 1) → w778835 w.D m)) =
      Fintype.card (κ × Fin (r + 1) × w.D → ZMod (q₂ * m)) := by
    simp only [Fintype.card_prod, Fintype.card_pi, Finset.prod_const, Finset.card_univ, ZMod.card,
      Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, ← mul_pow]
    ring
  have hbij := (Fintype.bijective_iff_injective_and_card Φ).mpr ⟨hΦ, hcard⟩
  have h := w063112.w523873 hZU (Equiv.ofBijective Φ hbij)
  exact ⟨h.1, fun c => (h.2 c).trans (by congr!)⟩

end w920300.v493898.w827452
