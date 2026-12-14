module

public import P.M33885

@[expose] public section

noncomputable section

namespace w439130.w611278

open Matrix

private theorem w618358 {g : ℕ} {c d : (Fin g → ℂ) → ℂ} {z : Fin g → ℂ}
    (hc : DifferentiableAt ℂ c z) (hd : DifferentiableAt ℂ d z) (hz : d z ≠ 0)
    (v : Fin g → ℂ) :
    fderiv ℂ (fun w => c w / d w) z v =
      (fderiv ℂ c z v * d z - c z * fderiv ℂ d z v) / d z ^ 2 := by
  have h := hc.hasFDerivAt.mul ((hasDerivAt_inv hz).comp_hasFDerivAt z hd.hasFDerivAt)
  have w990265 : (fun w => c w / d w) = c * (Inv.inv ∘ d) := by
    ext w
    simp [div_eq_mul_inv]
  rw [w990265, h.fderiv]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    Function.comp_apply]
  field_simp
  ring

private theorem w383334 {g : ℕ}
    (A : Matrix (Option (Fin g)) (Option (Fin g)) ℂ) (hA : ∀ j, A (some j) none = 0) :
    A.det = (Matrix.of fun j k : Fin g => A (some j) (some k)).det * A none none := by
  rw [← Matrix.det_reindex_self (Equiv.optionEquivSumPUnit.{0} (Fin g)) A]
  have w150941 :
      reindex (Equiv.optionEquivSumPUnit.{0} (Fin g)) (Equiv.optionEquivSumPUnit.{0} (Fin g)) A =
      fromBlocks (Matrix.of fun j k : Fin g => A (some j) (some k)) 0
        (Matrix.of fun (_ : PUnit.{1}) k => A none (some k))
        (Matrix.of fun (_ : PUnit.{1}) (_ : PUnit.{1}) => A none none) := by
    ext (i | i) (j | j) <;> simp [hA]
  rw [w150941, det_fromBlocks_zero₁₂,
    det_unique (of fun (_ : PUnit.{1}) (_ : PUnit.{1}) => A none none)]
  rfl

private theorem w631364 {g : ℕ}
    (P : Matrix (Option (Fin g)) (Option (Fin g)) ℂ) (hP : ∀ j, P none (some j) = 0)
    (hnone : P none none = 1) (hsome : ∀ j k, P (some j) (some k) = if j = k then 1 else 0) :
    P.det = 1 := by
  rw [← Matrix.det_transpose, w383334 _ (fun j => by simp [hP])]
  have w759487 : (Matrix.of fun j k : Fin g => Pᵀ (some j) (some k)) = 1 := by
    ext j k
    simp [hsome, Matrix.one_apply, eq_comm]
  rw [w759487]
  simp [hnone]

theorem w779077 : w459086 := by
  intro g f z hf h0
  set W := (Matrix.of fun s t : Option (Fin g) =>
    t.elim (f s z) fun k => fderiv ℂ (f s) z (Pi.single k 1)) with hW
  let q : Fin g → ℂ := fun j => f (some j) z / f none z
  let P : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s s' =>
    s'.elim (s.elim 1 q) fun j' => if s = some j' then 1 else 0
  let V : Matrix (Option (Fin g)) (Option (Fin g)) ℂ := Matrix.of fun s t =>
    s.elim (W none t) fun j => W (some j) t - q j * W none t
  have w263879 : W = P * V := by
    ext s t
    rw [Matrix.mul_apply, Fintype.sum_option]
    cases s with
    | none => simp [P, V]
    | some i => simp [P, V]
  have w331359 : P.det = 1 :=
    w631364 P (fun j => by simp [P]) (by simp [P])
      (fun j k => by simp [P])
  have w871649 : ∀ j, V (some j) none = 0 := by
    intro j
    simp [V, hW, q]
    field_simp
    simp
  have w078213 : V none none = f none z := by simp [V, hW]
  have w659173 : (Matrix.of fun j k : Fin g => V (some j) (some k)) = f none z •
      Matrix.of fun j k : Fin g =>
        fderiv ℂ (fun w => f (some j) w / f none w) z (Pi.single k 1) := by
    ext j k
    simp only [V, hW, q, of_apply, Option.elim, Matrix.smul_apply, smul_eq_mul,
      w618358 (hf _) (hf _) h0]
    field_simp
  rw [w263879, det_mul, w331359, w383334 V w871649, w659173, w078213, det_smul,
    Fintype.card_fin]
  ring

end w439130.w611278
