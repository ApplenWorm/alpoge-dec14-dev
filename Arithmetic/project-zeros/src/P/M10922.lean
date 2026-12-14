module
public import P.M79874
public import P.M82133
public import P.M52599
public import P.M74183
public import P.M28661
public import P.M36795
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w241631
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w047857 w920300.w047857.w137077

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n r : ℕ}

def w387771 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)) :=
  Matrix.of fun i l => (p : ZMod (p ^ n)) ^ ((l : ℕ) - i) * M i l

omit [Fact p.Prime] in
theorem w547184 (i : Fin r) (y : ZMod (p ^ n)) :
    (transvection i.castSucc i.succ y : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))).BlockTriangular
      id := by
  intro j l hlj
  have hjl : j ≠ l := (ne_of_lt hlj).symm
  simp only [transvection, Matrix.add_apply, Matrix.one_apply_ne hjl, Matrix.single_apply, zero_add]
  rw [if_neg]
  rintro ⟨rfl, rfl⟩
  exact absurd hlj (lt_asymm ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)))

omit [Fact p.Prime] in
theorem w443918 {M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hM : M.BlockTriangular id)
    (i : Fin r) (y : ZMod (p ^ n)) :
    w387771 (transvection i.castSucc i.succ y * M) =
      transvection i.castSucc i.succ ((p : ZMod (p ^ n)) * y) * w387771 M := by
  ext j l
  by_cases hj : j = i.castSucc
  · subst hj
    simp only [w387771, Matrix.of_apply, transvection_mul_apply_same]
    by_cases hl : (i.succ : ℕ) ≤ l
    · have e : (l : ℕ) - (i.castSucc : ℕ) = ((l : ℕ) - (i.succ : ℕ)) + 1 := by
        simp only [Fin.coe_castSucc, Fin.val_succ] at hl ⊢
        omega
      rw [e, pow_succ]
      ring
    · rw [hM (show id l < id i.succ from (Fin.lt_def.2 (by omega) : l < i.succ))]
      ring
  · simp only [w387771, Matrix.of_apply, transvection_mul_apply_of_ne, hj, ne_eq, not_false_eq_true]

omit [Fact p.Prime] in
theorem w824511 : w387771 (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) = 1 := by
  ext i l
  by_cases h : i = l
  · subst h
    simp [w387771]
  · simp [w387771, Matrix.one_apply_ne h]

omit [Fact p.Prime] in
theorem w210234 (s : ZMod (p ^ n)) : w387771 (w846005 r s) = w846005 r ((p : ZMod (p ^ n)) * s) := by
  ext i l
  simp only [w387771, w846005, Matrix.of_apply]
  ring

theorem w650734 {a : w228079 r} (ha : w192414 n a) (hia : w948984 p a) (i : Fin r) (y : ZMod (p ^ n))
    {G : w131897 → Fin (r + 1) → ZMod (p ^ n)} (hG : w369767 G) :
    w883580.Cone.v896483 S n a (fun ω => transvection i.castSucc i.succ ((p : ZMod (p ^ n)) * y) *ᵥ G ω) =
      w883580.Cone.v896483 S n a G := by
  have w713276 : i.castSucc ≠ i.succ := ((show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne
  have h := w883580.Cone.w682671 S ha w713276 1 (fun m μ hμ => by simpa using hia.2 i m μ hμ) 1 y hG
  simp only [Units.val_one, one_mul, Fin.val_one, pow_one] at h
  simpa only [w384231 w713276] using h

theorem w994537 {a : w228079 r} (ha : w192414 n a) (hia : w948984 p a)
    (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (i : Fin r) (y : ZMod (p ^ n))
    (hM : M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧ ∀ G : w131897 → Fin (r + 1) → ZMod (p ^ n), w369767 G →
      w883580.Cone.v896483 S n a (fun ω => w387771 M *ᵥ G ω) = w883580.Cone.v896483 S n a G) :
    (transvection i.castSucc i.succ y * M).BlockTriangular id ∧
      (∀ j, (transvection i.castSucc i.succ y * M) j j = 1) ∧
      ∀ G : w131897 → Fin (r + 1) → ZMod (p ^ n), w369767 G →
        w883580.Cone.v896483 S n a (fun ω => w387771 (transvection i.castSucc i.succ y * M) *ᵥ G ω) =
          w883580.Cone.v896483 S n a G := by
  obtain ⟨hu, hd, hm⟩ := hM
  refine ⟨(w547184 i y).mul hu, fun j => ?_, fun G hG => ?_⟩
  · by_cases hj : j = i.castSucc
    · subst hj
      have h0 : M i.succ i.castSucc = 0 := hu (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
      rw [transvection_mul_apply_same, h0, mul_zero, add_zero, hd]
    · rw [transvection_mul_apply_of_ne (ha := hj), hd]
  · have hY : w369767 fun ω => w387771 M *ᵥ G ω := by
      refine w714461 hG (w843911 (fun j l h => ?_) fun j => ?_)
      · simp only [w387771, Matrix.of_apply, hu h, mul_zero]
      · simp [w387771, hd j]
    rw [w443918 hu]
    simp only [← Matrix.mulVec_mulVec]
    rw [w650734 S ha hia i y hY, hm G hG]

omit [Fact p.Prime] in
theorem w500127 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (hM : IsUnit M.det) :
    IsUnit (M.submatrix Fin.rev id).det := by
  rw [show M.submatrix Fin.rev id = M.submatrix (Fin.revPerm : Equiv.Perm (Fin (r + 1))) id from rfl,
    Matrix.det_permute]
  refine IsUnit.mul ?_ hM
  rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin (r + 1)))) with hs | hs
  · rw [hs]
    simp
  · rw [hs]
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
    exact isUnit_one.neg

theorem w264684 {u v : ℤ} (h : ((u : ℤ) : ZMod p) ≠ (v : ZMod p)) :
    IsUnit ((u : ZMod (p ^ n)) - (v : ZMod (p ^ n))) := by
  have hp : p.Prime := Fact.out
  have hd : ¬ (p : ℤ) ∣ u - v := fun hd => h ((ZMod.intCast_eq_intCast_iff_dvd_sub v u p).2 hd).symm
  have hc : Nat.Coprime (u - v).natAbs (p ^ n) :=
    Nat.Coprime.pow_right n ((hp.coprime_iff_not_dvd.2 fun h' => hd (Int.natCast_dvd.2 h')).symm)
  have hu : IsUnit (((u - v).natAbs : ℕ) : ZMod (p ^ n)) := (ZMod.isUnit_iff_coprime _ _).2 hc
  have he : (u : ZMod (p ^ n)) - v = ((u - v : ℤ) : ZMod (p ^ n)) := by push_cast; ring
  rw [he]
  rcases Int.natAbs_eq (u - v) with h1 | h1
  · rw [h1, Int.cast_natCast]
    exact hu
  · rw [h1, Int.cast_neg, Int.cast_natCast]
    exact hu.neg

theorem w142350 {A : w228079 r} (hA : w192414 n A) {F : w131897 → Fin (r + 1) → ZMod (p ^ n)} (hF : w369767 F)
    {u : W.M.F} (hu : w406324 u) : 0 ≤ w530770 (w883580.Cone.v896483 S n A F) u := by
  rw [w044525]
  unfold w883580.Cone.v896483
  refine le_trans (Finset.sum_nonneg fun α _ => ?_) (w667358 u _ _)
  rw [w044525]
  exact w883580.Cone.w086207 S (hA α) (w750216 hF α) hu

end w920300.w047857.w241631
