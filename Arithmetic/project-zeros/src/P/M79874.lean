module
public import P.M50049
public import P.M62594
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
namespace w920300.w047857.w137077
open w357961 w357961.w080701 w357961.w560388 w903466 Matrix w920300.w047857

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n r : ℕ}

theorem w779664 {R : Type*} [CommRing R] {M : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (h : M.BlockTriangular OrderDual.toDual) (hu : ∀ i, IsUnit (M i i)) : IsUnit M.det := by
  rw [Matrix.det_of_isLowerTriangular M h]
  exact Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ => h₁.mul h₂) isUnit_one fun i _ => hu i

theorem w843911 {R : Type*} [CommRing R] {M : Matrix (Fin (r + 1)) (Fin (r + 1)) R}
    (h : M.BlockTriangular id) (hu : ∀ i, IsUnit (M i i)) : IsUnit M.det := by
  rw [Matrix.det_of_isUpperTriangular h]
  exact Finset.prod_induction _ IsUnit (fun _ _ h₁ h₂ => h₁.mul h₂) isUnit_one fun i _ => hu i

theorem w714461 {F : w131897 → Fin (r + 1) → ZMod (p ^ n)} (hF : w369767 F)
    {C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hC : IsUnit C.det) :
    w369767 fun ω => C *ᵥ F ω := by
  let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
    { toFun := fun x => C *ᵥ x
      invFun := fun x => C⁻¹ *ᵥ x
      left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC]
      right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC] }
  exact hF.comp (w546029 e)

theorem w416134 {F : w131897 → Fin (r + 1) → ZMod (p ^ n)} (hF : w369767 F) :
    w369767 fun ω => F ω ∘ Fin.rev := by
  let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
    { toFun := fun x => x ∘ Fin.rev
      invFun := fun x => x ∘ Fin.rev
      left_inv := fun x => by funext i; simp
      right_inv := fun x => by funext i; simp }
  exact hF.comp (w546029 e)

theorem w750216 {F : w131897 → Fin (r + 1) → ZMod (p ^ n)} (hF : w369767 F) (α : Fin (r + 1)) :
    w369767 fun ω => F ω α :=
  ((w834876 (E := fun α ω => F ω α)).1 hF).1 α

theorem w954222 {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) (s : ZMod (p ^ n)) :
    w369767 fun ω => w786356 s (Z ω) :=
  w714461 w512847 (by rw [w507908]; exact isUnit_one)

theorem w380045 {a : w228079 r} (ha : w192414 n a) {Y : w131897 → Fin (r + 1) → ZMod (p ^ n)}
    (hY : w369767 Y) :
    w883580.Cone.v896483 S n a Y = w883580.Cone.v896483 S n (a ∘ Fin.rev) fun ω => Y ω ∘ Fin.rev := by
  obtain ⟨ℒ, w900957, hmem, -, -⟩ := S.w500293 (E := fun α ω => Y ω α) hY
  unfold w883580.Cone.v896483
  conv_lhs => rw [← Finset.map_univ_equiv Fin.revPerm]
  rw [w900957.w200271 _ fun i _ => hmem _ _ (w883580.Cone.w616143 S (ha _))]
  rfl

theorem w384231 {R : Type*} [CommRing R] {α γ : Fin (r + 1)} (h : α ≠ γ) (x : R)
    (v : Fin (r + 1) → R) : transvection α γ x *ᵥ v = Function.update v α (v α + x * v γ) := by
  rw [transvection, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.single_mulVec]
  ext k
  by_cases hk : k = α
  · subst hk
    simp
  · simp [Function.update_of_ne hk]

omit [Fact p.Prime] in
theorem w259843 {a : w228079 r} (w741467 : w518834 p a) {j m : Fin (r + 1)} (hjm : j ≤ m) (k : ℕ) :
    ∀ μ ∈ v383305 p, a m k μ ≤ a j k μ := by
  obtain ⟨d, hd⟩ : ∃ d, (m : ℕ) = j + d := ⟨m - j, by have := Fin.le_def.1 hjm; omega⟩
  induction d generalizing m with
  | zero =>
    intro μ _
    have : m = j := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ d ih =>
    intro μ hμ
    have hm := m.isLt
    let i : Fin r := ⟨(m : ℕ) - 1, by omega⟩
    have h1 : i.succ = m := Fin.ext (by simp [i]; omega)
    have h2 : j ≤ i.castSucc := Fin.le_def.2 (by simp [i]; omega)
    calc a m k μ = a i.succ k μ := by rw [h1]
      _ ≤ a i.castSucc k μ := w741467 i k μ hμ
      _ ≤ a j k μ := ih h2 (by simp [i]; omega) μ hμ

omit [Fact p.Prime] in
theorem w180297 {a : w228079 r} (w741467 : w518834 p a) : w768741 p (a ∘ Fin.rev) := by
  intro i j μ hμ
  simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
  exact w741467 (Fin.rev i) j μ hμ

omit [Fact p.Prime] in
theorem w676158 {a : w228079 r} (hra : w768741 p a) : w518834 p (a ∘ Fin.rev) := by
  intro i j μ hμ
  simp only [Function.comp_apply, Fin.rev_castSucc, Fin.rev_succ]
  exact hra (Fin.rev i) j μ hμ

theorem w477548 {a : w228079 r} (ha : w192414 n a) (α : Fin (r + 1)) (β : (ZMod (p ^ n))ˣ)
    (c : Fin (r + 1) → ZMod (p ^ n)) (w811571 : c α = 0)
    (hc : ∀ γ, c γ ≠ 0 → ∀ m, ∀ μ ∈ v383305 p, a α m μ ≤ a γ m μ) :
    ∀ (s : Finset (Fin (r + 1))) (G : w131897 → Fin (r + 1) → ZMod (p ^ n)), w369767 G →
      w883580.Cone.v896483 S n a (fun ω => Function.update (G ω) α (β * G ω α + ∑ γ ∈ s, c γ * G ω γ)) =
        w883580.Cone.v896483 S n a G := by
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro G hG
    simp only [Finset.sum_empty, add_zero]
    unfold w883580.Cone.v896483
    refine w660159 fun j _ => ?_
    by_cases hj : j = α
    · subst hj
      simp only [Function.update_self]
      exact w883580.Cone.w865065 S (ha j) β (w750216 hG j)
    · simp only [Function.update_of_ne hj]
  | insert γ s hγs ih =>
    intro G hG
    simp only [Finset.sum_insert hγs]
    by_cases w615323 : c γ = 0
    · simp only [w615323, zero_mul, zero_add]
      exact ih G hG
    have hαγ : α ≠ γ := fun h => w615323 (h ▸ w811571)
    set χ : ZMod (p ^ n) := (↑β⁻¹ : ZMod (p ^ n)) * c γ with hχ
    have hG' : w369767 fun ω => Function.update (G ω) α (G ω α + χ * G ω γ) := by
      have := w714461 hG (C := transvection α γ χ) (by rw [show (transvection α γ χ).det = 1 from Matrix.det_transvection_of_ne α γ hαγ χ]; exact isUnit_one)
      simpa only [w384231 hαγ] using this
    have w800729 := w883580.Cone.w682671 S ha hαγ 0 (fun m μ hμ => by simpa using hc γ w615323 m μ hμ) 1 χ hG
    simp only [Units.val_one, one_mul, Fin.val_zero, pow_zero] at w800729
    rw [← w800729, ← ih _ hG']
    congr 1
    funext ω
    simp only [Function.update_idem, Function.update_self]
    congr 1
    have hs : ∑ j ∈ s, c j * Function.update (G ω) α (G ω α + χ * G ω γ) j = ∑ j ∈ s, c j * G ω j := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j = α
      · subst hj
        simp [w811571]
      · rw [Function.update_of_ne hj]
    rw [hs, hχ, mul_add, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, add_assoc]

def w024499 (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (k : ℕ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)) :=
  Matrix.of fun i => if k ≤ (i : ℕ) then T i else (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) i

omit [Fact p.Prime] in
theorem w687399 (T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))) (k : ℕ)
    (v : Fin (r + 1) → ZMod (p ^ n)) (i : Fin (r + 1)) :
    (w024499 T k *ᵥ v) i = if k ≤ (i : ℕ) then (T *ᵥ v) i else v i := by
  by_cases hk : k ≤ (i : ℕ)
  · simp only [Matrix.mulVec, w024499, Matrix.of_apply, if_pos hk]
  · simp only [Matrix.mulVec, w024499, Matrix.of_apply, if_neg hk]
    exact congrFun (Matrix.one_mulVec v) i

omit [Fact p.Prime] in
theorem w529497 {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))}
    (hT : T.BlockTriangular OrderDual.toDual) (w000959 : ∀ i, IsUnit (T i i)) (k : ℕ) :
    IsUnit (w024499 T k).det := by
  refine w779664 (fun i j hij => ?_) fun i => ?_
  · by_cases hk : k ≤ (i : ℕ)
    · simp only [w024499, Matrix.of_apply, if_pos hk]
      exact hT hij
    · simp only [w024499, Matrix.of_apply, if_neg hk]
      exact Matrix.one_apply_ne fun h => by subst h; exact lt_irrefl _ hij
  · by_cases hk : k ≤ (i : ℕ)
    · simp only [w024499, Matrix.of_apply, if_pos hk]
      exact w000959 i
    · simp only [w024499, Matrix.of_apply, if_neg hk, Matrix.one_apply_eq]
      exact isUnit_one

end w920300.w047857.w137077
