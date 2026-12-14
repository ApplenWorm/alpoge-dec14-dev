module
public import P.M24424
public import P.M05742
public import P.M01645
public import P.M90316
public import P.M10674
public import P.M47207

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w685658

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.Filter

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r n : ℕ}


theorem w754802 (t : ℝ≥0) (γ : ℝ → ℝ≥0) :
    t • v993865 r n γ = w820791 r (t • w883580.Cone.w398937 n γ) 0 := by
  funext i j μ
  simp only [v993865, w820791, Pi.smul_apply, Pi.zero_apply, add_zero, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply,
    Pi.natCast_apply]
  ring

theorem w908951 (t : ℝ≥0) (γ : ℝ → ℝ≥0) (i : Fin (r + 1)) :
    (t • v993865 r n γ) i = (t * ((r - (i : ℕ) : ℕ) : ℝ≥0)) • w883580.Cone.w398937 n γ := by
  show t • ((r - (i : ℕ)) • w883580.Cone.w398937 n γ) = _
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0, smul_smul]

theorem w312960 {J : Set ℝ} (w513829 : MeasurableSet J) (t : ℝ≥0) :
    w192414 n (t • v993865 r n (J.indicator fun _ => (1 : ℝ≥0))) := fun i => by
  rw [w908951]; exact w853247 w513829 _

theorem w224091 {J : Set ℝ} (w513829 : MeasurableSet J) {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}
    (w512847 : w369767 Z) (t w499190 : ℝ≥0) (w : v617641) :
    w530770 (w497057 S n (t • v993865 r n (J.indicator fun _ => (1 : ℝ≥0))) Z w)
      (w883580.Cone.v896483 S n (fun _ : Fin (r + 1) =>
        (w499190 * r) • w883580.Cone.w398937 n (J.indicator fun _ => (1 : ℝ≥0))) Z) =
      n * t * w499190 * r * w025060 p (w883580.v036057 p (J.indicator fun _ => (1 : ℝ≥0)))
        (w883580.v036057 p (J.indicator fun _ => (1 : ℝ≥0))) * (r * (r + 1) / 2) := by
  have w251034 : w192414 n (fun _ : Fin (r + 1) =>
      (w499190 * r) • w883580.Cone.w398937 n (J.indicator fun _ => (1 : ℝ≥0))) := fun _ => w853247 w513829 _
  rw [← w974247 S w251034 (fun _ => rfl) w512847 w, w157749 S (w312960 w513829 t) w251034 w512847]
  unfold w183652
  simp only [w908951, w948941, NNReal.coe_mul, NNReal.coe_natCast]
  rw [← w308211 r, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem w690996 {J : Set ℝ} (w513829 : MeasurableSet J) {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)}
    (w512847 : w369767 Z) (w499190 : ℝ≥0) :
    w530770 (w883580.Cone.v896483 S n (fun _ : Fin (r + 1) =>
             (w499190 * r) • w883580.Cone.w398937 n (J.indicator fun _ => (1 : ℝ≥0))) Z)
      (w883580.Cone.v896483 S n (fun _ : Fin (r + 1) =>
        (w499190 * r) • w883580.Cone.w398937 n (J.indicator fun _ => (1 : ℝ≥0))) Z) =
      (r + 1) * (n * (((r : ℝ) * w499190) ^ 2 * w025060 p (w883580.v036057 p (J.indicator fun _ => (1 : ℝ≥0)))
        (w883580.v036057 p (J.indicator fun _ => (1 : ℝ≥0))))) := by
  rw [w883580.Cone.w241033 S (fun _ => w853247 w513829 _) (fun _ => w853247 w513829 _) w512847]
  simp only [w948941, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem w805989 (hW : w883580.w356041) (hn : 1 ≤ n) (hp : 7 ≤ p)
    {Z : w131897 → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z) {w499190 : ℝ≥0} {J : Set ℝ}
    (w513829 : MeasurableSet J) (w337794 : J ⊆ Set.Ici (2 * (w499190 : ℝ)) ∩ v383305 p) {Δ : Type} {Z' : w131897 → Δ}
    (w517611 : Indep Z Z') {y : OnePoint (ZMod p) → W.M.F} (hy : ∀ v ∈ w747023 p, v050344 Z' (y v))
    (s : OnePoint (ZMod p)) :
    w225675 (v812354 p (w747023 p) (fun x => w497057 S n ((w499190 * (v599770 (w812163 p x)).toNNReal) •
            v993865 r n (J.indicator fun _ => (1 : ℝ≥0))) Z (v253188 (w812163 p x)) ⊞₂ y x) s) ^ 2 ≤
      n * ((r + 1) * r ^ 2 * Real.log p + (r + 1) * ((r : ℝ) * w499190) ^ 2 *
        w025060 p (w883580.v036057 p (J.indicator fun _ => (1 : ℝ≥0))) (w883580.v036057 p (J.indicator fun _ => (1 : ℝ≥0)))) +
      w225675 (v812354 p (w747023 p) y s) ^ 2 := by
  classical
  have h := w397498 S hW hn w512847 w517611 (w747023 p)
    (fun x => (w499190 * (v599770 (w812163 p x)).toNNReal) • w883580.Cone.w398937 n (J.indicator fun _ => (1 : ℝ≥0)))
    (fun _ => 0) (fun _ => w853247 w513829 _) (fun _ => w019231) (w763850 p) w152951 hy s
  have w214820 : v812354 p (w747023 p) (fun x => w497057 S n ((w499190 * (v599770 (w812163 p x)).toNNReal) •
        v993865 r n (J.indicator fun _ => (1 : ℝ≥0))) Z (v253188 (w812163 p x)) ⊞₂ y x) s =
      v812354 p (w747023 p) (fun v => w497057 S n (w820791 r ((w499190 * (v599770 (w812163 p v)).toNNReal) •
        w883580.Cone.w398937 n (J.indicator fun _ => (1 : ℝ≥0))) 0) Z (w763850 p v) ⊞₂ y v) s := by
    refine w996528 (fun x hx => ?_) _
    rw [w763850, if_pos hx, ← w754802]
  rw [w214820]
  refine le_trans h (add_le_add_left ?_ _)
  refine le_trans (Finset.sum_le_sum fun j hj =>
    w089248 (r := r) (n := n) hW hp w513829 w337794 (Finset.mem_range.1 hj)) ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

theorem w316819 {κ : ℕ} {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z)
    (e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n))) :
    ∃ ℒ : Set W.M.F, w062227 ℒ ∧
      (∀ a : w228079 r, w192414 n a → ∀ k, w883580.Cone.v896483 S n a (fun ω => e (Z ω k)) ∈ ℒ) ∧
      (∀ a b : w228079 r, w192414 n a → w192414 n b → ∀ k l, k ≠ l →
        w530770 (w883580.Cone.v896483 S n a (fun ω => e (Z ω k))) (w883580.Cone.v896483 S n b (fun ω => e (Z ω l))) = 0) := by
  classical
  let Φ : (Fin κ → Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin κ × Fin (r + 1) → ZMod (p ^ n)) :=
    (Equiv.piCongrRight fun _ => e).trans (Equiv.curry (Fin κ) (Fin (r + 1)) (ZMod (p ^ n))).symm
  have hΦ : w369767 (Φ ∘ Z) := w512847.comp (w546029 Φ)
  obtain ⟨ℒ, w900957, hmem, -, w118788⟩ := S.w500293 (E := fun α ω => Φ (Z ω) α) hΦ
  have w167635 : ∀ (a : w228079 r) (k : Fin κ), w883580.Cone.v896483 S n a (fun ω => e (Z ω k)) =
      w381257 Finset.univ fun i => w883580.w255659 S n (a i) (fun ω => Φ (Z ω) (k, i)) := fun a k => rfl
  refine ⟨ℒ, w900957, fun a ha k => ?_, fun a b ha hb k l w794563 => ?_⟩
  · rw [w167635 a k]
    exact w900957.w298875 fun i _ => hmem (k, i) _ (w883580.Cone.w616143 S (ha i))
  · rw [w167635 a k, w167635 b l, w900957.w456797 (fun i _ => hmem (k, i) _ (w883580.Cone.w616143 S (ha i)))
      (fun i _ => hmem (l, i) _ (w883580.Cone.w616143 S (hb i)))]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    exact w118788 (k, i) (l, j) _ _ (fun h => w794563 (congrArg Prod.fst h)) (w883580.Cone.w616143 S (ha i))
      (w883580.Cone.w616143 S (hb j))

theorem w177301 {κ : ℕ} {Z : w131897 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (w512847 : w369767 Z)
    (w : v617641) :
    ∃ ℒ : Set W.M.F, w062227 ℒ ∧
      (∀ a : w228079 r, w192414 n a → ∀ k, w497057 S n a (fun ω => Z ω k) w ∈ ℒ) ∧
      (∀ a b : w228079 r, w192414 n a → w192414 n b → ∀ k l, k ≠ l →
        w530770 (w497057 S n a (fun ω => Z ω k) w) (w497057 S n b (fun ω => Z ω l) w) = 0) := by
  classical
  cases w with
  | none =>
    obtain ⟨ℒ, w900957, hmem, w118788⟩ := w316819 S w512847 (Equiv.refl _)
    exact ⟨ℒ, w900957, fun a ha k => hmem (a ∘ Fin.rev) (fun i => ha _) k,
      fun a b ha hb k l w794563 => w118788 _ _ (fun i => ha _) (fun i => hb _) k l w794563⟩
  | some v =>
    let C := w846005 r ((v : ℤ) : ZMod (p ^ n))
    have hC : IsUnit C.det := by rw [w507908]; exact isUnit_one
    let e : (Fin (r + 1) → ZMod (p ^ n)) ≃ (Fin (r + 1) → ZMod (p ^ n)) :=
      { toFun := fun x => Matrix.mulVec C x
        invFun := fun x => Matrix.mulVec C⁻¹ x
        left_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hC]
        right_inv := fun x => by simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hC] }
    obtain ⟨ℒ, w900957, hmem, w118788⟩ := w316819 S w512847 e
    exact ⟨ℒ, w900957, fun a ha k => hmem a ha k, fun a b ha hb k l w794563 => w118788 a b ha hb k l w794563⟩

end w920300.w685658
