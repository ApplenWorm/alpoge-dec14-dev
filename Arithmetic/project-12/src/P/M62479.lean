module

public import P.M07587
public import P.M76413

@[expose] public section

open Polynomial
open scoped BigOperators
noncomputable section
namespace w357961.w080701
namespace w097391
open w903466 v767560 w904492 v747052.Sub w322504
variable {K : Type} [Field K] {M : w322504.{0} K} (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) K]

abbrev v084879 : Type := Option (OnePoint (ZMod p) × ZMod p)
abbrev v294081 : Type := OnePoint (ZMod p) ⊕ ZMod p × ZMod p

variable {p}
def w101917 : v294081 p → OnePoint (ZMod p) → v084879 p
  | .inl j, t => t.elim none fun a => some (j, a)
  | .inr x, t => t.elim (some (OnePoint.infty, x.2)) fun s => some (s, x.1 + s * x.2)

theorem w932622 (x : v294081 p) : Function.Injective (w101917 x) := by
  intro t t' h
  rcases x with j | x <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [w101917]

theorem w724520 (f : v084879 p → ℝ) : ∑ x, ∑ t, f (w101917 x t) = (p + 1) * ∑ l, f l := by
  have one : ∀ g : OnePoint (ZMod p) → ℝ, ∑ t, g t = g OnePoint.infty + ∑ s : ZMod p, g s :=
    fun g => Fintype.sum_option g
  have shift : ∀ s b : ZMod p, ∑ a, f (some (s, a + s * b)) = ∑ a, f (some (s, a)) := fun s b =>
    Equiv.sum_comp (Equiv.addRight (s * b)) fun a => f (some (s, a))
  have off : ∑ a, ∑ b, ∑ s : ZMod p, f (some (s, a + s * b)) = p * ∑ s : ZMod p, ∑ a, f (some (s, a)) := by
    rw [Finset.sum_comm]
    simp only [Finset.sum_comm (γ := ZMod p) (f := fun (a s : ZMod p) => f (some (s, a + s * _))), shift,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, one, w101917, OnePoint.elim_infty,
    OnePoint.elim_some, Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  ring

variable (K) in
def w105006 (l : v084879 p) : Matrix (Fin 3) (Fin 3) K := l.elim 1 fun x => w582721 p x.1 x.2

theorem w614418 (l : v084879 p) : (w105006 K l).det ≠ 0 := by
  rcases l with _ | ⟨j, a⟩
  · simp [w105006]
  · induction j using OnePoint.rec <;> simp [w105006, w582721, Matrix.det_fin_three]

variable (K) in
def v761929 : v294081 p → Matrix (Fin 3) (Fin 3) K
  | .inl j => j.elim !![0, -1, 0; 0, 0, 1; 1, 0, 0] fun s => !![0, -1, 0; 1, 0, -algebraMap _ K s; 0, 0, 1]
  | .inr x => !![0, 0, 1; 1, 0, -algebraMap _ K x.1; 0, -1, -algebraMap _ K x.2]

theorem w672313 (x : v294081 p) : (v761929 K x).det ≠ 0 := by
  rcases x with j | x
  · induction j using OnePoint.rec <;> simp [v761929, Matrix.det_fin_three]
  · simp [v761929, Matrix.det_fin_three]

theorem w730176 (x : v294081 p) (t : OnePoint (ZMod p)) : ∃ c : K, Matrix.vecMul (w105006 K (w101917 x t) 0) (v761929 K x) =
    ![c * w004295 (v343061 p t) 0 0, c * w004295 (v343061 p t) 0 1, 0] := by
  induction t using OnePoint.rec with
  | infty =>
    refine ⟨-1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [w105006, w101917, v761929, v343061, w004295, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [w105006, w582721, w101917, v761929, v343061, w004295, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
  | coe s =>
    refine ⟨1, funext fun i => ?_⟩
    rcases x with j | x
    · induction j using OnePoint.rec <;> fin_cases i <;>
        simp [w105006, w582721, w101917, v761929, v343061, w004295, Matrix.vecMul, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> simp [w105006, w582721, w101917, v761929, v343061, w004295, Matrix.vecMul, dotProduct, Fin.sum_univ_three]

theorem w819353 {H H' : Matrix (Fin 3) (Fin 3) K} (h : ∃ i j, H i 2 * H' j 2 ≠ H j 2 * H' i 2) :
    ∃ l, Matrix.vecMul l H 2 = 1 ∧ Matrix.vecMul l H' 2 = 0 := by
  obtain ⟨i, j, h⟩ := h
  have h' := sub_ne_zero.2 h
  refine ⟨(H i 2 * H' j 2 - H j 2 * H' i 2)⁻¹ • (H' j 2 • Pi.single i 1 - H' i 2 • Pi.single j 1), ?_, ?_⟩ <;>
    simp only [Matrix.smul_vecMul, Matrix.sub_vecMul, Matrix.single_one_vecMul, Pi.smul_apply, Pi.sub_apply,
      smul_eq_mul, Matrix.row_apply]
  · field_simp
  · ring

theorem w167844 (x y : v294081 p) (h : x ≠ y) :
    ∃ l, Matrix.vecMul l (v761929 K x) 2 = 1 ∧ Matrix.vecMul l (v761929 K y) 2 = 0 := by
  refine w819353 ?_
  by_contra hc
  push Not at hc
  have h₁ := hc 0 1
  have h₂ := hc 0 2
  have h₃ := hc 1 2
  have inj : ∀ a b : ZMod p, algebraMap _ K a = algebraMap _ K b ↔ a = b := fun _ _ =>
    (algebraMap (ZMod p) K).injective.eq_iff
  apply h
  rcases x with j | x <;> rcases y with j' | y
  · induction j using OnePoint.rec <;> induction j' using OnePoint.rec <;> simp_all [v761929]
  · induction j using OnePoint.rec <;> simp [v761929] at h₁ h₂
  · induction j' using OnePoint.rec <;> simp [v761929] at h₁ h₂
  · simp_all [v761929, Prod.ext_iff]

theorem v388482 [Infinite K] {z : v084879 p → M.F} {R : ℕ} (hz : ∀ l, w327685 (z l) R) : ∀ᶠ n : ℕ in Filter.atTop,
    ((n + 2).choose 2 : ℕ) * M.v296260 - (n + 1) * ∑ l, w418327 (z l) R - p * ∑ l, w287016 (z l) R +
      ∑ x, w287016 (w674138 (w977391 p K) (w252820 p fun t => z (w101917 x t)) R OnePoint.infty) ((p + 1) * R) ≤
    w553964 (⨅ l, w661994 (w105006 K l) (z l) R n : M.Sub (v174850 n)) := by
  classical
  set q := 2 * ((p + 1) * R)
  filter_upwards [Filter.eventually_ge_atTop ((Fintype.card (v294081 p) - 1) * (q * q) + q),
    Filter.eventually_ge_atTop (2 * R)] with n hn hn'
  obtain ⟨S, hS⟩ := w647890 (w672313 (K := K)) w167844 q hn
  have key := w937485 (fun l => w661994 (w105006 K l) (z l) R n) w101917 w932622
    (fun x => w010273 (v761929 K x) q n) S hS (fun x t => w271977 (w004295 (v343061 p t)) (z (w101917 x t)) R q)
    fun x t => w938738 (by rw [w554659]; exact one_ne_zero) (w730176 x t).choose_spec _ R q n
  have line : ∀ l, w224881 (w661994 (w105006 K l) (z l) R n) = (n + 1) * w418327 (z l) R - w287016 (z l) R := fun l =>
    w701062 (w614418 l) (hz l) (by omega)
  rw [Finset.sum_congr rfl fun x _ => w032496 (fun t => hz (w101917 x t)) le_rfl, Finset.sum_sub_distrib,
    w724520 fun l => w287016 (z l) R, Finset.sum_congr rfl fun l _ => line l, Finset.sum_sub_distrib,
    ← Finset.mul_sum, w224881, w038050, w386124] at key
  linarith

end w097391
end w357961.w080701
