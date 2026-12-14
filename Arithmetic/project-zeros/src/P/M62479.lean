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
  rcases x with j | ⟨a, b⟩ <;> induction t using OnePoint.rec <;> induction t' using OnePoint.rec <;>
    simp_all [w101917]

private theorem w342111 {β : Type} [AddCommMonoid β] (g : OnePoint (ZMod p) → β) :
    ∑ t, g t = g OnePoint.infty + ∑ a : ZMod p, g a := Fintype.sum_option g

theorem w724520 (f : v084879 p → ℝ) : ∑ x, ∑ t, f (w101917 x t) = (p + 1) * ∑ l, f l := by
  have shift : ∀ s b : ZMod p, ∑ a : ZMod p, f (some ((s : OnePoint (ZMod p)), a + s * b)) =
      ∑ c : ZMod p, f (some ((s : OnePoint (ZMod p)), c)) := fun s b =>
    Fintype.sum_equiv (Equiv.addRight (s * b)) _ _ fun _ => rfl
  have off : ∑ a : ZMod p, ∑ b : ZMod p, ∑ s : ZMod p, f (some ((s : OnePoint (ZMod p)), a + s * b)) =
      p * ∑ s : ZMod p, ∑ c : ZMod p, f (some ((s : OnePoint (ZMod p)), c)) := by
    rw [Finset.sum_comm, Finset.sum_congr rfl fun b _ => Finset.sum_comm]
    simp only [shift, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_option, w342111, w101917,
    OnePoint.elim_infty, OnePoint.elim_some]
  simp only [Finset.sum_add_distrib, off, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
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
  rcases x with j | ⟨a, b⟩ <;> [induction j using OnePoint.rec; skip] <;> simp [v761929, Matrix.det_fin_three]

theorem w730176 (x : v294081 p) (t : OnePoint (ZMod p)) : ∃ c : K, Matrix.vecMul (w105006 K (w101917 x t) 0) (v761929 K x) =
    ![c * w004295 (v343061 p t) 0 0, c * w004295 (v343061 p t) 0 1, 0] := by
  rcases x with j | ⟨a, b⟩ <;> [induction j using OnePoint.rec <;> induction t using OnePoint.rec;
      induction t using OnePoint.rec] <;>
    first
    | (refine ⟨-1, ?_⟩; ext i; fin_cases i <;> simp [w101917, w105006, w582721, v761929, w004295, v343061, Matrix.vecMul,
        dotProduct, Fin.sum_univ_three]; done)
    | (refine ⟨1, ?_⟩; ext i; fin_cases i <;> simp [w101917, w105006, w582721, v761929, w004295, v343061, Matrix.vecMul,
        dotProduct, Fin.sum_univ_three])

theorem w819353 {H H' : Matrix (Fin 3) (Fin 3) K} (h : ∃ i j, H i 2 * H' j 2 ≠ H j 2 * H' i 2) :
    ∃ l, Matrix.vecMul l H 2 = 1 ∧ Matrix.vecMul l H' 2 = 0 := by
  obtain ⟨i, j, hij⟩ := h
  set D := H i 2 * H' j 2 - H j 2 * H' i 2
  have hD : D ≠ 0 := sub_ne_zero.2 hij
  have ev : ∀ G : Matrix (Fin 3) (Fin 3) K,
      Matrix.vecMul (fun k => ((if k = i then H' j 2 else 0) - (if k = j then H' i 2 else 0)) / D) G 2 =
        (G i 2 * H' j 2 - G j 2 * H' i 2) / D := fun G => by
    simp only [Matrix.vecMul, dotProduct, div_mul_eq_mul_div, sub_mul, ite_mul, zero_mul, ← Finset.sum_div,
      Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  refine ⟨_, (ev H).trans (div_self hD), (ev H').trans ?_⟩
  rw [mul_comm (H' i 2), sub_self, zero_div]

theorem w167844 (x y : v294081 p) (h : x ≠ y) :
    ∃ l, Matrix.vecMul l (v761929 K x) 2 = 1 ∧ Matrix.vecMul l (v761929 K y) 2 = 0 := by
  apply w819353
  have inj := (algebraMap (ZMod p) K).injective
  rcases x with j | ⟨a, b⟩ <;> rcases y with j' | ⟨a', b'⟩
  · induction j using OnePoint.rec <;> induction j' using OnePoint.rec
    · exact absurd rfl h
    iterate 2 exact ⟨1, 2, by simp [v761929]⟩
    rename_i s' s
    have hs : s ≠ s' := fun e => h (by rw [e])
    exact ⟨1, 2, by simp [v761929, inj.eq_iff, hs.symm]⟩
  · induction j using OnePoint.rec
    exacts [⟨0, 1, by simp [v761929]⟩, ⟨0, 2, by simp [v761929]⟩]
  · induction j' using OnePoint.rec
    exacts [⟨0, 1, by simp [v761929]⟩, ⟨0, 2, by simp [v761929]⟩]
  · by_cases ha : a = a'
    · subst ha
      have hb : b ≠ b' := fun e => h (by rw [e])
      exact ⟨0, 2, by simp [v761929, inj.eq_iff, hb.symm]⟩
    · exact ⟨0, 1, by simp [v761929, inj.eq_iff, Ne.symm ha]⟩

theorem v388482 [Infinite K] {z : v084879 p → M.F} {R : ℕ} (hz : ∀ l, w327685 (z l) R) : ∀ᶠ n : ℕ in Filter.atTop,
    ((n + 2).choose 2 : ℕ) * M.v296260 - (n + 1) * ∑ l, w418327 (z l) R - p * ∑ l, w287016 (z l) R +
      ∑ x, w287016 (w674138 (w977391 p K) (w252820 p fun t => z (w101917 x t)) R OnePoint.infty) ((p + 1) * R) ≤
    w553964 (⨅ l, w661994 (w105006 K l) (z l) R n : M.Sub (v174850 n)) := by
  classical
  set q := 2 * ((p + 1) * R)
  filter_upwards [Filter.eventually_ge_atTop ((Fintype.card (v294081 p) - 1) * (q * q) + q),
    Filter.eventually_ge_atTop (2 * R)] with n hn hn2
  obtain ⟨S, hS⟩ := w647890 (H := v761929 K) (fun x => w672313 x) (fun x y h => w167844 x y h) q hn
  have loc := w937485 (M := M) (fun l => w661994 (w105006 K l) (z l) R n) w101917 w932622
    (fun x => w010273 (v761929 K x) q n) S hS (fun x t => w271977 (w004295 (v343061 p t)) (z (w101917 x t)) R q)
    fun x t => by
      obtain ⟨c, hc⟩ := w730176 (K := K) x t
      exact w938738 (by rw [w554659]; exact one_ne_zero) hc _ R q n
  rw [Finset.sum_congr rfl fun x _ => w032496 (fun t => hz (w101917 x t)) le_rfl,
    Finset.sum_sub_distrib, w724520 fun l => w287016 (z l) R] at loc
  have col : ∀ l, w224881 (w661994 (w105006 K l) (z l) R n) = (n + 1) * w418327 (z l) R - w287016 (z l) R :=
    fun l => w701062 (w614418 l) (hz l) (by omega)
  simp only [col, Finset.sum_sub_distrib, ← Finset.mul_sum] at loc
  unfold w224881 at loc
  rw [w038050, w386124] at loc
  linarith

end w097391
end w357961.w080701
