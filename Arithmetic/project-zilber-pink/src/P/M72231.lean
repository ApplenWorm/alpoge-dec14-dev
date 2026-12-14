import P.M06183
import P.M79556
import P.M03544

set_option autoImplicit false
noncomputable section
namespace w399838.w624951.w559826
open w693945
def w086616 (c : ℕ) (f : ℕ → ℕ) : Prop := ∀ X : ℕ, 2 ≤ X → f X ≤ X ^ c
variable {c c' : ℕ} {f g : ℕ → ℕ}
theorem w086616.const (n : ℕ) : w086616 n fun _ => n := fun _ h => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h n)
theorem w086616.v011996 : w086616 1 fun X => X := fun _ _ => (pow_one _).ge
theorem w086616.mul (h : w086616 c f) (h' : w086616 c' g) : w086616 (c + c') fun X => f X * g X := fun X l =>
  (Nat.mul_le_mul (h X l) (h' X l)).trans_eq (pow_add ..).symm
theorem w086616.add (h : w086616 c f) (h' : w086616 c' g) : w086616 (c + c' + 1) fun X => f X + g X := fun X l => by
  have u := (h X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right c c'))
  have v := (h' X l).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left c' c))
  rw [pow_succ]; nlinarith
theorem w086616.pow (h : w086616 c f) (n : ℕ) : w086616 (c * n) fun X => f X ^ n := fun X l => pow_mul X c n ▸ Nat.pow_le_pow_left (h X l) n
variable {R a n r N e : ℕ} (w774495 : w524132 R)
include w774495
theorem v952775 (ha : a ≤ A 9 R) (hn : n ≤ R) (hr : r ≤ R) (hN : N ≤ R) (he : e ≤ A 9 R) : ∃ c ≤ A 40 R, w086616 c fun M =>
    (a * (n + 2).factorial + M) * (((M + 2 + 1) * n + 1) * (4 * r + 1) * (M + 1) ^ N + 1) * (((M + 2 + 1) * n + e + 9) * (2 * M) + 1) := by
  constructor; constructor; swap
  · repeat' with_reducible first | exact w086616.const _ | exact w086616.v011996 | apply w086616.add | apply w086616.mul | apply w086616.pow
  repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply ad w774495 | apply v665522 w774495 | apply w857491 w774495 | apply w249014 w774495
theorem w496045 (ha : a ≤ R) (hn : n ≤ R) : (a * (R + 1) ^ n) ^ (1 + (2 * R + 1) * n + 1 + 1) ≤ A 9 R ∧ 1 + (2 * R + 1) * n + 1 + 1 + 1 ≤ A 9 R := by
  have : R ≤ R := le_rfl
  constructor <;> repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply ad w774495 | apply v665522 w774495 | apply w857491 w774495 | apply w249014 w774495
end w399838.w624951.w559826

namespace w581521.w624951.w172655
open Matrix w581521.N w581521.N.w334136 w810138.w250134
open Finsupp (degree single)
section
variable {k : IntermediateField ℚ ℂ} {D d e m r δ : ℕ} {A ι : Type} [CommRing A] [Algebra ℂ A] {N : ℕ} {R : w580425 A N} {G : ι → A}
theorem w254539 (h : ∀ i, w654877 k R δ m (D ^ e) (G i)) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (s : Finset ι) :
    w654877 k R δ m (D ^ ((e + 1) * s.card)) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact w667225
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, mul_comm (G _)]; exact ih.mul (h i) h0 h1 h2
theorem w907246 [Fintype ι] {P : MvPolynomial ι ℂ} (p : P.totalDegree ≤ r) (q : ∀ ν, w224615 k d (P.coeff ν))
    (a : d * (r + 1) ^ Fintype.card ι ∣ D) (h0 : 0 < D) (h1 : 0 < δ) (h2 : 2 ^ m ∣ D) (h : ∀ i, w654877 k R δ m D (G i)) :
    w654877 k R δ m (D ^ (1 + (2 * r + 1) * Fintype.card ι + 1 + 1)) (MvPolynomial.aeval G P) := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', pow_succ]
  refine w377246 (fun ν hν => w654877.mul (w700266 ((q ν).up ((dvd_of_mul_right_dvd a).trans (by simp)) (by positivity)))
    (w254539 (fun i => ?_) h0 h1 h2 _) h0 h1 h2) ((w399838.w419881.w399777 p).trans (Nat.le_of_dvd h0 (dvd_of_mul_left_dvd a)))
  exact (w654877.pow (e := 1) ((pow_one D).symm ▸ h i) h0 h1 h2 _).le h0 h1 (Nat.mul_le_mul_left 2 (w399838.w419881.v281426 p hν i))
end

theorem w159995 : w399838.w624951.w895011 := by
  intro A _ _ N R ι _ n G b b' P Q l Λ k w608293 d w774495 w776711 cd d0 w214359 dg h1 h2 h3 h4 h5 w911673 h7 w376869
  haveI := w776711.1
  obtain ⟨J, w513829⟩ : ∃ J : ι → Fin n → ℂ, ∀ t r, R.ev (MvPolynomial.aeval G (Q t r)) = J t r := ⟨_, fun _ _ => rfl⟩
  obtain ⟨D₀, e, s0, w617143, w020316, s1, s2, w624511⟩ : ∃ D₀ e, 0 < D₀ ∧ D₀ ≤ w399838.A 9 w608293 ∧ e + 1 ≤ w399838.A 9 w608293 ∧ d ∣ D₀ ∧ (∀ t r, w224615 k D₀ (J t r)) ∧
      ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 0 < D → 0 < δ → (∀ t, w654877 k R δ m D (G t)) → 0 < e ∧
        w654877 k R δ m (D ^ e) (MvPolynomial.aeval G P) ∧ ∀ t r, w654877 k R δ m (D ^ e) (MvPolynomial.aeval G (Q t r)) := by
    have u := w399838.w624951.w559826.w496045 w774495 w214359 (show Fintype.card ι ≤ w608293 by omega)
    have v := dvd_pow_self (d * (w608293 + 1) ^ Fintype.card ι) (Nat.succ_ne_zero (1 + (2 * w608293 + 1) * Fintype.card ι + 1))
    refine ⟨_, _, by positivity, u.1, u.2, dvd_of_mul_right_dvd v, fun t r => ?_, fun D δ m a1 a2 a3 w560602 w531508 => ⟨Nat.succ_pos _,
      w907246 dg.1 (fun ν => (h1 ν).1) (v.trans a1) a3 w560602 a2 w531508, fun t r =>
        w907246 (dg.2 t r) (fun ν => (h1 ν).2 t r) (v.trans a1) a3 w560602 a2 w531508⟩⟩
    rw [← w513829]
    exact w719129.1 (w907246 (m := 0) (dg.2 t r) (fun ν => (h1 ν).2 t r) dvd_rfl (by positivity) one_pos (one_dvd _) fun i =>
      w719129.2 fun w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ w224615.up (h4 i) (dvd_mul_right _ _) (by positivity)) [] le_rfl
  have w886459 : w224615 k D₀ l := w224615.up h2 s1 s0
  have w407511 : ∀ a, w224615 k D₀ (Λ a) := fun a => w224615.up (h3 a).1 s1 s0
  have w215507 : ∀ a r, w224615 k D₀ (R.w324956 [a] (G (b r))) := fun a r => w224615.up ((h3 a).2 r) s1 s0
  have w550863 : ∀ t, w224615 k D₀ (R.ev (G t)) := fun t => w224615.up (h4 t) s1 s0
  obtain ⟨F, f1, f2⟩ : ∃ F : Option (ι × Fin n) → A, (∀ o, R.ev (F o) = 0 ∧ ∀ D δ m, D₀ ∣ D → 2 ^ m ∣ D → 2 ≤ D → 0 < δ →
      (∀ t, w654877 k R δ m D (G t)) → w654877 k R δ m (D ^ (e + 1)) (F o)) ∧ ∀ a t, R.d a (G t) = ∑ r, J t r • R.d a (G (b r)) +
        ∑ o : Option (Fin n), F (o.map (t, ·)) * R.d a (G (o.elim t b)) := by
    refine ⟨fun o => o.elim (1 - MvPolynomial.aeval G P) fun p => MvPolynomial.aeval G (Q p.1 p.2) - algebraMap ℂ A (J p.1 p.2),
      Option.rec ⟨by simp only [Option.elim, map_sub, map_one, h5, sub_self], fun D δ m a1 a2 a3 w560602 w531508 => ?x⟩
        fun p => ⟨(map_sub _ _ _).trans (sub_eq_zero.2 ((w513829 _ _).trans (R.ev.commutes _).symm)), fun D δ m a1 a2 a3 w560602 w531508 => ?y⟩, fun a t => ?_⟩
    case x =>
      simp only [Option.elim, sub_eq_add_neg]
      exact (w667225.le (by omega) w560602 e.zero_le).add (w624511 D δ m a1 a2 (by omega) w560602 w531508).2.1.v480196 a3
    case y =>
      have u := w624511 D δ m a1 a2 (by omega) w560602 w531508
      simp only [Option.elim, sub_eq_add_neg]
      exact (u.2.2 _ _).add (w700266 ((s2 _ _).up (a1.trans (dvd_pow_self D u.1.ne')) (by positivity))).v480196 a3
    simp only [Fintype.sum_option, Option.map, Option.elim, sub_mul, Finset.sum_sub_distrib, ← w911673, Algebra.smul_def]
    ring
  generalize e + 1 = e' at w020316 f1
  obtain ⟨c, c1, hc⟩ := w399838.w624951.w559826.v952775 w774495 w617143 (show n ≤ w608293 by omega) w776711.2.1 (show N ≤ w608293 by omega) w020316
  refine ⟨c, c1, fun M₀ => ?_⟩
  have m1 : M₀ ≤ M₀ + 2 ∧ 2 ≤ M₀ + 2 := by omega
  generalize M₀ + 2 = M at m1
  have n1 : ∀ D, D₀ ∣ D → 2 ≤ D → ∀ ν ∈ w279451 N M, ∀ r s, w224615 k (D ^ (M + 2))
      (((l * v454453 Λ ν) • (1 : w427199 n ℂ) - of fun r s => J (b' r) s) r s) := fun D a1 a2 ν hν r s => by
    rw [Matrix.sub_apply, sub_eq_add_neg, Matrix.smul_apply, Matrix.one_apply]
    refine w224615.add (D := D ^ (M + 1)) ?_ ((s2 _ _).v480196.up (a1.trans (dvd_pow_self D M.succ_ne_zero)) (by positivity)) a2
    split_ifs
    · rw [smul_eq_mul, mul_one, mul_comm]
      exact ((w561143 (fun a => (w407511 a).up a1 (by omega)) ν).le (by omega) (w299174.1 hν)).mul (w886459.up a1 (by omega))
    · rw [smul_zero]
      exact w592270
  have w570428 : ∀ D, D₀ * (n + 2).factorial * 2 ^ M ∣ D → 0 < D →
      D₀ ∣ D ∧ 2 ^ M ∣ D ∧ n + 2 ≤ D ∧ n.factorial ≤ D := fun D a1 a2 =>
    have a3 := dvd_of_mul_right_dvd a1
    have w560602 := Nat.le_of_dvd a2 (dvd_of_mul_left_dvd a3)
    ⟨dvd_of_mul_right_dvd a3, dvd_of_mul_left_dvd a1,
      (Nat.self_le_factorial _).trans w560602, (Nat.factorial_le le_self_add).trans w560602⟩
  have w074350 := w570428 _ dvd_rfl (by positivity)
  obtain ⟨D, e1, e2, w694113, w033666⟩ := w225001 (w279451 N M) (by positivity) (fun ν hν => w009344 w074350.2.2.2
    (n1 _ w074350.1 (le_add_self.trans w074350.2.2.1) ν hν)) w789014
  obtain ⟨g1, w731638, w969539, w120277⟩ := w570428 D e1 e2
  have w809400 : ∀ ν ∈ w279451 N M, ∀ r s, w224615 k (D ^ ((M + 2 + 1) * n + 1 + 1))
      (((l * v454453 Λ ν) • (1 : w427199 n ℂ) - of fun r s => J (b' r) s)⁻¹ r s) := fun ν hν r s => by
    rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, mul_comm (_⁻¹ : ℂ), adjugate_apply]
    refine (w009344 w120277 fun i j => ?_).mul (w033666 ν hν)
    rw [updateRow_apply, Pi.single_apply]
    split_ifs
    exacts [w043612 (by positivity), w592270, n1 D g1 (by omega) ν hν i j]
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = D ^ ((M + 2 + 1) * n + e' + 9) := ⟨_, rfl⟩
  have δ0 : 0 < δ := by rw [hδ]; positivity
  have main : ∀ m ≤ M, ∀ t, w654877 k R δ m D (G t) := fun m => by
    induction m with
    | zero => exact fun _ t w hw => List.length_eq_zero_iff.1 (Nat.le_zero.1 hw) ▸ (w550863 t).up (g1.mul_right _) (by positivity)
    | succ m ih =>
    intro hm t w hw
    replace ih := ih (by omega)
    obtain hw | hw := (Nat.le_succ_iff.1 hw)
    · exact ih t w hw
    obtain ⟨a, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    obtain rfl : w.length = m := Nat.succ_injective hw
    have w393090 := (pow_dvd_pow 2 (Nat.le_of_succ_le hm)).trans w731638
    have w223984 : ∀ t, w224615 k (δ ^ (2 * w.length) * D ^ (e' + 3)) (R.w324956 (a :: w) (G t) - ∑ r, J t r * R.w324956 (a :: w) (G (b r))) := fun t => by
      rw [w580425.w324956, f2, (w884831 R w).map_add, w682978, w682978]
      simp only [(w884831 R w).map_smul, smul_eq_mul, w580425.w324956]
      rw [add_sub_cancel_left, pow_succ, ← mul_assoc]
      refine w769672 (fun o _ => (w360058 (E := δ ^ (2 * w.length) * D ^ (e' + 1)) w fun u v c => ?_).up
        (by rw [pow_succ D (e' + 1), ← mul_assoc]; exact mul_dvd_mul_left _ w393090) (by positivity)) (by simp; omega)
      cases u with
      | nil => rw [w580425.w324956, (f1 _).1, zero_mul]; exact w592270
      | cons a' u =>
        rw [List.length_cons] at c
        refine (((f1 _).2 D δ _ g1 w393090 (by omega) δ0 ih (a' :: u) (by simp; omega)).mul
          (ih _ (a :: v) (by simp; omega))).up (dvd_of_eq ?_) (by positivity)
        rw [mul_mul_mul_comm, ← pow_add δ, mul_comm, List.length_cons, List.length_cons]
        exact congrArg (δ ^ · * _) (by omega)
    have y2 : ∀ r, w224615 k (δ ^ (2 * w.length) * D ^ ((M + 2 + 1) * n + 1 + 1 + (e' + 3) + 1)) (R.w324956 (a :: w) (G (b r))) := fun r => by
      cases w with
      | nil => exact (w215507 a r).up ((g1.trans (dvd_pow_self D (Nat.succ_ne_zero _))).mul_left _) (by positivity)
      | cons a' w =>
        obtain ⟨ν, v1, v2⟩ := v333374 Λ (a :: a' :: w)
        have v3 := w376869 (a :: a' :: w) (by simp)
        simp only [w513829, v2] at v3
        refine (congrArg _ (w411714 v3 (x := fun r => R.w324956 (a :: a' :: w) (G (b r))) ?_ r)).mp
          (v505032 (w809400 ν (w299174.2 (v1.trans_le hm)) r) (fun s => w223984 (b' s)) (by simp; omega))
        rw [sub_mulVec, smul_mulVec, one_mulVec]
        funext s
        rw [h7, v2]
        rfl
    rw [← sub_add_cancel (R.w324956 (a :: w) (G t)) (∑ r, J t r * R.w324956 (a :: w) (G (b r)))]
    refine (((w223984 t).up (mul_dvd_mul_left _ (pow_dvd_pow D (by omega))) (by positivity)).add (v505032 (e := 1) (fun r =>
      (s2 t r).up (g1.trans (by simp)) (by positivity)) y2 (by simp; omega)) (le_add_self.trans w969539)).up ⟨D, ?_⟩ (by positivity)
    rw [show 2 * (a :: w).length - 1 = 2 * w.length + 1 from rfl, pow_succ δ]
    generalize δ ^ (2 * w.length) = z
    rw [hδ]
    ring
  refine w519644 (D := δ ^ (2 * M) * D) (by positivity) ?_ fun z ⟨t, w, hw, e⟩ => e ▸ (main M le_rfl t w (hw.trans m1.1)).up
    (mul_comm D _ ▸ mul_dvd_mul_left D (pow_dvd_pow δ (by omega))) (by positivity)
  refine le_trans ?_ (Nat.pow_le_pow_right two_pos (hc M m1.2))
  rw [hδ, ← pow_mul, ← pow_succ, pow_mul 2, pow_mul 2, pow_add 2]
  exact Nat.pow_le_pow_left (w694113.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le) _)) _
end w581521.w624951.w172655
