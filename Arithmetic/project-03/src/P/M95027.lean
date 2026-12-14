import P.M68816
import P.M70795
import P.M02744

namespace w595962

open w242173.K Matrix Complex w439130.w611278 Module

variable {g M : ℕ}

open Submodule in
private theorem w293618 {K ι : Type} [Field K] [Algebra K ℂ] [Fintype ι] {y : ι → ℂ} {n : ι → ℕ}
    (hn : ∀ i, 2 ≤ n i) (h : ∀ i, y i ^ n i ∈ span K (insert 1 (Set.range y))) :
    FiniteDimensional K (IntermediateField.adjoin K (Set.range y)) ∧
      finrank K (IntermediateField.adjoin K (Set.range y)) ≤ ∏ i, n i := by
  classical
  let W := span K (Set.range fun e : ∀ i, Fin (n i) => ∏ i, y i ^ (e i : ℕ))
  have mono : ∀ d (e : ι → ℕ), ∑ i, e i < d → ∏ i, y i ^ e i ∈ W := fun d => by
    induction d with
    | zero => simp
    | succ d ih =>
      intro e he
      by_cases! k : ∀ i, e i < n i
      · exact subset_span ⟨fun i => ⟨e i, k i⟩, rfl⟩
      obtain ⟨i, hi⟩ := k
      obtain ⟨e, rfl⟩ := exists_add_of_le (show Pi.single i (n i) ≤ e from fun j => by
        by_cases c : j = i <;> simp [c, hi])
      have single : ∀ j m, ∏ l, y l ^ (Pi.single j m + e : ι → ℕ) l = y j ^ m * ∏ l, y l ^ e l := fun j m => by
        simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
        simp [Pi.single_apply]
      have := hn i
      simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ, ite_true] at he
      rw [single]
      refine (span_le (p := W.comap (LinearMap.mulRight K _))).2 ?_ (h i)
      rintro _ (rfl | ⟨j, rfl⟩)
      · simpa using ih e (by omega)
      · have := ih (Pi.single j 1 + e) (by simp [Finset.sum_add_distrib]; omega)
        rwa [single, pow_one] at this
  have le : (Algebra.adjoin K (Set.range y)).toSubmodule ≤ W := by
    rw [Algebra.adjoin_eq_span, span_le]
    intro x hx
    obtain ⟨e, rfl⟩ := Submonoid.mem_closure_range_iff_of_fintype.1 hx
    exact mono _ e (Nat.lt_succ_self _)
  have : FiniteDimensional K W := FiniteDimensional.span_of_finite K (Set.finite_range _)
  have fin := Submodule.finiteDimensional_of_le le
  rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun x hx => (IsIntegral.of_mem_of_fg _
    (Module.Finite.iff_fg.1 fin) x (Algebra.subset_adjoin hx)).isAlgebraic] at le fin
  exact ⟨fin, (finrank_mono le).trans ((finrank_range_le_card _).trans (by simp))⟩

private theorem w920776 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) (M₀ : M ≠ 0)
    (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (n : ℤ) (r : w529675 (Fin g) M), w385834 Ω (v422919 M l) = ex (1 / M ^ 2) ^ n * w071700 M Ω r := by
  have e : v749107 (0 : w529675 (Fin g) 1) = 0 := by ext <;> simp [v749107]
  simpa [w791820 h, v159054, e, sym, w561525.w287139] using w480518 h M₀ (one_dvd M) l 0

private theorem w772664 {k : ℕ} (N₀ : M * k ≠ 0) :
    ex (1 / M ^ 2) = ex (1 / (M * k : ℕ) ^ 2) ^ ((k : ℤ) ^ 2) := by
  have : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul N₀)
  have : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul N₀)
  rw [← w368857]
  congr 1
  push_cast
  field_simp

private theorem w232829 (b : w529675 (Fin g) M) :
    w855666 b = ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) := by
  rw [← zpow_natCast, ← w368857, w855666]
  congr 1
  simp only [w040329, v749107, dotProduct]
  push_cast
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

open w561525 in
private theorem w197792 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) : ∃ c : w529675 (Fin g) 2 → ℂ,
    (∀ x, Fintype.card (w529675 (Fin g) 2) * w385834 Ω ((1 / 2 : ℝ) • x) ^ 4 = ∑ b, c b * v779970 2 Ω x b) ∧
      ∀ b x, c b * v779970 2 Ω x b = ∑ d : w529675 (Fin g) 2, ex (-2 * sym (v749107 b) (w502884 (up d))) *
        (ex ((up d).1 ⬝ᵥ (up d).2 : ℤ) * (ex (sym (w502884 (up d)) x) * w385834 Ω ((1 / 2 : ℝ) • (x + w502884 (up d))) ^ 4)) := by
  have w499379 : w750543 Ω 1 fun x => w385834 Ω ((1 / 2 : ℝ) • x) ^ 4 := by
    simpa only [add_zero, pow_succ, pow_zero, one_mul] using w578542 h (a := 0) (b := 0) (c := 0) (d := 0) (by simp)
  choose c hc using w451127 (m := 2) h even_two w499379 fun l => funext fun x => by
    rw [v159054, smul_add, smul_smul, Nat.cast_ofNat, one_div_mul_cancel two_ne_zero, one_smul, w458608 h, ← w158689,
      ← w958366, mul_pow, ← mul_assoc, ← zpow_natCast (ex _), ← w368857, ← w958366,
      w001669 (t := 0) (2 * (l.1 ⬝ᵥ l.2)), w287139, one_mul]
    rw [w370283, w542873]
    push_cast
    ring
  refine ⟨c, fun x => ?_, fun b x => ?_⟩
  · exact (congrFun (w502575 (m := 2) (F := fun x => w385834 Ω ((1 / 2 : ℝ) • x) ^ 4)) x).symm.trans
      ((Finset.sum_apply _ _ _).trans (Finset.sum_congr rfl fun b _ => w791820 h x b ▸ congrFun (hc b) x))
  · rw [w791820 h]
    refine (congrFun (hc b) x).symm.trans ?_
    simp only [P, S, v159054, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul]

theorem w836228 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w421579 Ω) {κ : ℂ} (w568087 : κ ≠ 0) {K : Subfield ℂ}
    (four : ∀ d : w529675 (Fin g) 4, w385834 Ω (v749107 d) / κ ∈ K) (M₀ : M ≠ 0) (hM : 4 ∣ M) (root : ex (1 / M ^ 2) ∈ K)
    (r : w529675 (Fin g) M) : (w071700 M Ω r / κ) ^ 4 ∈ Submodule.span K (Set.range fun r => w071700 M Ω r / κ) := by
  obtain ⟨c, hc, hc'⟩ := w197792 h
  have card : (Fintype.card (w529675 (Fin g) 2) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have small : ex (1 / (4 : ℕ) ^ 2) ∈ K := by
    obtain ⟨j, rfl⟩ := hM
    exact w772664 M₀ ▸ zpow_mem root _
  have phase : ∀ (n : ℤ) l l', ex (n * sym (v422919 4 l) (v422919 (ν := Fin g) 4 l')) ∈ K := fun n l l' => by
    convert zpow_mem small (n * (l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1)) using 1
    rw [← w368857, v422919, v422919, w561525.w370283, w561525.w542873, w561525.w319795]
    congr 1
    push_cast
    ring
  have w165262 : ∀ l, w502884 l = v422919 (ν := Fin g) 4 ((4 : ℤ) • l) := fun l => by
    rw [v422919, w561525.w586524, smul_smul]
    norm_num
  have w755921 : ∀ l, v422919 2 l = v422919 (ν := Fin g) 4 ((2 : ℤ) • l) := fun l => by
    rw [v422919, v422919, w561525.w586524, smul_smul]
    norm_num
  have coeff : ∀ b, c b / κ ^ 3 ∈ K := fun b => by
    obtain ⟨b', hb⟩ := Function.ne_iff.1 (w971493 h even_two two_ne_zero 0)
    rw [w791820 h, v159054, zero_add] at hb
    have ne : v779970 2 Ω (v422919 2 (w561525.up b' - w561525.up b)) b ≠ 0 := by
      have e : v422919 2 (w561525.up b' - w561525.up b) + v749107 b = v749107 b' := by
        rw [w561525.w971033, w561525.w971033, v422919, ← smul_add, ← w561525.w240570, sub_add_cancel]
      rw [w791820 h, v159054, e]
      exact mul_ne_zero (w561525.w714227 _) (right_ne_zero_of_mul hb)
    have e := hc' b (v422919 2 (w561525.up b' - w561525.up b))
    generalize w561525.up b' - w561525.up b = l at ne e
    have value : v779970 2 Ω (v422919 2 l) b / κ ∈ K := by
      obtain ⟨n, r, e⟩ := w480518 h four_ne_zero (by norm_num : 2 ∣ 4) ((2 : ℤ) • l) b
      rw [w755921, e, mul_div_assoc]
      exact mul_mem (zpow_mem small n) (four r)
    have sum : c b * v779970 2 Ω (v422919 2 l) b / κ ^ 4 ∈ K := by
      rw [e, Finset.sum_div]
      refine sum_mem fun d _ => ?_
      have e' : (1 / 2 : ℝ) • (v422919 2 l + w502884 (w561525.up d)) = v422919 4 (l + (2 : ℤ) • w561525.up d) := by
        rw [v422919, v422919, w561525.w240570, w561525.w586524]
        push_cast
        module
      obtain ⟨n, r, e''⟩ := w920776 h four_ne_zero (l + (2 : ℤ) • w561525.up d)
      rw [mul_div_assoc, mul_div_assoc, mul_div_assoc, ← div_pow, e', e'', mul_div_assoc]
      refine mul_mem ?_ (mul_mem (w561525.w158689 _ ▸ zpow_mem (neg_mem (one_mem _)) _) (mul_mem ?_
        (pow_mem (mul_mem (zpow_mem small n) (four r)) 4)))
      · have := phase (-2) ((2 : ℤ) • w561525.up b) ((4 : ℤ) • w561525.up d)
        rwa [← w165262, ← w755921, v422919, ← w561525.w971033, Int.cast_neg, Int.cast_ofNat] at this
      · simpa only [← w165262, ← w755921, Int.cast_one, one_mul] using phase 1 ((4 : ℤ) • w561525.up d) ((2 : ℤ) • l)
    convert div_mem sum value using 1
    field_simp
  have mem : ∀ b, v779970 2 Ω (v422919 M ((2 : ℤ) • w561525.up r)) b / κ ∈
      Submodule.span K (Set.range fun r => w071700 M Ω r / κ) := fun b => by
    obtain ⟨n, r, e⟩ := w480518 h M₀ (dvd_trans (by norm_num : 2 ∣ 4) hM) ((2 : ℤ) • w561525.up r) b
    rw [e, mul_div_assoc]
    exact Submodule.smul_mem _ (⟨_, zpow_mem root n⟩ : K) (Submodule.subset_span ⟨r, rfl⟩)
  rw [v422919, w561525.w586524, smul_comm, ← w561525.w971033] at mem
  have e₁ := hc (((2 : ℤ) : ℝ) • v749107 r)
  rw [smul_smul, show (1 / 2 : ℝ) * (2 : ℤ) = 1 by norm_num, one_smul] at e₁
  have e : (w071700 M Ω r / κ) ^ 4 = Fintype.card (w529675 (Fin g) 2) * w385834 Ω (v749107 r) ^ 4 /
      (κ ^ 4 * Fintype.card (w529675 (Fin g) 2)) := by
    rw [w071700]
    field_simp
  rw [e, e₁, Finset.sum_div]
  refine sum_mem fun b _ => ?_
  convert Submodule.smul_mem _ (⟨_, div_mem (coeff b) (natCast_mem K (Fintype.card (w529675 (Fin g) 2)))⟩ : K)
    (mem b) using 1
  simp only [Subfield.smul_def, smul_eq_mul]
  field_simp

theorem w321669 (M₀ : M ≠ 0) (h₄ : 4 ∣ M) {k : ℕ} (hk : k ≠ 0) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (h : w137641 Ω) (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L)
    (hy : w046480 i (w667951 M Ω) y) :
    ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (z : w644027 g (M * k) L'),
      z.Ω = Ω ∧ z.i.comp (algebraMap L L') = i ∧ finrank L L' ≤ w495217 g (M * k) := by
  obtain ⟨κ, hκ⟩ := hy
  have N₀ : M * k ≠ 0 := mul_ne_zero M₀ hk
  have value : ∀ b : w529675 (Fin g) M,
      ex (1 / M ^ 2) ^ (∑ i, (b.1 i : ℕ) * (b.2 i : ℕ)) * w071700 M Ω b = κ * i (y b) := fun b =>
    w232829 b ▸ (w360781 h.1 b).symm.trans (congrFun hκ b)
  have w568087 : κ ≠ 0 := by
    rintro rfl
    refine w971493 (Ω := Ω) h (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄)) M₀ 0 (funext fun b => ?_)
    have e : w385834 Ω (v749107 b) = 0 :=
      (mul_eq_zero.1 ((value b).trans (zero_mul _))).resolve_left (pow_ne_zero _ (w561525.w714227 _))
    rw [w791820 h, v159054, zero_add, e, mul_zero, Pi.zero_apply]
  let := i.toAlgebra
  let u : Unit → ℂ := fun _ => ex (1 / (M * k : ℕ) ^ 2)
  obtain ⟨w342715, le₁⟩ := w293618 (K := L) (y := u) (n := fun _ => 2 * (M * k) ^ 2)
    (fun _ => Nat.le_mul_of_pos_right 2 (by positivity)) fun _ => by
      have : ((M * k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 N₀
      rw [← zpow_natCast, ← w368857, w561525.w001669 (t := 0) 1 (by
        rw [Int.cast_natCast, Nat.cast_mul 2, Nat.cast_pow]
        field_simp
        norm_num), w561525.w287139]
      exact Submodule.subset_span (Set.mem_insert _ _)
  set E := IntermediateField.adjoin L (Set.range u)
  have root : ex (1 / (M * k : ℕ) ^ 2) ∈ E := IntermediateField.subset_adjoin _ _ ⟨(), rfl⟩
  have w728843 : ex (1 / M ^ 2) ∈ E := w772664 N₀ ▸ zpow_mem root _
  have four : ∀ d : w529675 (Fin g) 4, w385834 Ω (v749107 d) / κ ∈ E := fun d => by
    obtain ⟨j, hj⟩ := h₄
    have e : v749107 d = v422919 M ((j : ℤ) • w561525.up d) := by
      have : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ M₀))
      rw [w561525.w971033, v422919, w561525.w586524, smul_smul, hj]
      congr 1
      push_cast
      field_simp
    obtain ⟨n, r, e'⟩ := w920776 h M₀ ((j : ℤ) • w561525.up d)
    rw [e, e', mul_div_assoc]
    refine mul_mem (zpow_mem w728843 n) ?_
    convert div_mem (E.algebraMap_mem (y r)) (pow_mem w728843 (∑ i, (r.1 i : ℕ) * (r.2 i : ℕ))) using 1
    rw [div_eq_div_iff w568087 (pow_ne_zero _ (w561525.w714227 _)), mul_comm, value, mul_comm]
    rfl
  let x : w529675 (Fin g) (M * k) → ℂ := fun r => w071700 (M * k) Ω r / κ
  obtain ⟨w217880, le₂⟩ := w293618 (K := E) (y := x) (n := fun _ => 4) (fun _ => by norm_num) fun r =>
    Submodule.span_mono (Set.subset_insert _ _)
      (w836228 h w568087 (K := E.toSubfield) four N₀ (h₄.mul_right k) root r)
  set F := IntermediateField.adjoin E (Set.range x)
  have : FiniteDimensional L F := FiniteDimensional.trans L E F
  refine ⟨F, inferInstance, NumberField.of_module_finite L F, inferInstance,
    ⟨Ω, algebraMap F ℂ, fun r => ⟨x r, IntermediateField.subset_adjoin _ _ ⟨r, rfl⟩⟩, h,
      ⟨algebraMap E F ⟨_, root⟩, rfl⟩, κ, w568087, funext fun r => (mul_div_cancel₀ _ w568087).symm⟩, rfl, rfl, ?_⟩
  have := Module.Free.of_divisionRing E F
  rw [← finrank_mul_finrank L E F]
  exact Nat.mul_le_mul (le₁.trans_eq (by simp)) (le₂.trans_eq (by simp [two_mul, pow_add]))

end w595962
