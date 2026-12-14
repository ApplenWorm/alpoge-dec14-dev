import P.M90018
import P.M19542
import P.M70020
import P.M49751

set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w872523.P.w623878
open Matrix
open w810138 (w300491 v460876 w613553 w499241 w040329 w654877)
open Fintype (card)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem w220778 {α β R : Type} [Ring R] (a : Matrix α β ℤ) (i : α) (k : β) : v930430 R a i k = (a i k : R) := rfl
theorem w954770 {α β : Type} {p : Matrix α κ ℤ} {q : Matrix κ β ℤ} {A B Y : ℕ} (hp : ∀ i j, |p i j| ≤ A) (hq : ∀ i j, |q i j| ≤ B) (hY : card κ ≤ Y) (i : α) (j : β) :
    |(p * q) i j| ≤ (Y * (A * B) : ℕ) := by
  rw [mul_apply]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((A : ℤ) * B) fun k _ => ?_).trans ?_)
  · rw [abs_mul]
    exact mul_le_mul (hp i k) (hq k j) (abs_nonneg _) (Int.natCast_nonneg _)
  · rw [Finset.card_univ, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ hY
theorem w444636 {p : Matrix ι κ ℤ} {q : Matrix κ κ ℤ} {r : Matrix κ ι ℤ} {Y : ℕ} (hp : ∀ i j, |p i j| ≤ Y) (hq : ∀ i j, |q i j| ≤ Y) (hr : ∀ i j, |r i j| ≤ Y)
    (hY : card κ ≤ Y) (i j : ι) : |(p * q * r) i j| ≤ (Y ^ 5 : ℕ) := (w954770 (w954770 hp hq hY) hr hY i j).trans_eq (by push_cast; ring)

theorem w254049 (W : Submodule ℚ (Matrix ι ι ℚ)) {Y Z : ℕ} (h : W ≤ Submodule.span ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = v930430 ℚ z ∧ ∀ i j, |z i j| ≤ Y})
    (h1 : Y ≤ Z) (h2 : card ι * card ι * Y ≤ Z) : v721114 Z {a | v930430 ℚ a ∈ W} := fun a m => by
  obtain ⟨f, hf, sp, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = v930430 ℚ z ∧ ∀ i j, |z i j| ≤ Y}
  have rk := (Submodule.span ℚ {x | x ∈ W ∧ ∃ z : Matrix ι ι ℤ, x = v930430 ℚ z ∧ ∀ i j, |z i j| ≤ Y}).finrank_le
  rw [Module.finrank_matrix, Module.finrank_self, mul_one] at rk
  obtain ⟨q, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (sp.ge (h m))
  have w665339 := fun i => (hf i).1
  choose z w337609 w007793 using fun i => (hf i).2
  have k : v930430 ℚ (a - ∑ l, ⌊q l⌋ • z l) = ∑ l, Int.fract (q l) • f l := by
    ext i j
    have := congrFun (congrFun e i) j
    simp only [Matrix.sum_apply, Matrix.smul_apply, w337609, w220778, smul_eq_mul, Matrix.sub_apply, Int.fract, sub_mul, Finset.sum_sub_distrib] at this ⊢
    push_cast
    rw [this]
  rw [← sub_add_cancel a (∑ l, ⌊q l⌋ • z l)]
  refine AddSubgroup.add_mem _ (AddSubgroup.subset_closure ?_) (AddSubgroup.sum_mem _ fun l _ => AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure ?_) _)
  swap
  · exact ⟨show v930430 ℚ (z l) ∈ W from w337609 l ▸ w665339 l, fun i j => (w007793 l i j).trans (Nat.cast_le.2 h1)⟩
  refine ⟨?_, fun i j => ?_⟩
  · show v930430 ℚ _ ∈ W
    rw [k]
    exact W.sum_mem fun l _ => W.smul_mem _ (w665339 l)
  have : |v930430 ℚ (a - ∑ l, ⌊q l⌋ • z l) i j| ≤ Z := by
    rw [k, Matrix.sum_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (Y : ℚ) fun l _ => ?_).trans ?_)
    · rw [Matrix.smul_apply, smul_eq_mul, abs_mul, w337609, w220778, abs_of_nonneg (Int.fract_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (Int.fract_lt_one _).le).trans (by exact_mod_cast w007793 l i j)
    · rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact_mod_cast (Nat.mul_le_mul_right Y rk).trans h2
  rw [w220778] at this
  exact_mod_cast this

theorem pull {j : Matrix ι ι ℝ} {j' : Matrix κ κ ℝ} {a : Matrix κ ι ℤ} {a' : Matrix ι κ ℤ} {δ : ℕ} {E : Matrix κ κ ℤ} (δ0 : 0 < δ) (e : a' * a = δ • 1)
    (c : v930430 ℝ a * j = j' * v930430 ℝ a) (h : v601406 1 (w911996.w708695 j') E) : v601406 1 (w911996.w708695 j) (aᵀ * E * a) := by
  obtain ⟨w403562, ⟨sk, pd⟩, -⟩ := h
  have d : (δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 δ0.ne'
  have e' : v930430 ℝ a' * v930430 ℝ a = (δ : ℝ) • 1 := by
    rw [← w099627, e]
    ext i k
    rw [w220778, Matrix.smul_apply, Matrix.smul_apply, one_apply, one_apply]
    split_ifs <;> simp
  refine ⟨smul_right_injective _ d ?_, ⟨?_, ?_⟩, fun s => by simp [w911996.w708695]⟩
  · have : v930430 ℝ a' * v930430 ℝ a * (j * j) = v930430 ℝ a' * v930430 ℝ a * -1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ j, c, Matrix.mul_assoc j', c, ← Matrix.mul_assoc j', show j' * j' = -1 from w403562]
      simp
    rw [e', Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.one_mul] at this
    exact this
  · simp only [transpose_mul, transpose_transpose, sk, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  · have := pd.conjTranspose_mul_mul_same (B := v930430 ℝ a) fun x y k => smul_right_injective _ d (by
      simpa only [mulVec_mulVec, e', smul_mulVec, one_mulVec] using congrArg (v930430 ℝ a' *ᵥ ·) k)
    refine (congrArg PosDef ?_).mp this
    show _ * (j'ᵀ * v930430 ℝ E) * _ = jᵀ * v930430 ℝ (aᵀ * E * a)
    rw [w099627, w099627, conjTranspose_eq_transpose_of_trivial, show v930430 ℝ aᵀ = (v930430 ℝ a)ᵀ from rfl]
    simp only [← Matrix.mul_assoc, ← transpose_mul, c]

variable {h : ℕ} {τ : w300491 h}
theorem w267228 (m : τ ∈ w499241 h) : (-w040329 τ)ᵀ * v930430 ℝ (-J (Fin h) ℤ) = w810138.w814766 τ := by
  have : v930430 ℝ (J (Fin h) ℤ) = J (Fin h) ℝ := by ext (i | i) (k | k) <;> simp [J, one_apply, apply_ite]
  rw [w896819, this, transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  exact eq_neg_of_add_eq_zero_left ((w810138.w550940 h).1 τ m).2.1
theorem w926364 (m : τ ∈ w499241 h) : v601406 1 (w911996.w708695 (-w040329 τ)) (-J (Fin h) ℤ) :=
  ⟨(neg_mul_neg (w040329 τ) (w040329 τ)).trans ((w810138.w550940 h).1 τ m).1, ⟨by rw [transpose_neg, J_transpose],
    (congrArg PosDef (w267228 m)).mpr ((w810138.w550940 h).1 τ m).2.2.1⟩, fun s => by simp [w911996.w708695]⟩
theorem w059910 : w431114 (-w040329 τ) = w810138.v804134 τ := congrArg sInf (Set.ext fun 𝔥 => Submodule.neg_mem_iff (w810138.w398963 𝔥) (x := w040329 τ))
theorem w053934 (i k : w613553 h) : |(-J (Fin h) ℤ) i k| ≤ 1 := by
  rcases i with i | i <;> rcases k with k | k <;> simp [J, one_apply] <;> split_ifs <;> simp
theorem w962675 (k R X : ℕ) : R ≤ w857491 k R X :=
  (w299695.w633640 k R).trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (Nat.le_add_left 2 X) _))
end w872523.P.w623878

open Matrix w872523.P.w623878 Fintype in
theorem w872523.P.w375690 (red : w872523.w883958) (w314679 : w872523.w191386) (w750059 : w872523.w933428) (gen : w872523.w802107) (hpr : w872523.w689192) (num : w872523.w181703) : w872523.w150023 := by
  intro ι _ _ h R X τ j ⟨w641148, sc⟩ ⟨a, b, w925231, w934057, w723868⟩ core
  obtain ⟨-, rR, hR⟩ := sc h le_rfl
  have m := core.1.1
  have c2 : card (w810138.w613553 h) = h + h := by simp
  have c1 : card ι ≤ card (w810138.w613553 h) := by
    rw [← rank_one (R := ℤ) (n := ι), ← w925231]
    exact (rank_mul_le_right b a).trans a.rank_le_card_height
  obtain ⟨γ, ⟨j₁, ρ₁⟩, E₁, w, g1, g2, w674330, wt⟩ := red Unit ι (.w708695 j) 1 ⟨_, pull one_pos (w925231.trans (one_smul _ _).symm) w934057 (w926364 m)⟩
  obtain rfl : ρ₁ = 1 := MonoidHom.ext fun _ => ρ₁.map_one
  replace g1 : v930430 ℝ γ.1 * j₁ = j * v930430 ℝ γ.1 := g1.1
  replace g2 : v930430 ℝ γ⁻¹.1 * j = j₁ * v930430 ℝ γ⁻¹.1 := g2.1
  have w057469 : γ⁻¹.1 * b * (a * γ.1) = 1 := by rw [Matrix.mul_assoc, ← Matrix.mul_assoc b, w925231, Matrix.one_mul, Units.inv_mul]
  have w553386 : v930430 ℝ (a * γ.1) * j₁ = -w810138.w040329 τ * v930430 ℝ (a * γ.1) := by rw [w099627, Matrix.mul_assoc, g1, ← Matrix.mul_assoc, w934057, Matrix.mul_assoc]
  obtain ⟨N, hN, -, pr⟩ := (w314679 ι h R X τ j₁ w641148 hR ⟨_, _, w057469, w553386, by
    rw [w099627, Matrix.mul_assoc, w723868, ← Matrix.mul_assoc, g2, Matrix.mul_assoc]⟩ m).2 core
  have w575353 : (0 : ℝ) < w810138.N.v040221 h := Nat.cast_pos.2 (w810138.N.w546157 h)
  obtain ⟨c', w879939, c0, w886459⟩ := w810138.w614009 h (1 / w810138.N.v040221 h) (one_div_pos.2 w575353) R w641148 (by omega) (by rw [one_div, inv_inv]; exact Nat.cast_le.2 rR)
  have w085608 : (0 : ℝ) < 1 / (card ι + 1).factorial := one_div_pos.2 (Nat.cast_pos.2 (Nat.factorial_pos _))
  have m0 := lt_min w085608 c0
  have w407511 := (w886459 τ core.1).1
  rw [← w267228 m] at w407511
  have w864189 : (card ι + 1).factorial ≤ w299695.E 2 R :=
    w299695.up (w299695.w938564 w641148 (w299695.Le.v576702 (w299695.Le.add (w299695.Le.v570375 (by omega)) w299695.Le.v952775)))
  have w942729 := w750059 Unit ι (w810138.w613553 h) (.w708695 j₁) (.w708695 (-w810138.w040329 τ)) (w299695.E 2 R) N _ 1 E₁ _ w _ ⊥ (w641148.E 2) (w299695.w718892 2 (by omega)) m0 (by
      rcases min_choice (1 / ((card ι + 1).factorial : ℝ)) c' with e | e <;> rw [e]
      · rw [one_div, inv_inv]; exact Nat.cast_le.2 w864189
      · exact w879939) w674330 (w926364 m) ((w810138.w650836 ι ι _ _ _ w085608 wt).1 _ m0 (min_le_left _ _))
    ((w810138.w650836 _ ι _ _ _ c0 w407511).1 _ m0 (min_le_right _ _)) pr
  obtain ⟨a₁, u₁, δ, -, a₁', δ0, e₁, w236842⟩ := gen ι (w810138.w613553 h) R _ _ w641148 (by omega) w942729
    ⟨a * γ.1, ⟨w553386, fun s _ => by simp [w911996.w708695]⟩, 1, one_pos, _, w057469.trans (one_smul _ _).symm⟩
  have w253539 : w857491 1 R (w857491 12 (w299695.E 2 R) N) ≤ w857491 16 R X := num.1 1 15 16 R _ X w641148 (by omega) (by omega) (by
    rw [w857491, w299695.w579519]
    exact num.1 14 4 15 R N X w641148 (by omega) (by omega) hN)
  have w223984 := w962675 16 R X
  have y2 := (num.2.1 16 R X w641148).1
  have w501625 : w857491 16 R X ^ 8 ≤ w857491 17 R X := ((num.2.1 0 R _ w641148).2.2 8 (le_trans (by norm_num) w641148)).2.1.trans (num.1 1 16 17 R _ X w641148 (by omega) (by omega) le_rfl)
  have w822701 : w857491 17 R X ^ card ι ≤ w857491 24 R X := ((num.2.1 0 R _ w641148).2.2 _ (by omega)).2.1.trans (num.1 1 17 24 R _ X w641148 (by omega) (by omega) le_rfl)
  have w372155 : w857491 17 R X ≤ w857491 24 R X := num.1 17 0 24 R X X w641148 (by omega) (by omega) (num.2.1 0 R X w641148).1
  have w747348 : ∀ i k, |a₁ i k| ≤ w857491 16 R X := fun i k => (w236842 i k).1.trans (Nat.cast_le.2 w253539)
  have w583709 : ∀ i k, |a₁' i k| ≤ w857491 16 R X := fun i k => (w236842 k i).2.trans (Nat.cast_le.2 w253539)
  generalize w857491 16 R X = Y at w223984 y2 w501625 w747348 w583709
  have w590009 : 1 ≤ Y := le_trans (by norm_num) (le_trans w641148 w223984)
  have w234395 : card (w810138.w613553 h) ≤ Y := by omega
  have w370372 : card ι ≤ Y := by omega
  have p : ∀ k ≤ 8, Y ^ k ≤ w857491 17 R X := fun k l => (Nat.pow_le_pow_right w590009 l).trans w501625
  have w208379 := w444636 (p := a₁ᵀ) (fun i k => w747348 k i) (fun i k => (w053934 i k).trans (Nat.one_le_cast.2 w590009)) w747348 w234395
  refine ⟨γ, j₁, _, g1, (pull δ0 e₁ u₁.1 (w926364 m)).2.1, w254049 (w431114 j₁).toSubmodule (Y := Y ^ 5) (fun y my => ?_) ((p 5 (by omega)).trans w372155) ?_,
    fun i k => (w208379 i k).trans (Nat.cast_le.2 ((p 5 (by omega)).trans w372155)), (le_abs_self _).trans ((det_le (abv := AbsoluteValue.abs) w208379).trans ?_)⟩
  · have H := hpr ι (w810138.w613553 h) j₁ _ a₁ a₁' δ δ0 e₁ u₁.1
    obtain ⟨x, w382937, rfl⟩ := (H y).1 my
    replace w382937 : x ∈ Submodule.span ℚ _ := core.2 ((w059910 (τ := τ)).le w382937)
    clear my
    induction w382937 using Submodule.span_induction with
    | mem x k =>
      obtain ⟨k, z, rfl, w007793⟩ := k
      refine Submodule.subset_span ⟨(H _).2 ⟨_, (w059910 (τ := τ)).ge k, rfl⟩, a₁' * z * a₁, by rw [w099627, w099627]; rfl,
        w444636 w583709 (fun i k => le_trans ?_ (Nat.cast_le.2 y2)) w747348 w234395⟩
      exact_mod_cast w007793 i k
    | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
    | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
    | smul q x _ hx => rw [Matrix.mul_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ _ hx
  · exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul w370372 w370372)).trans (((show _ = Y ^ 7 by ring).trans_le (p 7 (by omega))).trans w372155)
  · rw [nsmul_eq_mul]
    have : (card ι).factorial * (Y ^ 5) ^ card ι ≤ w857491 24 R X := by
      refine le_trans ?_ ((Nat.pow_le_pow_left (p 6 (by omega)) _).trans w822701)
      rw [pow_succ' Y 5, mul_pow]
      exact Nat.mul_le_mul_right _ ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left w370372 _))
    exact_mod_cast this
