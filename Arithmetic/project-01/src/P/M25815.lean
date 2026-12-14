import P.M42217
import P.M21805
set_option autoImplicit false
noncomputable section
namespace w249175.P.w538980
open Matrix w872523 w872523.P.w623878
open w810138 (w300491 v460876 w613553 w499241 w040329)
open Fintype (card)

theorem w930023 {ι : Type} [Fintype ι] {g g' b E F : Matrix ι ι ℤ} (h : g * F * gᵀ = F) (h' : g'ᵀ * E * g' = E) :
    (F * ((g' * b * g)ᵀ * E * (g' * b * g))).trace = (F * (bᵀ * E * b)).trace := by
  have : F * ((g' * b * g)ᵀ * E * (g' * b * g)) = F * gᵀ * (bᵀ * (g'ᵀ * E * g') * b) * g := by
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [this, h', trace_mul_cycle, ← Matrix.mul_assoc g, h]

theorem conj {A : Type} [Monoid A] {g g' b j j' : A} (e1 : g * j = j' * g) (e2 : g' * j' = j * g') (c : b * j' = j' * b) :
    g' * b * g * j = j * (g' * b * g) := by
  rw [mul_assoc, e1, ← mul_assoc, mul_assoc g', c, ← mul_assoc, e2]
  simp only [mul_assoc]

theorem gen (w641078 : w906669) (w125672 : w167898) (w314679 : w191386) (w171392 : w780492) (adj : w243231) (num : w181703) {h R : ℕ} {k : w810138.w645496.w870640} {W : w300491 h}
    (sc : Sc h R) (fd : FiniteDimensional ℚ k) (w628036 : Over k W) (a : v460876 h ℤ) (ha : v930430 ℝ a * -w040329 W = -w040329 W * v930430 ℝ a) :
    a ∈ AddSubgroup.closure {b : v460876 h ℤ | v930430 ℝ b * -w040329 W = -w040329 W * v930430 ℝ b ∧
      (J (Fin h) ℤ * (bᵀ * -J (Fin h) ℤ * b)).trace ≤ w857491 99 R (Module.finrank ℚ k)} := by
  obtain ⟨γ, 𝔥, red, adm, w942729⟩ := w641078 h R k W sc fd w628036
  obtain ⟨w641148, sc⟩ := sc
  obtain ⟨-, rR, hR⟩ := sc h le_rfl
  have core : Core (w810138.v089970 γ.1 W) _ := ⟨red, w125672 h R _ _ 𝔥 w641148 hR adm w942729⟩
  obtain ⟨hact, w217862, -, hα⟩ := w810138.w465531 h
  have h1 : (γ⁻¹).1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)
  have hgi : v930430 ℝ (γ⁻¹).1 * v930430 ℝ γ.1 = 1 := by rw [← w099627, h1, P.v162158.w856003]
  have hcx : w040329 (w810138.v089970 γ.1 W) = v930430 ℝ γ.1 * w040329 W * v930430 ℝ (γ⁻¹).1 := by
    have := ((hα _ (w217862 γ).1).2 W w628036.1).2.1
    rw [← hact] at this
    rw [this, P.v162158.w510758, Matrix.inv_eq_left_inv hgi]
  clear red adm w942729 hact w217862 hα
  generalize w810138.v089970 γ.1 W = τ at core hcx
  generalize Module.finrank ℚ k = d at core ⊢
  have e1 : v930430 ℝ γ.1 * -w040329 W = -w040329 τ * v930430 ℝ γ.1 := by
    rw [hcx, Matrix.neg_mul, Matrix.mul_assoc, hgi, Matrix.mul_one, Matrix.mul_neg]
  have e2 : v930430 ℝ (γ⁻¹).1 * -w040329 τ = -w040329 W * v930430 ℝ (γ⁻¹).1 := by
    rw [hcx, Matrix.mul_neg, Matrix.mul_assoc, ← Matrix.mul_assoc, hgi, Matrix.one_mul, Matrix.neg_mul]
  have m := core.1.1
  have c2 : card (w613553 h) = h + h := by simp
  have o : v930430 ℝ (1 : v460876 h ℤ) * -w040329 τ = -w040329 τ * v930430 ℝ (1 : v460876 h ℤ) := by rw [P.v162158.w856003, Matrix.one_mul, Matrix.mul_one]
  obtain ⟨N, hN, pr, -⟩ := (w314679 (w613553 h) h R _ τ (-w040329 τ) w641148 hR ⟨1, 1, Matrix.mul_one 1, o, o⟩ m).2 core
  have w575353 : (0 : ℝ) < w810138.N.v040221 h := Nat.cast_pos.2 (w810138.N.w546157 h)
  obtain ⟨c', w879939, c0, w886459⟩ := w810138.w614009 h (1 / w810138.N.v040221 h) (one_div_pos.2 w575353) R w641148 (by omega)
    (by rw [one_div, inv_inv]; exact Nat.cast_le.2 rR)
  have w407511 := (w886459 τ core.1).1
  rw [← w267228 m] at w407511
  have w942729 := w171392 (w613553 h) (w299695.E 2 R) N c' _ _ _ (w641148.E 2) (w299695.w718892 2 (by omega)) c0 w879939 w407511
    (adj Unit (w613553 h) (.w708695 (-w040329 τ)) 1 _ ⊥ (w926364 m)).1 pr
  have w253539 : w857491 12 (w299695.E 2 R) N ≤ w857491 19 R d := by
    rw [w857491, w299695.w579519]
    exact num.1 14 18 19 R N d w641148 (by omega) (by omega) (hN.trans (num.1 4 17 18 R _ d w641148 (by omega) (by omega)
      (num.1 9 16 17 R _ d w641148 (by omega) (by omega) le_rfl)))
  have w223984 := w962675 19 R d
  have w501625 : w857491 19 R d ^ 7 ≤ w857491 99 R d := ((num.2.1 0 R _ w641148).2.2 7 (le_trans (by norm_num) w641148)).2.1.trans
    (num.1 1 19 99 R _ d w641148 (by omega) (by omega) le_rfl)
  generalize w857491 19 R d = Y at w253539 w223984 w501625
  generalize w857491 99 R d = Z at w501625 ⊢
  generalize w857491 12 (w299695.E 2 R) N = X at w253539 w942729
  have w590009 : 1 ≤ Y := le_trans (by norm_num) (le_trans w641148 w223984)
  have w234395 : card (w613553 h) ≤ Y := by omega
  have w845128 := w942729 ((P.v162158.w007224 (.w708695 (-w040329 τ)) (γ.1 * a * (γ⁻¹).1)).2 (by rw [w099627, w099627]; exact conj e2 e1 ha))
  have w986238 : a = (γ⁻¹).1 * (γ.1 * a * (γ⁻¹).1) * γ.1 := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one, ← Matrix.mul_assoc, h1, Matrix.one_mul]
  rw [w986238]
  clear w986238
  generalize γ.1 * a * (γ⁻¹).1 = x at w845128
  induction w845128 using AddSubgroup.closure_induction with
  | mem b hb =>
    refine AddSubgroup.subset_closure ⟨by rw [w099627, w099627]; exact conj e1 e2 hb.1.1, ?_⟩
    rw [w930023 (SymplecticGroup.mem_iff.1 γ.2) (by
      rw [Matrix.mul_neg, Matrix.neg_mul, SymplecticGroup.mem_iff'.1 (γ⁻¹).2])]
    have w747348 : ∀ i l, |b i l| ≤ Y := fun i l => (hb.2 i l).trans (Nat.cast_le.2 w253539)
    have w583709 := w444636 (p := bᵀ) (fun i l => w747348 l i) (fun i l => (w053934 i l).trans (Nat.one_le_cast.2 w590009)) w747348 w234395
    have w462446 := w954770 (p := J (Fin h) ℤ) (A := 1) (fun i l => by simpa using w053934 i l) w583709 w234395
    refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => (le_abs_self _).trans (w462446 i i)).trans ?_
    have : card (w613553 h) * (Y * (1 * Y ^ 5)) ≤ Z := (Nat.mul_le_mul_right _ w234395).trans ((show _ = Y ^ 7 by ring).trans_le w501625)
    rw [nsmul_eq_mul, Finset.card_univ]
    exact_mod_cast this
  | zero => rw [Matrix.mul_zero, Matrix.zero_mul]; exact zero_mem _
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.add_mul]; exact add_mem hx hy
  | neg x _ hx => rw [Matrix.mul_neg, Matrix.neg_mul]; exact neg_mem hx

end w249175.P.w538980
