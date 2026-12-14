import P.M92971
import P.M70710
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace w456828.B
open MvPolynomial w077334.w618655 w077334.v734797 Z Set
open Fintype (card)
variable {L τ κ : Type} [Field L] [CharZero L] [Fintype τ] [Fintype κ] {g k : ℕ} {y : τ → L} {w : κ → L}
theorem Z.w609506 (h : 3 * g + 5 ≤ k) : w429958 (3 * g) (k + 2) + k + 1 ≤ k ^ (8 * (3 * g + 2) ^ 3 + 1) := by
  have a : w429958 (3 * g) (k + 2) ≤ k ^ (8 * (3 * g + 2) ^ 3) :=
    (Nat.pow_le_pow_left (show _ ≤ k ^ 2 by nlinarith) _).trans_eq (by rw [← pow_mul]; congr 1; ring)
  have b := Nat.le_self_pow (show 8 * (3 * g + 2) ^ 3 ≠ 0 by positivity) k
  rw [pow_succ]
  nlinarith
theorem w889322.v761359 (F : w889322 g y w) {σ : Type} [Fintype σ] (p : Option σ → MvPolynomial κ ℤ) (c : card (Option σ) ≤ g) (h : 3 * g + 5 ≤ k)
    (b : ∀ i, v992012 k (p i) ∧ constantCoeff (p i) = 0) (f : w518530 fun i => aeval w (p i))
    (i : AlgebraicIndependent ℤ fun i => aeval w (p (some i))) :
    ∃ R : MvPolynomial κ ℤ, v992012 (T 8 (k ^ (8 * (3 * g + 2) ^ 3 + 1))) R ∧ aeval w R = 0 ∧ constantCoeff R ≠ 0 := by
  obtain ⟨n, l⟩ := f.v761359 i
  obtain ⟨P, o, s, e⟩ := F.v616128 (u := fun i => aeval w (p i)) (fun i => ⟨p i, 1, (b i).1, w747348, by simp, by simp⟩) (by omega) c n
  obtain ⟨W, d, z, a⟩ := l P o e
  have t := w609506 h
  generalize k ^ (8 * (3 * g + 2) ^ 3 + 1) = K at t ⊢
  replace s : v992012 K P := w236634 s
  have w188202 : v992012 (3 * (K + 1) ^ Nat.card (Option σ) + K) W := ⟨((totalDegree_le_of_dvd_of_isDomain d o).trans s.1).trans (Nat.le_add_left _ _),
    (w190780 o d s.1).trans (by rw [pow_add 2]; exact Nat.mul_le_mul_left _ s.2)⟩
  refine ⟨aeval p W, w236634 ((w283160 _ κ _ k W 0).2.2.2.2.2.2.2.2.2.2.2.1 w188202 p fun i => (b i).1) ?_, (w468006 (aeval w : _ →ₐ[ℤ] L).toRingHom p W).trans z,
    a p fun i => (b i).2⟩
  have := w433651 0 K
  have : k ≤ T 0 K := w718892 0
  have : Nat.card (Option σ) ≤ T 0 K := w718892 0 (by rw [Nat.card_eq_fintype_card]; omega)
  refine w560616 8 0 ?_
  repeat' first | exact Le.v570375 (by with_reducible assumption) | (apply Le.v458496; decide) | apply Le.add | apply Le.mul | apply Le.pow
theorem w889322.v537254 (F : w889322 g y w) (n : ℕ) : ∀ (k : ℕ) (σ : Type) [Fintype σ] (p : σ → MvPolynomial κ ℤ), card σ = n → n ≤ g → 3 * g + 5 ≤ k →
    (∀ i, v992012 k (p i) ∧ constantCoeff (p i) = 0) → (w518530 fun i => aeval w (p i)) →
    ∃ R : MvPolynomial κ ℤ, v992012 (T 8 (k ^ (8 * (3 * g + 2) ^ 3 + 1) ^ n)) R ∧ aeval w R = 0 ∧ constantCoeff R ≠ 0 := by
  classical
  induction n with
  | zero => exact fun k σ _ p c _ _ _ f => (Fintype.card_eq_zero_iff.1 c).elim (f ⊤ fun _ => ValuationSubring.mem_top _).choose
  | succ n ih =>
    intro k σ _ p c l h b f
    obtain ⟨j, -⟩ := f ⊤ fun _ => ValuationSubring.mem_top _
    have cd : ∀ j : σ, card {i // i ≠ j} = n := fun j => by
      have := Fintype.card_congr (Equiv.optionSubtypeNe j)
      rw [Fintype.card_option] at this
      omega
    have t := w609506 h
    by_cases i : AlgebraicIndependent ℤ fun i : {i // i ≠ j} => aeval w (p i) / aeval w (p j)
    · obtain ⟨j', i'⟩ := w216519 (u := fun i => aeval w (p i)) j i
      obtain ⟨R, r, s⟩ := F.v761359 (p ∘ Equiv.optionSubtypeNe j') (by rw [Fintype.card_option, cd]; exact l) h (fun _ => b _)
        (fun O q => let ⟨l, m⟩ := f O q; ⟨(Equiv.optionSubtypeNe j').symm l, by simpa only [Function.comp_apply, Equiv.apply_symm_apply] using m⟩) i'
      exact ⟨R, w236634 r (w459084 le_rfl (Nat.pow_le_pow_right (by omega) (Nat.le_self_pow n.succ_ne_zero _))), s⟩
    · obtain ⟨μ, o, s, e⟩ := F.v616128 (k := k) (u := fun i : {i // i ≠ j} => aeval w (p i) / aeval w (p j))
        (fun i => if z : aeval w (p j) = 0 then ⟨0, 1, w277002, w747348, by simp, by simp [z]⟩ else
        ⟨p i, p j, (b _).1, (b _).1, z, mul_div_cancel₀ _ z⟩) (by omega) (by rw [cd]; omega) i
      obtain ⟨v, m, z⟩ := v749107 o
      rw [pow_succ' _ n, pow_mul]
      refine ih _ _ (fun i : {i // i ≠ j} => p i - C (v i) * p j) (cd j) (by omega) (by omega) (fun i => ⟨w236634 (w053666 (w236634 (b i).1)
        (w108574 (w932599 (((m i).trans s.1).trans Nat.lt_two_pow_self.le)) (b j).1)) t, by simp [(b _).2]⟩) ?_
      simpa using f.proj j e z

theorem w095070 : w288750 := by
  intro L τ κ _ _ _ _ g y w F f
  have := F.2.1
  obtain ⟨R, b, r⟩ := F.v537254 _ (3 * g + 5) κ X rfl (by omega) le_rfl (fun i => ⟨w236634 (w034423 i), by simp⟩) (by simp only [aeval_X]; exact f)
  refine ⟨R, w236634 b (w161764 (w938509 (k := 10) (x := g) ?_)), r⟩
  have x : ∀ {j}, Le j (T 0 g) g := .v570375 (w433651 0 g)
  exact w560616 10 0 (.pow (.add (.mul .v952775 x) .v952775) (.pow (.add (.mul .v952775 (.pow (.add (.mul .v952775 x) .v952775) .v952775)) .v952775) (.v570375 (w718892 0))))

end w456828.B
