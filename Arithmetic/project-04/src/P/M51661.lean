import P.M92971
import P.M99259
import P.M84046
import P.M69567
import P.M43937
import P.M10333
set_option autoImplicit false
open MvPolynomial IntermediateField w955610 E291425 w930540 w077334.w618655
open Fintype (card)
noncomputable section
namespace w756626.K

theorem w347055 (ids : w511577) : w563564 := by
  intro K σ κ _ _ _ _ g hc a b hs w573381
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap w687479 K).injective
  obtain ⟨τ, _, y, c1, ind, sub, al⟩ := w286255.v469795 (k := w687479) (Sum.elim a b)
  have c2 := hs.1
  have x : ∀ c {j}, w456828.Le j (w456828.T 0 (U c g)) (U c g) := fun c _ => .v570375 (w456828.w433651 0 _)
  have w586492 := w187501 0 g
  have g1 : U 0 g + U 0 g ≤ U 1 g := w839805 0 1 (.add (x 0) (x 0))
  have g2 : U 1 g ≤ U 41 g := w185369
  have w731638 : g + 65536 ≤ U 41 g := w648175 40 g
  have w969539 := w456828.w433651 20 (U 41 g)
  have sz : ∀ l, w117227 y (U 41 g) (Sum.elim a b l) := fun l => by
    have := (ids K (σ ⊕ κ) τ (U 1 g) (by omega) _ y ind).2.2 (hs.mono (w187501 1 g)) sub l (w930540.w247931.2 (al l))
    rwa [w647801] at this
  have key : ∀ i, a i ≠ 0 → ∃ R : MvPolynomial κ ℤ, v992012 (w456828.T 20 (w456828.T 20 (U 41 g))) R ∧
      aeval (fun l => b l / a i) R = 0 ∧ R.coeff 0 ≠ 0 := fun i hi =>
    w456828.B.w095070 K τ κ (w456828.T 20 (U 41 g)) y (fun l => b l / a i) ⟨w286255.w077719 ind, by omega, fun l =>
      ((w930540.v784864 K τ (σ ⊕ κ) (U 41 g) y _ ind (by omega) (by omega) sz).2.1 _ ⟨X (.inr l), X (.inl i), w286255.w034423 (by omega) _,
        w286255.w034423 (by omega) _, by rwa [aeval_X], by rw [aeval_X, aeval_X]; exact mul_div_cancel₀ _ hi⟩).2⟩
      fun O hO => w286255.w278090 O (w573381 O (w286255.w700363 (AlgebraicClosure.isAlgebraic ℚ) O hO)) hi
  have w120277 : w456828.T 20 (w456828.T 20 (U 41 g)) ≤ U 43 g := w545763 (c := 42) (w545763 (c := 41) le_rfl)
  have w393090 : 2 * (2 ^ U 43 g).factorial ≤ U 44 g := w839805 43 5 (.mul .v952775 (.v576702 (.pow (j := 0) .v952775 (x 43))))
  have w002667 : U 44 g ≤ U 90 g := w185369
  have w817409 : U 44 g ≤ U 91 g := w185369
  have w314287 := Nat.factorial_pos (2 ^ U 43 g)
  refine ⟨(2 ^ U 43 g).factorial, w314287, by omega, fun α β h => ?_⟩
  obtain ⟨hi, hf⟩ := w286255.both (α := α) (β := β) (G := 2 ^ U 43 g) fun i e => by
    obtain ⟨p, q⟩ := w286255.spec (k := w687479) (z := Sum.elim a b) (z' := Sum.elim α β) (fun P p => h p) (.inl i) .inr e
    obtain ⟨R, r1, r2, w080042⟩ := key i p
    exact ⟨R, r1.2.trans (Nat.pow_le_pow_right two_pos w120277), q R r2, w080042⟩
  refine ⟨hi, fun q => hf q.1, fun ha => ?_⟩
  have m := w200416 (b := β) ha w192581 0 0 _ w314287 (fun v => ⟨(), by rw [pow_zero, map_one, one_mul]; exact hi v⟩)
    fun O => ⟨(), by rw [pow_zero, map_one, one_mul]; exact hf O.1⟩
  generalize (2 ^ U 43 g).factorial = N at m w393090
  have l1 := Real.log_natCast_nonneg N
  have w079641 := Real.log_le_self (Nat.cast_nonneg N)
  have w166225 : (2 : ℝ) * N ≤ U 91 g := by exact_mod_cast w393090.trans w817409
  have w285968 := w663510 β
  simp only [Nat.cast_zero, zero_mul, add_zero] at m
  rw [ENNReal.ofReal_le_ofReal_iff (by linarith)] at m
  linarith

end w756626.K
