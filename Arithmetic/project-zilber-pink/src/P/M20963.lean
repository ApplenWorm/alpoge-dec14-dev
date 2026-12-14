import P.M31386
import P.M02019
import P.M52980

set_option autoImplicit false
noncomputable section
namespace w399838.w020585
open w581521 w693945 Matrix
open w581521.Top (w976102 w488272)
open w810138 (w613553)
open scoped IntermediateField
section
variable (S : w911996) (D : w063846) (U₀ : w508236 D.n) (g : ℕ)
def w840906 (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) := w236842 fun h : w810138.w672972 ∧ 0 < c => w581521.R.w537118 h.1 κ h.2
def w642421 := w236842 fun h : False => w418758.v655071 h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def w868115 (M : ℕ) := w236842 fun h : False => w418758.w128042 (g := g) (M := M) (c := 1) (𝒯 := ∅) h.elim h.elim h.elim h.elim h.elim
def w339455 := w236842 fun h : False => w418758.w322376 h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def w013645 := w236842 fun h : False => w418758.den h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def w447599 := w236842 fun h : False => w418758.w561160 h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim
  h.elim h.elim h.elim g
def w902060 := w236842 fun h : w260135.w350496 => h g
def w425146 := w236842 fun h => w418758.w307310.w575726 h g
def w435767 := w236842 fun h : w418758.w563263 S => h D g
def w754551 := w236842 fun h : w418758.w983492 => h D g
def w453314 := w236842 fun h => w418758.w176891 h D g
def w739612 := w236842 fun h : w418758.w007594 => h D g
def w104908 := w236842 fun h : w418758.w380002 => h D g
def w681210 := w236842 fun h : w418758.v508713 => h D g
def w283107 := w236842 fun h : w260135.w309577 S => h D g
def w654137 := w236842 fun h => w260135.v413950.w084346 h D
def w666061 := w236842 fun h : w260135.w240711 => h D
def w829492 := w236842 fun h : w260135.w310641 => h D
def w282134 (l : ℕ) [Fact l.Prime] := w236842 fun h : False => w260135.w062698.w586911 h.elim h.elim h.elim D l
def w014947 := w236842 fun h : False => w260135.w062698.w573897 h.elim h.elim
def w132903 := w236842 fun h : w209888.w248785 S ∧ w976102 D => w248003.B.w444202 h.1 h.2
def w569078 := w236842 fun h : w260135.w804198 S ∧ w488272 D U₀ => h.1 D U₀ h.2
def w345723 := w236842 fun h : w260135.w663842 S ∧ w488272 D U₀ => h.1 D U₀ h.2
def w515434 := w236842 fun h : w260135.w258227 S ∧ w488272 D U₀ => h.1 D U₀ h.2
def w186867 := w236842 fun h : w260135.w867876 S ∧ w488272 D U₀ => h.1 D U₀ h.2
def w179382 (c₀ : ℕ) := w236842 fun h : w260135.w001338 => h D.n D.L (w613553 g) c₀ ⟨_, D.mem⟩
end
abbrev w856897 (k R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ A k R, P c
abbrev w314287 (R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ R, P c

variable {x u v a b j R : ℕ}
theorem w654380 (p : u ≤ (x + 2) ^ a) (q : v ≤ (x + 2) ^ b) : u * v ≤ (x + 2) ^ (a + b) := pow_add (x + 2) a b ▸ Nat.mul_le_mul p q
theorem w122821 (p : u ≤ (x + 2) ^ a) (n : ℕ) : u ^ n ≤ (x + 2) ^ (a * n) := pow_mul (x + 2) a n ▸ Nat.pow_le_pow_left p n
theorem w388578 : x ≤ (x + 2) ^ 1 := by rw [pow_one]; omega
theorem w443216 (a : ℕ) : a ≤ (x + 2) ^ a := (Nat.lt_pow_self (by omega)).le
theorem w255117 (p : u ≤ (x + 2) ^ a) (q : v ≤ (x + 2) ^ b) : u + v ≤ (x + 2) ^ (a + b + 1) := by
  have := p.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := q.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [pow_succ]; nlinarith
theorem v662648 (p : a ≤ A j R) : a.primeFactors.card ≤ A j R := ((Finset.card_le_card fun _ h => Finset.mem_Icc.2
  ⟨Nat.pos_of_mem_primeFactors h, Nat.le_of_mem_primeFactors h⟩).trans_eq (by simp)).trans p
theorem v099498 {z : ℂ} {n : ℕ} (h : IsPrimitiveRoot z n) (p : 0 < n) : Module.finrank ℚ ℚ⟮z⟯ ≤ n := by
  rw [IntermediateField.adjoin.finrank (h.isIntegral p).tower_top]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z (p := Polynomial.X ^ n - Polynomial.C 1) (by simp [h.pow_eq_one]))
    (Polynomial.X_pow_sub_C_ne_zero p 1)).trans_eq Polynomial.natDegree_X_pow_sub_C
theorem w451517 {D : w063846} (B : w524132 R) (s : w117227 D R) : (w825663 D.L ℤ).det.natAbs ≤ A 9 R := by
  have n := s.1
  have e : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => by rw [Int.abs_eq_natAbs]; exact_mod_cast s.2 i j k
  have := det_le (A := w825663 D.L ℤ) (abv := AbsoluteValue.abs) (x := (D.n * (D.n * (R * R)) : ℕ)) fun i j => by
    show |∑ a, ∑ b, D.L.c i a b * D.L.c j b a| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((D.n * (R * R) : ℕ) : ℤ) fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((R * R : ℕ) : ℤ) fun b _ => ?_).trans_eq
        (by simp))).trans_eq (by simp))
    rw [abs_mul, Nat.cast_mul]
    exact mul_le_mul (e _ _ _) (e _ _ _) (abs_nonneg _) (Nat.cast_nonneg _)
  rw [Fintype.card_fin, AbsoluteValue.abs_apply, Int.abs_eq_natAbs, nsmul_eq_mul] at this
  exact (show _ ≤ D.n.factorial * (D.n * (D.n * (R * R))) ^ D.n by exact_mod_cast this).trans
    (v665522 B (w249014 B (v381367 n)) (w857491 B (v665522 B (v381367 n) (v665522 B (v381367 n) (v665522 B (v381367 le_rfl) (v381367 le_rfl)))) (v381367 n)))
theorem w786746 {D : w063846} {Γ : Subring ℚ} (h : (((w825663 D.L ℤ).det.natAbs : ℕ) : ℚ)⁻¹ ∈ Γ) : (w825663 D.L ℚ)⁻¹ ∈ Γ.matrix := fun i j => by
  have e : w825663 D.L ℚ = (Int.castRingHom ℚ).mapMatrix (w825663 D.L ℤ) := by ext; simp [w825663]
  rw [inv_def, Ring.inverse_eq_inv', e, ← RingHom.map_det, ← RingHom.map_adjugate]
  refine Γ.mul_mem ?_ (intCast_mem Γ _)
  rw [Nat.cast_natAbs] at h
  rcases abs_choice (w825663 D.L ℤ).det with o | o <;> rw [o] at h
  · exact h
  · rw [Int.cast_neg, inv_neg] at h; exact neg_mem_iff.1 h
end w399838.w020585
