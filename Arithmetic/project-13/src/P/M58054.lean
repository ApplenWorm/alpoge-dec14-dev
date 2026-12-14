import P.M44363
import P.M26075
import P.M23309
import P.M14770
import P.M04007
import P.M60705
import P.M38138
import P.M17587
import P.M72764
import P.M35199
import P.M28137
import P.M56307
import P.M34170
import P.M89925
import P.M05968
import P.M31552
import P.M79082
import P.M11191
import P.M04901
import P.M44652
import P.M93498
import P.M44118
import P.M14500
import P.M37527
import P.M43051
import P.M85888
import P.M11848
import P.M01568
import P.M91635
import P.M82907
import P.M79669
import P.M33352
import P.M80970
import P.M81211
import P.M81492
import P.M05060
import P.M40448
import P.M42316
import P.M14841
import P.M19687
import P.M78325
import P.M15264
import P.M28769
import P.M33051
import P.M68042
import P.M29501
import P.M00409
import P.M65696
import P.M28530
import P.M98778
import P.M38878
import P.M71588
import P.M64377
import P.M39091
import P.M34259
import P.M04260
import P.M31250
import P.M73618
import P.M26213

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.v298554
open E w357961 MvPolynomial
open E.w735106

theorem w615242 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (hn : 0 < n)
    (hna : n ≤ a)
    (hs : s ≤ a) (hak : a ≤ k) :
    Fintype.card (w056039 ι φ s) ≤ 6 * a ^ 2 ∧ Fintype.card (w844196 κ φ s) ≤ 6 * a ^ 2 ∧
      Fintype.card φ ≤ 6 * a ^ 2 ∧ n ≤ 6 * a ^ 2 ∧ s ≤ 6 * a ^ 2 ∧ 6 * a ^ 2 ≤ w093005 k := by
  have ha : 1 ≤ a := by omega
  have hk : 1 ≤ k := by omega
  have w809874 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have w824370 : a ≤ a ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left a ha
  have w654204 : a ^ 2 ≤ k ^ 2 := Nat.pow_le_pow_left hak 2
  have w963968 : s * Fintype.card φ ≤ a ^ 2 := by rw [sq]; exact Nat.mul_le_mul hs hφ
  have w181692 : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
  simp only [w093005, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith

end w439130.v298554

end

end

namespace w439130.v298554
open E v896959 E.w980052

theorem w180281 {y c a b j : ℕ} (ha : w098372 0 y c a) (hb : b ≤ 2 ^ j) :
    w098372 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)

end w439130.v298554
