import P.M50566
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.w546555.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (w687479 w704041 w042895)
open w901613.w885523 (w231743 w366016 w703009)
open scoped Classical
open E291425 (v957260 w877358)
def w750059 (m : ℕ → ℕ) : Subfield (Germ w769829 Φ) where
  carrier := {u | ∀ c, ∀ᶠ n in w769829, c * v957260 w687479 (w460362 u n) ≤ m n}
  mul_mem' {a b} h h' c := by
    filter_upwards [h (2 * c), h' (2 * c), w256264 a b] with n x y z
    rw [z]; nlinarith [Nat.mul_le_mul_left c (w612494 (w460362 a n) (w460362 b n))]
  add_mem' {a b} h h' c := by
    filter_upwards [h (2 * c), h' (2 * c), w585212 a b] with n x y z
    rw [z]; nlinarith [Nat.mul_le_mul_left c (w763942 (w460362 a n) (w460362 b n))]
  one_mem' c := (w157055 (K := Φ)).mono fun n z => by rw [z, w372910]; exact Nat.zero_le _
  zero_mem' c := w208315.mono fun n z => by rw [z, ← map_zero (algebraMap w687479 Φ), w674568]; simp
  neg_mem' {a} h c := by
    filter_upwards [h c, w005331 a] with n x z
    have := w612494 (algebraMap w687479 Φ (-1)) (w460362 a n)
    rw [w674568, map_neg, map_one, neg_one_mul, zero_add] at this
    rw [z]; exact (Nat.mul_le_mul_left c this).trans x
  inv_mem' a h c := by filter_upwards [h c, w796181 a] with n x z using by rwa [z, w070174]
theorem w309441 {m : ℕ → ℕ} {u : ℕ → Φ} : w656176 Φ u ∈ w750059 m ↔ ∀ c, ∀ᶠ n in w769829, c * v957260 w687479 (u n) ≤ m n :=
  show (∀ c, ∀ᶠ n in w769829, c * v957260 w687479 (w460362 (u : Germ w769829 Φ) n) ≤ m n) ↔ _ from
    forall_congr' fun _ => eventually_congr ((w146438 u).mono fun _ h => by rw [h])
theorem w430526 {m : ℕ → ℕ} {N : ℕ} {w : Fin (N + 1) → Germ w769829 Φ} (h : ∀ i, w i ∈ w750059 m) (l : w (Fin.last N) = 1) {u}
    (e : ∑ i, w i * u ^ (i : ℕ) = 0) : u ∈ w750059 m := fun c => by
  have : w656176 Φ (∑ i, w460362 (w i) * w460362 u ^ (i : ℕ)) = w656176 Φ 0 := by
    simp only [map_sum, map_mul, map_pow, map_zero, show ∀ a, w656176 Φ (w460362 a) = a from w370679, e]
  filter_upwards [Germ.coe_eq.1 this, eventually_all.2 fun i => h i ((N + 1) * c), w157055 (K := Φ)] with n x y z
  rw [← l] at z
  have n0 : w460362 (w (Fin.last N)) n ≠ 0 := z.trans_ne one_ne_zero
  have := (E291425.w026949 (k := w687479) (fun i => w460362 (w i) n) (fun q => n0 (congrFun q _)) _ (by simpa using x)).trans
    (E291425.w263269 _ n0)
  simp only [z, div_one] at this
  have s := Finset.sum_le_card_nsmul _ _ _ fun i (_ : i ∈ Finset.univ) => y i
  rw [← Finset.mul_sum, Finset.card_fin, smul_eq_mul, mul_assoc] at s
  exact (Nat.mul_le_mul_left c (by exact_mod_cast this)).trans (Nat.le_of_mul_le_mul_left s N.succ_pos)

end w901613.w546555.U
