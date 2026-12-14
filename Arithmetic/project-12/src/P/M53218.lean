import P.M03121
import P.M46665
import P.M89681

namespace w439130.w559789.Field
open w387988 w439130.w559789.w451509 NumberField Height Module

def w534423 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : Fin 4 → F), v774258 s →
  (w208215.w619517 fun i => algebraMap F (AlgebraicClosure F) (s i)) ∨
    logHeight s ≤ ack 13 28 * w611714 s + ack 13 (finrank ℚ F + 28) * (1 + Real.log |(discr F : ℝ)|)

variable {G : ℕ → ℕ} {A : ℕ → ℕ → ℕ} (hG : ∀ b, G b ≤ ack 12 b)
  (hA : ∀ d n, A d n ≤ ack 4 (9 + 2 ^ (d + 14) * (n + 2)))
include hG hA

theorem w014367 {x y d : ℕ} (hx : 84 ≤ x) (hy : y ≤ x) (hd : d ≤ x) : Le 5 19 x
    (bound x ((y + 3) ^ 3) d G (fun m => G m * (2 * m + 3)) (w949699 w365714 w602439 A)) := by
  have hn : Le 5 2 x ((y + 3) ^ 3) := by w842031
  generalize (y + 3) ^ 3 = n at hn
  have h1 : Le 5 6 x (v258725 n) := by unfold v258725; w842031
  have h2 : Le 5 4 x (w354734 n) := by unfold w354734; w842031
  have h3 : Le 5 6 x (G (w354734 n ^ 4)) := .v350253 (hG _) le_rfl (by w842031)
  have h4 : Le 5 7 x (w123713 n + 1) := by unfold w123713; w842031
  have h5 : Le 5 7 x (2 * v258725 n) := by w842031
  have w911673 : Le 5 4 x (6 * n ^ 2) := by w842031
  have h7 : Le 5 7 x (w771071 G n) := by unfold w771071; w842031
  have w376869 : Le 5 8 x (d * w771071 G n) := by w842031
  have w004267 : Le 5 9 x (G (d * w771071 G n)) := .v350253 (hG _) le_rfl w376869
  have h0 : Le 5 14 x ((Finset.range (6 * n ^ 2 + 1) ×ˢ Finset.range (d * w771071 G n + 1)).sup fun p =>
      w949699 w365714 w602439 A p.1 (w123713 n) p.2 (2 * v258725 n)) := ⟨Finset.sup_le fun ⟨e, m⟩ h => by
    have he : Le 5 4 x e := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).1)).trans w911673.le⟩
    have hm : Le 5 8 x m := ⟨(Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_product.1 h).2)).trans w376869.le⟩
    have hz : Le 5 7 x ((ack (5 + 7))^[7] x) := ⟨le_rfl⟩
    obtain ⟨a, b⟩ := w205574 (Le.v929462 (m := 5) (j := 7) (show 4 ≤ x by omega)).le e 0 _ _ _
      ⟨(he.mono (by omega)).le⟩ ⟨h4.le⟩ ⟨h5.le⟩
    generalize (ack (5 + 7))^[7] x = z at hz a b
    have a : Le 5 9 x (w365714 e (w123713 n) (2 * v258725 n)) := .v350253 (a.le.trans (w080053 _ _ _)) (by omega) (by w842031)
    have b : Le 5 9 x (w602439 e (w123713 n) (2 * v258725 n)) := .v350253 (b.le.trans (w080053 _ _ _)) (by omega) (by w842031)
    have c : Le 5 13 x (A m (w365714 e (w123713 n) (2 * v258725 n))) := .v350253 (hA _ _) (by omega) (by w842031)
    exact (c.add (b.mono (by omega))).le⟩
  unfold bound
  beta_reduce
  w842031

theorem w002182 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (he : e 3 = ack 12 8) (hC : ∀ d, C 3 d = ack 12 (d + 8))
    (h : v534810 e C G (fun m => G m * (2 * m + 3)) (w949699 w365714 w602439 A)) : w534423 := by
  intro F _ _ s p
  refine (h F s p).imp_right fun a => a.trans ?_
  have hx : 84 ≤ e 3 := (le_trans (by norm_num) (w710386 (a := 8) (b := 8) 5 le_rfl le_rfl).2.2).trans_eq he.symm
  have up : ∀ d x, x = ack 12 (d + 8) → (ack (5 + 7))^[19] x ≤ ack 13 (d + 28) := fun d x c =>
    c ▸ (Function.iterate_succ_apply (ack 12) 19 _).ge.trans (w080053 12 20 _)
  have y : e 3 ≤ C 3 (finrank ℚ F) := he.trans_le ((ack_mono_right 12 (Nat.le_add_left _ _)).trans_eq (hC _).symm)
  have k := (w451509.w014367 hG (K := fun _ => 0) (fun _ => Nat.zero_le _) hx).2.le.trans (up 0 _ he)
  have b := (w014367 hG hA (hx.trans y) y (d := finrank ℚ F)
    (((Nat.le_add_right _ 8).trans (lt_ack_right 12 _).le).trans_eq (hC _).symm)).le.trans (up _ _ (hC _))
  have l : 0 ≤ Real.log |(discr F : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
  exact add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Nat.le_add_right _ 2).trans k))
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 b) (by positivity))

end w439130.w559789.Field
