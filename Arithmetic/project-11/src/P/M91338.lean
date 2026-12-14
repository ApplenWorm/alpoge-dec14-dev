import Mathlib

section

noncomputable section

namespace w403962.v608917

open Polynomial

variable {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S]

theorem w892657 (z : WittVector p S) {i j : ℕ} (h : i < j) :
    ((⇑WittVector.verschiebung)^[j] z).coeff i = 0 := by
  induction j generalizing i with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih (by omega)

theorem w540952 (z : WittVector p S) (j : ℕ) :
    ((⇑WittVector.verschiebung)^[j] z).coeff j = z.coeff 0 := by
  simpa using WittVector.iterate_verschiebung_coeff z j 0

theorem w721464 (y d : WittVector p S) (j : ℕ) :
    y * (⇑WittVector.verschiebung)^[j] d =
      (⇑WittVector.verschiebung)^[j] ((⇑WittVector.frobenius)^[j] y * d) := by
  induction j generalizing y d with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply _ j d, ih, Function.iterate_succ_apply' (⇑WittVector.frobenius),
      Function.iterate_succ_apply (⇑WittVector.verschiebung), mul_comm _ d,
      WittVector.verschiebung_mul_frobenius, mul_comm]

theorem w998058 [CharP S p] (y : WittVector p S) (j : ℕ) :
    ((⇑WittVector.frobenius)^[j] y).coeff 0 = y.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul, pow_succ]

def w130215 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then a.coeff i else 0

def w089507 (a : WittVector p S) (j : ℕ) : WittVector p S :=
  WittVector.mk p fun i => if i < j then 0 else a.coeff i

theorem w652039 (a : WittVector p S) (j : ℕ) : w130215 a j + w089507 a j = a := by
  ext i
  rw [WittVector.coeff_add_of_disjoint]
  · simp only [w130215, w089507, WittVector.coeff_mk]; split_ifs <;> simp
  · intro k; simp only [w130215, w089507, WittVector.coeff_mk]; split_ifs <;> simp

theorem w049379 (a : WittVector p S) (j : ℕ) :
    w089507 a j = (⇑WittVector.verschiebung)^[j] ((w089507 a j).shift j) :=
  WittVector.eq_iterate_verschiebung fun i hi => by simp [w089507, WittVector.coeff_mk, hi]

theorem w149545 (y e : WittVector p S) (j : ℕ) :
    (y + (⇑WittVector.verschiebung)^[j] e).coeff j = y.coeff j + e.coeff 0 := by
  have hsum : y + (⇑WittVector.verschiebung)^[j] e =
      w130215 y j + (⇑WittVector.verschiebung)^[j] ((w089507 y j).shift j + e) := by
    rw [iterate_map_add, ← w049379, ← add_assoc, w652039]
  rw [hsum, WittVector.coeff_add_of_disjoint, w540952,
    WittVector.add_coeff_zero, WittVector.shift_coeff]
  · simp [w130215, w089507, WittVector.coeff_mk]
  · intro i
    by_cases hi : i < j
    · exact Or.inr (w892657 _ hi)
    · exact Or.inl (by simp [w130215, WittVector.coeff_mk, hi])

theorem w778340 (g : (WittVector p S)[X]) (x : WittVector p S) :
    (g.eval x).coeff 0 = (g.map WittVector.constantCoeff).eval (x.coeff 0) := by
  rw [eval_map]
  exact (eval₂_hom WittVector.constantCoeff x).symm

theorem w814017 (f : (WittVector p S)[X]) {a b : WittVector p S}
    (h : a.coeff 0 = b.coeff 0) : (f.eval a).coeff 0 = (f.eval b).coeff 0 := by
  rw [w778340, w778340, h]

theorem w233931 [CharP S p] (g : (WittVector p S)[X]) (θ : WittVector p S) {j : ℕ}
    (hj : 0 < j) :
    (g.eval θ).coeff j =
      (g.eval (w130215 θ j)).coeff j + ((derivative g).eval θ).coeff 0 ^ p ^ j * θ.coeff j := by
  obtain ⟨k, hk⟩ := binomExpansion g (w130215 θ j) (w089507 θ j)
  have key : g.eval θ = g.eval (w130215 θ j) + (⇑WittVector.verschiebung)^[j]
      ((⇑WittVector.frobenius)^[j] ((derivative g).eval (w130215 θ j) + k * w089507 θ j) *
        (w089507 θ j).shift j) := by
    rw [← w721464, ← w049379]
    conv_lhs => rw [← w652039 θ j]
    rw [hk]
    ring
  have hw : ((derivative g).eval (w130215 θ j) + k * w089507 θ j).coeff 0 =
      ((derivative g).eval θ).coeff 0 := by
    have h0 : (w089507 θ j).coeff 0 = 0 := by simp [w089507, WittVector.coeff_mk, hj]
    rw [WittVector.add_coeff_zero, WittVector.mul_coeff_zero, h0, mul_zero, add_zero]
    exact w814017 _ (by simp [w130215, WittVector.coeff_mk, hj])
  rw [key, w149545, WittVector.mul_coeff_zero, w998058,
    hw, WittVector.shift_coeff]
  simp [w089507, WittVector.coeff_mk]

end w403962.v608917
