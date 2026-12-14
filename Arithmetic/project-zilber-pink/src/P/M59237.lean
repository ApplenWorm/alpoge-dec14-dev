import Mathlib
import P.M63191

set_option autoImplicit false

namespace w581521.v169275
open scoped Matrix

theorem w954185 {n : ℕ} (κ A A' : w427199 n ℤ) (j l : Fin n) :
    (Aᵀ * κ * A') j l = (fun i => A i j) ⬝ᵥ (κ *ᵥ fun i => A' i l) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  ring

theorem w901254 {n : ℕ} (κ : w427199 n ℤ) (hκ : κᵀ = κ) (v w : w295602 n ℤ) :
    v ⬝ᵥ (κ *ᵥ w) = w ⬝ᵥ (κ *ᵥ v) := by
  have h : ∀ i j, κ i j = κ j i := fun i j => by rw [← Matrix.transpose_apply κ j i, hκ]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h]; ring

theorem w358461 {n : ℕ} (κ : w427199 n ℤ) (hκ : κᵀ = κ) (X c c' : w295602 n ℤ) (s s' P : ℤ) :
    (s • X + P • c) ⬝ᵥ (κ *ᵥ (s' • X + P • c')) =
      s * s' * (X ⬝ᵥ (κ *ᵥ X)) + P * (s * (X ⬝ᵥ (κ *ᵥ c')) + s' * (X ⬝ᵥ (κ *ᵥ c))) +
        P ^ 2 * (c ⬝ᵥ (κ *ᵥ c')) := by
  have h := w901254 κ hκ c X
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]
  linear_combination P * s' * h

theorem w530803 {n p : ℕ} [NeZero p] (A : w427199 n ℤ) (x u : w295602 n (ZMod p))
    (h : A.map Int.cast = Matrix.vecMulVec x u) (j : Fin n) :
    ∃ c : w295602 n ℤ, (fun i => A i j) = ((u j).val : ℤ) • (fun i => ((x i).val : ℤ)) + (p : ℤ) • c := by
  have hd : ∀ i, (p : ℤ) ∣ A i j - ((u j).val : ℤ) * ((x i).val : ℤ) := by
    intro i
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    have h1 := congrFun (congrFun h i) j
    simp only [Matrix.map_apply, Matrix.vecMulVec_apply] at h1
    have e1 : ((((u j).val : ℕ) : ℤ) : ZMod p) = u j := by simp
    have e2 : ((((x i).val : ℕ) : ℤ) : ZMod p) = x i := by simp
    rw [Int.cast_sub, Int.cast_mul, e1, e2, h1, mul_comm, sub_self]
  choose c hc using hd
  refine ⟨c, funext fun i => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linarith [hc i]

theorem w746966 {p : ℤ} (hp : p ≠ 0) {a b : ℤ} (h : p ^ 2 ∣ p * a + p ^ 2 * b) : p ∣ a := by
  have h2 : p ^ 2 ∣ p * a := by
    have := dvd_sub h (dvd_mul_right (p ^ 2) b)
    rwa [add_sub_cancel_right] at this
  rw [pow_two] at h2
  exact (mul_dvd_mul_iff_left hp).mp h2

theorem w842575 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (ZMod p) p] at h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp h')

theorem w951573 {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (q u0 w465394 w895820 w177911 w391661 w960673 v0 w042989 w273742 w161593 w559729 w160619 C : ℤ)
    (hu0 : ((u0 : ℤ) : ZMod p) ≠ 0) (w961853 : ((v0 : ℤ) : ZMod p) ≠ 0)
    (w783849 : (p : ℤ) ^ 2 ∣ u0 * u0 * q + p * (u0 * w465394 + u0 * w465394) + p ^ 2 * w895820)
    (hj0 : (p : ℤ) ^ 2 ∣ w177911 * u0 * q + p * (w177911 * w465394 + u0 * w391661) + p ^ 2 * w960673)
    (w636863 : (p : ℤ) ^ 2 ∣ v0 * v0 * q + p * (v0 * w042989 + v0 * w042989) + p ^ 2 * w273742)
    (w911238 : (p : ℤ) ^ 2 ∣ w161593 * v0 * q + p * (w161593 * w042989 + v0 * w559729) + p ^ 2 * w160619) :
    (p : ℤ) ^ 2 ∣ w177911 * w161593 * q + p * (w177911 * w559729 + w161593 * w391661) + p ^ 2 * C := by
  have h2 := w842575 hp2
  have hP : (p : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have w684624 : ∀ a : ℤ, (p : ℤ) ∣ a → ((a : ℤ) : ZMod p) = 0 :=
    fun a h => (CharP.intCast_eq_zero_iff (ZMod p) p a).mpr h
  have hq : (p : ℤ) ∣ q := by
    have h1 : (p : ℤ) ∣ u0 * u0 * q := by
      have h3 := (dvd_pow_self (p : ℤ) two_ne_zero).trans w783849
      have h4 : (p : ℤ) ∣ p * (u0 * w465394 + u0 * w465394) + p ^ 2 * w895820 :=
        dvd_add (dvd_mul_right _ _) ((dvd_pow_self (p : ℤ) two_ne_zero).trans (dvd_mul_right _ _))
      have h5 := dvd_sub h3 h4
      rwa [show u0 * u0 * q + p * (u0 * w465394 + u0 * w465394) + p ^ 2 * w895820 -
        (p * (u0 * w465394 + u0 * w465394) + p ^ 2 * w895820) = u0 * u0 * q by ring] at h5
    have w911673 := w684624 _ h1
    push_cast at w911673
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    exact (mul_eq_zero.mp w911673).resolve_left (mul_ne_zero hu0 hu0)
  obtain ⟨q', rfl⟩ := hq
  have w085608 := w684624 _ (w746966 hP (a := u0 * u0 * q' + (u0 * w465394 + u0 * w465394)) (b := w895820)
    (by convert w783849 using 1; ring))
  have fj := w684624 _ (w746966 hP (a := w177911 * u0 * q' + (w177911 * w465394 + u0 * w391661)) (b := w960673)
    (by convert hj0 using 1; ring))
  have w586492 := w684624 _ (w746966 hP (a := v0 * v0 * q' + (v0 * w042989 + v0 * w042989)) (b := w273742)
    (by convert w636863 using 1; ring))
  have w733344 := w684624 _ (w746966 hP (a := w161593 * v0 * q' + (w161593 * w042989 + v0 * w559729)) (b := w160619)
    (by convert w911238 using 1; ring))
  push_cast at w085608 fj w586492 w733344
  have a0 : 2 * (w465394 : ZMod p) + u0 * q' = 0 := by
    have h7 : (u0 : ZMod p) * (2 * w465394 + u0 * q') = 0 := by linear_combination w085608
    exact (mul_eq_zero.mp h7).resolve_left hu0
  have w934057 : 2 * (w391661 : ZMod p) + w177911 * q' = 0 := by
    have h7 : (u0 : ZMod p) * (2 * w391661 + w177911 * q') = 0 := by
      linear_combination 2 * fj - (w177911 : ZMod p) * a0
    exact (mul_eq_zero.mp h7).resolve_left hu0
  have w277002 : 2 * (w042989 : ZMod p) + v0 * q' = 0 := by
    have h7 : (v0 : ZMod p) * (2 * w042989 + v0 * q') = 0 := by linear_combination w586492
    exact (mul_eq_zero.mp h7).resolve_left w961853
  have w283160 : 2 * (w559729 : ZMod p) + w161593 * q' = 0 := by
    have h7 : (v0 : ZMod p) * (2 * w559729 + w161593 * q') = 0 := by
      linear_combination 2 * w733344 - (w161593 : ZMod p) * w277002
    exact (mul_eq_zero.mp h7).resolve_left w961853
  have hG : (p : ℤ) ∣ w177911 * w161593 * q' + (w177911 * w559729 + w161593 * w391661) := by
    rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
    push_cast
    have h7 : (2 : ZMod p) * (w177911 * w161593 * q' + (w177911 * w559729 + w161593 * w391661)) = 0 := by
      linear_combination (w177911 : ZMod p) * w283160 + (w161593 : ZMod p) * w934057
    exact (mul_eq_zero.mp h7).resolve_left h2
  obtain ⟨t, ht⟩ := hG
  exact ⟨t + C, by linear_combination (p : ℤ) * ht⟩

theorem w215319 : w558234 := by
  intro n p κ B B' x hp hp2 hκ hA
  haveI : Fact p.Prime := ⟨hp⟩
  haveI : NeZero p := ⟨hp.ne_zero⟩
  obtain ⟨hB, u, hu, w955620⟩ := hA B (Set.mem_insert _ _)
  obtain ⟨hB', u', hu', w421581⟩ := hA B' (Set.mem_insert_of_mem _ rfl)
  choose c hc using w530803 B x u w955620
  choose c' hc' using w530803 B' x u' w421581
  have w536605 : ∀ A A' : w427199 n ℤ, w217210 (p ^ 2) (Aᵀ * κ * A') 0 → ∀ j l,
      (p : ℤ) ^ 2 ∣ (fun i => A i j) ⬝ᵥ (κ *ᵥ fun i => A' i l) := by
    intro A A' h j l
    have h1 := h j l
    rw [sub_zero, w954185] at h1
    exact_mod_cast h1
  obtain ⟨w271445, hj0⟩ : ∃ j, u j ≠ 0 := by
    by_contra h; push_neg at h; exact hu (funext h)
  obtain ⟨w702372, w308160⟩ : ∃ l, u' l ≠ 0 := by
    by_contra h; push_neg at h; exact hu' (funext h)
  have w321856 : ∀ a : ZMod p, ((((a.val : ℕ) : ℤ)) : ZMod p) = a := fun a => by simp
  have hu0 : ((((u w271445).val : ℤ)) : ZMod p) ≠ 0 := by rw [w321856]; exact hj0
  have w961853 : ((((u' w702372).val : ℤ)) : ZMod p) ≠ 0 := by rw [w321856]; exact w308160
  intro j l
  have w783849 := w536605 B B hB w271445 w271445
  rw [hc w271445, w358461 κ hκ] at w783849
  have w853608 := w536605 B B hB j w271445
  rw [hc j, hc w271445, w358461 κ hκ] at w853608
  have w636863 := w536605 B' B' hB' w702372 w702372
  rw [hc' w702372, w358461 κ hκ] at w636863
  have w911238 := w536605 B' B' hB' l w702372
  rw [hc' l, hc' w702372, w358461 κ hκ] at w911238
  rw [sub_zero, w954185, hc j, hc' l, w358461 κ hκ]
  push_cast
  exact w951573 hp2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu0 w961853 w783849 w853608 w636863 w911238

end w581521.v169275
