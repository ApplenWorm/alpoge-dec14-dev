module
public import Mathlib

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w516874
open Polynomial

variable {T T' : Type*} [CommRing T] [CommRing T'] {N : ℕ} {F G L L' : T[X]}

def w961780 (N : ℕ) (F L : T[X]) : Prop := X ^ N ∣ X * derivative F - F * L

theorem w961780.congr (h : w961780 N F L) (hL : X ^ N ∣ L - L') : w961780 N F L' := by
  unfold w961780 at *; convert dvd_add h (dvd_mul_of_dvd_right hL F) using 1; ring

theorem w961780.v122109 : w961780 N (1 : T[X]) 0 := ⟨0, by simp⟩

theorem w961780.mul (h : w961780 N F L) (h' : w961780 N G L') : w961780 N (F * G) (L + L') := by
  unfold w961780 at *; rw [derivative_mul]
  convert dvd_add (dvd_mul_of_dvd_right h G) (dvd_mul_of_dvd_right h' F) using 1; ring

theorem w961780.v227210 {ι : Type*} (s : Finset ι) {F L : ι → T[X]}
    (h : ∀ i ∈ s, w961780 N (F i) (L i)) :
    w961780 N (∏ i ∈ s, F i) (∑ i ∈ s, L i) := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact w961780.v122109
  | cons a s ha ih =>
    rw [Finset.prod_cons, Finset.sum_cons]
    exact (h a (Finset.mem_cons_self a s)).mul (ih fun i hi => h i (Finset.mem_cons_of_mem hi))

theorem w961780.pow (h : w961780 N F L) (m : ℕ) : w961780 N (F ^ m) (m * L) := by
  induction m with
  | zero => rw [pow_zero, Nat.cast_zero, zero_mul]; exact w961780.v122109
  | succ m ih => simpa [pow_succ, add_mul] using ih.mul h

private theorem w883153 (f : T →+* T') :
    X * derivative (F.map f) - F.map f * L.map f = (X * derivative F - F * L).map f := by
  simp [derivative_map]

theorem w961780.map (h : w961780 N F L) (f : T →+* T') : w961780 N (F.map f) (L.map f) := by
  rw [w961780, w883153]
  simpa using Polynomial.map_dvd f h

theorem w961780.v074346 (f : T →+* T') (hf : Function.Injective f)
    (h : w961780 N (F.map f) (L.map f)) : w961780 N F L := by
  rw [w961780, w883153] at h
  refine X_pow_dvd_iff.2 fun m hm => hf ?_
  rw [map_zero, ← coeff_map]; exact X_pow_dvd_iff.1 h m hm

theorem w961780.comp (h : w961780 N F L) (c : T) {q : ℕ} (hq : q ≠ 0) :
    w961780 N (F.comp (C c * X ^ q)) (q * L.comp (C c * X ^ q)) := by
  obtain ⟨D, hD⟩ := h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq
  set S : T[X] := C c * X ^ (r + 1) with hS
  have w356625 : X * derivative S = ((r + 1 : ℕ) : T[X]) * S := by
    rw [hS, derivative_C_mul, derivative_X_pow, Nat.add_sub_cancel, C_eq_natCast]
    ring
  have e : X * derivative (F.comp S) - F.comp S * (((r + 1 : ℕ) : T[X]) * L.comp S) =
      ((r + 1 : ℕ) : T[X]) * (X * derivative F - F * L).comp S := by
    simp only [derivative_comp, sub_comp, mul_comp, X_comp]
    linear_combination (derivative F).comp S * w356625
  rw [w961780, e, hD, mul_comp, pow_comp, X_comp]
  have hX : X ∣ S := dvd_mul_of_dvd_right (dvd_pow_self X hq) _
  exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hX N) _) _

theorem w841639 (F : T[X]) (m : ℕ) : (X * derivative F).coeff m = m * F.coeff m := by
  rcases m with _ | m
  · simp
  · rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]; exact mul_comm _ _

theorem w961780.v633342 [NoZeroDivisors T] [CharZero T] (h : w961780 N F L) (h' : w961780 N G L)
    (h0 : F.coeff 0 = G.coeff 0) (hL : L.coeff 0 = 0) : X ^ N ∣ F - G := by
  have hE : w961780 N (F - G) L := by
    unfold w961780 at *; rw [derivative_sub]; convert dvd_sub h h' using 1; ring
  refine X_pow_dvd_iff.2 fun m => ?_
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm
  have hs : ((F - G) * L).coeff m = 0 := by
    rw [coeff_mul]; refine Finset.sum_eq_zero fun w842588 hij => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij
    rcases Nat.eq_zero_or_pos w842588.2 with h2 | h2
    · rw [h2, hL, mul_zero]
    · rw [ih w842588.1 (by omega) (by omega), zero_mul]
  have hc := X_pow_dvd_iff.1 hE m hm
  rw [coeff_sub, w841639, hs, sub_zero] at hc
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · rw [coeff_sub, h0, sub_self]
  · exact (mul_eq_zero.1 hc).resolve_left (Nat.cast_ne_zero.2 hpos.ne')

def v036057 (a : ℕ → T) (N : ℕ) : T[X] := ∑ i ∈ Finset.range N, C (a i) * X ^ i

theorem w926873 (a : ℕ → T) {m : ℕ} (hm : m < N) : (v036057 a N).coeff m = a m := by
  rw [v036057, finsetSum_coeff]; simp_rw [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]; simp [hm]

theorem w394941 (a : ℕ → T) (f : T →+* T') : (v036057 a N).map f = v036057 (fun i => f (a i)) N := by
  simp only [v036057, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]

theorem w614867 (a : ℕ → T) : v036057 a (N + 1) = v036057 a N + C (a N) * X ^ N := by
  simp only [v036057, Finset.sum_range_succ]

theorem w721520 {a : ℕ → T}
    (h : ∀ m < N, m * a m = ∑ w842588 ∈ Finset.HasAntidiagonal.antidiagonal m, a w842588.1 * L.coeff w842588.2) :
    w961780 N (v036057 a N) L := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  rw [coeff_sub, w841639, w926873 a hm, h m hm, coeff_mul, sub_eq_zero]
  refine Finset.sum_congr rfl fun w842588 hij => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hij; rw [w926873 a (by omega)]

variable {p : ℕ}

variable (p) in
def w558271 (w : ℕ → T) (J : ℕ) : T[X] := ∑ j ∈ Finset.range J, C (w j) * X ^ p ^ j

theorem w983251 (w : ℕ → T) (J : ℕ) (f : T →+* T') :
    (w558271 p w J).map f = w558271 p (fun j => f (w j)) J := by
  simp only [w558271, Polynomial.map_sum, Polynomial.map_mul, map_C, Polynomial.map_pow, map_X]

theorem w174939 (hp : p ≠ 0) (w : ℕ → T) (J : ℕ) : (w558271 p w J).coeff 0 = 0 := by
  rw [w558271, finsetSum_coeff]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coeff_C_mul_X_pow]; simp [hp, (pow_ne_zero j hp).symm]

theorem w965908 (hp : p ≠ 0) (w : ℕ → T) {J J' : ℕ} (w513829 : N ≤ p ^ J) (hJ' : N ≤ p ^ J') :
    X ^ N ∣ w558271 p w J - w558271 p w J' := by
  have key : ∀ {A B : ℕ}, N ≤ p ^ A → A ≤ B → X ^ N ∣ w558271 p w B - w558271 p w A := by
    intro A B hA hAB
    rw [w558271, w558271, ← Finset.sum_range_add_sum_Ico _ hAB, add_sub_cancel_left]
    refine Finset.dvd_sum fun j hj => dvd_mul_of_dvd_right (pow_dvd_pow X ?_) _
    exact hA.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp) (Finset.mem_Ico.1 hj).1)
  rcases le_total J J' with hle | hle
  · rw [← neg_sub, dvd_neg]; exact key w513829 hle
  · exact key hJ' hle

end w357961.w560388.w846893.w516874
