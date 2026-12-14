module
public import Mathlib

@[expose] public section

noncomputable section
namespace w357961.w560388.w846893.w516874
open Polynomial

variable {T T' : Type*} [CommRing T] [CommRing T'] {N : ℕ} {F G L L' : T[X]}

def w961780 (N : ℕ) (F L : T[X]) : Prop := X ^ N ∣ X * derivative F - F * L

theorem w961780.congr (h : w961780 N F L) (hL : X ^ N ∣ L - L') : w961780 N F L' := by
  have e : X * derivative F - F * L' = (X * derivative F - F * L) + F * (L - L') := by ring
  rw [w961780, e]
  exact dvd_add h (hL.mul_left F)

theorem w961780.v122109 : w961780 N (1 : T[X]) 0 := by simp [w961780]

theorem w961780.mul (h : w961780 N F L) (h' : w961780 N G L') : w961780 N (F * G) (L + L') := by
  have e : X * derivative (F * G) - F * G * (L + L') =
      G * (X * derivative F - F * L) + F * (X * derivative G - G * L') := by
    rw [derivative_mul]; ring
  rw [w961780, e]
  exact dvd_add (Dvd.dvd.mul_left h G) (Dvd.dvd.mul_left h' F)

theorem w961780.v227210 {ι : Type*} (s : Finset ι) {F L : ι → T[X]} (h : ∀ i ∈ s, w961780 N (F i) (L i)) :
    w961780 N (∏ i ∈ s, F i) (∑ i ∈ s, L i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w961780.v122109
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w961780.pow (h : w961780 N F L) (m : ℕ) : w961780 N (F ^ m) (m * L) := by
  simpa using w961780.v227210 (Finset.range m) (F := fun _ => F) (L := fun _ => L) fun _ _ => h

theorem w961780.map (h : w961780 N F L) (f : T →+* T') : w961780 N (F.map f) (L.map f) := by
  simpa [w961780, derivative_map] using Polynomial.map_dvd f h

theorem w961780.v074346 (f : T →+* T') (hf : Function.Injective f) (h : w961780 N (F.map f) (L.map f)) :
    w961780 N F L := by
  refine X_pow_dvd_iff.2 fun m hm => hf ?_
  rw [← coeff_map, map_zero]
  simpa [derivative_map] using X_pow_dvd_iff.1 h m hm

theorem w961780.comp (h : w961780 N F L) (c : T) {q : ℕ} (hq : q ≠ 0) :
    w961780 N (F.comp (C c * X ^ q)) (q * L.comp (C c * X ^ q)) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq
  obtain ⟨D, hD⟩ := h
  have h1 := congrArg (fun P : T[X] => P.comp (C c * X ^ (r + 1))) hD
  simp only [sub_comp, mul_comp, pow_comp, X_comp] at h1
  refine ⟨((r : T[X]) + 1) * (C c * X ^ r) ^ N * D.comp (C c * X ^ (r + 1)), ?_⟩
  have h2 : (C c * X ^ (r + 1) : T[X]) ^ N = X ^ N * (C c * X ^ r) ^ N := by ring
  rw [h2] at h1
  rw [derivative_comp, derivative_C_mul, derivative_X_pow_succ, map_add, map_natCast, map_one]
  push_cast
  linear_combination ((r : T[X]) + 1) * h1

theorem w841639 (F : T[X]) (m : ℕ) : (X * derivative F).coeff m = m * F.coeff m := by
  cases m with
  | zero => simp
  | succ m => rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem w961780.v633342 [NoZeroDivisors T] [CharZero T] (h : w961780 N F L) (h' : w961780 N G L)
    (h0 : F.coeff 0 = G.coeff 0) (hL : L.coeff 0 = 0) : X ^ N ∣ F - G := by
  have hD : X ^ N ∣ X * derivative (F - G) - (F - G) * L := by
    have e : X * derivative (F - G) - (F - G) * L =
        (X * derivative F - F * L) - (X * derivative G - G * L) := by rw [derivative_sub]; ring
    rw [e]
    exact dvd_sub h h'
  suffices H : ∀ m ≤ N, X ^ m ∣ F - G from H N le_rfl
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    have ih := ih (by omega)
    have h1 : X ^ (m + 1) ∣ (F - G) * L := by
      rw [pow_succ]
      exact mul_dvd_mul ih (X_dvd_iff.2 hL)
    have h2 : X ^ (m + 1) ∣ X * derivative (F - G) := by
      simpa using dvd_add ((pow_dvd_pow X hm).trans hD) h1
    have h3 : (m : T) * (F - G).coeff m = 0 := by
      rw [← w841639]
      exact X_pow_dvd_iff.1 h2 m (Nat.lt_succ_self m)
    have h4 : (F - G).coeff m = 0 := by
      rcases mul_eq_zero.1 h3 with h5 | h5
      · obtain rfl : m = 0 := by exact_mod_cast h5
        rw [coeff_sub, h0, sub_self]
      · exact h5
    refine X_pow_dvd_iff.2 fun d hd => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.1 hd with hd | rfl
    · exact X_pow_dvd_iff.1 ih d hd
    · exact h4

def v036057 (a : ℕ → T) (N : ℕ) : T[X] := ∑ i ∈ Finset.range N, C (a i) * X ^ i

theorem w926873 (a : ℕ → T) {m : ℕ} (hm : m < N) : (v036057 a N).coeff m = a m := by
  simp [v036057, coeff_X_pow, hm]

theorem w394941 (a : ℕ → T) (f : T →+* T') : (v036057 a N).map f = v036057 (fun i => f (a i)) N := by
  simp [v036057, Polynomial.map_sum]

theorem w614867 (a : ℕ → T) : v036057 a (N + 1) = v036057 a N + C (a N) * X ^ N := Finset.sum_range_succ _ _

theorem w721520 {a : ℕ → T}
    (h : ∀ m < N, m * a m = ∑ w842588 ∈ Finset.HasAntidiagonal.antidiagonal m, a w842588.1 * L.coeff w842588.2) :
    w961780 N (v036057 a N) L := by
  refine X_pow_dvd_iff.2 fun m hm => ?_
  rw [coeff_sub, w841639, w926873 a hm, h m hm, coeff_mul, sub_eq_zero]
  refine Finset.sum_congr rfl fun w842588 hij => ?_
  rw [w926873 a (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hij; omega)]

variable {p : ℕ}

variable (p) in
def w558271 (w : ℕ → T) (J : ℕ) : T[X] := ∑ j ∈ Finset.range J, C (w j) * X ^ p ^ j

theorem w983251 (w : ℕ → T) (J : ℕ) (f : T →+* T') :
    (w558271 p w J).map f = w558271 p (fun j => f (w j)) J := by
  simp [w558271, Polynomial.map_sum]

theorem w174939 (hp : p ≠ 0) (w : ℕ → T) (J : ℕ) : (w558271 p w J).coeff 0 = 0 := by
  have (j : ℕ) : 0 ≠ p ^ j := (pow_ne_zero j hp).symm
  simp [w558271, coeff_X_pow, this]

theorem w965908 (hp : p ≠ 0) (w : ℕ → T) {J J' : ℕ} (w513829 : N ≤ p ^ J) (hJ' : N ≤ p ^ J') :
    X ^ N ∣ w558271 p w J - w558271 p w J' := by
  wlog hle : J' ≤ J generalizing J J'
  · rw [← dvd_neg, neg_sub]
    exact this hJ' w513829 (by omega)
  rw [w558271, w558271, Finset.sum_range_sub_sum_range hle]
  refine Finset.dvd_sum fun j hj => Dvd.dvd.mul_left (pow_dvd_pow X (hJ'.trans ?_)) _
  exact Nat.pow_le_pow_right (Nat.pos_of_ne_zero hp) (Finset.mem_filter.1 hj).2

end w357961.w560388.w846893.w516874
