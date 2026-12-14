import P.M89961
import P.M80410

noncomputable section
namespace w439130.w660845
open Polynomial
open D (w101995 w330585 w654877 w672347 v409239)

namespace w817677

section
variable {K : Type} [Field K]

theorem w569586 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : w654877 a n u) {i j : ℕ} (hi : i ∈ u.support)
    (hj : j ∈ (u.coeff i).support) : ((j + a * i : ℕ) : ℤ) ≤ n := by
  have h1 := hu i (Polynomial.mem_support_iff.mp hi)
  have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast Polynomial.le_natDegree_of_mem_supp j hj
  push_cast
  linarith

theorem w985952 {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : w654877 a n u) (he : 2 * (N : ℤ) * n + d ≤ e) {i j : ℕ}
    (hi : i ∈ u.support) (hj : j ∈ (u.coeff i).support) : 2 * N * (j + a * i) + d ≤ e := by
  have h3 := w569586 hu hi hj
  have h4 : (2 * N : ℤ) * ((j + a * i : ℕ) : ℤ) ≤ 2 * N * n := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : ((2 * N * (j + a * i) + d : ℕ) : ℤ) ≤ e := by push_cast at h4 ⊢; linarith
  exact_mod_cast h5

theorem w685908 {L : Type} [Field L] (f : w101995 K →+* L) {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : w654877 a n u)
    (he : 2 * (N : ℤ) * n ≤ e) (hw : f (MvPolynomial.X (2, 0)) ≠ 0) :
    f (hom a N e u) = f (MvPolynomial.X (2, 0)) ^ e *
      w672347 (u.map (mapRingHom (f.comp MvPolynomial.C))) (f (MvPolynomial.X (0, 0)) / f (MvPolynomial.X (2, 0)) ^ (2 * N))
        (f (MvPolynomial.X (1, 0)) / f (MvPolynomial.X (2, 0)) ^ (2 * N * a)) := by
  rw [w672347, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.eval_finset_sum,
    Finset.mul_sum, hom, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.sum_def, map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.coe_mapRingHom, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle := w985952 (d := 0) hu (by simpa using he) hi hj
  obtain ⟨m, hm⟩ : ∃ m, e = m + 2 * N * (j + a * i) := ⟨e - 2 * N * (j + a * i), by omega⟩
  rw [hm, Nat.add_sub_cancel]
  simp only [map_mul, map_pow, RingHom.coe_comp, Function.comp_apply]
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
  field_simp
  ring

theorem w760788 {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : w654877 a n u) (he : 2 * (N : ℤ) * n ≤ e)
    (ξ : Fin 3 × Fin 2 → K) (hw : ξ (2, 0) ≠ 0) :
    MvPolynomial.eval ξ (hom a N e u) =
      ξ (2, 0) ^ e * w672347 u (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) := by
  have h := w685908 (MvPolynomial.eval ξ) hu he (by simpa using hw)
  have hc : (MvPolynomial.eval ξ).comp MvPolynomial.C = RingHom.id K := by ext; simp
  rw [hc, Polynomial.mapRingHom_id, Polynomial.map_id] at h
  simpa using h

theorem w145526 (p : ℕ) {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : w654877 a n u)
    (he : 2 * (N : ℤ) * n ≤ e) : (hom a N e u).IsWeightedHomogeneous (w499190 (w831172 a N) p) e := by
  rw [hom, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle := w985952 (d := 0) hu (by simpa using he) hi hj
  obtain ⟨m, hm⟩ : ∃ m, e = m + 2 * N * (j + a * i) := ⟨e - 2 * N * (j + a * i), by omega⟩
  have hx : ∀ (v : Fin 3 × Fin 2) (k : ℕ),
      ((MvPolynomial.X v : w101995 K) ^ k).IsWeightedHomogeneous (w499190 (w831172 a N) p) (k * w499190 (w831172 a N) p v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K _ v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (w499190 (w831172 a N) p) ((u.coeff i).coeff j)).mul
    (hx (0, 0) j)).mul (hx (1, 0) i)).mul (hx (2, 0) m)
  rw [hm, Nat.add_sub_cancel]
  convert this using 1
  simp only [w499190, w831172]
  simp
  ring

theorem w141226 {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : w654877 a n u) (he : 2 * (N : ℤ) * n + d ≤ e) :
    (MvPolynomial.X (2, 0) : w101995 K) ^ d ∣ hom a N e u := by
  rw [hom, Polynomial.sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Polynomial.sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have hle := w985952 hu he hi hj
  exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _

theorem v340681 (a N e : ℕ) : hom a N e (0 : K[X][X]) = 0 := by simp [hom]

theorem w787299 (a N e : ℕ) (u v : K[X][X]) : hom a N e (u + v) = hom a N e u + hom a N e v := by
  unfold hom
  refine Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => ?_
  exact Polynomial.sum_add_index _ _ _ (fun j => by simp) fun j k₁ k₂ => by simp [add_mul]

theorem w979678 (a N e i j : ℕ) (k : K) :
    hom a N e (monomial i (monomial j k)) = (MvPolynomial.C k : w101995 K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ j *
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i * MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ (e - 2 * N * (j + a * i)) := by
  unfold hom
  rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp)]

theorem w293188 (a N : ℕ) (G H : K[X][X]) : w857822 a N (G + H) = w857822 a N G + w857822 a N H := by
  unfold w857822
  refine Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => ?_
  exact Polynomial.sum_add_index _ _ _ (fun j => by simp) fun j k₁ k₂ => by simp [add_mul]

theorem w258569 (a N i j : ℕ) (k : K) :
    w857822 a N (monomial i (monomial j k)) = MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
      MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j)) := by
  unfold w857822
  rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp)]

theorem w673528 (u v : K[X][X]) : v409239 (u + v) = v409239 u + v409239 v := by
  unfold v409239
  exact Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => by simp

theorem w416386 (i : ℕ) (c : K[X]) : v409239 (monomial i c) = monomial i (derivative c) := by
  unfold v409239
  rw [Polynomial.sum_monomial_index _ _ (by simp)]

theorem w245879 (a N : ℕ) (G : K[X][X]) : w330585 K (w857822 a N G) = hom a N (2 * N * (a * N)) G := by
  rw [w857822, hom, Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, D.w330585, MvPolynomial.rename_X, MvPolynomial.rename_C]
  rw [Nat.sub_sub, Nat.mul_sub, add_comm (a * i) j]

theorem w321229 (a N : ℕ) (G : K[X][X]) :
    w330585 K (MvPolynomial.pderiv 1 (w857822 a N G)) = hom a N (2 * N * (a * N) - 2 * N * a) (derivative G) := by
  induction G using Polynomial.induction_on' with
  | add G H hG hH => rw [w293188, map_add, map_add, hG, hH, derivative_add, w787299]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add c d hc hd => rw [map_add (monomial n) c d, w293188, map_add, map_add, hc, hd, derivative_add, w787299]
    | monomial j k =>
      have w062960 : (monomial j k : K[X]) * (n : K[X]) = monomial j (k * n) := by
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_mul, ← map_natCast (C : K →+* K[X]) n]
        ring
      rw [w258569, derivative_monomial, w062960]
      rcases n with _ | n
      · simp [v340681]
      · rw [Nat.add_sub_cancel, w979678]
        have hE : 2 * N * (a * N - a * (n + 1) - j) = 2 * N * (a * N) - 2 * N * a - 2 * N * (j + a * n) := by
          rw [Nat.sub_sub, Nat.mul_sub, Nat.sub_sub]
          congr 1
          ring
        rw [hE]
        simp [D.w330585, MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow, Pi.single_apply]
        ring

theorem w331710 (a N : ℕ) (G : K[X][X]) :
    w330585 K (MvPolynomial.pderiv 0 (w857822 a N G)) = hom a N (2 * N * (a * N) - 2 * N) (v409239 G) := by
  induction G using Polynomial.induction_on' with
  | add G H hG hH => rw [w293188, map_add, map_add, hG, hH, w673528, w787299]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add c d hc hd => rw [map_add (monomial n) c d, w293188, map_add, map_add, hc, hd, ← w787299, ← w673528]
    | monomial j k =>
      rw [w258569, w416386, derivative_monomial]
      rcases j with _ | j
      · simp [v340681]
      · rw [Nat.add_sub_cancel, w979678]
        have hE : 2 * N * (a * N - a * n - (j + 1)) = 2 * N * (a * N) - 2 * N - 2 * N * (j + a * n) := by
          rw [Nat.sub_sub, Nat.mul_sub, Nat.sub_sub]
          congr 1
          ring
        rw [hE]
        simp [D.w330585, MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow, Pi.single_apply]
        ring

theorem w419719 {a N : ℕ} {G : K[X][X]} (hG : w654877 a (a * N : ℕ) G) :
    (w857822 a N G).IsWeightedHomogeneous (w831172 a N) (2 * N * (a * N)) := by
  rw [w857822, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle : j + a * i ≤ a * N := by exact_mod_cast w569586 hG hi hj
  obtain ⟨m, hm⟩ : ∃ m, a * N = j + a * i + m := ⟨a * N - (j + a * i), by omega⟩
  have hx : ∀ (v : Fin 3) (k : ℕ),
      ((MvPolynomial.X v : MvPolynomial (Fin 3) K) ^ k).IsWeightedHomogeneous (w831172 a N) (k * w831172 a N v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K _ v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (w831172 a N) ((G.coeff i).coeff j)).mul
    (hx 0 j)).mul (hx 1 i)).mul (hx 2 (2 * N * m))
  rw [show a * N - a * i - j = m by omega]
  convert this using 1
  simp only [w831172]
  simp
  rw [hm]
  ring

theorem w210080 {L : Type} [CommRing L] (f : w101995 K →+* L) (C0 : MvPolynomial (Fin 3) K) :
    f (w330585 K C0) = MvPolynomial.eval₂ (f.comp MvPolynomial.C) (fun j => f (MvPolynomial.X (j, 0))) C0 := by
  induction C0 using MvPolynomial.induction_on with
  | C k => simp [D.w330585]
  | add p q hp hq => rw [map_add, map_add, hp, hq, MvPolynomial.eval₂_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    simp [D.w330585]

theorem w078870 {L : Type} [Field L] (φ : K →+* L) (C0 : MvPolynomial (Fin 3) K) (τ σ : L) :
    w672347 ((w781207 C0).map (mapRingHom φ)) τ σ = MvPolynomial.eval₂ φ ![τ, σ, 1] C0 := by
  induction C0 using MvPolynomial.induction_on with
  | C k => simp [w781207, w672347]
  | add p q hp hq =>
    rw [w781207, map_add, Polynomial.map_add, ← w781207, ← w781207, MvPolynomial.eval₂_add, ← hp, ← hq]
    simp [w672347]
  | mul_X p j hp =>
    rw [w781207, map_mul, Polynomial.map_mul, ← w781207, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← hp]
    simp only [w672347, Polynomial.eval_mul]
    congr 1
    fin_cases j <;> simp

theorem w434595 {σ R L : Type} [CommSemiring R] [CommSemiring L] (g : R →+* L) {w : σ → ℕ} {n : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsWeightedHomogeneous w n) (c : L) (x : σ → L) :
    MvPolynomial.eval₂ g (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval₂ g x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = n := hF (MvPolynomial.mem_support_iff.mp hm)
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hw] at hc
  simp only [MvPolynomial.eval₂_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

abbrev w046834 (K : Type) [Field K] := FractionRing (w101995 K)

theorem w754832 : Function.Injective (algebraMap (w101995 K) (w046834 K)) := IsFractionRing.injective _ _

theorem w905106 (v : Fin 3 × Fin 2) : algebraMap (w101995 K) (w046834 K) (MvPolynomial.X v) ≠ 0 := by
  rw [Ne, ← map_zero (algebraMap (w101995 K) (w046834 K)), w754832.eq_iff]
  exact MvPolynomial.X_ne_zero _

theorem w810369 {a N e : ℕ} {n : ℤ} {C0 : MvPolynomial (Fin 3) K} (hC : C0.IsWeightedHomogeneous (w831172 a N) e)
    (hw : w654877 a n (w781207 C0)) (he : 2 * (N : ℤ) * n ≤ e) : w330585 K C0 = hom a N e (w781207 C0) := by
  apply w754832
  have hX := w905106 (K := K) (2, 0)
  rw [w685908 _ hw he hX, w078870, w210080]
  set W := algebraMap (w101995 K) (w046834 K) (MvPolynomial.X (2, 0))
  have w167635 : (fun j : Fin 3 => algebraMap (w101995 K) (w046834 K) (MvPolynomial.X (j, 0))) = fun j =>
      W ^ w831172 a N j * ![algebraMap (w101995 K) (w046834 K) (MvPolynomial.X (0, 0)) / W ^ (2 * N),
        algebraMap (w101995 K) (w046834 K) (MvPolynomial.X (1, 0)) / W ^ (2 * N * a), 1] j := by
    funext j
    fin_cases j <;> simp [w831172, W] <;> field_simp
  rw [w167635, w434595 _ hC]

theorem w110854 {a N e e' : ℕ} {n n' : ℤ} {u v : K[X][X]} (hu : w654877 a n u) (w573381 : w654877 a n' v)
    (he : 2 * (N : ℤ) * n ≤ e) (w681963 : 2 * (N : ℤ) * n' ≤ e') :
    hom a N (e + e') (u * v) = hom a N e u * hom a N e' v := by
  have huv : w654877 a (n + n') (u * v) := (D.w863053 K a).1 _ _ _ _ hu w573381
  apply w754832
  have hX := w905106 (K := K) (2, 0)
  rw [map_mul, w685908 _ huv (by push_cast; linarith) hX, w685908 _ hu he hX, w685908 _ w573381 w681963 hX,
    Polynomial.map_mul]
  simp only [w672347, Polynomial.eval_mul]
  ring

theorem w504869 {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : w654877 a n u) (he : 2 * (N : ℤ) * n ≤ e) :
    hom a N (e + d) u = MvPolynomial.X (2, 0) ^ d * hom a N e u := by
  apply w754832
  have hX := w905106 (K := K) (2, 0)
  rw [map_mul, w685908 _ hu (by push_cast; linarith) hX, w685908 _ hu he hX, map_pow]
  ring

theorem w403090 {p : ℕ} [Fact p.Prime] [CharP K p] {a N e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (w831172 a N) e) :
    MvPolynomial.X (2, 0) ^ p *
        (∑ j, w330585 K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + w330585 K C0) -
      (e : w101995 K) * MvPolynomial.X (2, 1) * w330585 K W ^ p =
      MvPolynomial.X (2, 0) ^ p * w330585 K C0 + w330585 K (MvPolynomial.pderiv 1 W) ^ p * lead p (2 * N * a) 1 +
        w330585 K (MvPolynomial.pderiv 0 W) ^ p * lead p (2 * N) 0 := by
  have w083233 : ∀ n : ℕ, ((n : w101995 K)) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have w076856 := hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, w831172, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, one_smul, nsmul_eq_mul] at w076856
  have hE := congrArg (w330585 K) w076856
  simp only [map_add, map_mul, map_natCast, D.w330585, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, w083233] at hP
  simp only [map_pow, Fin.sum_univ_three, lead, D.w330585]
  linear_combination MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) * hP

end

end w817677

end w439130.w660845
