import P.M22378
import P.M86456
import P.M62534

noncomputable section
namespace w439130.D
open Polynomial

section Rename
variable {σ τ : Type}

theorem w278586 {R M : Type} [CommRing R] [AddCommMonoid M] {w : τ → M} {f : σ → τ}
    {φ : MvPolynomial σ R} {m : M} (h : φ.IsWeightedHomogeneous (w ∘ f) m) :
    (MvPolynomial.rename f φ).IsWeightedHomogeneous w m := by
  intro d hd
  by_contra w713276
  apply hd
  apply MvPolynomial.coeff_rename_eq_zero
  intro u hu
  by_contra hu0
  exact w713276 (by rw [← hu, w509001]; exact h hu0)

end Rename

section Level
variable {K : Type} [Field K]

theorem w585324 : Function.Injective fun j : Fin 3 => (j, (0 : Fin 2)) := fun _ _ e => congrArg Prod.fst e

theorem w572153 {a p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (w850106 a j : ℤ)) e) :
    (w330585 K h).IsWeightedHomogeneous (fun v => (w231367 a p v : ℤ)) e :=
  w278586 (f := fun j : Fin 3 => (j, (0 : Fin 2))) (by
    convert hh using 2 with j
    simp [w231367])

theorem w791176 (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (0 : Fin 2)) (w330585 K h) = w330585 K (MvPolynomial.pderiv i h) :=
  MvPolynomial.pderiv_rename w585324 i h

theorem w732874 (h : MvPolynomial (Fin 3) K) (i : Fin 3) :
    MvPolynomial.pderiv (i, (1 : Fin 2)) (w330585 K h) = 0 := by
  refine MvPolynomial.induction_on (motive := fun h => MvPolynomial.pderiv (i, (1 : Fin 2)) (w330585 K h) = 0) h
    ?_ ?_ ?_
  · intro c
    simp [w330585]
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, add_zero]
  · intro f j hf
    rw [map_mul, Derivation.leibniz, hf]
    simp [w330585, MvPolynomial.pderiv_X]

theorem w200732 (p : ℕ) [CharP K p] (v : Fin 3 × Fin 2) (u : w101995 K) :
    MvPolynomial.pderiv v (u ^ p) = 0 := by
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul]

theorem w378080 (p : ℕ) (h : MvPolynomial (Fin 3) K) : w519127 p K (w330585 K h) = w330585 K (MvPolynomial.pderiv 1 h) := by
  rw [w196061, w791176, w732874, mul_zero, sub_zero]

theorem w012819 (p : ℕ) [CharP K p] (f C0 : MvPolynomial (Fin 3) K)
    (w385885 : ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j f ^ p * MvPolynomial.X j ^ (p - 1) -
      f ^ (p - 1) * MvPolynomial.pderiv j f) :
    w519127 p K (∑ j, w330585 K (MvPolynomial.pderiv j f ^ p) * MvPolynomial.X (j, 1) + w330585 K C0) =
      -(w330585 K f ^ (p - 1) * w519127 p K (w330585 K f)) := by
  rw [w378080, w196061]
  simp only [map_add, Derivation.leibniz, w791176, w732874, w385885, map_pow,
    MvPolynomial.pderiv_X, Fin.sum_univ_three, smul_eq_mul, map_sub, map_mul, w200732]
  simp [w330585]
  ring
end Level

section Point
variable {K : Type} [Field K]

theorem w366139 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have h := hG.hom (i + 1) hi
    have he : a * (N - (i + 1)) = a * (N - 1) - a * i := by
      rw [show N - (i + 1) = N - 1 - i by omega, Nat.mul_sub]
    rw [he] at h
    have hc : ((i : w387038 K) + 1) = MvPolynomial.C ((i : K) + 1) := by
      rw [map_add, map_one, map_natCast]
    rw [hc]
    simpa using h.mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem w919156 {a N : ℕ} {G : (w387038 K)[X]} (hG : w042895 a N G) (i : ℕ)
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt, zero_mul]
  rw [hG.deg]
  by_contra h
  exact absurd hi (not_lt.2 (Nat.mul_le_mul_left a (by omega)))

theorem w193320 {φ : MvPolynomial (Fin 2) K} {n : ℕ} (hφ : φ.IsHomogeneous n) {x0 : K}
    (hx : x0 ≠ 0) (z0 : K) :
    MvPolynomial.eval ![x0, z0] φ = x0 ^ n * MvPolynomial.eval ![1, z0 / x0] φ := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : d 0 + d 1 = n := (w754740 d).symm.trans (hφ (MvPolynomial.mem_support_iff.1 hd))
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, one_pow, one_mul,
    div_pow]
  rw [← h, pow_add]
  field_simp

theorem w339558 {H : (w387038 K)[X]} {a w : ℕ}
    (hH : ∀ i, H.coeff i ≠ 0 → (H.coeff i).IsHomogeneous (w - a * i) ∧ a * i ≤ w) {x0 : K} (hx : x0 ≠ 0)
    (z0 s0 : K) :
    H.eval₂ (MvPolynomial.eval ![x0, z0]) (x0 ^ a * s0) =
      x0 ^ w * H.eval₂ (MvPolynomial.eval ![1, z0 / x0]) s0 := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.sum_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨hh, hle⟩ := hH i (Polynomial.mem_support_iff.1 hi)
  have hw : x0 ^ w = x0 ^ (w - a * i) * x0 ^ (a * i) := by rw [← pow_add, Nat.sub_add_cancel hle]
  rw [w193320 hh hx, hw, mul_pow, ← pow_mul]
  ring

theorem w558438 (t0 : K) :
    (Polynomial.evalRingHom t0).comp (MvPolynomial.aeval ![(1 : K[X]), (Polynomial.X : K[X])]).toRingHom =
      MvPolynomial.eval ![1, t0] := by
  refine MvPolynomial.ringHom_ext (fun c => by simp) fun i => ?_
  fin_cases i <;> simp

theorem w338481 (Δ : w387038 K) (t0 : K) : (w940678 Δ).eval t0 = MvPolynomial.eval ![1, t0] Δ :=
  DFunLike.congr_fun (w558438 t0) Δ

theorem w375004 (H : (w387038 K)[X]) (t0 s0 : K) :
    w672347 (w308761 H) t0 s0 = H.eval₂ (MvPolynomial.eval ![1, t0]) s0 := by
  rw [w672347, w308761, Polynomial.eval_map, ← Polynomial.coe_evalRingHom, Polynomial.hom_eval₂,
    w558438, Polynomial.coe_evalRingHom, Polynomial.eval_C]

theorem w075414 (ξ : Fin 3 × Fin 2 → K) (H : (w387038 K)[X]) :
    MvPolynomial.eval ξ (w330585 K (w925569 H)) = H.eval₂ (MvPolynomial.eval ![ξ (0, 0), ξ (2, 0)]) (ξ (1, 0)) := by
  rw [w330585, MvPolynomial.eval_rename, w925569, Polynomial.hom_eval₂]
  congr 1
  · refine RingHom.ext fun c => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, MvPolynomial.coe_eval₂Hom, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, MvPolynomial.eval_rename]
    rw [show ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = ![ξ (0, 0), ξ (2, 0)] from by
      funext i; fin_cases i <;> rfl]
  · simp

theorem w693625 (c : w387038 K) : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
  refine MvPolynomial.induction_on (motive := fun c => MvPolynomial.pderiv (1 : Fin 3)
    (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0) c ?_ ?_ ?_
  · intro c
    simp
  · intro f g hf hg
    rw [map_add, map_add, hf, hg, add_zero]
  · intro f j hf
    rw [map_mul, Derivation.leibniz, hf]
    fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply]

theorem w884477 (H : (w387038 K)[X]) : MvPolynomial.pderiv (1 : Fin 3) (w925569 H) = w925569 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add f g hf hg =>
    simp only [w925569, Polynomial.eval₂_add, map_add, derivative_add] at hf hg ⊢
    rw [hf, hg]
  | monomial n c =>
    rw [w925569, w925569, Polynomial.eval₂_monomial, derivative_monomial, Polynomial.eval₂_monomial, Derivation.leibniz]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w693625, smul_zero, add_zero,
      Derivation.leibniz_pow, MvPolynomial.pderiv_X, map_mul, map_natCast]
    simp
    ring
end Point

theorem w890324 : w112445 := by
  intro p _ K _ _ a N w486039 C0 b ξ w922230 hhom w776756 w594103
  obtain ⟨α, β, lam, hD⟩ := w922230.data
  have hN : 1 ≤ N := by have := hD.N2; omega
  have w083233 := w790397 (w933866 (p := p) (K := K)) w486039
  have hf : (MvPolynomial.map w933866 (w925569 w486039)).IsWeightedHomogeneous (fun j => (w850106 a j : ℤ)) ((a * N : ℕ) : ℤ) := by
    refine (w877881 _ _ _).2 fun d hd => hhom ?_
    rw [MvPolynomial.coeff_map] at hd
    exact fun h => hd (by rw [h, map_zero])
  have w823940 : w289551 p K w486039 1 = ∑ j, w330585 K (MvPolynomial.pderiv j (MvPolynomial.map w933866 (w925569 w486039)) ^ p) *
      MvPolynomial.X (j, 1) + w330585 K C0 := w922230.w247127
  have h1 : (w850106 a 1 : ℤ) = a := by simp [w850106]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← w083233, w823940]
    exact w012819 p _ C0 w922230.w849597
  · rw [← w083233, w378080, ← w877881]
    have h := w572153 (p := p) (w814287 hf 1)
    convert h using 1
    rw [h1, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hN]
    ring
  · rw [← w083233, ← w877881]
    exact w572153 hf
  · rw [w823940, ← w877881]
    refine MvPolynomial.IsWeightedHomogeneous.add (w706588 _ _ fun j _ => ?_) ?_
    · have h := (w572153 (p := p) ((w814287 hf j).pow p)).mul
        (MvPolynomial.isWeightedHomogeneous_X K (fun v => (w231367 a p v : ℤ)) (j, 1))
      convert h using 1
      simp [w231367]
      ring
    · exact w572153 ((w877881 _ _ _).2 w922230.hom)
  · intro h0 hx hΔ
    have hG := hD.form
    have hxa : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ hx
    have hy : ξ (1, 0) = ξ (0, 0) ^ a * (ξ (1, 0) / ξ (0, 0) ^ a) := by field_simp
    have w344235 : ∀ i, (w486039.map (MvPolynomial.map w933866)).coeff i ≠ 0 →
        ((w486039.map (MvPolynomial.map w933866)).coeff i).IsHomogeneous (a * N - a * i) ∧ a * i ≤ a * N := by
      intro i hi
      have w999028 : i ≤ N := by
        by_contra h
        exact hi (coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega))
      refine ⟨?_, Nat.mul_le_mul_left a w999028⟩
      rw [← Nat.mul_sub]
      exact hG.hom i w999028
    have w643909 : ∀ i, (derivative (w486039.map (MvPolynomial.map w933866))).coeff i ≠ 0 →
        ((derivative (w486039.map (MvPolynomial.map w933866))).coeff i).IsHomogeneous (a * (N - 1) - a * i) ∧
          a * i ≤ a * (N - 1) :=
      fun i hi => ⟨w366139 hG i, not_lt.1 fun h => hi (w919156 hG i h)⟩
    have hat : w672347 (w308761 (w486039.map (MvPolynomial.map w933866))) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) = 0 := by
      rw [w075414, hy, w339558 w344235 hx] at h0
      rw [w375004]
      exact (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hx)
    have hd : (w940678 (v163401 (w486039.map (MvPolynomial.map w933866)) (derivative (w486039.map (MvPolynomial.map w933866))))).eval
        (ξ (2, 0) / ξ (0, 0)) ≠ 0 := by
      rw [w338481]
      rw [w193320 w594103 hx] at hΔ
      exact right_ne_zero_of_mul hΔ
    refine ⟨hat, hd, ?_⟩
    rw [w378080, w884477, w075414, hy, w339558 w643909 hx]
    refine mul_ne_zero (pow_ne_zero _ hx) ?_
    rw [← w375004, w308761, ← Polynomial.derivative_map, ← w308761]
    obtain ⟨q, hq⟩ := w776756.hb
    have hE := congrArg (fun u : K[X][X] => w672347 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a)) hq
    simp only [w672347, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hd hE

end w439130.D
