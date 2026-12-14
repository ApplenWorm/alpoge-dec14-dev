import P.M98518

noncomputable section
namespace w439130.D
open Polynomial

section
variable {K : Type} [Field K]

theorem w439190 [Infinite K] {σ : Type} {F F' : MvPolynomial σ K} (i : σ)
    (h : ∀ ξ : σ → K, ξ i ≠ 0 → MvPolynomial.eval ξ F = MvPolynomial.eval ξ F') : F = F' := by
  have hX : (MvPolynomial.X i : MvPolynomial σ K) * F = MvPolynomial.X i * F' := by
    apply MvPolynomial.funext
    intro ξ
    by_cases hξ : ξ i = 0
    · simp [hξ]
    · simp [h ξ hξ]
  exact mul_left_cancel₀ (MvPolynomial.X_ne_zero i) hX

theorem w699805 {σ : Type} {w : σ → ℕ} {n : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsWeightedHomogeneous w n) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = n := hF (MvPolynomial.mem_support_iff.mp hm)
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hw] at hc
  simp only [MvPolynomial.eval_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

theorem w044560 {a e : ℕ} {u : K[X][X]} (hu : w654877 a e u) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (w662726 a e u) =
      ξ (0, 0) ^ e * w672347 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [w672347, Polynomial.eval_eq_sum (p := u), Polynomial.sum_def, Polynomial.eval_finset_sum, w662726, Polynomial.sum_def,
    map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.sum_def, map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_eq_sum (p := u.coeff i), Polynomial.sum_def, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle : j + a * i ≤ e := by
    have h1 := hu i (Polynomial.mem_support_iff.mp hi)
    have h2 := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  obtain ⟨m, rfl⟩ : ∃ m, e = m + j + a * i := ⟨e - j - a * i, by omega⟩
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    show m + j + a * i - j - a * i = m by omega]
  rw [div_pow, div_pow, ← pow_mul, pow_add, pow_add]
  have hj' : ξ (0, 0) ^ j ≠ 0 := pow_ne_zero _ h0
  have hi' : ξ (0, 0) ^ (a * i) ≠ 0 := pow_ne_zero _ h0
  field_simp

theorem w811418 {a e : ℕ} (p : ℕ) {u : K[X][X]} (hu : w654877 a e u) :
    (w662726 a e u).IsWeightedHomogeneous (w231367 a p) e := by
  rw [w662726, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle : j + a * i ≤ e := by
    have h1 := hu i (Polynomial.mem_support_iff.mp hi)
    have h2 := Polynomial.le_natDegree_of_mem_supp j hj
    omega
  have hx : ∀ (v : Fin 3 × Fin 2) (k : ℕ), ((MvPolynomial.X v : w101995 K) ^ k).IsWeightedHomogeneous (w231367 a p) (k * w231367 a p v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K (w231367 a p) v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (w231367 a p) (((u.coeff i).coeff j) : K)).mul
    (hx (0, 0) (e - j - a * i))).mul (hx (2, 0) j)).mul (hx (1, 0) i)
  convert this using 1
  simp [w231367, w850106]
  have := Nat.mul_comm i a
  omega

theorem w339813 {a e : ℕ} {n : ℤ} {u : K[X][X]} (hu : w654877 a n u) (m : ℕ) (hm : n + m ≤ e) :
    (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) : w101995 K) ^ m ∣ w662726 a e u := by
  rw [w662726, Polynomial.sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Polynomial.sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have h1 := hu i (Polynomial.mem_support_iff.mp hi)
  have h2 := Polynomial.le_natDegree_of_mem_supp j hj
  exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _) _) _

theorem w720170 (F : MvPolynomial (Fin 3) K) (t0 s0 : K) :
    w672347 (w836335 F) t0 s0 = MvPolynomial.eval ![1, s0, t0] F := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [w836335, w672347]
  | add f g hf hg => simp only [w836335, map_add, w672347, Polynomial.eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [w836335, map_mul, w672347, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem w338481 (c : w387038 K) (t0 : K) : (w940678 c).eval t0 = MvPolynomial.eval ![1, t0] c := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [w940678]
  | add f g hf hg => simp only [w940678, map_add, Polynomial.eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [w940678, map_mul, Polynomial.eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

theorem w262661 (c : w387038 K) : w940678 (MvPolynomial.pderiv 1 c) = derivative (w940678 c) := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [w940678]
  | add f g hf hg => simp only [w940678, map_add, derivative_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [w940678, map_mul, Derivation.leibniz, MvPolynomial.aeval_X, derivative_mul, smul_eq_mul, map_add] at *
    rw [hf]
    fin_cases i <;> simp [MvPolynomial.pderiv_X] <;> ring

private theorem w385417 (u : K[X][X]) (n : ℕ) : (v409239 u).coeff n = derivative (u.coeff n) := by
  rw [v409239, Polynomial.sum_def, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, derivative_zero]

private theorem w315522 (i : Fin 2) (G : (w387038 K)[X]) (n : ℕ) : (w269440 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [w269440, Polynomial.finset_sum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h, map_zero]

theorem w138310 (G : (w387038 K)[X]) : w308761 (w269440 1 G) = v409239 (w308761 G) := by
  ext1 n
  rw [w385417, w308761, w308761, Polynomial.coeff_map, Polynomial.coeff_map, w315522]
  exact w262661 _

theorem w873025 (G : (w387038 K)[X]) : w308761 (derivative G) = derivative (w308761 G) :=
  (Polynomial.derivative_map G _).symm

private theorem w000253 {a d : ℕ} {c : w387038 K} (hc : c.IsHomogeneous d) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] c).IsWeightedHomogeneous (w850106 a) d := by
  conv_lhs => rw [c.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  have hd : Finsupp.weight 1 s = d := hc (MvPolynomial.mem_support_iff.mp hs)
  rw [← hd, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index
    (h := fun (i : Fin 3) (k : ℕ) => k • w850106 a i) (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun j _ => ?_
  fin_cases j <;> simp [w850106]

def w288981 (a w : ℕ) (H : (w387038 K)[X]) : Prop :=
  (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) ∧ ∀ i, w < a * i → H.coeff i = 0

theorem w000760 {a w : ℕ} {H : (w387038 K)[X]} (hH : w288981 a w H) :
    (w925569 H).IsWeightedHomogeneous (w850106 a) w := by
  rw [w925569, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hle : a * i ≤ w := by
    by_contra h
    exact Polynomial.mem_support_iff.mp hi (hH.2 i (by omega))
  have := (w000253 (a := a) (hH.1 i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (w850106 a) (1 : Fin 3)).pow i)
  convert this using 1
  simp [w850106]
  have := Nat.mul_comm i a
  omega

theorem w652034 {a w : ℕ} {H : (w387038 K)[X]} (hH : w288981 a w H) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (w330585 K (w925569 H)) =
      ξ (0, 0) ^ w * w672347 (w308761 H) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [w330585, MvPolynomial.eval_rename, w925569, Polynomial.hom_eval₂, Polynomial.eval₂_eq_sum, Polynomial.sum_def,
    w672347, w308761, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.eval_finset_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : a * i ≤ w := by
    by_contra h
    exact Polynomial.mem_support_iff.mp hi (hH.2 i (by omega))
  have w167635 : (fun j : Fin 2 => ξ (0, 0) ^ (1 : Fin 2 → ℕ) j * ![1, ξ (2, 0) / ξ (0, 0)] j) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  have w890153 := w699805 (hH.1 i) (ξ (0, 0)) ![1, ξ (2, 0) / ξ (0, 0)]
  rw [w167635] at w890153
  have hcomp : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> rfl
  have hd := w338481 (H.coeff i) (ξ (2, 0) / ξ (0, 0))
  rw [w940678] at hd
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval_rename, MvPolynomial.eval_X, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_C, map_mul, map_pow] at *
  rw [hcomp, w890153, hd]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + a * i := ⟨w - a * i, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, ← pow_mul, pow_add]
  have hi' : ξ (0, 0) ^ (a * i) ≠ 0 := pow_ne_zero _ h0
  field_simp

theorem w288981.v367928 {a w : ℕ} {H : (w387038 K)[X]} (hH : w288981 a w H) :
    w288981 a (w - a) (derivative H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [Polynomial.coeff_derivative]
    have h1 := (hH.1 (i + 1)).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
    rw [add_zero, show w - a * (i + 1) = w - a - a * i by rw [Nat.mul_succ]; omega] at h1
    simpa using h1
  · rw [Polynomial.coeff_derivative, hH.2 (i + 1) (by rw [Nat.mul_succ]; omega), zero_mul]

theorem w288981.w269440 {a w : ℕ} {H : (w387038 K)[X]} (hH : w288981 a w H) : w288981 a (w - 1) (w269440 1 H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [w315522]
    have h1 := (hH.1 i).pderiv (i := (1 : Fin 2))
    rwa [show w - a * i - 1 = w - 1 - a * i by omega] at h1
  · rw [w315522]
    rcases Nat.lt_or_ge w (a * i) with h | h
    · rw [hH.2 i h, map_zero]
    · have h0 : (H.coeff i).IsHomogeneous 0 := by
        have h1 := hH.1 i
        rwa [show w - a * i = 0 by omega] at h1
      by_cases hc : H.coeff i = 0
      · rw [hc, map_zero]
      · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (h0.totalDegree hc), MvPolynomial.pderiv_C]

theorem w016574 (G H : (w387038 K)[X]) : w925569 (G + H) = w925569 G + w925569 H := Polynomial.eval₂_add _ _

theorem w636325 (H : (w387038 K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (w925569 H) = w925569 (derivative H) := by
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [derivative_add, w016574, w016574, map_add, hp, hq]
  | monomial n c =>
    have hr : MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.rename ![(0 : Fin 3), 2] c) = 0 := by
      induction c using MvPolynomial.induction_on with
      | C k => simp
      | add f g hf hg => rw [map_add, map_add, hf, hg, add_zero]
      | mul_X f j hf =>
        rw [map_mul, Derivation.leibniz, hf, MvPolynomial.rename_X]
        fin_cases j <;> simp [MvPolynomial.pderiv_X]
    simp only [w925569, Polynomial.eval₂_monomial, Polynomial.derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, hr, MvPolynomial.pderiv_X_self, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul, smul_zero, add_zero]
    ring

theorem w578474 (H : (w387038 K)[X]) :
    MvPolynomial.pderiv (2 : Fin 3) (w925569 H) = w925569 (w269440 1 H) := by
  have w081924 : ∀ p q : (w387038 K)[X], w269440 1 (p + q) = w269440 1 p + w269440 1 q := fun p q => by
    ext1 n
    simp only [w315522, Polynomial.coeff_add, map_add]
  have w295639 : ∀ (n : ℕ) (c : w387038 K), w269440 1 (monomial n c) = monomial n (MvPolynomial.pderiv 1 c) := fun n c => by
    ext1 m
    rw [w315522, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs <;> simp
  have hinj : Function.Injective ![(0 : Fin 3), 2] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  induction H using Polynomial.induction_on' with
  | add p q hp hq => rw [w081924, w016574, w016574, map_add, hp, hq]
  | monomial n c =>
    have hr := MvPolynomial.pderiv_rename hinj (1 : Fin 2) c
    simp only [Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero] at hr
    rw [w295639]
    simp only [w925569, Polynomial.eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr, MvPolynomial.pderiv_X, smul_eq_mul]
    simp [Pi.single_apply]
    ring

theorem w973925 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (w925569 G) = w925569 (G.map (MvPolynomial.map f)) := by
  rw [w925569, w925569, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun c => by simp [MvPolynomial.map_rename]

theorem w403090 {p : ℕ} [Fact p.Prime] [CharP K p] {a e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (w850106 a) e) :
    MvPolynomial.X (0, 0) ^ p *
        (∑ j, w330585 K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + w330585 K C0) -
      w330585 K (MvPolynomial.pderiv 1 W) ^ p * w841735 p a - w330585 K (MvPolynomial.pderiv 2 W) ^ p * v999912 p -
      MvPolynomial.X (0, 0) ^ p * w330585 K C0 = (e : w101995 K) * MvPolynomial.X (0, 1) * w330585 K W ^ p := by
  have w083233 : ∀ n : ℕ, ((n : w101995 K)) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have w076856 := hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, w850106, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, one_smul, nsmul_eq_mul] at w076856
  have hE := congrArg (w330585 K) w076856
  simp only [map_add, map_mul, map_natCast, w330585, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, w083233] at hP
  simp only [map_pow, Fin.sum_univ_three, w841735, v999912, w330585]
  linear_combination MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * hP

theorem w062594 (u v : K[X][X]) (t0 s0 : K) : w672347 (u - v) t0 s0 = w672347 u t0 s0 - w672347 v t0 s0 := by simp [w672347]

theorem w753543 (u v : K[X][X]) (t0 s0 : K) : w672347 (u * v) t0 s0 = w672347 u t0 s0 * w672347 v t0 s0 := by simp [w672347]

theorem w601437 (u : K[X][X]) (n : ℕ) (t0 s0 : K) : w672347 (u ^ n) t0 s0 = w672347 u t0 s0 ^ n := by simp [w672347]

theorem w058905 (h : K[X]) (t0 s0 : K) : w672347 (C h) t0 s0 = h.eval t0 := by simp [w672347]

theorem w154068 {a e : ℕ} {F : MvPolynomial (Fin 3) K}
    (hF : F.IsWeightedHomogeneous (w850106 a) e) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (w330585 K F) =
      ξ (0, 0) ^ e * w672347 (w836335 F) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  have ha : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ h0
  have w167635 : (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) = fun i =>
      ξ (0, 0) ^ w850106 a i * ![1, ξ (1, 0) / ξ (0, 0) ^ a, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [w850106, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ ha]
  rw [w720170, w330585, MvPolynomial.eval_rename, w167635, w699805 hF]

theorem w567526 {d : ℕ} {r : w387038 K} (hr : r.IsHomogeneous d) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (w330585 K (MvPolynomial.rename ![(0 : Fin 3), 2] r)) =
      ξ (0, 0) ^ d * (w940678 r).eval (ξ (2, 0) / ξ (0, 0)) := by
  have w167635 : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = fun i =>
      ξ (0, 0) ^ (1 : Fin 2 → ℕ) i * ![1, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  rw [w330585, MvPolynomial.eval_rename, MvPolynomial.eval_rename, w338481, w167635, w699805 hr]

end

end w439130.D
