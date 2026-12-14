import P.M39600
import P.M20233

noncomputable section

namespace w403962.w897473

open Polynomial w357961 w439130 w439130.D w357961.w560388.w846893

section
variable {K : Type} [Field K]

theorem w439190 [Infinite K] {σ : Type} {F F' : MvPolynomial σ K} (i : σ)
    (h : ∀ ξ : σ → K, ξ i ≠ 0 → MvPolynomial.eval ξ F = MvPolynomial.eval ξ F') :
    F = F' := by
  refine mul_left_cancel₀ (MvPolynomial.X_ne_zero i) (MvPolynomial.funext fun ξ => ?_)
  by_cases hξ : ξ i = 0
  · simp [hξ]
  · simp [h ξ hξ]

private theorem w699805 {σ : Type} {w : σ → ℕ} {n : ℕ} {F : MvPolynomial σ K}
    (hF : F.IsWeightedHomogeneous w n) (c : K) (x : σ → K) :
    MvPolynomial.eval (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ n := by
    rw [← hF (MvPolynomial.mem_support_iff.mp hm), Finsupp.weight_apply, Finsupp.prod,
      Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  simp only [MvPolynomial.eval_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

theorem w044560 {a e : ℕ} {u : K[X][X]} (hu : w476273 a e u) (ξ : Fin 3 × Fin 2 → K)
    (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (w456546 a e u) =
      ξ (0, 0) ^ e * w640416 u (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^ a) := by
  rw [w640416, eval_eq_sum (p := u), sum_def, eval_finsetSum, w456546, sum_def, map_sum,
      Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [sum_def, map_sum, eval_mul, eval_pow, eval_C, eval_eq_sum (p := u.coeff i), sum_def,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  obtain ⟨m, rfl⟩ : ∃ m, e = m + j + a * i := ⟨e - j - a * i, by omega⟩
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X,
    show m + j + a * i - j - a * i = m by omega]
  rw [div_pow, div_pow, ← pow_mul, pow_add, pow_add]
  have := pow_ne_zero j h0
  have := pow_ne_zero (a * i) h0
  field_simp

theorem w811418 {a e : ℕ} (p : ℕ) {u : K[X][X]} (hu : w476273 a e u) :
    (w456546 a e u).IsWeightedHomogeneous (w804696 a p) e := by
  rw [w456546, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  have hX (v : Fin 3 × Fin 2) (k : ℕ) :=
    (MvPolynomial.isWeightedHomogeneous_X K (w804696 a p) v).pow k
  convert (((MvPolynomial.isWeightedHomogeneous_C (w804696 a p) ((u.coeff i).coeff j)).mul
    (hX (0, 0) (e - j - a * i))).mul (hX (2, 0) j)).mul (hX (1, 0) i) using 1
  simp only [w804696, w814969]
  simp
  have := Nat.mul_comm i a
  omega

theorem w339813 {a e : ℕ} {n : ℤ} {u : K[X][X]} (hu : w476273 a n u) (m : ℕ) (hm : n + m ≤ e) :
    (MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) : w292256 K) ^ m ∣ w456546 a e u := by
  rw [w456546, sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have h1 := hu i (mem_support_iff.mp hi)
  have h2 := le_natDegree_of_mem_supp j hj
  exact ((Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _).mul_right _).mul_right _

private theorem w305915 (F : MvPolynomial (Fin 3) K) (t0 s0 : K) :
    w640416 (w087833 F) t0 s0 = MvPolynomial.eval ![1, s0, t0] F := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [w087833, w640416]
  | add f g hf hg => simp only [w087833, map_add, w640416, eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [w087833, map_mul, w640416, eval_mul, MvPolynomial.aeval_X,
        MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem w338481 (c : w387038 K) (t0 : K) :
    (w206176 c).eval t0 = MvPolynomial.eval ![1, t0] c := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [w206176]
  | add f g hf hg => simp only [w206176, map_add, eval_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [w206176, map_mul, eval_mul, MvPolynomial.aeval_X, MvPolynomial.eval_X] at *
    rw [hf]
    fin_cases i <;> simp

private theorem w262661 (c : w387038 K) : w206176 (MvPolynomial.pderiv 1 c) = derivative
    (w206176 c) := by
  induction c using MvPolynomial.induction_on with
  | C k => simp [w206176]
  | add f g hf hg => simp only [w206176, map_add] at *; rw [hf, hg]
  | mul_X f i hf =>
    simp only [w206176, map_mul, Derivation.leibniz, MvPolynomial.aeval_X, derivative_mul,
      smul_eq_mul, map_add] at *
    rw [hf]
    fin_cases i
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]
      ring

private theorem w385417 (u : K[X][X]) (n : ℕ) : (w950630 u).coeff n = derivative (u.coeff n) := by
  rw [w950630, sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem w334730 (i : Fin 2) (G : (w387038 K)[X]) (n : ℕ) :
    (w269440 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  rw [w439130.D.w269440, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem w138310 (G : (w387038 K)[X]) : w897473.w295700 (w269440 1 G) = w950630 (w897473.w295700 G) := by
  ext1 n
  rw [w385417, w897473.w295700, w897473.w295700, coeff_map, coeff_map,
      w334730]
  exact w262661 _

theorem w873025 (G : (w387038 K)[X]) : w897473.w295700 (derivative G) = derivative
    (w897473.w295700 G) :=
  (derivative_map G _).symm

private theorem w278586 {a d : ℕ} {c : w387038 K} (hc : c.IsHomogeneous d) :
    (MvPolynomial.rename ![(0 : Fin 3), 2] c).IsWeightedHomogeneous (w814969 a) d := by
  conv_lhs => rw [c.as_sum]
  rw [map_sum]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.rename_monomial]
  refine MvPolynomial.isWeightedHomogeneous_monomial _ _ _ ?_
  rw [← hc (MvPolynomial.mem_support_iff.mp hs), Finsupp.weight_apply, Finsupp.weight_apply,
    Finsupp.sum_mapDomain_index (h := fun (i : Fin 3) (k : ℕ) => k • w814969 a i)
      (fun _ => zero_smul ℕ _) (fun _ _ _ => add_smul _ _ _)]
  refine Finsupp.sum_congr fun j _ => ?_
  fin_cases j <;> simp [w814969]

def w288981 (a w : ℕ) (H : (w387038 K)[X]) : Prop :=
  (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) ∧ ∀ i, w < a * i → H.coeff i = 0

private theorem w288981.w548430 {a w : ℕ} {H : (w387038 K)[X]} (hH : w288981 a w H)
    {i : ℕ} (hi : i ∈ H.support) : a * i ≤ w :=
  not_lt.mp fun h => mem_support_iff.mp hi (hH.2 i h)

theorem w000760 {a w : ℕ} {H : (w387038 K)[X]} (hH : w288981 a w H) :
    (w324745 H).IsWeightedHomogeneous (w814969 a) w := by
  rw [w324745, eval₂_eq_sum, sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  have hle := hH.w548430 hi
  convert (w278586 (a := a) (hH.1 i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (w814969 a) (1 : Fin 3)).pow i) using 1
  simp [w814969]
  have := Nat.mul_comm i a
  omega

theorem w508266 {a w : ℕ} {H : (w387038 K)[X]} (hH : w288981 a w H)
    (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (v545052 K (w324745 H)) =
      ξ (0, 0) ^ w * w640416 (w897473.w295700 H) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^
          a) := by
  rw [v545052, MvPolynomial.eval_rename, w324745, hom_eval₂, eval₂_eq_sum, sum_def,
      w640416, w897473.w295700,
    eval_map, eval₂_eq_sum, sum_def, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle := hH.w548430 hi
  have w167635 : (fun j : Fin 2 => ξ (0, 0) ^ (1 : Fin 2 → ℕ) j * ![1, ξ (2, 0) / ξ (0, 0)] j) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  have w890153 := w699805 (hH.1 i) (ξ (0, 0)) ![1, ξ (2, 0) / ξ (0, 0)]
  rw [w167635] at w890153
  have hcomp : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) =
      ![ξ (0, 0), ξ (2, 0)] := by
    funext j
    fin_cases j <;> rfl
  have hd := w338481 (H.coeff i) (ξ (2, 0) / ξ (0, 0))
  rw [w206176] at hd
  simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    MvPolynomial.eval_rename, MvPolynomial.eval_X, eval_mul, eval_pow, eval_C] at *
  rw [hcomp, w890153, hd]
  obtain ⟨m, rfl⟩ : ∃ m, w = m + a * i := ⟨w - a * i, by omega⟩
  rw [Nat.add_sub_cancel, div_pow, ← pow_mul, pow_add]
  have := pow_ne_zero (a * i) h0
  field_simp

theorem w288981.v367928 {a w : ℕ} {H : (w387038 K)[X]} (hH : w288981 a w H) :
    w288981 a (w - a) (derivative H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [coeff_derivative]
    have h1 := (hH.1 (i + 1)).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : K) + 1))
    rw [add_zero, show w - a * (i + 1) = w - a - a * i by rw [Nat.mul_succ]; omega] at h1
    simpa using h1
  · rw [coeff_derivative, hH.2 (i + 1) (by rw [Nat.mul_succ]; omega), zero_mul]

theorem w288981.w813908 {a w : ℕ} {H : (w387038 K)[X]} (hH : w288981 a w H) :
    w288981 a (w - 1) (w269440 1 H) := by
  refine ⟨fun i => ?_, fun i hi => ?_⟩
  · rw [w334730, show w - 1 - a * i = w - a * i - 1 by omega]
    exact (hH.1 i).pderiv
  · rw [w334730]
    rcases Nat.lt_or_ge w (a * i) with h | h
    · rw [hH.2 i h, map_zero]
    · have h0 : (H.coeff i).IsHomogeneous 0 := by simpa [show w - a * i = 0 by omega] using hH.1 i
      by_cases hc : H.coeff i = 0
      · rw [hc, map_zero]
      · rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (h0.totalDegree hc),
          MvPolynomial.pderiv_C]

private theorem w016574 (G H : (w387038 K)[X]) : w324745 (G + H) = w324745 G +
    w324745 H :=
  eval₂_add _ _

theorem w636325 (H : (w387038 K)[X]) :
    MvPolynomial.pderiv (1 : Fin 3) (w324745 H) = w324745 (derivative H) := by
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
    simp only [w324745, eval₂_monomial, derivative_monomial, Derivation.leibniz,
      Derivation.leibniz_pow, hr, MvPolynomial.pderiv_X_self, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, map_mul, map_natCast, smul_eq_mul, nsmul_eq_mul]
    ring

theorem w578474 (H : (w387038 K)[X]) :
    MvPolynomial.pderiv (2 : Fin 3) (w324745 H) = w324745 (w269440 1 H) := by
  have hinj : Function.Injective ![(0 : Fin 3), 2] := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp_all
  induction H using Polynomial.induction_on' with
  | add p q hp hq =>
    have w081924 : w269440 1 (p + q) = w269440 1 p + w269440 1 q := by
      ext1 n
      simp only [w334730, coeff_add, map_add]
    rw [w081924, w016574, w016574, map_add, hp, hq]
  | monomial n c =>
    have w295639 : w269440 1 (monomial n c) = monomial n (MvPolynomial.pderiv 1 c) := by
      ext1 m
      rw [w334730, coeff_monomial, coeff_monomial]
      split_ifs <;> simp
    have hr := MvPolynomial.pderiv_rename hinj (1 : Fin 2) c
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hr
    rw [w295639]
    simp only [w324745, eval₂_monomial, Derivation.leibniz, Derivation.leibniz_pow,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, hr, MvPolynomial.pderiv_X, smul_eq_mul]
    simp
    ring

theorem w973925 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (w324745 G) = w324745 (G.map (MvPolynomial.map f)) := by
  rw [w324745, w324745, hom_eval₂, eval₂_map, MvPolynomial.map_X]
  congr 1
  exact RingHom.ext fun c => by simp [MvPolynomial.map_rename]

theorem w403090 {p : ℕ} [Fact p.Prime] [CharP K p] {a e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (w814969 a) e) :
    MvPolynomial.X (0, 0) ^ p *
        (∑ j, v545052 K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + v545052 K C0) -
      v545052 K (MvPolynomial.pderiv 1 W) ^ p * w730362 p a - v545052 K (MvPolynomial.pderiv 2
          W) ^ p * w916587 p -
      MvPolynomial.X (0, 0) ^ p * v545052 K C0 = (e : w292256 K) * MvPolynomial.X (0, 1) *
          v545052 K W ^ p := by
  have w083233 (n : ℕ) : (n : w292256 K) ^ p = n := by rw [← frobenius_def, map_natCast]
  have hE := congrArg (v545052 K) hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, w814969, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, nsmul_eq_mul, map_add,
    map_mul, map_natCast, v545052, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, w083233] at hP
  simp only [map_pow, Fin.sum_univ_three, w730362, w916587, v545052]
  linear_combination MvPolynomial.X ((0 : Fin 3), (1 : Fin 2)) * hP

theorem w964777 (u v : K[X][X]) (t0 s0 : K) :
    w640416 (u - v) t0 s0 = w640416 u t0 s0 - w640416 v t0 s0 := by
  simp [w640416]

theorem w165609 (u v : K[X][X]) (t0 s0 : K) :
    w640416 (u * v) t0 s0 = w640416 u t0 s0 * w640416 v t0 s0 := by
  simp [w640416]

theorem w217427 (u : K[X][X]) (n : ℕ) (t0 s0 : K) : w640416 (u ^ n) t0 s0 = w640416 u t0 s0 ^
    n := by
  simp [w640416]

theorem w435152 (h : K[X]) (t0 s0 : K) : w640416 (C h) t0 s0 = h.eval t0 := by
  simp [w640416]

theorem w638059 {a e : ℕ} {F : MvPolynomial (Fin 3) K}
    (hF : F.IsWeightedHomogeneous (w814969 a) e) (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (v545052 K F) =
      ξ (0, 0) ^ e * w640416 (w087833 F) (ξ (2, 0) / ξ (0, 0)) (ξ (1, 0) / ξ (0, 0) ^
          a) := by
  have ha : ξ (0, 0) ^ a ≠ 0 := pow_ne_zero _ h0
  have w167635 : (ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) = fun i =>
      ξ (0, 0) ^ w814969 a i * ![1, ξ (1, 0) / ξ (0, 0) ^ a, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [w814969, mul_div_cancel₀ _ h0, mul_div_cancel₀ _ ha]
  rw [w305915, v545052, MvPolynomial.eval_rename, w167635, w699805 hF]

theorem w705807 {d : ℕ} {r : w387038 K} (hr : r.IsHomogeneous d)
    (ξ : Fin 3 × Fin 2 → K) (h0 : ξ (0, 0) ≠ 0) :
    MvPolynomial.eval ξ (v545052 K (MvPolynomial.rename ![(0 : Fin 3), 2] r)) =
      ξ (0, 0) ^ d * (w206176 r).eval (ξ (2, 0) / ξ (0, 0)) := by
  have w167635 : ((ξ ∘ fun j : Fin 3 => (j, (0 : Fin 2))) ∘ ![(0 : Fin 3), 2]) = fun i =>
      ξ (0, 0) ^ (1 : Fin 2 → ℕ) i * ![1, ξ (2, 0) / ξ (0, 0)] i := by
    funext j
    fin_cases j <;> simp [mul_div_cancel₀ _ h0]
  rw [v545052, MvPolynomial.eval_rename, MvPolynomial.eval_rename, w338481, w167635,
      w699805 hr]

end

end w403962.w897473
