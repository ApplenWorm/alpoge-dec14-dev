import P.M98518

noncomputable section
namespace w439130.D
open MvPolynomial

section Carry
variable (p : ℕ) [hp : Fact p.Prime]

def w183744 : MvPolynomial (Fin 2) ℤ :=
  aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0) (WittVector.wittAdd p 1)

theorem w610471 (σ : Type) : (p : MvPolynomial σ ℤ) ≠ 0 := by
  rw [← map_natCast (C : ℤ →+* MvPolynomial σ ℤ) p]
  exact (map_ne_zero_iff _ (C_injective σ ℤ)).mpr (by exact_mod_cast hp.out.ne_zero)

theorem w674487 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittAdd p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) + (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (1, 1) +
        (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p + (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p -
        ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 0)) ^ p := by
  have h := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, bind₁_C_right, rename_X,
    rename_C, map_natCast] at h
  have h0 : wittStructureInt p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) + X (1, 0) :=
    WittVector.wittAdd_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 + X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem w412942 :
    (p : MvPolynomial (Fin 2) ℤ) * w183744 p =
      (X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
        ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p := by
  have h := congrArg (aeval (fun v : Fin 2 × ℕ => if v.2 = 0 then (X v.1 : MvPolynomial (Fin 2) ℤ) else 0))
    (w674487 p)
  simpa [w183744] using h

theorem w506997 :
    WittVector.wittAdd p 1 = (X (0, 1) : MvPolynomial (Fin 2 × ℕ) ℤ) + X (1, 1) +
      rename (fun i : Fin 2 => (i, (0 : ℕ))) (w183744 p) := by
  apply mul_left_cancel₀ (w610471 p _)
  have h1 := congrArg (rename (fun i : Fin 2 => (i, (0 : ℕ)))) (w412942 p)
  simp only [map_mul, map_natCast, map_add, map_sub, map_pow, rename_X] at h1
  rw [w674487]
  linear_combination -h1

theorem w051029 :
    (p : MvPolynomial (Fin 2 × ℕ) ℤ) * WittVector.wittMul p 1 =
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * ((X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
        (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
        (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1)) := by
  have h := wittStructureInt_prop p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, bind₁_X_right, bind₁_C_right, rename_X,
    rename_C, map_natCast] at h
  have h0 : wittStructureInt p (X 0 * X 1 : MvPolynomial (Fin 2) ℤ) 0 = X (0, 0) * X (1, 0) :=
    WittVector.wittMul_zero (p := p)
  change (p : MvPolynomial (Fin 2 × ℕ) ℤ) * wittStructureInt p (X 0 * X 1) 1 = _
  rw [h0] at h
  linear_combination h

theorem w498966 :
    WittVector.wittMul p 1 = (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (1, 1) +
      (X (1, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) ^ p * X (0, 1) +
      (p : MvPolynomial (Fin 2 × ℕ) ℤ) * X (0, 1) * X (1, 1) :=
  mul_left_cancel₀ (w610471 p _) (w051029 p)

theorem w059716 {R : Type} [CommRing R] (x y : WittVector p R) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 +
      eval₂Hom (Int.castRingHom R) ![x.coeff 0, y.coeff 0] (w183744 p) := by
  rw [WittVector.add_coeff, w506997]
  have hf : (Function.uncurry ![x.coeff, y.coeff] ∘ fun i : Fin 2 => (i, (0 : ℕ))) = ![x.coeff 0, y.coeff 0] := by
    funext i; fin_cases i <;> rfl
  simp only [WittVector.peval, map_add, aeval_X, aeval_rename, hf]
  rfl

theorem v560718 {R : Type} [CommRing R] [CharP R p] (x y : WittVector p R) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 := by
  rw [WittVector.mul_coeff, w498966]
  simp [WittVector.peval, Function.uncurry]

end Carry

section Chain

theorem w621623 {σ R : Type} [CommRing R] (c : MvPolynomial (Fin 2) ℤ)
    (v : Fin 2 → MvPolynomial σ R) (j : σ) :
    pderiv j (eval₂Hom (Int.castRingHom _) v c) =
      eval₂Hom (Int.castRingHom _) v (pderiv 0 c) * pderiv j (v 0) +
        eval₂Hom (Int.castRingHom _) v (pderiv 1 c) * pderiv j (v 1) := by
  induction c using MvPolynomial.induction_on
  next n =>
    have h : eval₂Hom (Int.castRingHom (MvPolynomial σ R)) v (C n) = C (n : R) := by
      rw [coe_eval₂Hom, eval₂_C, eq_intCast, map_intCast]
    rw [h, pderiv_C]
    simp
  next f g hf hg =>
    simp only [map_add, hf, hg]
    ring
  next f i hf =>
    simp only [map_mul, coe_eval₂Hom, eval₂_X, Derivation.leibniz, smul_eq_mul] at hf ⊢
    rw [hf]
    fin_cases i <;> simp [pderiv_X, Pi.single_apply] <;> ring

theorem w629054 {A B : Type} [CommRing A] [CommRing B] (k : A →+* B)
    (c : MvPolynomial (Fin 2) ℤ) (g h : A) :
    k (eval₂Hom (Int.castRingHom A) ![g, h] c) = eval₂Hom (Int.castRingHom B) ![k g, k h] c := by
  induction c using MvPolynomial.induction_on
  next n => simp [coe_eval₂Hom, eval₂_C]
  next f g hf hg => simp only [map_add, hf, hg]
  next f i hf =>
    simp only [map_mul, hf]
    congr 1
    fin_cases i <;> simp [coe_eval₂Hom, eval₂_X]

theorem w099225 {σ R : Type} [CommRing R] {w : σ → ℕ} {c : MvPolynomial (Fin 2) ℤ}
    {n : ℕ} (hc : c.IsHomogeneous n) {g h : MvPolynomial σ R} {e : ℕ}
    (hg : g.IsWeightedHomogeneous w e) (hh : h.IsWeightedHomogeneous w e) :
    (eval₂Hom (Int.castRingHom _) ![g, h] c).IsWeightedHomogeneous w (n * e) := by
  rw [c.as_sum, map_sum]
  apply IsWeightedHomogeneous.sum
  intro d hd
  have w795580 : d 0 + d 1 = n := by
    have := hc (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using this
  rw [coe_eval₂Hom, eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]
  have hC : (Int.castRingHom (MvPolynomial σ R) (c.coeff d)).IsWeightedHomogeneous w 0 := by
    rw [eq_intCast, ← map_intCast (C : R →+* MvPolynomial σ R)]
    exact isWeightedHomogeneous_C w _
  have key := hC.mul ((hg.pow (d 0)).mul (hh.pow (d 1)))
  have hw : 0 + (d 0 • e + d 1 • e) = n * e := by
    rw [← w795580]
    simp only [smul_eq_mul, zero_add]
    ring
  rw [hw] at key
  exact key

end Chain

section w126602
variable (p : ℕ) [hp : Fact p.Prime]

theorem w306942 : (w183744 p).IsHomogeneous p := by
  have hR : ((X 0 : MvPolynomial (Fin 2) ℤ) ^ p + (X 1 : MvPolynomial (Fin 2) ℤ) ^ p -
      ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p).IsHomogeneous p := by
    have h1 := (isHomogeneous_X_pow (R := ℤ) (0 : Fin 2) p).add (isHomogeneous_X_pow (R := ℤ) (1 : Fin 2) p)
    have h2 : (((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ p).IsHomogeneous p := by
      simpa using ((isHomogeneous_X (R := ℤ) (0 : Fin 2)).add (isHomogeneous_X (R := ℤ) (1 : Fin 2))).pow p
    rw [← mem_homogeneousSubmodule] at h1 h2 ⊢
    exact Submodule.sub_mem _ h1 h2
  intro d hd
  apply hR
  rw [← w412942, ← map_natCast (C : ℤ →+* MvPolynomial (Fin 2) ℤ) p, coeff_C_mul]
  exact mul_ne_zero (by exact_mod_cast hp.out.ne_zero) hd

theorem w631374 :
    pderiv 0 (w183744 p) = (X 0 : MvPolynomial (Fin 2) ℤ) ^ (p - 1) - ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ (p - 1) := by
  apply mul_left_cancel₀ (w610471 p _)
  have h := congrArg (pderiv (0 : Fin 2)) (w412942 p)
  simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply, nsmul_eq_mul] at h
  linear_combination h

theorem w045935 :
    pderiv 1 (w183744 p) = (X 1 : MvPolynomial (Fin 2) ℤ) ^ (p - 1) - ((X 0 : MvPolynomial (Fin 2) ℤ) + X 1) ^ (p - 1) := by
  apply mul_left_cancel₀ (w610471 p _)
  have h := congrArg (pderiv (1 : Fin 2)) (w412942 p)
  simp [Derivation.leibniz_pow, pderiv_X, Pi.single_apply, nsmul_eq_mul] at h
  linear_combination h

end w126602

section Shape
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [Field K] [CharP K p] {a : ℕ}

theorem w880668 (c : MvPolynomial (Fin 2) ℤ) (g h : MvPolynomial (Fin 3) K) :
    w330585 K (eval₂Hom (Int.castRingHom _) ![g, h] c) = eval₂Hom (Int.castRingHom _) ![w330585 K g, w330585 K h] c :=
  w629054 (w330585 K).toRingHom c g h

def w534908 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (a e : ℕ)
    (f : MvPolynomial (Fin 3) (WittVector p K)) : Prop :=
  (MvPolynomial.map w933866 f).IsWeightedHomogeneous (w850106 a) e ∧
  ∃ C0 : MvPolynomial (Fin 3) K, C0.IsWeightedHomogeneous (w850106 a) (p * e) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) f).coeff 0 = w330585 K (MvPolynomial.map w933866 f) ∧
    (MvPolynomial.eval₂ (WittVector.map MvPolynomial.C) (w991243 p K) f).coeff 1 =
      ∑ j, w330585 K (MvPolynomial.pderiv j (MvPolynomial.map w933866 f) ^ p) * MvPolynomial.X (j, 1) + w330585 K C0 ∧
    ∀ j, MvPolynomial.pderiv j C0 = MvPolynomial.pderiv j (MvPolynomial.map w933866 f) ^ p * MvPolynomial.X j ^ (p - 1) -
      MvPolynomial.map w933866 f ^ (p - 1) * MvPolynomial.pderiv j (MvPolynomial.map w933866 f)

theorem w046399 (e : ℕ) : w534908 p K a e 0 := by
  refine ⟨by rw [map_zero]; exact isWeightedHomogeneous_zero _ _ _, 0, isWeightedHomogeneous_zero _ _ _,
    ?_, ?_, ?_⟩
  · simp
  · simp [hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

theorem w772150 (c : WittVector p K) : w534908 p K a 0 (C c) := by
  refine ⟨by rw [map_C]; exact isWeightedHomogeneous_C _ _, C (c.coeff 1),
    by rw [mul_zero]; exact isWeightedHomogeneous_C _ _, ?_, ?_, ?_⟩
  · simp only [eval₂_C, WittVector.map_coeff, map_C, w330585, rename_C]
    rfl
  · simp [w330585, hp.out.ne_zero]
  · intro j
    simp [hp.out.ne_zero]

theorem w987733 (i : Fin 3) : w534908 p K a (w850106 a i) (X i) := by
  refine ⟨by rw [map_X]; exact isWeightedHomogeneous_X _ _ _, 0, isWeightedHomogeneous_zero _ _ _, ?_, ?_, ?_⟩
  · simp [w991243, w330585]
  · fin_cases i <;> simp [w991243, w330585, pderiv_X, Pi.single_apply, Fin.sum_univ_three, hp.out.ne_zero]
  · intro j
    fin_cases i <;> fin_cases j <;> simp [pderiv_X, Pi.single_apply, hp.out.ne_zero]

theorem w534908.add {e : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : w534908 p K a e g)
    (hh : w534908 p K a e h) : w534908 p K a e (g + h) := by
  obtain ⟨hg0, C1, w821773, hg1, hg2, hg3⟩ := hg
  obtain ⟨w767044, w171972, w221389, w420040, w004599, w331345⟩ := hh
  refine ⟨by rw [map_add]; exact hg0.add w767044,
    C1 + w171972 + eval₂Hom (Int.castRingHom _) ![MvPolynomial.map w933866 g, MvPolynomial.map w933866 h]
      (w183744 p), ?_, ?_, ?_, ?_⟩
  · exact (w821773.add w221389).add (w099225 (w306942 p) hg0 w767044)
  · rw [eval₂_add, WittVector.add_coeff_zero, hg1, w420040, map_add, map_add]
  · rw [eval₂_add, w059716, hg1, w420040, hg2, w004599, map_add (MvPolynomial.map w933866), ← w880668]
    simp only [map_add, add_pow_char, add_mul, Finset.sum_add_distrib]
    ring
  · intro j
    rw [map_add (MvPolynomial.map w933866), map_add, map_add, hg3, w331345, w621623,
      w631374, w045935]
    simp only [map_sub, map_pow, map_add, coe_eval₂Hom, eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, add_pow_char]
    ring

theorem w534908.mul {e₁ e₂ : ℕ} {g h : MvPolynomial (Fin 3) (WittVector p K)} (hg : w534908 p K a e₁ g)
    (hh : w534908 p K a e₂ h) : w534908 p K a (e₁ + e₂) (g * h) := by
  obtain ⟨hg0, C1, w821773, hg1, hg2, hg3⟩ := hg
  obtain ⟨w767044, w171972, w221389, w420040, w004599, w331345⟩ := hh
  refine ⟨by rw [map_mul]; exact hg0.mul w767044,
    MvPolynomial.map w933866 g ^ p * w171972 + MvPolynomial.map w933866 h ^ p * C1, ?_, ?_, ?_, ?_⟩
  · have w456038 := (hg0.pow p).mul w221389
    have w475049 := (w767044.pow p).mul w821773
    have w247127 : p • e₁ + p * e₂ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    have w187560 : p • e₂ + p * e₁ = p * (e₁ + e₂) := by rw [smul_eq_mul]; ring
    rw [w247127] at w456038
    rw [w187560] at w475049
    exact w456038.add w475049
  · rw [eval₂_mul, WittVector.mul_coeff_zero, hg1, w420040, map_mul, map_mul]
  · rw [eval₂_mul, v560718, hg1, w420040, hg2, w004599]
    simp only [map_mul, map_add, map_pow, Derivation.leibniz, smul_eq_mul, add_pow_char, mul_pow,
      Fin.sum_univ_three]
    ring
  · intro j
    have hz : ∀ q : MvPolynomial (Fin 3) K, pderiv j (q ^ p) = 0 := fun q => by
      rw [Derivation.leibniz_pow]
      simp
    rw [map_mul (MvPolynomial.map w933866)]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, hz, hg3, w331345, mul_zero, add_zero]
    rw [add_pow_char]
    have w462571 : ∀ x : MvPolynomial (Fin 3) K, x ^ p = x ^ (p - 1) * x := fun x => by
      rw [← pow_succ, Nat.sub_add_cancel hp.out.one_le]
    simp only [w462571]
    ring

theorem w534908.pow {e : ℕ} {g : MvPolynomial (Fin 3) (WittVector p K)} (hg : w534908 p K a e g) (n : ℕ) :
    w534908 p K a (n * e) (g ^ n) := by
  induction n with
  | zero => simpa using w772150 (p := p) (K := K) (a := a) 1
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hg

theorem w402866 (m : Fin 3 →₀ ℕ) (c : WittVector p K) :
    w534908 p K a (Finsupp.weight (w850106 a) m) (monomial m c) := by
  have h : (monomial m c : MvPolynomial (Fin 3) (WittVector p K)) =
      C c * (X 0 ^ m 0 * X 1 ^ m 1 * X 2 ^ m 2) := by
    rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three]
  have hw : Finsupp.weight (w850106 a) m = 0 + (m 0 * w850106 a 0 + m 1 * w850106 a 1 + m 2 * w850106 a 2) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
    simp only [smul_eq_mul, zero_add]
  rw [h, hw]
  exact (w772150 c).mul ((((w987733 0).pow _).mul ((w987733 1).pow _)).mul ((w987733 2).pow _))

end Shape

theorem w117598 : w845492 := by
  intro p _ K _ _ a e f hf
  have key : w534908 p K a e f := by
    rw [f.as_sum]
    refine Finset.sum_induction _ (w534908 p K a e) (fun _ _ h1 h2 => h1.add h2) (w046399 e) ?_
    intro m hm
    have hm' := w402866 (a := a) m (f.coeff m)
    rwa [hf (mem_support_iff.mp hm)] at hm'
  obtain ⟨-, C0, h0, h1, h2, h3⟩ := key
  exact ⟨C0, h0, h1, h2, h3⟩

end w439130.D
