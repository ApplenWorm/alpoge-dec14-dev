import P.M32657
set_option autoImplicit false

namespace w675311.G.w360610
open MvPolynomial Set IntermediateField
variable {K R : Type} [Field K] [Field R] [Algebra K R] {O : ValuationSubring R} {t y a : R} {B : Subalgebra K R}
theorem v253188 {P : MvPolynomial (Fin 2) K} (n : P ≠ 0) (m : 0 ∉ P.vars) : ¬ X 0 ∣ P := fun ⟨Q, r⟩ => by
  obtain ⟨d, s⟩ := ne_zero_iff.1 (right_ne_zero_of_mul (r ▸ n))
  exact m ((mem_vars_iff_mem_support 0).2 ⟨Finsupp.single 0 1 + d, mem_support_iff.2 (by rwa [r, coeff_X_mul]), by simp⟩)
section
variable (o : ∀ c, algebraMap K R c ∈ O) (l : O.valuation t < 1) (h : ∀ P : Polynomial K, P ≠ 0 → O.valuation (Polynomial.aeval y P) = 1)
include o l h
theorem v791575 {P : MvPolynomial (Fin 2) K} (n : ¬ X 0 ∣ P) : O.valuation (aeval ![t, y] P) = 1 := by
  obtain ⟨p, q, rfl⟩ : ∃ (p : Polynomial K) (q : MvPolynomial (Fin 2) K), P = Polynomial.aeval (X 1) p + X 0 * q := by
    clear n
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨.C c, 0, by simp⟩
    | add _ _ u v =>
      obtain ⟨p, q, rfl⟩ := u
      obtain ⟨p', q', rfl⟩ := v
      exact ⟨p + p', q + q', by simp; ring⟩
    | mul_X P i u =>
      fin_cases i
      · exact ⟨0, P, by simp [mul_comm]⟩
      · obtain ⟨p, q, rfl⟩ := u
        exact ⟨p * .X, q * X 1, by simp; ring⟩
  have e := h p fun z => n (by simp [z])
  have m : aeval ![t, y] q ∈ O := eval₂_mem (fun _ _ => o _) (Fin.forall_fin_two.2 ⟨(O.valuation_le_one_iff _).1 l.le, (O.valuation_le_one_iff _).1 (by simpa using (h _ Polynomial.X_ne_zero).le)⟩)
  rw [map_add, ← Polynomial.aeval_algHom_apply, map_mul, aeval_X, aeval_X]
  exact (Valuation.map_add_eq_of_lt_left _ ((((map_mul _ _ _).trans_le (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 m))).trans_lt l).trans_eq e.symm)).trans e
theorem v777704 (t0 : t ≠ 0) : AlgebraicIndependent K ![t, y] := algebraicIndependent_iff.2 fun P z => by_contra fun n => by
  obtain ⟨k, Q, q, rfl⟩ := WfDvdMonoid.max_power_factor' n (X_prime (i := 0)).not_isUnit
  have := v791575 o l h q
  rw [map_mul, map_pow, aeval_X] at z
  rw [(mul_eq_zero.1 z).resolve_left (pow_ne_zero _ t0), map_zero] at this
  exact zero_ne_one this
end
variable (d : ∀ a ∈ B, a ∈ O ∧ (O.valuation a = 1 → a⁻¹ ∈ B))
include d
section
variable (m : y ∈ O) (n : ¬ ∃ P : Polynomial B, P.Monic ∧ O.valuation (Polynomial.aeval y P) < 1)
include m n
theorem w022064 {E : Type} [Field E] [Algebra E R] (e : ∀ c, algebraMap E R c ∈ B) (P : Polynomial E) (p : P ≠ 0) : O.valuation (Polynomial.aeval y P) = 1 := by
  have s : Polynomial.aeval y P ∈ O := by
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem fun i _ => by rw [Algebra.smul_def]; exact mul_mem (d _ (e _)).1 (pow_mem m i)
  obtain ⟨f, hf⟩ : ∃ f : E →+* B, (algebraMap B R).comp f = algebraMap E R := ⟨(algebraMap E R).codRestrict B e, rfl⟩
  refine ((O.valuation_le_one_iff _).2 s).eq_of_not_lt fun l => n ⟨_, (Polynomial.monic_mul_leadingCoeff_inv p).map f, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, hf, ← Polynomial.aeval_def]
  rw [map_mul, map_mul, Polynomial.aeval_C]
  exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (d _ (e _)).1)).trans_lt l
theorem v784864 (l : O.valuation t < 1) (t0 : t ≠ 0) (w627172 : Algebra.trdeg K R = 2) {b : R} (w841755 : b ∈ B) : ∃ P : Polynomial K, P ≠ 0 ∧ O.valuation (Polynomial.aeval b P) < 1 := by_contra fun u => by
  have a (P : Polynomial K) : Polynomial.aeval b P ∈ B := Algebra.adjoin_le (singleton_subset_iff.2 w841755) (Polynomial.aeval_mem_adjoin_singleton K b)
  have v (P : Polynomial K) (p : P ≠ 0) : O.valuation (Polynomial.aeval b P) = 1 := ((O.valuation_le_one_iff _).2 (d _ (a P)).1).eq_of_not_lt fun l => u ⟨P, p, l⟩
  have e (c : adjoin K {b}) : algebraMap _ R c ∈ B := by
    obtain ⟨r, s, q⟩ := (mem_adjoin_simple_iff K c.1).1 c.2
    refine mem_of_eq_of_mem q ?_
    by_cases z : s = 0
    · simp [z]
    · exact div_eq_mul_inv (G := R) _ _ ▸ mul_mem (a r) ((d _ (a s)).2 (v s z))
  have tr : Transcendental K (AdjoinSimple.gen K b) := (transcendental_algebraMap_iff (A := R) Subtype.val_injective).1 (transcendental_iff.2 fun P z => by_contra fun p => by
    have := v P p
    rw [show Polynomial.aeval b P = 0 from z, map_zero] at this
    exact zero_ne_one this)
  have := (((algebraicIndependent_unique_type_iff (x := fun _ : Unit => AdjoinSimple.gen K b)).2 tr).sumElim_comp (v777704 (fun c => (d _ (e c)).1) l (w022064 d m n e) t0)).cardinalMk_le_trdeg
  rw [w627172, Cardinal.mk_fintype] at this
  exact absurd (Nat.cast_le.1 (this.trans_eq Nat.cast_two.symm)) (by simp)
end
theorem small (f : ∀ z, ∃ a ∈ B, ∃ b ∈ B, a / b = z) : (∀ z, z ∈ B) ∨ ∃ t ∈ B, t ≠ 0 ∧ O.valuation t < 1 := or_iff_not_imp_right.2 fun n z => by
  obtain ⟨a, p, b, q, rfl⟩ := f z
  by_cases h : b = 0
  · simp [h]
  · exact div_eq_mul_inv (G := R) _ _ ▸ mul_mem p ((d _ q).2 (((O.valuation_le_one_iff _).2 (d _ q).1).eq_of_not_lt fun l => n ⟨b, q, h, l⟩))
variable (nm : ∀ a : R, (∀ O' : ValuationSubring R, (B : Set R) ⊆ O' → a ∈ O') → a ∈ B) (w845128 : a ∈ O)
include nm w845128
theorem w574403 (k : ℕ) : ∀ p : Polynomial R, (∀ i, p.coeff i ∈ B) → p.eval a ∈ B → O.valuation (p.eval a) < 1 → O.valuation (p.coeff k) = 1 → a ∈ B := by
  have s (p : Polynomial R) (c : ∀ i, p.coeff i ∈ B) (e : p.eval a ∈ B) (l : O.valuation (p.eval a) < 1) :
      a ∈ B ∨ p.divX.eval a ∈ B ∧ O.valuation (p.divX.eval a) < 1 ∧ O.valuation (p.coeff 0) < 1 := or_iff_not_imp_left.2 fun n => by
    have q : a * p.divX.eval a = p.eval a - p.coeff 0 := eq_sub_of_add_eq (by simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C] using congrArg (Polynomial.eval a) p.X_mul_divX_add)
    have m : a * p.divX.eval a ∈ B := q ▸ sub_mem e (c 0)
    have a0 : a ≠ 0 := fun z => n (z ▸ zero_mem B)
    have r : p.divX.eval a ∈ B := nm _ fun O' s => (O'.mem_or_inv_mem a).elim (fun u => Polynomial.eval_eq_sum_range (p := p.divX) a ▸ sum_mem fun i _ => mul_mem (s (Polynomial.coeff_divX (p := p) ▸ c (i + 1))) (pow_mem u i))
      fun u => inv_mul_cancel_left₀ a0 (p.divX.eval a) ▸ mul_mem u (s m)
    have v := ((O.valuation_le_one_iff _).2 (d _ r).1).lt_of_ne fun u => n (by
      have := mul_mem m ((d _ r).2 u)
      rwa [mul_inv_cancel_right₀ fun z => by simp [z] at u] at this)
    refine ⟨r, v, ?_⟩
    rw [← sub_sub_cancel (p.eval a) (p.coeff 0), ← q]
    exact Valuation.map_sub_lt _ l (((map_mul _ _ _).trans_le (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 w845128))).trans_lt v)
  induction k with
  | zero => exact fun p c e l u => (s p c e l).resolve_right fun h => h.2.2.ne u
  | succ k ih => exact fun p c e l u => (s p c e l).elim id fun h => ih p.divX (fun i => Polynomial.coeff_divX (p := p) ▸ c (i + 1)) h.1 h.2.1 ((congrArg _ Polynomial.coeff_divX).trans u)
theorem all (l : O.valuation t < 1) (h : ∀ P : Polynomial K, P ≠ 0 → O.valuation (Polynomial.aeval y P) = 1) (b : IsTranscendenceBasis K ![t, y]) (mt : t ∈ B) (my : y ∈ B) : a ∈ B := by
  obtain ⟨Q, q0, q⟩ := b.isAlgebraic.isAlgebraic a
  obtain ⟨n, S, s, e⟩ := WfDvdMonoid.max_power_factor' ((Polynomial.map_ne_zero_iff (f := b.1.aevalEquiv.symm.toRingEquiv.toRingHom) (AlgEquiv.injective _)).2 q0)
    (Polynomial.isUnit_C.not.2 (X_prime (i := 0)).not_isUnit)
  obtain ⟨k, u⟩ := not_forall.1 ((Polynomial.C_dvd_iff_dvd_coeff _ _).not.1 s)
  have z := congrArg (Polynomial.eval₂ (aeval ![t, y] : _ →ₐ[K] R).toRingHom a) e
  rw [Polynomial.eval₂_map, show RingHom.comp _ _ = algebraMap _ R from RingHom.ext fun c => (b.1.algebraMap_aevalEquiv _).symm.trans (congrArg _ (AlgEquiv.apply_symm_apply _ c)), ← Polynomial.aeval_def, q,
    Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_C, ← Polynomial.eval_map] at z
  have z := (mul_eq_zero.1 z.symm).resolve_left (pow_ne_zero _ (by simpa using b.1.ne_zero 0))
  refine w574403 d nm w845128 k _ (fun i => ?_) (z ▸ zero_mem B) (by rw [z, map_zero]; exact zero_lt_one) ((congrArg _ (Polynomial.coeff_map _ k)).trans (v791575 (fun c => (d _ (B.algebraMap_mem c)).1) l h u))
  rw [Polynomial.coeff_map]
  exact eval₂_mem (fun _ _ => B.algebraMap_mem _) (Fin.forall_fin_two.2 ⟨mt, my⟩)
omit d nm w845128
variable {N : ℕ} {x : Fin N → R} (g : adjoin K {w | ∃ i j, w = x i / x j} = ⊤)
include g
theorem v099498 {l : Fin N} (n : x l ≠ 0) (m : ∀ j, x j / x l ∈ B) (z : R) : ∃ a ∈ B, ∃ b ∈ B, a / b = z := by
  have := adjoin_le_subfield K _ (K := Subfield.closure (B.toSubring : Set R)) (range_subset_iff.2 fun c => Subfield.subset_closure (B.algebraMap_mem c)) (by
    rintro _ ⟨i, j, rfl⟩
    rw [← div_div_div_cancel_right₀ n]
    exact div_mem (Subfield.subset_closure (m i)) (Subfield.subset_closure (m j))) (g.ge (mem_top (x := z)))
  rwa [Subfield.mem_closure_iff, Subring.closure_eq] at this
theorem v704198 : (⊤ : IntermediateField K R).FG := g ▸ fg_adjoin_of_finite ((finite_range fun p : Fin N × Fin N => x p.1 / x p.2).subset fun _ ⟨i, j, e⟩ => ⟨(i, j), e.symm⟩)
theorem v164908 (h : Transcendental K a) : x ≠ 0 := fun z => by
  obtain ⟨c, rfl⟩ := mem_bot.1 ((g.ge.trans (adjoin_le_iff.2 fun _ ⟨i, j, e⟩ => by simp [e, z])) (mem_top (x := a)))
  exact h (isAlgebraic_algebraMap c)
omit g in
theorem w348245 (f : ∀ z, ∃ a ∈ B, ∃ b ∈ B, a / b = z) : IsFractionRing B R := .of_field B R fun z => by
  obtain ⟨a, p, b, q, e⟩ := f z
  exact ⟨⟨a, p⟩, ⟨b, q⟩, e.symm⟩
omit g in
theorem v537254 [CharZero K] (w102785 : w803620.w866873) (fg : (⊤ : IntermediateField K R).FG) {z : Fin 2 → R} (tb : IsTranscendenceBasis K z) {A : Subalgebra K R} (d : ∀ a ∈ B, a ∈ O ∧ (O.valuation a = 1 → a⁻¹ ∈ B))
    (d' : ∀ a ∈ A, a ∈ O ∧ (O.valuation a = 1 → a⁻¹ ∈ A)) (f : ∀ z, ∃ a ∈ B, ∃ b ∈ B, a / b = z) (f' : ∀ z, ∃ a ∈ A, ∃ b ∈ A, a / b = z)
    (nm : ∀ a : R, (∀ O' : ValuationSubring R, (A : Set R) ⊆ O' → a ∈ O') → a ∈ A) (m : y ∈ A) (n : ¬ ∃ P : Polynomial B, P.Monic ∧ O.valuation (Polynomial.aeval y P) < 1) :
    (∃ w : Fin 2 → R, w803620.w220459 K O w 0 ∧ w803620.w369767 O (w 0) ∧ ∀ s, w s ∈ A) ∧ ∀ b ∈ B, b ∈ O ∧ ∃ P : Polynomial K, P ≠ 0 ∧ O.valuation (Polynomial.aeval b P) < 1 := by
  have o (c : K) : algebraMap K R c ∈ O := (d _ (B.algebraMap_mem c)).1
  obtain ⟨t₀, -, t0, w344057⟩ := (small d f).resolve_left fun a => by
    obtain ⟨c, rfl⟩ : ∃ c : B, algebraMap B R c = y := ⟨⟨y, a y⟩, rfl⟩
    refine n ⟨_, Polynomial.monic_X_sub_C c, ?_⟩
    rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_self, map_zero]
    exact zero_lt_one
  obtain ⟨t, mt, t1, tl'⟩ := (small d' f').resolve_left fun a => by
    have := (O.valuation_le_one_iff _).2 (d' _ (a t₀⁻¹)).1
    rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff _).2 t0)] at this
    exact w344057.not_ge this
  have ry := w022064 (E := K) d (d' y m).1 n B.algebraMap_mem
  have b := (v777704 o tl' ry t1).isTranscendenceBasis_of_trdeg_le_of_finite tb.cardinalMk_eq_trdeg.ge
  have w269440 : w803620.w220459 K O ![t, y] 0 := ⟨b, tl', fun P p0 q => v791575 o tl' ry (v253188 p0 q)⟩
  obtain ⟨-, -, ⟨π, u⟩, p, -⟩ := w102785 K R fg (Fin 2) O _ 0 w269440
  have w627172 : Algebra.trdeg K R = 2 := tb.cardinalMk_eq_trdeg.symm.trans (by simp)
  have al (c : R) (w871141 : c ∈ O) : c ∈ A := all d' nm w871141 tl' ry b mt m
  obtain ⟨w, p1, p2⟩ : ∃ w : Fin 2 → R, w803620.w220459 K O w 0 ∧ w803620.w369767 O (w 0) := ⟨Function.update ![t, y] 0 π, p π u, by rwa [Function.update_self]⟩
  exact ⟨⟨w, p1, p2, fun s => al _ ((w102785 K R fg (Fin 2) O w 0 p1).2.1 s)⟩, fun c w871141 => ⟨(d c w871141).1, v784864 d (d' y m).1 n w344057 t0 w627172 w871141⟩⟩
end w675311.G.w360610
