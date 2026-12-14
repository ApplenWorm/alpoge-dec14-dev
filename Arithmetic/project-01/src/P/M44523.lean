import Mathlib
set_option autoImplicit false

namespace w740347.w196953.w101421
open Polynomial Set Cardinal

section
variable {E L σ ι : Type} [Field E] [CharZero E] [Field L] [CharZero L]

theorem w833574 (ψ : E →+* L) (δ : E →+ L) (hl : ∀ a b, δ (a * b) = ψ a * δ b + ψ b * δ a) (s : Set E) (hs : ∀ a ∈ s, δ a = 0)
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ s) E) (a : E) : δ a = 0 := by
  have h1 : δ 1 = 0 := by simpa using hl 1 1
  have hK : ∀ x ∈ IntermediateField.adjoin ℚ s, δ x = 0 := fun x hx => by
    induction hx using IntermediateField.adjoin_induction with
    | mem x hx => exact hs x hx
    | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_rat_smul, h1, smul_zero]
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | mul x y _ _ hx hy => rw [hl, hx, hy]; simp
    | inv x _ hx =>
      by_cases x0 : x = 0
      · simp [x0]
      · have := hl x x⁻¹
        rw [mul_inv_cancel₀ x0, h1, hx] at this
        simpa [x0] using this
  have hP : ∀ P : (IntermediateField.adjoin ℚ s)[X], δ (aeval a P) = ψ (aeval a P.derivative) * δ a := fun P => by
    induction P using Polynomial.induction_on with
    | C c => simpa using hK c c.2
    | add P Q hP hQ => simp only [map_add, hP, hQ, add_mul]
    | monomial n c ih =>
      rw [pow_succ, ← mul_assoc, map_mul, hl, ih, derivative_mul (f := C c * X ^ n)]
      simp only [aeval_X, derivative_X, mul_one, map_add, map_mul]
      ring
  have h2 := hP (minpoly _ a)
  have h3 := (Algebra.IsSeparable.isSeparable (IntermediateField.adjoin ℚ s) a).aeval_derivative_ne_zero (minpoly.aeval _ a)
  rw [minpoly.aeval, map_zero] at h2
  simpa [h3] using h2

variable [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι]

theorem w061043 {D : σ → Derivation ℚ L L} {y u : σ → L} (dual : ∀ a b, D a (y b) = if a = b then 1 else 0)
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (range u)) L) : (Matrix.of fun a b => D a (u b)).det ≠ 0 := fun h0 => by
  obtain ⟨c, hc, h⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hc (funext fun b => ?_)
  have := w833574 (RingHom.id L) (AddMonoidHom.mk' (fun g => ∑ a, c a * D a g) fun x y => by simp [mul_add, Finset.sum_add_distrib])
    (fun x y => by
      simp only [AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring) _
    (by rintro _ ⟨b, rfl⟩; exact congrFun h b) alg (y b)
  simpa [dual] using this

theorem v113546 (ψ : E →+* L) {D' : σ → Derivation ℚ E E} {u : σ → E} (dual : ∀ a b, D' a (u b) = if a = b then 1 else 0)
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (range u)) E) (d : Derivation ℚ L L) (g : E) :
    d (ψ g) = ∑ c, d (ψ (u c)) * ψ (D' c g) := by
  refine sub_eq_zero.1 (w833574 ψ (AddMonoidHom.mk' (fun g => d (ψ g) - ∑ c, d (ψ (u c)) * ψ (D' c g)) fun x y => ?_) (fun x y => ?_) _ ?_ alg g)
  · simp only [map_add, mul_add, Finset.sum_add_distrib]; ring
  · simp only [AddMonoidHom.mk'_apply, Derivation.leibniz, smul_eq_mul, map_mul, map_add, mul_sub, Finset.mul_sum]
    rw [sub_add_sub_comm, ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun a _ => by ring
  · rintro _ ⟨b, rfl⟩
    simp [dual, apply_ite ψ]

theorem w831632 (ψ : E →+* L) {D' : σ → Derivation ℚ E E} {u : σ → E} (dual : ∀ a b, D' a (u b) = if a = b then 1 else 0)
    (alg : Algebra.IsAlgebraic (IntermediateField.adjoin ℚ (range u)) E) (D : ι → Derivation ℚ L L) (e : ι ≃ σ) (h : σ → E) :
    (Matrix.of fun a b => D a (ψ (h (e b)))).det =
      (Matrix.of fun a b => D a (ψ (u (e b)))).det * ψ (Matrix.of fun a b => D' a (h b)).det := by
  rw [← Matrix.det_submatrix_equiv_self e (Matrix.of fun a b => D' a (h b)), RingHom.map_det, ← Matrix.det_mul]
  congr 1
  ext a b
  rw [Matrix.of_apply, v113546 ψ dual alg, Matrix.mul_apply, ← e.sum_comp]
  rfl

theorem w599363 (fg : (⊤ : IntermediateField ℚ L).FG) (K : IntermediateField ℚ L) (alg : Algebra.IsAlgebraic K L) : FiniteDimensional K L := by
  obtain ⟨S, hS⟩ := fg
  have h : IntermediateField.adjoin K (S : Set L) = ⊤ := IntermediateField.adjoin_eq_top_of_adjoin_eq_top ℚ hS
  have : FiniteDimensional K (IntermediateField.adjoin K (S : Set L)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  rw [h] at this
  exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
end

variable {k L τ ι : Type} [Field k] [Field L] [Algebra k L] {O : ValuationSubring L} {t : L} {w : τ → L}

theorem v236714 {A : Type} [CommRing A] [IsDomain A] [Algebra A L] (hA : ∀ a ≠ 0, O.valuation (algebraMap A L a) = 1) (ht : O.valuation t < 1)
    (Q : A[X]) (hQ : Q ≠ 0) : ∃ (m : ℕ) (Q' : A[X]), aeval t Q = t ^ m * aeval t Q' ∧ O.valuation (aeval t Q') = 1 := by
  obtain ⟨Q', e, n⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd Q hQ 0
  rw [C_0, sub_zero] at e n
  refine ⟨rootMultiplicity 0 Q, Q', by conv_lhs => rw [e, map_mul, map_pow, aeval_X], ?_⟩
  have h1 : ∀ R : A[X], O.valuation (aeval t R) ≤ 1 := fun R => by
    rw [aeval_eq_sum_range]
    refine O.valuation.map_sum_le fun i _ => ?_
    rw [Algebra.smul_def, map_mul, map_pow]
    refine mul_le_one' ?_ (pow_le_one' ht.le _)
    by_cases z : R.coeff i = 0
    · simp [z]
    · exact (hA _ z).le
  have h2 := hA _ (mt X_dvd_iff.2 n)
  rw [← X_mul_divX_add Q', map_add, map_mul, aeval_X, aeval_C, Valuation.map_add_eq_of_lt_right, h2]
  rw [h2, map_mul]
  exact (mul_le_of_le_one_right' (h1 _)).trans_lt ht

theorem trans {A : Type} [CommRing A] [IsDomain A] [Algebra A L] (hA : ∀ a ≠ 0, O.valuation (algebraMap A L a) = 1) (t0 : t ≠ 0)
    (ht : O.valuation t < 1) : Transcendental A t := fun ⟨Q, hQ, h⟩ => by
  obtain ⟨m, Q', e, v⟩ := v236714 hA ht Q hQ
  rw [(mul_eq_zero.1 (e.symm.trans h)).resolve_left (pow_ne_zero _ t0), map_zero] at v
  exact zero_ne_one v

theorem w109866 (hw : ∀ P : MvPolynomial τ k, P ≠ 0 → O.valuation (MvPolynomial.aeval w P) = 1) (a : Algebra.adjoin k (range w)) (h : a ≠ 0) :
    O.valuation (algebraMap _ L a) = 1 := by
  obtain ⟨a, m⟩ := a
  obtain ⟨P, rfl⟩ : ∃ P : MvPolynomial τ k, MvPolynomial.aeval w P = a := by
    rw [Algebra.adjoin_range_eq_range_aeval] at m; exact m
  exact hw P fun z => h (by subst z; exact Subtype.ext (map_zero _))

theorem v777704 (t0 : t ≠ 0) (ht : O.valuation t < 1) (hw : ∀ P : MvPolynomial τ k, P ≠ 0 → O.valuation (MvPolynomial.aeval w P) = 1) :
    AlgebraicIndependent k fun o : Option τ => o.elim t w :=
  AlgebraicIndependent.option_iff.2 ⟨algebraicIndependent_iff.2 fun P h => by
    by_contra z
    have := hw P z
    rw [h, map_zero] at this
    exact zero_ne_one this, trans (w109866 hw) t0 ht⟩

theorem w903373 (D : ι → Derivation k L L) (N : Submodule O (ι → L)) (t0 : t ≠ 0) (ht : O.valuation t < 1) (hk : ∀ c, algebraMap k L c ∈ O)
    (hw : ∀ P : MvPolynomial τ k, P ≠ 0 → O.valuation (MvPolynomial.aeval w P) = 1)
    (hN : ∀ s ∈ range w ∪ {t}, (fun i => D i s / s) ∈ N) (a : L) (ha : a ∈ IntermediateField.adjoin k (range w ∪ {t})) :
    (fun i => D i a / a) ∈ N := by
  have w942729 : ∀ x ∈ O, ∀ v ∈ N, x • v ∈ N := fun x h v m => N.smul_mem ⟨x, h⟩ m
  have h1 : ∀ x ∈ Algebra.adjoin k (range w ∪ {t}), x ∈ O ∧ (fun i => D i x) ∈ N := fun x hx => by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      have w726451 : x ∈ O := by
        rcases hx with ⟨j, rfl⟩ | rfl
        · exact (O.valuation_le_one_iff _).1 (by simpa using (hw (.X j) (MvPolynomial.X_ne_zero j)).le)
        · exact (O.valuation_le_one_iff _).1 ht.le
      refine ⟨w726451, ?_⟩
      convert w942729 x w726451 _ (hN x hx) using 1
      funext i
      by_cases z : x = 0
      · simp [z]
      · simp only [Pi.smul_apply, smul_eq_mul]; field_simp
    | algebraMap c => exact ⟨hk c, by simp only [Derivation.map_algebraMap]; exact N.zero_mem⟩
    | add x y _ _ hx hy => exact ⟨add_mem hx.1 hy.1, by simp only [map_add]; exact N.add_mem hx.2 hy.2⟩
    | mul x y _ _ hx hy =>
      exact ⟨mul_mem hx.1 hy.1, by simp only [Derivation.leibniz]; exact N.add_mem (w942729 x hx.1 _ hy.2) (w942729 y hy.1 _ hx.2)⟩
  have e : ∀ x, x ∈ Algebra.adjoin k (range w ∪ {t}) ↔ ∃ Q : (Algebra.adjoin k (range w))[X], aeval t Q = x := fun x => by
    rw [Algebra.adjoin_union_eq_adjoin_adjoin, Subalgebra.mem_restrictScalars, Algebra.adjoin_singleton_eq_range_aeval]
    rfl
  have h2 : ∀ x ∈ Algebra.adjoin k (range w ∪ {t}), x ≠ 0 → (fun i => D i x / x) ∈ N := fun x hx x0 => by
    obtain ⟨Q, rfl⟩ := (e x).1 hx
    obtain ⟨m, Q', q, v⟩ := v236714 (w109866 hw) ht Q fun z => x0 (by rw [z, map_zero])
    have h3 := (h1 _ ((e _).2 ⟨Q', rfl⟩)).2
    rw [q]
    generalize aeval t Q' = x' at v h3
    have w336534 : x' ≠ 0 := fun z => by simp [z] at v
    convert N.add_mem (nsmul_mem (hN t (Or.inr rfl)) m) (w942729 x'⁻¹ ((O.valuation_le_one_iff _).1 (by simp [v])) _ h3) using 1
    funext i
    simp only [Derivation.leibniz, Derivation.leibniz_pow, Pi.add_apply, Pi.smul_apply, smul_eq_mul, nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    rcases m with _ | m
    · simp [div_eq_inv_mul]
    · simp only [Nat.add_sub_cancel, pow_succ]; field_simp; ring
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 ha
  by_cases z : r / s = 0
  · simp only [z, div_zero]; exact N.zero_mem
  obtain ⟨w575353, s0⟩ := div_ne_zero_iff.1 z
  convert N.sub_mem (h2 r hr w575353) (h2 s hs s0) using 1
  funext i
  simp only [Derivation.leibniz_div, smul_eq_mul, Pi.sub_apply]
  field_simp

theorem v743440 [Fintype ι] [DecidableEq ι] (D : ι → Derivation k L L) (u x : ι → L) (x0 : ∀ b, x b ≠ 0)
    (h : ∀ b, (fun a => D a (x b) / x b) ∈ Submodule.span O (range fun b a => D a (u b) / u b)) :
    O.valuation (Matrix.of fun a b => D a (x b)).det ≤ (∏ b, O.valuation (x b)) * O.valuation (Matrix.of fun a b => D a (u b) / u b).det := by
  choose c hc using fun b => (Submodule.mem_span_range_iff_exists_fun O).1 (h b)
  have e : (Matrix.of fun a b => D a (x b)) = Matrix.of fun a b => x b *
      ((Matrix.of fun a b => D a (u b) / u b) * O.subtype.mapMatrix (Matrix.of fun j b => c b j)) a b := by
    ext a b
    have h1 := congrFun (hc b) a
    have h2 := x0 b
    simp only [Finset.sum_apply, Pi.smul_apply] at h1
    have h3 : ∑ j, D a (u j) / u j * (c b j : L) = D a (x b) / x b := (Finset.sum_congr rfl fun j _ => mul_comm _ _).trans h1
    change D a (x b) = x b * ∑ j, D a (u j) / u j * (c b j : L)
    rw [h3]; field_simp
  rw [e, Matrix.det_mul_row, Matrix.det_mul, ← RingHom.map_det, map_mul, map_mul, map_prod]
  exact mul_le_mul_right (mul_le_of_le_one_right' (O.valuation_le_one _)) _

variable {E : Type} [Field E] [Algebra E L] [Algebra.IsAlgebraic E L]

theorem small (t0 : t ≠ 0) (ht : O.valuation t < 1) : ∃ a : E, a ≠ 0 ∧ O.valuation (algebraMap E L a) < 1 := by
  by_contra! H
  refine trans (A := E) (fun a a0 => le_antisymm ?_ (H a a0)) t0 ht (Algebra.IsAlgebraic.isAlgebraic t)
  have := H a⁻¹ (inv_ne_zero a0)
  rw [map_inv₀, map_inv₀] at this
  exact (one_le_inv₀ (zero_lt_one.trans_le (H a a0))).1 this

theorem v163401 [Algebra k E] [IsScalarTower k E L] {τ' : Type} (hc : #τ' ≤ #τ) (hk : ∀ c, algebraMap k L c ∈ O)
    (hw : ∀ P : MvPolynomial τ k, P ≠ 0 → O.valuation (MvPolynomial.aeval w P) = 1) :
    ∃ w' : τ' → E, ∀ P : MvPolynomial τ' k, P ≠ 0 → O.valuation (algebraMap E L (MvPolynomial.aeval w' P)) = 1 := by
  let : Algebra k O := ((algebraMap k L).codRestrict O hk).toAlgebra
  have : IsScalarTower k O L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let ρ : O →ₐ[k] IsLocalRing.ResidueField O := IsScalarTower.toAlgHom k O _
  let j : O →ₐ[k] L := IsScalarTower.toAlgHom k O L
  have key : ∀ {α : Type} (f : α → O) (P : MvPolynomial α k), MvPolynomial.aeval (fun i => ρ (f i)) P ≠ 0 ↔
      O.valuation (MvPolynomial.aeval (fun i => j (f i)) P) = 1 := fun f P => by
    rw [← MvPolynomial.comp_aeval_apply, ← MvPolynomial.comp_aeval_apply]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).trans (O.valuation_eq_one_iff _)
  let T : Set (IsLocalRing.ResidueField O) := ρ '' {x | ∃ a : E, algebraMap E L a = j x}
  have : Algebra.IsAlgebraic (Algebra.adjoin k T) (IsLocalRing.ResidueField O) := ⟨fun x => by
    obtain ⟨x, rfl⟩ : ∃ y, ρ y = x := IsLocalRing.residue_surjective x
    obtain ⟨P, P0, hP⟩ := Algebra.IsAlgebraic.isAlgebraic (R := E) (j x)
    obtain ⟨m, hm, w382937⟩ := P.support.exists_max_image (fun i => O.valuation (algebraMap E L (P.coeff i))) (support_nonempty.2 P0)
    have m0 := mem_support_iff.1 hm
    have hO : ∀ i, algebraMap E L (P.coeff i / P.coeff m) ∈ O := fun i => by
      by_cases z : P.coeff i = 0
      · simp [z]
      · rw [← O.valuation_le_one_iff, map_div₀, map_div₀]
        exact div_le_one_of_le₀ (w382937 i (mem_support_iff.2 z)) zero_le
    let c : ℕ → O := fun i => ⟨_, hO i⟩
    refine ⟨∑ i ∈ P.support, monomial i ⟨ρ (c i), Algebra.subset_adjoin ⟨_, ⟨_, rfl⟩, rfl⟩⟩, fun z => ?_, ?_⟩
    · have h1 := congrArg (fun Q => (coeff Q m).1) z
      have h2 : c m = 1 := Subtype.ext (by simp [c, m0])
      simp [coeff_monomial, hm, h2] at h1
    · have h1 : ∑ i ∈ P.support, c i * x ^ i = 0 := by
        apply Subtype.val_injective
        change j _ = 0
        rw [aeval_def, eval₂_eq_sum, Polynomial.sum] at hP
        rw [map_sum, ← zero_div (algebraMap E L (P.coeff m)), ← hP, Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, map_pow, mul_div_right_comm, ← map_div₀]
        rfl
      have h2 := congrArg ρ h1
      simp only [map_sum, map_mul, map_pow, map_zero] at h2
      simp only [map_sum, aeval_monomial]
      exact h2⟩
  obtain ⟨B, hB, tb⟩ := exists_isTranscendenceBasis_subset (R := k) T
  have w090870 : ∀ i, w i ∈ O := fun i => (O.valuation_le_one_iff _).1 (by simpa using (hw (.X i) (MvPolynomial.X_ne_zero i)).le)
  have w674330 : AlgebraicIndependent k fun i => ρ ⟨w i, w090870 i⟩ := algebraicIndependent_iff.2 fun P h => by
    by_contra z
    exact (key (fun i => ⟨w i, w090870 i⟩) P).2 (hw P z) h
  obtain ⟨f⟩ : Nonempty (τ' ↪ B) := (Cardinal.le_def _ _).1 (hc.trans (w674330.cardinalMk_le_trdeg.trans_eq tb.cardinalMk_eq_trdeg.symm))
  choose x hx hx' using fun i => hB (f i).2
  choose a ha using hx
  refine ⟨a, fun P z => ?_⟩
  have w399631 : AlgebraicIndependent k fun i => ρ (x i) := by
    simp only [hx']
    exact tb.1.comp f f.injective
  have := (key x P).1 fun h => z (algebraicIndependent_iff.1 w399631 P h)
  simp only [← ha] at this
  rwa [← MvPolynomial.aeval_algebraMap_apply]

section
variable {E L σ : Type} [Field E] [CharZero E] [Field L] [CharZero L] [Algebra E L] [Fintype σ] [DecidableEq σ] {n : ℕ}
  {D : Fin (n + 1) → Derivation ℚ L L} {y u : Fin (n + 1) → L} {O : ValuationSubring L} {Z : σ → E}

theorem w370779 {D₀ : σ → Derivation ℚ E E} (w148793 : IsTranscendenceBasis ℚ Z) (d0 : ∀ a b, D₀ a (Z b) = if a = b then 1 else 0)
    (tb : IsTranscendenceBasis ℚ y) (dual : ∀ a b, D a (y b) = if a = b then 1 else 0) (hy : ∀ i, ∃ a, algebraMap E L a = y i) :
    Algebra.IsAlgebraic E L ∧ ∃ (e : Fin (n + 1) ≃ σ) (j : E), j ≠ 0 ∧
      algebraMap E L j = (Matrix.of fun a b => D a (algebraMap E L (Z (e b)))).det := by
  have al : Algebra.IsAlgebraic E L := ⟨fun x => by
    let φ := IsScalarTower.toAlgHom ℚ E L
    have h1 : IsAlgebraic φ.range x := (tb.isAlgebraic.isAlgebraic x).tower_top_of_subalgebra_le
      (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hy i))
    exact IsAlgebraic.of_ringHom_of_comp_eq φ.rangeRestrict (RingHom.id L) h1 φ.rangeRestrict_surjective Function.injective_id
      (RingHom.ext fun _ => rfl)⟩
  obtain ⟨e⟩ := Cardinal.eq.1 (tb.cardinalMk_eq (w148793.algebraMap_comp (A := L)))
  choose y' hy using hy
  have h := w831632 (algebraMap E L) d0 w148793.isAlgebraic_field D e (y' ∘ e.symm)
  have h1 : (Matrix.of fun a b => D a (algebraMap E L ((y' ∘ e.symm) (e b)))) = 1 := by
    ext a b; simp [hy, dual, Matrix.one_apply]
  rw [h1, Matrix.det_one] at h
  generalize (Matrix.of fun a b => D₀ a ((y' ∘ e.symm) b)).det = j at h
  refine ⟨al, e, j⁻¹, inv_ne_zero fun z => by simp [z] at h, ?_⟩
  rw [map_inv₀]
  exact (eq_inv_of_mul_eq_one_left h.symm).symm

theorem w126604 (tb : IsTranscendenceBasis ℚ y) (u0 : u 0 ≠ 0) (ht : O.valuation (u 0) < 1)
    (hw : ∀ P : MvPolynomial (Fin n) ℚ, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun i => u i.succ) P) = 1) : IsTranscendenceBasis ℚ u :=
  ((algebraicIndependent_equiv' (finSuccEquiv n).symm (f := u) (funext fun o => by cases o <;> simp)).1
    (v777704 u0 ht hw)).isTranscendenceBasis_of_trdeg_le_of_finite tb.cardinalMk_eq_trdeg.ge

theorem v918387 [Algebra.IsAlgebraic E L] (w148793 : IsTranscendenceBasis ℚ Z) (e : Fin (n + 1) ≃ σ) (hk : ∀ c, algebraMap ℚ L c ∈ O)
    (u0 : u 0 ≠ 0) (ht : O.valuation (u 0) < 1)
    (hw : ∀ P : MvPolynomial (Fin n) ℚ, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun i => u i.succ) P) = 1) :
    ∃ u' : σ → E, IsTranscendenceBasis ℚ u' ∧ (O.comap (algebraMap E L)).valuation (u' (e 0)) < 1 ∧
      (∀ P : MvPolynomial {j // j ≠ e 0} ℚ, P ≠ 0 → (O.comap (algebraMap E L)).valuation (MvPolynomial.aeval (fun j => u' j.1) P) = 1) ∧
      ∏ b, O.valuation (algebraMap E L (u' (e b))) = O.valuation (algebraMap E L (u' (e 0))) := by
  have q : (O.comap (algebraMap E L)).valuation.IsEquiv (O.valuation.comap (algebraMap E L)) := Valuation.isEquiv_iff_val_le_one.2 fun {x} => by
    rw [Valuation.comap_apply, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff, ValuationSubring.mem_comap]
  obtain ⟨t, t0, lt⟩ := small (E := E) u0 ht
  have hc : #{j // j ≠ e 0} ≤ #(Fin n) := by
    rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_subtype_compl, ← Fintype.card_congr e]
    simp
  obtain ⟨w, hw'⟩ := v163401 (E := E) hc hk hw
  let u' : σ → E := fun j => if h : j = e 0 then t else w ⟨j, h⟩
  have e0 : u' (e 0) = t := by simp [u']
  have e1 : ∀ j : {j // j ≠ e 0}, u' j.1 = w j := fun j => by simp [u', j.2]
  have w815567 := q.lt_one_iff_lt_one.2 lt
  have hw'' := fun P h => q.eq_one_iff_eq_one.2 (hw' P h)
  refine ⟨u', ((algebraicIndependent_equiv' (Equiv.optionSubtypeNe (e 0)) (f := u') (funext fun o => ?_)).1
    (v777704 t0 w815567 hw'')).isTranscendenceBasis_of_trdeg_le_of_finite w148793.cardinalMk_eq_trdeg.ge, e0 ▸ w815567, ?_, ?_⟩
  · cases o <;> simp [e0, e1]
  · simpa only [e1] using hw''
  · refine Finset.prod_eq_single 0 (fun b _ hb => ?_) (by simp)
    have := hw' (.X ⟨e b, e.injective.ne hb⟩) (MvPolynomial.X_ne_zero _)
    rwa [MvPolynomial.aeval_X, ← e1] at this

theorem v761359 (w753228 : IsTranscendenceBasis ℚ u) (hk : ∀ c, algebraMap ℚ L c ∈ O) (u0 : u 0 ≠ 0) (ht : O.valuation (u 0) < 1)
    (hw : ∀ P : MvPolynomial (Fin n) ℚ, P ≠ 0 → O.valuation (MvPolynomial.aeval (fun i => u i.succ) P) = 1)
    (ext : ∀ (N : Submodule O (Fin (n + 1) → L)) (K : IntermediateField ℚ L), (∀ a ∈ K, (fun i => D i a / a) ∈ N) →
      ∀ c, IsAlgebraic K c → (fun i => D i c / c) ∈ N)
    (e : Fin (n + 1) ≃ σ) {u' : σ → E} {D' : σ → Derivation ℚ E E} (w663818 : IsTranscendenceBasis ℚ u')
    (d' : ∀ a b, D' a (u' b) = if a = b then 1 else 0)
    (pr : ∏ b, O.valuation (algebraMap E L (u' (e b))) = O.valuation (algebraMap E L (u' (e 0)))) :
    O.valuation (Matrix.of fun a b => D a (algebraMap E L (Z (e b)))).det ≤ O.valuation
      (algebraMap E L ((Matrix.of fun a b => D' a (Z b)).det * u' (e 0)) * (Matrix.of fun a b => D a (u b) / u b).det) := by
  have r : range u = range (fun i : Fin n => u i.succ) ∪ {u 0} := by rw [union_singleton]; exact Fin.range_fin_succ u
  have h := v743440 (O := O) D u (fun b => algebraMap E L (u' (e b))) (fun b => (_root_.map_ne_zero _).2 (w663818.1.ne_zero _)) fun b =>
    ext _ _ (fun a ha => w903373 D _ u0 ht hk hw (fun s hs => by
      rw [← r] at hs
      obtain ⟨b, rfl⟩ := hs
      exact Submodule.subset_span ⟨b, rfl⟩) a (r ▸ ha)) _ (w753228.isAlgebraic_field.isAlgebraic _)
  rw [w831632 _ d' w663818.isAlgebraic_field, map_mul, map_mul, map_mul, map_mul, mul_comm, mul_assoc, ← pr]
  exact mul_le_mul_right h _

theorem w431777 (w753228 : IsTranscendenceBasis ℚ u) (dual : ∀ a b, D a (y b) = if a = b then 1 else 0) :
    (Matrix.of fun a b => D a (u b) / u b).det ≠ 0 := by
  have h := Matrix.det_mul_row (fun b => (u b)⁻¹) (Matrix.of fun a b => D a (u b))
  simp only [div_eq_inv_mul]
  exact h.trans_ne (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun b _ => inv_ne_zero (w753228.1.ne_zero b)) (w061043 dual w753228.isAlgebraic_field))
end

end w740347.w196953.w101421
