import P.M27646
import P.M30473

set_option autoImplicit false
noncomputable section
namespace w581521.w418758
open Matrix Polynomial
variable {m : Type} [Fintype m] [DecidableEq m] {X : Matrix m m ℂ} {𝒴 : Set (Matrix m m ℂ)}

theorem w449919 {t : ℂ} : t ∈ X.charpoly.roots ↔ ∃ v ≠ 0, X *ᵥ v = t • v := by
  rw [mem_roots X.charpoly_monic.ne_zero, IsRoot, eval_charpoly, ← exists_mulVec_eq_zero_iff]
  refine exists_congr fun v => and_congr_right fun _ => ?_
  rw [sub_mulVec, sub_eq_zero, eq_comm, show scalar m t *ᵥ v = t • v by ext; simp [mulVec_diagonal]]
theorem w897803 {v : m → ℂ} {t : ℂ} (h : X *ᵥ v = t • v) (r : ℂ[X]) : aeval X r *ᵥ v = r.eval t • v := by
  induction r using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
  | add p q a b => rw [map_add, add_mulVec, a, b, eval_add, add_smul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, eval_mul (q := Polynomial.X), eval_X,
      mul_comm _ t, mul_smul]
theorem w482187 {p : ℂ[X]} (h : ∀ (t : ℂ) v, v ≠ 0 → X *ᵥ v = t • v → p.eval t = 0) : aeval X (p ^ Fintype.card m) = 0 := by
  have s := IsAlgClosed.splits X.charpoly
  obtain ⟨q, e⟩ : X.charpoly ∣ p ^ Fintype.card m := by
    rw [s.eq_prod_roots_of_monic X.charpoly_monic, ← X.charpoly_natDegree_eq_dim, s.natDegree_eq_card_roots,
      ← Multiset.prod_replicate, ← Multiset.map_const']
    exact Multiset.prod_dvd_prod_of_dvd _ _ fun t a => dvd_iff_isRoot.2 (by obtain ⟨v, b, c⟩ := w449919.1 a; exact h t v b c)
  rw [e, map_mul, aeval_self_charpoly, zero_mul]
theorem w888166 (G : AddSubmonoid ℂ) (h : ∀ (t : ℂ) v, v ≠ 0 → X *ᵥ v = t • v → t ∈ G) : X.trace ∈ G := by
  rw [trace_eq_sum_roots_charpoly]
  exact multiset_sum_mem _ fun t a => by obtain ⟨v, b, c⟩ := w449919.1 a; exact h t v b c
theorem w345936 {r : ℝ} (h : ∀ (t : ℂ) v, v ≠ 0 → X *ᵥ v = t • v → ‖t‖ ≤ r) : ‖X.trace‖ ≤ Fintype.card m * r := by
  rw [trace_eq_sum_roots_charpoly, ← X.charpoly_natDegree_eq_dim, (IsAlgClosed.splits _).natDegree_eq_card_roots,
    ← nsmul_eq_mul, ← Multiset.card_map norm]
  refine (norm_multiset_sum_le _).trans (Multiset.sum_le_card_nsmul _ _ fun s a => ?_)
  obtain ⟨t, a', rfl⟩ := Multiset.mem_map.1 a
  obtain ⟨v, b, c⟩ := w449919.1 a'
  exact h t v b c
theorem w112052 {W : Submodule ℂ (m → ℂ)} {P : Matrix m m ℂ} (p1 : ∀ v, P *ᵥ v ∈ W) (p2 : ∀ v ∈ W, P *ᵥ v = v)
    (st : ∀ Y ∈ 𝒴, ∀ v ∈ W, Y *ᵥ v ∈ W) (pf : X ∈ Submodule.span ℂ {Z | ∃ Y ∈ 𝒴, ∃ Y' ∈ 𝒴, Y * Y' - Y' * Y = Z}) :
    (X * P).trace = 0 := by
  have st' : ∀ Y ∈ 𝒴, P * (Y * P) = Y * P := fun Y a => ext_of_mulVec_single fun i => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]; exact p2 _ (st Y a _ (p1 _))
  refine Submodule.span_le (p := LinearMap.ker (traceLinearMap m ℂ ℂ ∘ₗ LinearMap.mulRight ℂ P)).2 ?_ pf
  rintro _ ⟨X, a, Y, b, rfl⟩
  change ((X * Y - Y * X) * P).trace = 0
  rw [sub_mul, trace_sub, mul_assoc, mul_assoc, ← st' Y b, ← st' X a, ← mul_assoc, ← mul_assoc Y, trace_mul_comm, sub_self]

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra in
open Module.End in
theorem w648953 {p : ℂ[X]} (p0 : p ≠ 0) (h : ∀ Y ∈ 𝒴, aeval (LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X) p Y = 0)
    (pf : X ∈ Submodule.span ℂ {Z | ∃ Y ∈ 𝒴, ∃ Y' ∈ 𝒴, Y * Y' - Y' * Y = Z}) (T : Set ℂ)
    (cl : ∀ s ∈ T, ∀ a, p.IsRoot a → ∀ v ≠ 0, X *ᵥ v = (s + a) • v → s + a ∈ T) {l : ℂ} (hl : l ∈ T) {v : m → ℂ} (v0 : v ≠ 0)
    (w573381 : X *ᵥ v = l • v) : ∃ (d : ℕ) (Z : Matrix m m ℂ), 0 < d ∧ d ≤ Fintype.card m ∧ Z.trace = -(l * d) ∧
      ∀ (t : ℂ) w, w ≠ 0 → Z *ᵥ w = t • w → l + t ∈ T := by
  obtain ⟨f, hf⟩ : ∃ f : Module.End ℂ (m → ℂ), f = toLin' X := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = ⨆ s ∈ T, f.maxGenEigenspace s := ⟨_, rfl⟩
  have ev : ∀ {s : ℂ} {w}, X *ᵥ w = s • w → w ∈ f.maxGenEigenspace s := fun e =>
    (mem_maxGenEigenspace _ _ _).2 ⟨1, by simp [hf, e]⟩
  have le : ∀ s ∈ T, f.maxGenEigenspace s ≤ W := fun s a => hW ▸ le_iSup₂ (f := fun s _ => f.maxGenEigenspace s) s a
  let φ := (Matrix.toLinAlgEquiv' : Matrix m m ℂ ≃ₐ[ℂ] _)
  have st : ∀ Y ∈ 𝒴, ∀ w ∈ W, Y *ᵥ w ∈ W := fun Y a w b => by
    obtain ⟨δ, hδ⟩ : ∃ δ : Module.End ℂ (Matrix m m ℂ), δ = LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X := ⟨_, rfl⟩
    rw [← hδ] at h
    have k : ∀ Y ∈ LinearMap.ker (aeval δ p), δ Y ∈ LinearMap.ker (aeval δ p) := fun Y a => by
      have : aeval δ p * δ = δ * aeval δ p := by simpa using congrArg (aeval δ) (mul_comm p Polynomial.X)
      rw [LinearMap.mem_ker, ← Module.End.mul_apply, this, Module.End.mul_apply, LinearMap.mem_ker.1 a, map_zero]
    have := (Submodule.eq_iSup_inf_genEigenspace ⊤ k (iSup_maxGenEigenspace_eq_top δ)).le (h Y a)
    refine (iSup_le (a := W.comap ((mulVecBilin ℂ ℂ).flip w)) fun c Y y => ?_) this
    by_cases w253539 : Y = 0
    · exact w253539 ▸ zero_mem _
    have r : p.IsRoot c := by_contra fun n => w253539 (by
      obtain ⟨j, e⟩ := (mem_maxGenEigenspace _ _ _).1 y.2
      obtain ⟨a, b, u⟩ := ((irreducible_X_sub_C c).coprime_iff_not_dvd.2 (mt dvd_iff_isRoot.1 n)).pow_left (m := j)
      simpa [Algebra.algebraMap_eq_smul_one, e, LinearMap.mem_ker.1 y.1] using (congrArg (aeval δ · Y) u).symm)
    rw [hW] at b
    refine (iSup₂_le (a := W.comap Y.mulVecLin) fun s t w b => ?_) b
    have : Y *ᵥ w ∈ f.maxGenEigenspace (c + s) := LieModule.lie_mem_maxGenEigenspace_toEnd (L := Module.End ℂ (m → ℂ)) (x := f)
      (y := φ Y) (by
        obtain ⟨j, e⟩ := (mem_maxGenEigenspace _ _ _).1 y.2
        refine (mem_maxGenEigenspace _ _ _).2 ⟨j, (LinearMap.congr_fun (commute_pow_left_of_commute (f := φ.toLinearMap)
          (g := δ - c • 1) (LinearMap.ext fun Z => ?_) j) Y).trans ((congrArg φ e).trans (map_zero φ))⟩
        rw [hδ, hf]
        change φ X * φ Z - φ Z * φ X - c • φ Z = φ (X * Z - Z * X - c • Z)
        simp only [map_sub, map_mul, map_smul]) b
    by_cases z : Y *ᵥ w = 0
    · exact Submodule.mem_comap.2 (z.symm ▸ zero_mem W :)
    obtain ⟨u, e⟩ := (hasUnifEigenvalue_iff_hasUnifEigenvalue_one (by simp)).1
      ((Submodule.ne_bot_iff _).2 ⟨_, this, z⟩ : f.HasUnifEigenvalue (c + s) ⊤) |>.exists_hasUnifEigenvector
    exact le _ (add_comm s c ▸ cl s t c r u e.2 (by rw [add_comm, ← e.apply_eq_smul, hf]; rfl)) this
  obtain ⟨P, p1, p2⟩ := w314679 W
  have w986635 : ∀ w ∈ W, X *ᵥ w ∈ W := fun w a => Submodule.span_le (p := W.comap ((mulVecBilin ℂ ℂ).flip w)).2 (by
    rintro _ ⟨Y, b, Y', c, rfl⟩
    change (Y * Y' - Y' * Y) *ᵥ w ∈ W
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (st Y b _ (st Y' c w a)) (st Y' c _ (st Y b w a))) pf
  refine ⟨Module.finrank ℂ W, X * P - l • P, Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1
    ((Submodule.ne_bot_iff _).2 ⟨v, le l hl (ev w573381), v0⟩)), by simpa using W.finrank_le,
    by rw [trace_sub, w112052 p1 p2 st pf, trace_smul, w749342 p1 p2, zero_sub, smul_eq_mul], fun t w w579066 e => ?_⟩
  by_cases t0 : t = 0
  · rwa [t0, add_zero]
  rw [sub_mulVec, smul_mulVec, ← mulVec_mulVec] at e
  have a : w ∈ W := (W.smul_mem_iff t0).1 (e ▸ sub_mem (w986635 _ (p1 w)) (W.smul_mem _ (p1 w)))
  rw [p2 w a, sub_eq_iff_eq_add', ← add_smul] at e
  exact by_contra fun n => w579066 (Submodule.disjoint_def.1 ((independent_maxGenEigenspace f).disjoint_biSup n) w (ev e) (hW ▸ a))

variable (pf : X ∈ Submodule.span ℂ {Z | ∃ Y ∈ 𝒴, ∃ Y' ∈ 𝒴, Y * Y' - Y' * Y = Z})
include pf
theorem w729108 {p : ℤ[X]} (p1 : p.Monic) (h : ∀ Y ∈ 𝒴, aeval (LinearMap.mulLeft ℂ X - LinearMap.mulRight ℂ X) p Y = 0) :
    IsIntegral ℤ (((Fintype.card m).factorial : ℂ) • X) := by
  classical
  have k : ∀ t ∈ (((Fintype.card m).factorial : ℂ) • X).charpoly.roots, IsIntegral ℤ t := fun t a => by
    obtain ⟨v, v0, e⟩ := w449919.1 a
    have w085608 : ((Fintype.card m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    obtain ⟨l, rfl⟩ : ∃ l, t = (Fintype.card m).factorial * l := ⟨_, (mul_inv_cancel_left₀ w085608 t).symm⟩
    rw [smul_mulVec, mul_smul] at e
    obtain ⟨d, Z, d0, d1, z, w⟩ := w648953 (p1.map (algebraMap ℤ ℂ)).ne_zero (by simpa only [aeval_map_algebraMap] using h) pf
      {s | IsIntegral ℤ (s - l)} (fun s a c r _ _ _ => by
        rw [Set.mem_setOf, add_sub_right_comm]
        exact IsIntegral.add a ⟨p, p1, (eval_map _ _).symm.trans r⟩) (l := l) (by simp [isIntegral_zero]) v0
      (smul_right_injective _ w085608 e)
    obtain ⟨j, e⟩ := Nat.dvd_factorial d0 d1
    have : IsIntegral ℤ Z.trace := w888166 (integralClosure ℤ ℂ).toAddSubmonoid fun t u a b =>
      show IsIntegral ℤ t by simpa using w t u a b
    convert (this.neg.mul (isIntegral_algebraMap (x := (j : ℤ)))) using 1
    rw [z, e]; simp; ring
  generalize ((Fintype.card m).factorial : ℂ) • X = Y at k
  refine ⟨(Y.charpoly.roots.map (minpoly ℤ)).prod ^ Fintype.card m,
    (monic_multiset_prod_of_monic _ _ fun t a => minpoly.monic (k t a)).pow _, ?_⟩
  rw [← aeval_def, ← aeval_map_algebraMap ℂ, Polynomial.map_pow]
  refine w482187 fun t v a b => ?_
  rw [eval_map_algebraMap]
  exact aeval_eq_zero_of_dvd_aeval_eq_zero (Multiset.dvd_prod (Multiset.mem_map_of_mem _ (w449919.2 ⟨v, a, b⟩))) (minpoly.aeval _ _)
theorem w966537 (h : ∀ Y ∈ 𝒴, ∀ Z Z', X * Y - Y * X = Z → X * Z - Z * X = Z' → X * Z' - Z' * X = Z) {l : ℂ} {v : m → ℂ}
    (v0 : v ≠ 0) (w573381 : X *ᵥ v = l • v) : ‖l‖ ≤ Fintype.card m ^ 2 ∧ ∃ k : ℤ, (Fintype.card m).factorial * l = k := by
  classical
  obtain ⟨j, w630743, w367541⟩ := Finset.exists_mem_notMem_of_card_lt_card (t := (Finset.range (Fintype.card m + 1)).image fun j : ℕ => (j + 1 : ℝ))
    (s := X.charpoly.roots.toFinset.image fun t => ‖t - l‖) (by
      rw [Finset.card_image_of_injective (Finset.range _) fun a b e => by exact_mod_cast add_right_cancel e, Finset.card_range,
        ← X.charpoly_natDegree_eq_dim]
      exact Nat.lt_succ_of_le (Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))))
  obtain ⟨j, w030712, rfl⟩ := Finset.mem_image.1 w630743
  obtain ⟨d, Z, d0, d1, z, w⟩ := w648953 (p := Polynomial.X ^ 3 - Polynomial.X) (fun e => by
      have := congrArg (eval 2) e; norm_num at this)
    (fun Y a => by
      rw [map_sub, aeval_X_pow, aeval_X, LinearMap.sub_apply, sub_eq_zero, pow_three]; exact h Y a _ _ rfl rfl) pf
    {s | ∃ k : ℤ, |k| ≤ j ∧ s = l + k} (by
      rintro _ ⟨k, a, rfl⟩ c r u u0 e
      obtain ⟨i, b, rfl⟩ : ∃ i : ℤ, |i| ≤ 1 ∧ c = i := by
        have : c * ((c - 1) * (c + 1)) = 0 := by rw [IsRoot] at r; simp at r; linear_combination r
        rcases mul_eq_zero.1 this with o | o
        · exact ⟨0, by simp, by simpa using o⟩
        · exact (mul_eq_zero.1 o).elim (fun o => ⟨1, by simp, by simpa [sub_eq_zero] using o⟩)
            fun o => ⟨-1, by simp, by simpa [add_eq_zero_iff_eq_neg] using o⟩
      refine ⟨k + i, by_contra fun n => w367541 (Finset.mem_image.2 ⟨_, Multiset.mem_toFinset.2 (w449919.2 ⟨u, u0, e⟩), ?_⟩),
        by push_cast; ring⟩
      have := abs_add_le k i
      rw [add_assoc, add_sub_cancel_left, ← Int.cast_add, Complex.norm_intCast, ← Int.cast_abs, show |k + i| = j + 1 by omega]
      simp) (l := l) ⟨0, by simp, by simp⟩ v0 w573381
  replace w : ∀ (t : ℂ) u, u ≠ 0 → Z *ᵥ u = t • u → ∃ k : ℤ, |k| ≤ j ∧ t = k := fun t u a b =>
    (w t u a b).imp fun k c => ⟨c.1, add_left_cancel c.2⟩
  obtain ⟨k, e⟩ := w888166 (X := Z) (Int.castRingHom ℂ).range.toAddSubmonoid fun t u a b => (w t u a b).imp fun k c => c.2.symm
  have b := w345936 (X := Z) (r := Fintype.card m) fun t u a b => by
    obtain ⟨k, c, rfl⟩ := w t u a b
    rw [Complex.norm_intCast]
    have := Finset.mem_range.1 w030712
    exact_mod_cast c.trans (by omega)
  obtain ⟨i, f⟩ := Nat.dvd_factorial d0 d1
  rw [z] at e b
  refine ⟨?_, -k * i, by rw [f]; push_cast; linear_combination i * (e : (k : ℂ) = _)⟩
  rw [norm_neg, norm_mul, Complex.norm_natCast, ← sq] at b
  exact (le_mul_of_one_le_right (norm_nonneg _) (by exact_mod_cast d0)).trans b
theorem w417561 (h : ∀ Y ∈ 𝒴, ∀ Z Z', X * Y - Y * X = Z → X * Z - Z * X = Z' → X * Z' - Z' * X = Z) :
    ∃ a : ℕ, a ≤ Fintype.card m ^ 5 * (Fintype.card m).factorial ^ 2 ∧ (Fintype.card m).factorial ^ 2 * (X * X).trace = a ∧
      (a = 0 → ∀ (l : ℂ) v, v ≠ 0 → X *ᵥ v = l • v → l = 0) := by
  obtain ⟨Y, hY⟩ : ∃ Y, Y = ((Fintype.card m).factorial : ℂ) • X := ⟨_, rfl⟩
  have w085608 : ((Fintype.card m).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have k : ∀ t ∈ (Y * Y).charpoly.roots, ∃ a : ℕ, a ≤ Fintype.card m ^ 4 * (Fintype.card m).factorial ^ 2 ∧ (a : ℂ) = t :=
    fun t a => by
      obtain ⟨v, v0, e⟩ := w449919.1 a
      obtain ⟨s, rfl⟩ := IsAlgClosed.exists_eq_mul_self t
      obtain ⟨l, u, u0, b, c⟩ : ∃ (l : ℂ) (u : m → ℂ), u ≠ 0 ∧ Y *ᵥ u = l • u ∧ l * l = s * s := by
        by_cases o : Y *ᵥ v + s • v = 0
        · exact ⟨-s, v, v0, by rw [neg_smul, eq_neg_of_add_eq_zero_left o], neg_mul_neg _ _⟩
        · exact ⟨s, _, o, by rw [mulVec_add, mulVec_mulVec, e, mulVec_smul, smul_add, smul_smul, add_comm], rfl⟩
      obtain ⟨l, rfl⟩ : ∃ l', l = (Fintype.card m).factorial * l' := ⟨_, (mul_inv_cancel_left₀ w085608 l).symm⟩
      rw [hY, smul_mulVec, mul_smul] at b
      obtain ⟨x, k, y⟩ := w966537 pf h u0 (smul_right_injective _ w085608 b)
      refine ⟨k.natAbs ^ 2, ?_, by rw [← c, y]; rw [← Int.cast_natCast, Nat.cast_pow, Int.natAbs_pow_two, sq, Int.cast_mul]⟩
      have : (k.natAbs : ℝ) ≤ Fintype.card m ^ 2 * (Fintype.card m).factorial := by
        rw [Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast, ← y, norm_mul, Complex.norm_natCast, mul_comm]; gcongr
      exact (Nat.pow_le_pow_left (by exact_mod_cast this) 2).trans (le_of_eq (show (Fintype.card m ^ 2 * _) ^ 2 = _ by ring))
  choose! g g1 g2 using k
  refine ⟨((Y * Y).charpoly.roots.map g).sum, (Multiset.sum_le_card_nsmul _ _ (Multiset.forall_mem_map_iff.2 g1)).trans ?_, ?_,
    fun z l v v0 e => ?_⟩
  · rw [Multiset.card_map, ← (IsAlgClosed.splits _).natDegree_eq_card_roots, charpoly_natDegree_eq_dim, smul_eq_mul]
    exact le_of_eq (by ring)
  · rw [Nat.cast_multiset_sum, Multiset.map_map, Multiset.map_congr (f := Nat.cast ∘ g) rfl g2, Multiset.map_id', ← trace_eq_sum_roots_charpoly,
      hY, smul_mul_assoc, mul_smul_comm, smul_smul, trace_smul, sq, smul_eq_mul]
  · have r : ((Fintype.card m).factorial * l) ^ 2 ∈ (Y * Y).charpoly.roots := w449919.2 ⟨v, v0, by
      simp only [hY, ← mulVec_mulVec, smul_mulVec, mulVec_smul, e, smul_smul, sq]⟩
    have := g2 _ r
    rw [Multiset.sum_eq_zero_iff.1 z _ (Multiset.mem_map_of_mem _ r)] at this
    simpa [w085608] using this.symm

end w581521.w418758
