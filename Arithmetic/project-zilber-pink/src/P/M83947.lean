import P.M81817
import P.M87656
import P.M68867

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.H.Y
open MvPolynomial W K MeasureTheory IntermediateField
open w703024 (w048350)
open w810138.F (w340002)

variable {e Q μ : ℕ} {t x : Fin e → ℂ} {δ : Fin e → Derivation ℚ ℂ ℂ}
theorem v791119 (d : Dual t δ) (E : IntermediateField (v457408 t) ℂ) [FiniteDimensional (v457408 t) E] (l : w926680.w747304 t δ μ E.toSubfield)
    {κ : Type} {y : κ → ℂ} (m : ∀ j, y j ∈ E) {f : ℂ} (r : w816339 Q y f) :
    FiniteDimensional E E⟮f⟯ ∧ w926680.w747304 t δ (μ * Q.factorial) E⟮f⟯.toSubfield := by
  obtain ⟨R, w575353, r1, r2, w080042⟩ := r
  obtain ⟨P, p1⟩ := (Polynomial.mem_lifts (f := algebraMap E ℂ) (R.map (eval y))).1
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, eval₂_mem (s := E) (f := RingHom.id ℂ) (fun μ _ =>
      E.algebraMap_mem ⟨_, le_sup_left (a := w340002) ((r2 n).2 μ)⟩) m⟩, (Polynomial.coeff_map (eval y) n).symm⟩)
  have p2 := (Polynomial.natDegree_map (algebraMap E ℂ)).symm.trans (congrArg _ p1)
  have z : P ≠ 0 := fun o => w575353 (by rw [← p1, o, Polynomial.map_zero])
  have a : Polynomial.aeval f P = 0 := by rw [← Polynomial.eval_map_algebraMap, p1, Polynomial.eval_map, w080042]
  have i : IsIntegral E f := IsAlgebraic.isIntegral ⟨P, z, a⟩
  exact ⟨adjoin.finiteDimensional i, (w673711.w293358 e t δ d).2 E μ _ _ inferInstance (adjoin.finiteDimensional i) l (.inr
    (Nat.factorial_dvd_factorial ((adjoin.finrank i).trans_le ((Polynomial.natDegree_le_natDegree
      (minpoly.degree_le_of_ne_zero E f z a)).trans (p2.trans_le (Polynomial.natDegree_map_le.trans r1))))))⟩
theorem w072863 (d : Dual t δ) {r ν : ℕ} {b : Fin r → ℂ} {F : Subfield ℂ} (E : IntermediateField F ℂ) (hF : F = v457408 t ⊔ .closure (.range b))
    (h : ∀ i, w816339 Q t (b i)) (fd : FiniteDimensional F E) (g : IsGalois F E) (n : Module.finrank F E ∣ ν) : ∃ E' : IntermediateField (v457408 t) ℂ,
      FiniteDimensional (v457408 t) E' ∧ (∀ a ∈ E, a ∈ E') ∧ w926680.w747304 t δ (Q.factorial ^ r * ν) E'.toSubfield := by
  have k : ∀ s : Finset (Fin r), ∃ G : IntermediateField (v457408 t) ℂ, FiniteDimensional (v457408 t) G ∧ G.toSubfield ≤ F ∧
      (∀ p ∈ s, b p ∈ G) ∧ w926680.w747304 t δ (Q.factorial ^ s.card) G.toSubfield := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      have : (⊥ : IntermediateField (v457408 t) ℂ).toSubfield ≤ v457408 t := fun _ v => (mem_bot.1 v).elim fun a y => y ▸ a.2
      exact ⟨⊥, inferInstance, this.trans (le_sup_left.trans hF.ge), nofun, fun O o f v => (w673711.w293358 e t δ d).1 O o f (this v)⟩
    | insert p s v ih =>
      obtain ⟨G, _, f1, f2, w207706⟩ := ih
      obtain ⟨_, l⟩ := v791119 d G w207706 (fun j => G.algebraMap_mem ⟨t j, le_sup_right (a := w340002) (Subfield.subset_closure ⟨j, rfl⟩)⟩) (h p)
      exact ⟨G⟮b p⟯.restrictScalars _, FiniteDimensional.trans (v457408 t) G G⟮b p⟯, Subfield.closure_le.2
        (Set.union_subset (Set.range_subset_iff.2 fun a => f1 a.2) (Set.singleton_subset_iff.2 (hF.ge (le_sup_right (a := v457408 t)
          (Subfield.subset_closure ⟨p, rfl⟩))))), (Finset.forall_mem_insert _ _ _).2 ⟨mem_adjoin_simple_self G _, fun p' v' =>
            G⟮b p⟯.algebraMap_mem ⟨_, f2 p' v'⟩⟩, by rw [Finset.card_insert_of_notMem v, pow_succ]; exact l⟩
  obtain ⟨G, fg, f1, f2, w207706⟩ := k Finset.univ
  obtain rfl : G.toSubfield = F := f1.antisymm (hF.trans_le (sup_le (fun a v => G.algebraMap_mem ⟨a, v⟩)
    (Subfield.closure_le.2 (Set.range_subset_iff.2 fun p => f2 p (Finset.mem_univ p)))))
  rw [Finset.card_fin] at w207706
  have tr : ∀ E : IntermediateField G ℂ, FiniteDimensional G E → FiniteDimensional (v457408 t) (E.restrictScalars (v457408 t)) := fun E _ =>
    FiniteDimensional.trans (v457408 t) G E
  exact ⟨_, tr E fd, fun _ => id, (w673711.w293358 e t δ d).2 G _ _ E fg fd w207706 (.inl ⟨g, n⟩)⟩
theorem v407508 (d : Derivation ℚ ℂ ℂ) (K : Subfield ℂ) (h : ∀ a ∈ K, d a = 0) {r : ℂ} (a : IsAlgebraic K r) : d r = 0 := by
  have := (Derivation.mk' (R := K) ⟨⟨d, map_add d⟩, fun c z => (d.leibniz c z).trans (by rw [h _ c.2, smul_zero, add_zero]; rfl)⟩
    d.leibniz).comp_aeval_eq r (minpoly K r)
  rw [minpoly.aeval, map_zero, smul_eq_mul, zero_eq_mul] at this
  exact this.resolve_left ((minpoly.irreducible a.isIntegral).separable.aeval_derivative_ne_zero (minpoly.aeval K r))
theorem w881442 {q : Fin e → MvPolynomial (Fin e) w048350} (h : ∀ j, w337609 x (q j) ≠ 0 ∧ ∀ i, j < i → (q j).degreeOf i = 0) {f} (r : w022185 q x f) :
    ∃ ε : ℤ, |ε| ≤ 1 ∧ (Matrix.of fun i j => δ i (x j)).det = ε * ((∏ j, f j) * v231836 δ f) := by
  have w085608 : ∀ j, f j ≠ 0 := fun j z => (h j).1 (by simpa [z] using r j)
  rw [v231836, ← Matrix.det_mul_row]
  simp only [Matrix.of_apply, mul_div_cancel₀ _ (w085608 _)]
  generalize hM : (Matrix.of fun i j => δ i (x j)) = M
  rcases eq_or_ne M.det 0 with z | z
  · exact ⟨0, by simp, by simp [z]⟩
  have k : ∀ k j, j ≤ k → (M⁻¹ * Matrix.of fun i j => δ i (f j)) k j = -(1 : Matrix _ _ ℂ) k j := fun k j l => by
    have s : ∀ a, (∑ i, M⁻¹ k i • δ i) a = ∑ i, M⁻¹ k i * δ i a := fun a =>
      (congrFun (map_sum (Derivation.coeFnAddMonoidHom (R := ℚ) (A := ℂ) (M := ℂ)) _ _) a).trans (Finset.sum_apply _ _ _)
    have s' : ∀ i, (∑ i, M⁻¹ k i • δ i) (x i) = (1 : Matrix _ _ ℂ) k i := fun i => by
      rw [s, ← M.nonsing_inv_mul z.isUnit, Matrix.mul_apply, ← hM]; rfl
    refine (s _).symm.trans ?_
    generalize ∑ i, M⁻¹ k i • δ i = d at s'
    let K : Subfield ℂ :=
      { d.toLinearMap.toAddMonoidHom.ker with
        one_mem' := d.map_one_eq_zero
        mul_mem' := fun {a b} (u : d a = 0) (v : d b = 0) => show d _ = 0 by rw [d.leibniz, u, v, smul_zero, smul_zero, add_zero]
        inv_mem' := fun a (u : d a = 0) => show d _ = 0 by rw [d.leibniz_inv, u, smul_zero] }
    let P : Polynomial K := eval₂ (Polynomial.C.comp (w048350.subtype.codRestrict K fun c => v407508 d K (fun _ => id)
      (IsIntegral.tower_top (R := ℤ) c.2).isAlgebraic)) (fun i => if v : i < j then .C ⟨x i, (s' i).trans
        (Matrix.one_apply_ne (v.trans_le l).ne')⟩ else .X) (q j)
    have p : ∀ a, Polynomial.aeval (x j + a) P = w337609 (x + Pi.single j a) (q j) := fun a =>
      (eval₂_comp_left (Polynomial.aeval (x j + a) : Polynomial K →ₐ[K] ℂ).toRingHom _ _ _).trans (eval₂Hom_congr'
        (RingHom.ext fun c => Polynomial.aeval_C _ _) (fun i v _ => by
          rcases (not_lt.1 fun y => mem_vars_iff_degreeOf_ne_zero.1 v ((h j).2 i y)).eq_or_lt with rfl | y
          · simp
          · simp [y, y.ne]; rfl) rfl)
    have := v407508 d K (fun _ => id) ⟨P, fun y => (h j).1 (by simpa [y] using (p 0).symm), (p _).trans (r j)⟩
    rwa [map_add, s', add_comm, add_eq_zero_iff_eq_neg] at this
  have := Matrix.det_of_upperTriangular (M := M⁻¹ * Matrix.of fun i j => δ i (f j)) fun i j (l : j < i) => by
    rw [k i j l.le, Matrix.one_apply_ne l.ne', neg_zero]
  simp only [k _ _ le_rfl, Matrix.one_apply_eq, Fin.prod_const, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv',
    inv_mul_eq_iff_eq_mul₀ z] at this
  exact ⟨(-1) ^ e, by simp, by rw [this]; push_cast; rw [mul_left_comm, ← mul_pow]; simp⟩
theorem w072617 {ι : Type} (s : Finset ι) {a : ι → ℂ} {L N : ℕ} {C : ℝ} (n : s.card ≤ N) (h : ∀ i ∈ s, w953472 t (L * N) C (a i))
    (σ : ℂ ≃+* ℂ) : ∃ S : Set (Fin e → ℂ), L * volume S ≤ 1 ∧ ∀ φ : ℂ ≃+* ℂ, (∀ x ∈ w340002, φ x = σ x) → ‖φ ∘ t‖ ≤ 1 → φ ∘ t ∉ S →
      ∀ i ∈ s, ‖φ (a i)‖ ≤ C := by
  choose! S s1 s2 using fun i m => h i m σ
  refine ⟨⋃ i ∈ s, S i, ?_, fun φ u v w i m => s2 i m φ u v fun y => w (Set.mem_biUnion m y)⟩
  rcases s.eq_empty_or_nonempty with rfl | o
  · simp
  obtain ⟨i, m, l⟩ := s.exists_max_image (fun i => volume (S i)) o
  refine le_trans ?_ (s1 i m)
  rw [Nat.cast_mul, mul_assoc]
  gcongr
  refine (measure_biUnion_finset_le s S).trans ((Finset.sum_le_card_nsmul _ _ _ l).trans ?_)
  rw [nsmul_eq_mul]
  gcongr

theorem w646030 (ld : w119352) (tb : w395854) : w554994 := fun e => by
  classical
  obtain ⟨c₁, ar⟩ := w004738.v447657 ld tb e
  obtain ⟨c₂, rk⟩ := w650980.w284787 e
  obtain ⟨c, hc⟩ := ((v921748.const e.factorial).mul ((((((v921748.v011996.add (.const 2)).pow c₂).add ((v921748.const 2).mul ((v921748.const e).mul
    ((v921748.const e).mul .v011996)))).add (.const 2)).pow c₁).pow e)).exists
  refine ⟨c, fun n Q Q₁ w ν B t x δ b F E₀ q g d hF hb fd w733344 w269440 h₀ w553964 => ?_⟩
  obtain ⟨E, _, m, l⟩ := w072863 d E₀ hF hb fd w733344 w269440
  have h := fun j => And.intro (h₀ j).2.2.2.1 (And.intro (h₀ j).2.2.1 (h₀ j).2.2.2.2)
  have z : ∀ j, (v156606 j (q j)).map (w337609 x) ≠ 0 := fun j y => (h j).2.1 ((w923951 _ x).symm.trans (by rw [y, Polynomial.coeff_zero]))
  have w022064 : ∀ j f, ((v156606 j (q j)).map (w337609 x)).eval f = 0 → w816339 Q x f := fun j f =>
    w272860 (z j) (w938581.1.trans (h j).1) fun n => (w938581.2 n).trans (h j).1
  refine ⟨fun O o => ?_, fun σ => ?_⟩
  · obtain ⟨f, r, a⟩ := w553964.1 O
    obtain ⟨ε, -, y⟩ := w881442 (δ := δ) (fun j => (h j).2) r
    have : (((Q.factorial ^ n * ν * Q.factorial : ℕ) : ℂ) • Matrix.of fun i j => δ i (f j) / f j).det ∈ O := by
      rw [Matrix.det_apply']
      exact sum_mem fun _ _ => mul_mem (intCast_mem _ _) (prod_mem fun j _ => (v791119 d E l (fun j => m _ (h₀ j).1)
        (w022064 j _ ((w702481 _ _ _).trans (r j)))).2 O o _ (mem_adjoin_simple_self E _) _)
    rw [Matrix.det_smul, Fintype.card_fin] at this
    convert mul_mem (mul_mem a (pow_mem this w)) (pow_mem (intCast_mem O ε) w) using 1
    rw [y, v231836]
    push_cast
    ring
  let R := Finset.univ.biUnion fun j => ((v156606 j (q j)).map (w337609 x)).roots.toFinset
  refine (w072617 (Finset.univ ×ˢ R) (a := fun i => δ i.1 i.2 / i.2) (N := e * (e * Q)) (by
    rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ ((Finset.card_biUnion_le_card_mul _ _ Q fun j _ => (Multiset.toFinset_card_le _).trans
      ((Polynomial.card_roots' _).trans (Polynomial.natDegree_map_le.trans (w938581.1.trans (h j).1)))).trans (by simp)))
    (fun i v => ar t δ _ _ _ _ d (rk _ t x (Q + Q₁) _ (fun j => w395087 (h₀ j).2.1 le_add_self) ((Finset.mem_biUnion.1 (Finset.mem_product.1 v).2).elim fun j y =>
      w395087 (w022064 j _ (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 y.2))) le_self_add))) σ).imp fun S s => ⟨s.1, fun φ u v w' => ?_⟩
  obtain ⟨f, r, a⟩ := w553964.2 φ
  obtain ⟨ε, e1, y⟩ := w881442 (δ := δ) (fun j => (h j).2) r
  have := Matrix.det_le (A := φ.toRingHom.mapMatrix (Matrix.of fun i j => δ i (f j) / f j)) (abv := NormedField.toAbsoluteValue ℂ)
    fun i j => s.2 φ u v w' (i, f j) (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _,
      Multiset.mem_toFinset.2 ((Polynomial.mem_roots (z j)).2 ((w702481 _ _ _).trans (r j)))⟩⟩)
  rw [← RingHom.map_det, Fintype.card_fin, nsmul_eq_mul] at this
  rw [y, show g * (ε * ((∏ j, f j) * v231836 δ f)) ^ w = g * (∏ j, f j) ^ w * (ε * v231836 δ f) ^ w by ring, map_mul, norm_mul, map_pow φ (_ * _),
    norm_pow, map_mul φ (ε : ℂ), norm_mul, map_intCast, Complex.norm_intCast, pow_mul]
  refine mul_le_mul a (pow_le_pow_left₀ (by positivity) ((mul_le_of_le_one_left (norm_nonneg _) (by exact_mod_cast e1)).trans
    (this.trans (le_trans ?_ ((le_abs_self _).trans (hc (Q + Q₁) (by positivity)))))) w) (by positivity) (by positivity)
  have w087246 : (Q : ℝ) ≤ Q + Q₁ := le_add_of_nonneg_right Q₁.cast_nonneg
  push_cast
  gcongr

end w581521.w632733.H.Y
