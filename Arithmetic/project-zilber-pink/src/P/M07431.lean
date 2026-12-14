import P.M38144
import P.M41650

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w569026.w617357
open Matrix Polynomial w581521.w964983.G Function Topology
open NormedSpace (exp)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {j α P E T : Matrix ι ι ℂ} {S : Set (Matrix ι ι ℂ)}
def w964983 {a b : Type} (A : ℝ → Matrix a b ℂ) : Prop := ∀ i k t, AnalyticAt ℝ (A · i k) t
theorem w964983.mul {a b c : Type} [Fintype b] {A : ℝ → Matrix a b ℂ} {B : ℝ → Matrix b c ℂ} (u : w964983 A) (v : w964983 B) :
    w964983 fun t => A t * B t := fun i k t => Finset.analyticAt_fun_sum _ fun l _ => (u i l t).mul (v l k t)
theorem w160093 {a b : Type} (A : Matrix a b ℂ) : w964983 fun _ => A := fun _ _ _ => analyticAt_const
theorem v899362 (s : ∀ x ∈ S, ∀ t : ℝ, t • x ∈ S) {B : Matrix ι ι ℂ} (h : B ∈ Submonoid.closure (exp '' S)) :
    ∃ A, w964983 A ∧ A 0 = 1 ∧ A 1 = B ∧ ∀ t, A t ∈ Submonoid.closure (exp '' S) := by
  induction h using Submonoid.closure_induction with
  | mem _ h =>
    obtain ⟨x, a, rfl⟩ := h
    refine ⟨fun t => exp (t • x), fun i k t => ?_, by simp, by simp, fun t => Submonoid.subset_closure ⟨_, s x a t, rfl⟩⟩
    open scoped Matrix.Norms.Operator in
    exact ((entryLinearMap ℝ ℂ i k).toContinuousLinearMap.analyticAt _).comp
      ((NormedSpace.exp_analytic _).comp (analyticAt_id.smul analyticAt_const))
  | one => exact ⟨_, w160093 1, rfl, rfl, fun _ => one_mem _⟩
  | mul _ _ _ _ a b =>
    obtain ⟨A, a, a0, rfl, a2⟩ := a; obtain ⟨B, b, w277002, rfl, w583709⟩ := b
    exact ⟨_, a.mul b, by simp [a0, w277002], rfl, fun t => mul_mem (a2 t) (w583709 t)⟩
open scoped ComplexOrder in
theorem v122109 (p : P * P = P) {A : ℝ → Matrix ι ι ℂ} (a : w964983 A) {t₀ : ℝ} (h : ∀ v, A t₀ *ᵥ P *ᵥ v = 0 → P *ᵥ v = 0) :
    ∃ φ : ℝ → ℂ, AnalyticOnNhd ℝ φ Set.univ ∧ φ t₀ ≠ 0 ∧ ∀ t, φ t ≠ 0 → ∀ v, A t *ᵥ P *ᵥ v = 0 → P *ᵥ v = 0 := by
  obtain ⟨N, X', X, rfl, u, -⟩ := w433583 P p
  refine ⟨fun t => ((A t₀ * X)ᴴ * (A t * X)).det, fun t _ => ?_, fun z => ?_, fun t z v e => ?_⟩
  · simp only [det_apply']
    exact Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul
      (Finset.analyticAt_fun_prod _ fun i _ => (w160093 _).mul (a.mul (w160093 X)) _ _ t)
  · obtain ⟨v, v0, e⟩ := exists_mulVec_eq_zero_iff.2 z
    have k : (X * X') *ᵥ X *ᵥ v = X *ᵥ v := by rw [mulVec_mulVec, Matrix.mul_assoc, u, Matrix.mul_one]
    have := h (X *ᵥ v) (by rw [k, mulVec_mulVec]; exact (conjTranspose_mul_self_mulVec_eq_zero _ _).1 e)
    exact v0 (by rw [← one_mulVec v, ← u, ← mulVec_mulVec, ← k, this, mulVec_zero])
  · rw [← mulVec_mulVec] at e ⊢
    rw [eq_zero_of_mulVec_eq_zero z (v := X' *ᵥ v) (by rw [← mulVec_mulVec, ← mulVec_mulVec, e, mulVec_zero]), mulVec_zero]
theorem w524161 (s : ∀ x ∈ S, Commute j x ∧ ∀ t : ℝ, t • x ∈ S) (p : P * P = P) (jp : Commute j P) (w403562 : j * (j * P) = -P)
    (w022695 : Commute j E) (H : ∀ B ∈ Submonoid.closure (exp '' S), ∃ v, v ≠ 0 ∧ P *ᵥ v = v ∧ E *ᵥ B *ᵥ v = 0) :
    ∃ ε : ℂ, ε * ε = -1 ∧ ∀ B ∈ Submonoid.closure (exp '' S), ∃ v, v ≠ 0 ∧ P *ᵥ v = v ∧ j *ᵥ v = ε • v ∧ E *ᵥ B *ᵥ v = 0 := by
  by_contra! n
  let Q := fun ε : ℂ => (2 : ℂ)⁻¹ • (P - ε • (j * P))
  have q : ∀ ε, ε * ε = -1 → P * Q ε = Q ε ∧ j * Q ε = ε • Q ε := fun ε e =>
    ⟨by simp only [Q, Matrix.mul_smul, Matrix.mul_sub, ← Matrix.mul_assoc, ← jp.eq, p]; rw [Matrix.mul_assoc, p], by
      simp only [Q, Matrix.mul_smul, Matrix.mul_sub, w403562]
      rw [smul_comm ε, smul_sub ε, smul_smul, e]; congr 1; simp only [smul_neg, neg_smul, one_smul, sub_neg_eq_add, add_comm]⟩
  have qq : ∀ ε, ε * ε = -1 → Q ε * Q ε = Q ε := fun ε e => by
    show ((2 : ℂ)⁻¹ • (P - ε • (j * P))) * Q ε = Q ε
    rw [Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc, (q ε e).1, (q ε e).2, smul_smul, e]; module
  have w674330 := Complex.I_mul_I
  have w399631 : -Complex.I * -Complex.I = -1 := (neg_mul_neg _ _).trans w674330
  obtain ⟨B, b, hb⟩ := n _ w674330
  obtain ⟨B', b', hb'⟩ := n _ w399631
  obtain ⟨A, a, a0, rfl, a2⟩ := v899362 (fun x h => (s x h).2) b
  obtain ⟨A', a', w308026, rfl, a2'⟩ := v899362 (fun x h => (s x h).2) b'
  have c : w964983 fun t => E * (A (1 - t) * A' t) := (w160093 E).mul (.mul (fun i k t => (a i k _).comp (analyticAt_const.sub analyticAt_id)) a')
  obtain ⟨φ, w085608, f1, f2⟩ := v122109 (qq _ w674330) c (t₀ := 0) fun v e => by_contra fun z => hb _ z (by rw [mulVec_mulVec, (q _ w674330).1])
    (by rw [mulVec_mulVec, (q _ w674330).2, smul_mulVec]) (by simpa only [sub_zero, w308026, mul_one, mulVec_mulVec, mul_assoc] using e)
  obtain ⟨φ', w586492, g1, g2⟩ := v122109 (qq _ w399631) c (t₀ := 1) fun v e => by_contra fun z => hb' _ z (by rw [mulVec_mulVec, (q _ w399631).1])
    (by rw [mulVec_mulVec, (q _ w399631).2, smul_mulVec]) (by simpa only [sub_self, a0, one_mul, mulVec_mulVec, mul_assoc] using e)
  refine (w085608.eq_zero_or_eq_zero_of_mul_eq_zero w586492 (fun t _ => by_contra fun z => ?_) isPreconnected_univ).elim
    (fun h => f1 (h _ trivial)) fun h => g1 (h _ trivial)
  have m := mul_mem (a2 (1 - t)) (a2' t)
  obtain ⟨v, v0, w165243, e⟩ := H _ m
  have w555825 : Commute j (A (1 - t) * A' t) := Submonoid.closure_induction (fun _ ⟨x, h, e⟩ => e ▸ (s x h).1.exp_right)
    (.one_right _) (fun _ _ _ _ => .mul_right) m
  have w827376 : ∀ ε, Q ε *ᵥ v = (2 : ℂ)⁻¹ • (v - ε • j *ᵥ v) := fun ε => by
    simp only [Q, smul_mulVec, sub_mulVec, ← mulVec_mulVec, w165243]
  have k : ∀ ε, (E * (A (1 - t) * A' t)) *ᵥ Q ε *ᵥ v = 0 := fun ε => by
    rw [mulVec_mulVec] at e
    rw [w827376, mulVec_smul, mulVec_sub, mulVec_smul, mulVec_mulVec, ← (w022695.mul_right w555825).eq, ← mulVec_mulVec v j, e]; simp
  have w456038 := f2 t (left_ne_zero_of_mul z) v (k _)
  have w475049 := g2 t (right_ne_zero_of_mul z) v (k _)
  rw [w827376] at w456038 w475049
  exact v0 (by linear_combination (norm := module) w456038 + w475049)

theorem w361913 {s : Finset ℂ} (h : ∀ l ∈ s, ∃ w, w ≠ 0 ∧ α *ᵥ w = l • w ∧ P *ᵥ w = w ∧ E *ᵥ w = 0 ∧ T *ᵥ w = 0) :
    (E * P).rank + s.card ≤ P.rank ∧ (P.rank ≤ (E * P).rank + s.card → ∀ v, P *ᵥ v = v → E *ᵥ v = 0 → T *ᵥ v = 0) := by
  choose! w w579066 w247127 w187560 w850106 w392929 using h
  let R := LinearMap.range P.mulVecLin
  have e : (E * P).rank + Module.finrank ℂ ↥(R ⊓ LinearMap.ker E.mulVecLin) = P.rank := by
    rw [← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq, Matrix.rank, mulVecLin_mul, LinearMap.range_comp,
      ← LinearMap.range_domRestrict, ← LinearMap.ker_domRestrict]
    exact LinearMap.finrank_range_add_finrank_ker _
  have c := finrank_span_eq_card (Module.End.eigenvectors_linearIndependent α.mulVecLin (s : Set ℂ) (fun l => w l)
    fun l => ⟨Module.End.mem_eigenspace_iff.2 (w247127 l l.2), w579066 l l.2⟩)
  rw [show Fintype.card (s : Set ℂ) = s.card by simp] at c
  have l : Submodule.span ℂ (Set.range fun l : (s : Set ℂ) => w l) ≤ R ⊓ LinearMap.ker E.mulVecLin :=
    Submodule.span_le.2 (Set.forall_mem_range.2 fun l => ⟨⟨_, w187560 l l.2⟩, w850106 l l.2⟩)
  have l' := Submodule.finrank_mono l
  refine ⟨by omega, fun k v a b => (Submodule.span_le (p := LinearMap.ker T.mulVecLin)).2 
    (Set.forall_mem_range.2 fun l : (s : Set ℂ) => w392929 l l.2)
    ((Submodule.eq_of_le_of_finrank_le l (by omega)).ge ⟨⟨v, a⟩, b⟩)⟩

theorem ev {κ : Type} {Z : Matrix ι κ ℂ} {l : ℂ} (h : α * Z = l • Z) (q : ℂ[X]) : aeval α q * Z = q.eval l • Z := by
  induction q using Polynomial.induction_on with
  | C a => simp [Algebra.algebraMap_eq_smul_one]
  | add p q a b => rw [map_add, Matrix.add_mul, a, b, eval_add, add_smul]
  | monomial n a i => rw [pow_succ, ← mul_assoc, map_mul, aeval_X, Matrix.mul_assoc, h, Matrix.mul_smul, i, smul_smul, eval_mul_X,
      mul_comm]
theorem w267604 {v : ι → ℂ} {l : ℂ} (h : α *ᵥ v = l • v) (q : ℂ[X]) : aeval α q *ᵥ v = q.eval l • v := funext fun i =>
  congrFun₂ (ev (Z := of fun i (_ : Unit) => v i) (Matrix.ext fun i _ => congrFun h i) q) i ()
theorem w902978 (p : P * P = P) : P.trace = P.rank := by
  obtain ⟨N, X', X, rfl, u, -⟩ := w433583 P p
  have := (rank_mul_le_left (X' * (X * X')) X).trans (rank_mul_le_right _ _)
  rw [← Matrix.mul_assoc, u, Matrix.one_mul, u, rank_one] at this
  rw [trace_mul_comm, u, trace_one, this.antisymm ((rank_mul_le_left _ _).trans (rank_le_card_width _))]
def w071842 (α : Matrix ι ι ℂ) (l : ℂ) (P : Matrix ι ι ℂ) : Prop := α * P = l • P ∧ ∃ q : ℂ[X], aeval α q = P ∧ q.eval l = 1
theorem w071842.w067924 {l : ℂ} (h : w071842 α l P) (c : Commute T α) : Commute T P := by
  obtain ⟨-, q, rfl, -⟩ := h
  exact Algebra.commute_of_mem_adjoin_singleton_of_commute (aeval_mem_adjoin_singleton ℂ α) c
theorem w071842.mul {l : ℂ} (h : w071842 α l P) (k : w071842 α l E) : P * E = E := by
  obtain ⟨-, q, rfl, e⟩ := h
  rw [ev k.1, e, one_smul]
theorem w071842.eq {l : ℂ} (h : w071842 α l P) (k : w071842 α l E) : P = E := by
  rw [← h.mul k, (k.w067924 (h.w067924 (.refl α)).symm).eq, k.mul h]
theorem w071842.map {l : ℂ} (h : w071842 α l P) (σ : ℂ →+* ℂ) (f : α.map σ = α) : w071842 α (σ l) (P.map σ) := by
  obtain ⟨a, q, rfl, e⟩ := h
  refine ⟨?_, q.map σ, ?_, by rw [eval_map, eval₂_hom, e, map_one]⟩
  · conv_lhs => rw [← f]
    rw [f, show α * (aeval α q).map σ = (α * aeval α q).map σ by rw [Matrix.map_mul, f], a]; ext; simp
  · exact (congrArg (aeval · (q.map σ)) f).symm.trans (map_aeval_eq_aeval_map (ψ := σ.mapMatrix)
      (by ext c i k; simp [algebraMap_matrix_apply, apply_ite σ]) q α).symm
theorem w891608 {f : ℚ[X]} (ir : Irreducible f) (w097175 : f.Monic) (z : aeval α f = 0) : ∃ (s : Finset ℂ) (p : ℂ → Matrix ι ι ℂ),
    s.card = f.natDegree ∧ s.Nonempty ∧ ∑ l ∈ s, p l = 1 ∧ ∀ l ∈ s, w071842 α l (p l) ∧ starRingEnd ℂ l ∈ s ∧ (l = 0 → α = 0) ∧
      ∀ l' ∈ s, ∃ σ : ℂ →+* ℂ, σ l = l' := by
  let g := f.map (algebraMap ℚ ℂ)
  let s : Finset ℂ := ⟨g.roots, nodup_roots ir.separable.map⟩
  have c : s.card = f.natDegree := IsAlgClosed.card_roots_eq_natDegree.trans (natDegree_map _)
  have n : s.Nonempty := Finset.card_pos.1 (c ▸ ir.natDegree_pos)
  have m : ∀ l, l ∈ s ↔ aeval l f = 0 := fun l => (mem_roots (w097175.map _).ne_zero).trans (by rw [IsRoot, eval_map_algebraMap])
  have e : Lagrange.nodal s id = g := prod_multiset_X_sub_C_of_monic_of_roots_card_eq (w097175.map _) IsAlgClosed.card_roots_eq_natDegree
  refine ⟨s, fun l => aeval α (Lagrange.basis s id l), c, n, by rw [← map_sum, Lagrange.sum_basis (Set.injOn_id _) n, map_one],
    fun l h => ⟨⟨?_, _, rfl, Lagrange.eval_basis_self (v := id) (Set.injOn_id _) h⟩, (m _).2 ?_, fun w702372 => ?_, fun l' h' => ?_⟩⟩
  · have : aeval α ((X - C l) * Lagrange.basis s id l) = 0 := by
      rw [Lagrange.basis_eq_prod_sub_inv_mul_nodal_div h, ← Lagrange.nodal_erase_eq_nodal_div h, mul_left_comm,
        show (X - C l) * _ = _ from (Lagrange.nodal_eq_mul_nodal_erase (v := id) h).symm, e, map_mul, aeval_map_algebraMap, z, mul_zero]
    rwa [map_mul, map_sub, aeval_X, aeval_C, sub_mul, ← Algebra.smul_def, sub_eq_zero] at this
  · exact (aeval_algHom_apply (starRingEnd ℂ).toRatAlgHom l f).trans (by rw [(m l).1 h, map_zero])
  · rwa [minpoly.eq_of_irreducible_of_monic ir ((m l).1 h) w097175, w702372, minpoly.zero, aeval_X] at z
  · have := Fact.mk ir
    obtain ⟨σ, k⟩ := w851932.ext (AdjoinRoot.lift (algebraMap ℚ ℂ) l ((m l).1 h)) (AdjoinRoot.lift (algebraMap ℚ ℂ) l' ((m l').1 h'))
    exact ⟨σ, (congrArg σ (AdjoinRoot.lift_root _).symm).trans ((k _).trans (AdjoinRoot.lift_root _))⟩
theorem rel {s : Finset ℂ} {ε : ℂ → ℂ} (h : ∀ l ∈ s, starRingEnd ℂ l ∈ s ∧ starRingEnd ℂ (ε (starRingEnd ℂ l)) = ε l) :
    ∃ Q : ℝ[X], ∀ l ∈ s, (Q.map (algebraMap ℝ ℂ)).eval l = ε l := by
  let q := Lagrange.interpolate s id ε
  have e : ∀ l ∈ s, q.eval l = ε l := fun l k => Lagrange.eval_interpolate_at_node (v := id) ε (Set.injOn_id _) k
  obtain ⟨Q, k⟩ := (mem_lifts _).1 ((lifts_iff_coeff_lifts (f := algebraMap ℝ ℂ) (C 2⁻¹ * (q + q.map (starRingEnd ℂ)))).2 fun n =>
    ⟨(q.coeff n).re, by simp [Complex.add_conj]⟩)
  refine ⟨Q, fun l a => ?_⟩
  rw [k, eval_mul, eval_C, eval_add, e l a, eval_map, ← Complex.conj_conj l, eval₂_hom, e _ (h l a).1, (h l a).2, Complex.conj_conj]
  ring
theorem v807956 (J : Matrix ι ι ℝ) : ∀ᶠ T in 𝓝 (0 : Matrix ι ι ℝ), Commute J (exp T) → Commute J T := by
  obtain ⟨c, h⟩ := J.finite_spectrum.exists_notMem
  have u : IsUnit (algebraMap ℝ _ c - J) := not_not.1 h
  have i := (isUnit_iff_isUnit_det _).1 u
  open scoped Matrix.Norms.Operator in
  obtain ⟨g, e⟩ : ∃ g : _ → Matrix ι ι ℝ, ∀ᶠ T in 𝓝 (0 : Matrix ι ι ℝ), g (exp T) = T :=
    ⟨_, HasStrictFDerivAt.eventually_left_inverse (f' := .refl ℝ _) hasStrictFDerivAt_exp_zero⟩
  filter_upwards [e, (Continuous.tendsto' (f := fun T => (algebraMap ℝ _ c - J) * T * (algebraMap ℝ _ c - J)⁻¹) (by fun_prop) 0 0
    (by simp)).eventually e] with T a b k
  rw [Matrix.exp_conj _ _ u, (Commute.sub_left (Algebra.commute_algebraMap_left c _) k).eq, mul_nonsing_inv_cancel_right _ _ i, a] at b
  have := congrArg (· * (algebraMap ℝ _ c - J)) b
  simp only [nonsing_inv_mul_cancel_right _ _ i] at this
  simp only [mul_sub, sub_mul, Algebra.commutes, sub_right_inj] at this
  exact this.symm
end w581521.w569026.w617357
