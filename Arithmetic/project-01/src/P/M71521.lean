import P.M12102
import P.M50732
import P.M68165
import P.M82021
import P.M86976
import P.M23913

namespace w595962

open MvPolynomial Matrix w242173.K

section
variable {σ R : Type} [CommRing R] [Algebra ℂ R]

private theorem w707222 {B : Type} [CommRing B] [Algebra ℂ B] [Algebra B R] [IsScalarTower ℂ B R]
    {s : Set R} (hs : ∀ x ∈ s, IsIntegral B x) {t : R} (ht : IsIntegral (Algebra.adjoin ℂ s) t) :
    IsIntegral B t := by
  have le : Algebra.adjoin ℂ s ≤ (integralClosure B R).restrictScalars ℂ := Algebra.adjoin_le hs
  refine isIntegral_trans (A := integralClosure B R) t ?_
  exact IsIntegral.map_of_comp_eq (T := integralClosure B R) (Subalgebra.inclusion le).toRingHom
    (RingHom.id R) rfl ht

private theorem w581460 [IsDomain R] {w : σ → R} (hw : AlgebraicIndependent ℂ w) {t : R}
    (ht : IsIntegral (Algebra.adjoin ℂ (Set.range w)) t) {Q : MvPolynomial (Option σ) ℂ} (ne : Q ≠ 0) {r : ℕ}
    (deg : Q.totalDegree ≤ r) (zero : aeval (fun o => o.elim t w) Q = 0) :
    ∃ G : Polynomial (MvPolynomial σ ℂ), G.Monic ∧ G.natDegree ≤ r ∧
      G.eval₂ (aeval w : MvPolynomial σ ℂ →ₐ[ℂ] R).toRingHom t = 0 := by
  let : Algebra (MvPolynomial σ ℂ) R := (aeval w : MvPolynomial σ ℂ →ₐ[ℂ] R).toRingHom.toAlgebra
  have eq : ∀ b, algebraMap (MvPolynomial σ ℂ) R b = aeval w b := fun _ => rfl
  have : IsScalarTower ℂ (MvPolynomial σ ℂ) R := IsScalarTower.of_algebraMap_eq fun c => by simp [eq]
  have : FaithfulSMul (MvPolynomial σ ℂ) R := (faithfulSMul_iff_algebraMap_injective _ _).2 hw
  have int : IsIntegral (MvPolynomial σ ℂ) t := by
    refine w707222 ?_ ht
    rintro _ ⟨j, rfl⟩
    have := isIntegral_algebraMap (R := MvPolynomial σ ℂ) (A := R) (x := X j)
    rwa [eq, aeval_X] at this
  have root : Polynomial.aeval t (optionEquivLeft ℂ σ Q) = 0 := by
    rw [← zero]
    refine AlgHom.congr_fun (φ₁ := ((Polynomial.aeval t).restrictScalars ℂ).comp (optionEquivLeft ℂ σ).toAlgHom)
      (φ₂ := aeval fun o => o.elim t w) ?_ Q
    ext o
    cases o <;> simp [eq]
  refine ⟨minpoly _ t, minpoly.monic int, ?_, minpoly.aeval _ t⟩
  refine (Polynomial.natDegree_le_of_dvd (minpoly.isIntegrallyClosed_dvd int root) (by simpa using ne)).trans ?_
  rw [natDegree_optionEquivLeft]
  exact (degreeOf_le_totalDegree _ _).trans deg

private theorem w747149 [IsDomain R] [Fintype σ] {m : ℕ} {w : Fin m → R}
    (hw : ∀ x : R, IsIntegral (Algebra.adjoin ℂ (Set.range w)) x) {v : σ → R} (w573381 : AlgebraicIndependent ℂ v) :
    Fintype.card σ ≤ m := by
  have : Algebra.IsIntegral (Algebra.adjoin ℂ (Set.range w)) R := ⟨hw⟩
  have := w573381.cardinalMk_le_trdeg.trans
    ((Algebra.IsAlgebraic.trdeg_le_cardinalMk ℂ (Set.range w)).trans Cardinal.mk_range_le)
  simpa using this

theorem w983757 [IsDomain R] [Fintype σ] (x : σ → R) {κ : Type} (l : κ → σ → ℂ)
    (h : ∀ y : σ → ℂ, (∀ (Q : MvPolynomial σ ℂ) d, Q.IsHomogeneous d → aeval x Q = 0 → eval y Q = 0) →
      (∀ j, l j ⬝ᵥ y = 0) → y = 0) (i : σ) :
    IsIntegral (Algebra.adjoin ℂ (Set.range fun j => ∑ i, l j i • x i)) (x i) := by
  let K := FractionRing R
  set B := Algebra.adjoin ℂ (Set.range fun j => ∑ i, l j i • x i)
  rw [← isIntegral_algebraMap_iff (B := K)]
  by_contra hi
  obtain ⟨W, hW, hy⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosure B K).toSubring) hi
  have mem : ∀ b ∈ B, algebraMap R K b ∈ W := fun b hb => hW (isIntegral_algebraMap (x := (⟨b, hb⟩ : B)))
  have := Nonempty.intro i
  obtain ⟨j, hj⟩ := Finite.exists_max fun j => W.valuation (algebraMap R K (x j))
  have lt := (not_le.1 (mt (W.valuation_le_one_iff _).1 hy)).trans_le (hj i)
  have pos := zero_lt_one.trans lt
  let φ : MvPolynomial σ ℂ →+* W := eval₂Hom ((algebraMap ℂ K).codRestrict W fun c => mem _ (B.algebraMap_mem c))
    fun i => ⟨(algebraMap R K (x j))⁻¹ * algebraMap R K (x i), (W.valuation_le_one_iff _).1 (by
      rw [map_mul, map_inv₀, inv_mul_le_one₀ pos]
      exact hj i)⟩
  have hφ : ∀ (Q : MvPolynomial σ ℂ) d, Q.IsHomogeneous d →
      (φ Q : K) = (algebraMap R K (x j))⁻¹ ^ d * algebraMap R K (aeval x Q) := fun Q d hQ => by
    rw [← aeval_algebraMap_apply, aeval_def, ← w123946.w607291 hQ]
    exact map_eval₂Hom _ _ W.subtype Q
  obtain ⟨m, hm, le⟩ := Ideal.exists_le_maximal _
    (Ideal.comap_ne_top φ (IsLocalRing.maximalIdeal.isMaximal W).ne_top)
  obtain ⟨y, rfl⟩ := isMaximal_iff_eq_vanishingIdeal_singleton.1 hm
  have zero : ∀ Q, W.valuation (φ Q) < 1 → eval y Q = 0 := fun Q k => le ((W.valuation_lt_one_iff _).2 k) y rfl
  have e := zero (X j - 1) (by simp [φ, inv_mul_cancel₀ (W.valuation.pos_iff.1 pos)])
  have lin : ∀ k, l k ⬝ᵥ y = 0 := fun k => by
    refine Eq.trans ?_ (zero (∑ i, C (l k i) * X i) ?_)
    · rw [map_sum]
      exact Finset.sum_congr rfl fun i _ => ((map_mul _ _ _).trans (congrArg₂ _ (eval_C _) (eval_X _))).symm
    · rw [hφ _ 1 (IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ i), pow_one, map_mul, map_inv₀,
        inv_mul_lt_one₀ pos]
      exact ((W.valuation_le_one_iff _).2 (mem _ (Algebra.subset_adjoin ⟨k, by simp [Algebra.smul_def]⟩))).trans_lt lt
  rw [h y (fun Q d hQ k => zero Q (by simp [hφ Q d hQ, k])) lin] at e
  simp at e

end

theorem w307968 {A ι : Type} {p : A → ι → ℂ} (a₀ : A) (prime : ∀ Q Q' : MvPolynomial ι ℂ,
      (∀ a, eval (p a) (Q * Q') = 0) → (∀ a, eval (p a) Q = 0) ∨ ∀ a, eval (p a) Q' = 0) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra ℂ R) (x : ι → R) (ε : A → R →ₐ[ℂ] ℂ),
      Algebra.adjoin ℂ (Set.range x) = ⊤ ∧ (∀ a i, ε a (x i) = p a i) ∧ ∀ y, (∀ a, ε a y = 0) → y = 0 := by
  let I : Ideal (MvPolynomial ι ℂ) := ⨅ a, RingHom.ker (eval (p a))
  have mem : ∀ Q, Q ∈ I ↔ ∀ a, eval (p a) Q = 0 := fun Q => by simp only [I, Ideal.mem_iInf, RingHom.mem_ker]
  have : I.IsPrime := ⟨fun h => one_ne_zero ((map_one _).symm.trans ((mem 1).1 (h ▸ Submodule.mem_top) a₀)),
    fun h => by simpa only [mem] using prime _ _ ((mem _).1 h)⟩
  refine ⟨_ ⧸ I, inferInstance, inferInstance, inferInstance, Ideal.Quotient.mkₐ ℂ I ∘ X,
    fun a => Ideal.Quotient.liftₐ I (aeval (p a)) fun Q k => (mem Q).1 k a, ?_, fun a i => aeval_X _ i, fun y k => ?_⟩
  · rw [Set.range_comp, ← AlgHom.map_adjoin, adjoin_range_X, Algebra.map_top]
    exact (AlgHom.range_eq_top _).2 (Ideal.Quotient.mkₐ_surjective ℂ I)
  · obtain ⟨Q, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((mem Q).2 k)

theorem w916660 {A ι τ : Type} [Fintype ι] [Fintype τ] {p : A → ι → ℂ} {r n : ℕ} (a₀ : A)
    (prime : ∀ Q Q' : MvPolynomial ι ℂ, (∀ a, eval (p a) (Q * Q') = 0) →
      (∀ a, eval (p a) Q = 0) ∨ ∀ a, eval (p a) Q' = 0)
    {e : τ → ι} (free : ∀ Q : MvPolynomial τ ℂ, (∀ a, eval (p a ∘ e) Q = 0) → Q = 0)
    (dependent : ∀ L : Matrix (Option τ) ι ℂ, ∃ Q : MvPolynomial (Option τ) ℂ, Q ≠ 0 ∧ Q.totalDegree ≤ r ∧
      ∀ a, eval (L *ᵥ p a) Q = 0) {l : Matrix (Fin n) ι ℂ}
    (finite : ∀ y : ι → ℂ, (∀ (Q : MvPolynomial ι ℂ) d, Q.IsHomogeneous d → (∀ a, eval (p a) Q = 0) → eval y Q = 0) →
      l *ᵥ y = 0 → y = 0) {u : ι → ℂ} {b : Fin n → ℂ} {U : Finset ℂ}
    (hU : ∀ x ∈ U, ∃ a, l *ᵥ p a = b ∧ u ⬝ᵥ p a = x) : U.card ≤ r := by
  obtain ⟨R, _, _, _, x, ε, top, hx, ext⟩ := w307968 a₀ prime
  have value : ∀ {κ : Type} (v : κ → R) (Q : MvPolynomial κ ℂ) a, ε a (aeval v Q) = eval (fun k => ε a (v k)) Q :=
    fun v Q a => AlgHom.congr_fun (comp_aeval v (ε a)) Q
  have linear : ∀ (u : ι → ℂ) a, ε a (∑ i, u i • x i) = u ⬝ᵥ p a := fun u a => by simp [hx, dotProduct]
  obtain ⟨m, w, span, ind, int⟩ := w401794 n fun j => ∑ i, l j i • x i
  have all : ∀ y : R, IsIntegral (Algebra.adjoin ℂ (Set.range w)) y := fun y => by
    refine w707222 (s := Set.range x) ?_
      (isIntegral_algebraMap (x := (⟨y, top.ge trivial⟩ : Algebra.adjoin ℂ (Set.range x))))
    rintro _ ⟨i, rfl⟩
    exact w707222 (by rintro _ ⟨j, rfl⟩; exact int j) (w983757 x l (fun y k k' =>
      finite y (fun Q d hQ z => k Q d hQ (ext _ fun a => by simpa only [value, hx] using z a)) (funext k')) i)
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun ℂ).1 (span j)
  have hw : ∀ j a, ε a (w j) = (c j ᵥ* l) ⬝ᵥ p a := fun j a => by
    simp only [← hc, ← dotProduct_mulVec, map_sum (ε a) fun k => c j k • _, map_smul, linear]
    rfl
  have le : m ≤ Fintype.card τ := by
    by_contra lt
    obtain ⟨f⟩ : Nonempty (Option τ ↪ Fin m) :=
      Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_option, Fintype.card_fin]; omega)
    obtain ⟨Q, h₁, -, h₃⟩ := dependent (.of fun o => c (f o) ᵥ* l)
    refine h₁ (algebraicIndependent_iff.1 (ind.comp f f.injective) Q (ext _ fun a => ?_))
    simp only [value, Function.comp_apply, hw]
    exact h₃ a
  let g : τ ≃ Fin m := Fintype.equivFinOfCardEq (le_antisymm (w747149 all (v := x ∘ e)
    (algebraicIndependent_iff.2 fun Q h => free Q fun a => by
      simpa only [value, Function.comp_def, hx, map_zero] using congrArg (ε a) h)) le)
  obtain ⟨Q, h₁, h₂, h₃⟩ := dependent (.of fun o => o.elim u fun k => c (g k) ᵥ* l)
  obtain ⟨G, monic, deg, root⟩ := w581460 (ind.comp g g.injective) (t := ∑ i, u i • x i)
    (by rw [g.surjective.range_comp]; exact all _) h₁ h₂ (ext _ fun a => (value _ Q a).trans
      ((congrArg (eval · Q) (funext fun o => by cases o; exacts [linear u a, hw _ a])).trans (h₃ a)))
  have monic' := monic.map (eval fun k => c (g k) ⬝ᵥ b)
  refine (Polynomial.card_le_degree_of_subset_roots fun y hy => (Polynomial.mem_roots monic'.ne_zero).2 ?_).trans
    (Polynomial.natDegree_map_le.trans deg)
  obtain ⟨a, rfl, rfl⟩ := hU y hy
  have := Polynomial.hom_eval₂ G (aeval (w ∘ g)).toRingHom (ε a).toRingHom (∑ i, u i • x i)
  rw [root, map_zero] at this
  rw [Polynomial.IsRoot, Polynomial.eval_map, this, ← linear]
  congr 1
  exact RingHom.ext fun q => ((value _ q a).trans (by simp only [Function.comp_apply, hw, dotProduct_mulVec])).symm

variable {g r : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

private theorem w100347.w445927 (h : w100347 f Λ) (hp : v834990.w400591 f) :
    ∃ e : Option (Fin g) → ι, ∀ (Q : MvPolynomial (Option (Fin g)) ℂ) n, Q.IsHomogeneous n →
      (∀ z, eval (f z ∘ e) Q = 0) → Q = 0 := by
  refine v834990.w445927 (fun z => Matrix.of fun b j => j.elim (f z b) fun i => fderiv ℂ f z (Pi.single i 1) b) hp
    (fun n Q hQ Q₀ z j => ?_) fun z => w101943 fun v w573381 => ?_
  · obtain _ | i := j
    · have e := w080072 (x := fun s : ℝ => (1 + s : ℂ) • f z) (x' := f z) (t := 0)
        (fun b => by simpa using ((Complex.ofRealCLM.hasDerivAt (x := 0)).const_add 1).mul_const (f z b)) Q
      simp only [w310208 hQ, Q₀, mul_zero] at e
      simpa using e.unique (hasDerivAt_const _ _)
    · have d := w937230 h.differentiable z 0 (Pi.single i 1)
      rw [← Complex.ofReal_zero] at d
      have e := w080072 (fun b => (hasDerivAt_pi.1 d b).comp_ofReal) Q
      simp only [Q₀] at e
      simpa using e.unique (hasDerivAt_const _ _)
  · have hb : v none • f z + fderiv ℂ f z (fun i => v (some i)) = 0 := by
      rw [← w573381, ← Finset.univ_sum_single fun i => v (some i), map_sum]
      funext b
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_option, Matrix.of_apply, Option.elim, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_comm (f z b)]
      refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
      rw [← mul_one (v (some i)), ← smul_eq_mul, Pi.single_smul, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
        mul_one, mul_comm]
    have h1 := h.w808836 z _ (-v none) (by rw [neg_smul]; exact eq_neg_of_add_eq_zero_right hb)
    rw [h1, map_zero, add_zero] at hb
    funext j
    obtain _ | i := j
    · exact (smul_eq_zero.1 hb).resolve_right (h.ne_zero z)
    · exact congrFun h1 i

theorem w100347.v728609 (h : w100347 f Λ) (dependent : ∀ L : (ι → ℂ) →ₗ[ℂ] (Option (Option (Fin g)) → ℂ),
      ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous r ∧ ∀ z, eval (L (f z)) Q = 0) {S : Set (ι → ℂ)}
    {Z : Finset ((Fin g → ℂ) ⧸ Λ)} (w512847 : ∀ z : Fin g → ℂ, (z : _ ⧸ Λ) ∈ Z ↔ ∀ s ∈ S, s ⬝ᵥ f z = 0) : Z.card ≤ r := by
  classical
  have T : w239205.T.w457959 (RingHom.id ℂ) Λ f := ⟨h.differentiable, h.ne_zero, h.fibre, h.w808836, h.compact,
    fun z _ _ _ => ⟨1, f z, (one_smul _ _).symm⟩⟩
  obtain ⟨e, free⟩ := h.w445927 fun τ _ H hH => by
    have := Fintype.ofFinite τ
    have key : ∀ s : Finset τ, ∃ z, ∃ c : ℂ, eval (c • f z) (∏ t ∈ s, H t) ≠ 0 := fun s => by
      induction s using Finset.cons_induction with
      | empty => exact ⟨0, 1, by simp⟩
      | cons t s _ ih =>
        obtain ⟨z, -, c, -, -, k⟩ := T.w403806 ((hH t).2.imp fun z k => ⟨1, by rwa [one_smul]⟩) ih
        exact ⟨z, c, by rwa [Finset.prod_cons]⟩
    obtain ⟨z, c, k⟩ := key Finset.univ
    rw [map_prod, Finset.prod_ne_zero_iff] at k
    exact ⟨z, fun t => (hH t).1.elim fun n hn =>
      right_ne_zero_of_mul (w310208 hn c _ ▸ k t (Finset.mem_univ t))⟩
  have avoid : ∀ {α : Type} [Finite α] (v : α → ι → ℂ), (∀ a, v a ≠ 0) → ∃ t, ∀ a, t ⬝ᵥ v a ≠ 0 := fun v w573381 => by
    simpa [dotProduct_comm] using Module.Dual.exists_forall_ne_zero_of_forall_exists
      (fun a => dotProductBilin ℂ ℂ (v a)) fun a => not_forall.1 (mt (dotProduct_eq_zero _) (w573381 a))
  obtain ⟨t, ht⟩ := avoid (fun z : Z => f z.1.out) fun z => h.ne_zero _
  let v := fun z : Z => (t ⬝ᵥ f z.1.out)⁻¹ • f z.1.out
  obtain ⟨u, hu⟩ := avoid (fun z : {z : Z × Z // z.1 ≠ z.2} => v z.1.1 - v z.1.2) fun ⟨⟨z, z'⟩, k⟩ => by
    rw [Ne, sub_eq_zero, inv_smul_eq_iff₀ (ht z), smul_smul]
    exact fun q => k (Subtype.ext (by simpa using QuotientAddGroup.eq_iff_sub_mem.2 ((h.fibre _ _).1 ⟨_, q⟩)))
  obtain ⟨n, s, hs⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (Submodule.span ℂ S))
  have hS : ∀ y : ι → ℂ, (∀ s ∈ S, s ⬝ᵥ y = 0) ↔ ∀ j, s j ⬝ᵥ y = 0 := fun y => by
    have k := (Submodule.span_le (p := LinearMap.ker ((dotProductBilin ℂ ℂ).flip y))).symm.trans
      (hs ▸ Submodule.span_le (s := Set.range s))
    exact k.trans Set.range_subset_iff
  rw [← Fintype.card_coe, ← Finset.card_univ, ← Finset.card_image_of_injective (f := fun z => u ⬝ᵥ v z) _
    fun z z' k => by_contra fun ne => hu ⟨(z, z'), ne⟩ (by rw [dotProduct_sub]; exact sub_eq_zero.2 k)]
  refine w916660 (p := fun a : (Fin g → ℂ) × ℂ => a.2 • f a.1) (e := e) (l := .of (Fin.cons t s)) (u := u)
    (b := Fin.cons 1 0) 0 (fun Q Q' H => ?_) (fun Q H => ?_) (fun L => ?_) (fun y k k' => by_contra fun y₀ => ?_) ?_
  · by_contra! H'
    obtain ⟨z, _, c, _, _, hz⟩ := T.w403806 (Prod.exists.1 H'.1) (Prod.exists.1 H'.2)
    exact hz (H (z, c))
  · rw [← sum_homogeneousComponent Q]
    refine Finset.sum_eq_zero fun d hd => free _ d (homogeneousComponent_isHomogeneous d Q) fun z => ?_
    have : ∑ d ∈ Finset.range (Q.totalDegree + 1), Polynomial.monomial d (eval (f z ∘ e) (homogeneousComponent d Q)) =
        0 := Polynomial.funext fun c => by
      have := H (z, c)
      rw [← sum_homogeneousComponent Q, map_sum] at this
      rw [Polynomial.eval_finsetSum, Polynomial.eval_zero, ← this]
      exact Finset.sum_congr rfl fun d _ => (Polynomial.eval_monomial.trans (mul_comm _ _)).trans
        (w310208 (homogeneousComponent_isHomogeneous d Q) c _).symm
    simpa [Polynomial.coeff_monomial, Nat.lt_succ_iff.1 (Finset.mem_range.1 hd)] using congrArg (·.coeff d) this
  · obtain ⟨Q, Q₀, hQ, k⟩ := dependent L.mulVecLin
    exact ⟨Q, Q₀, hQ.totalDegree_le, fun a => by
      rw [mulVec_smul, w310208 hQ]
      exact mul_eq_zero_of_right _ (k _)⟩
  · obtain ⟨z, c, rfl⟩ := T.v417229 y₀ fun Q d hQ H => k Q d hQ fun a => by
      rw [w310208 hQ]
      exact mul_eq_zero_of_right _ (H _)
    rw [mulVec_smul, smul_eq_zero_iff_right (left_ne_zero_of_smul y₀)] at k'
    obtain ⟨d, hd⟩ := (h.fibre _ z).2 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' (z : _ ⧸ Λ)))
    refine ht ⟨z, (w512847 z).2 ((hS _).2 fun j => congrFun k' j.succ)⟩ ?_
    rw [hd, dotProduct_smul, show t ⬝ᵥ f z = 0 from congrFun k' 0, smul_zero]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, forall_apply_eq_imp_iff]
    refine fun z => ⟨(_, _), funext (Fin.cases ?_ fun j => ?_), rfl⟩
    · exact (dotProduct_smul _ _ _).trans (inv_mul_cancel₀ (ht z))
    · exact (dotProduct_smul _ _ _).trans (smul_eq_zero_of_right _ ((hS _).1 ((w512847 z.1.out).1 (by simp)) j))

end w595962
