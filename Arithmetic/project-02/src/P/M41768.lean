module
public import P.M82260
public import P.M60378
public import P.M00284
public import P.M35821
public import P.M79528
public import P.M59297
public import P.M45346

@[expose] public section

noncomputable section
namespace w387988.w430892.w320174
open MvPolynomial

section
variable (S : w192698) {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

def conj (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a))
    (D : Derivation S.E L L) : Derivation S.E L L where
  toFun x := s (D (s.symm x))
  map_add' x y := by simp
  map_smul' c x := by
    have hc : s.symm (algebraMap S.E L c) = algebraMap S.E L (σ.symm c) := by
      apply s.injective
      rw [hs, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    simp only [Algebra.smul_def, map_mul, hc, RingHom.id_apply]
    rw [← Algebra.smul_def, D.map_smul, Algebra.smul_def, map_mul, hs, RingEquiv.apply_symm_apply]
  map_one_eq_zero' := by simp
  leibniz' x y := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, map_mul, Derivation.leibniz, smul_eq_mul, map_add,
      RingEquiv.apply_symm_apply]

theorem v722547 (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a))
    (D : Derivation S.E L L) (x : L) : conj S s σ hs D x = s (D (s.symm x)) := rfl

theorem w358389 (s : L ≃+* L) (σ : S.E ≃+* S.E) (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a)) :
    Function.Surjective (conj S s σ hs) := by
  have hs' : ∀ a, s.symm (algebraMap S.E L a) = algebraMap S.E L (σ.symm a) := fun a => by
    apply s.injective
    rw [hs, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
  intro D
  refine ⟨conj S s.symm σ.symm hs' D, ?_⟩
  ext x
  simp [v722547]

theorem w389123 (D : Derivation S.E L L) (P : S.G.v294081 L) (a : Fin S.ω.g) :
    S.w911943 D P a = ∑ l, aeval (P.w045366 S.homogeneous) (S.ω.c a (P.w667821 S.homogeneous) l) *
      D (P.w045366 S.homogeneous l) := by
  simp only [w192698.w911943]
  rw [S.G.w326862 S.homogeneous a _ (P.w452371 S.homogeneous).2 (P.w452371 S.homogeneous).1]
  rfl

theorem w866150 (D D' : Derivation S.E L L) (P : S.G.v294081 L) :
    S.w911943 (D + D') P = S.w911943 D P + S.w911943 D' P := by
  funext a
  simp only [w389123, Pi.add_apply, Derivation.coe_add, mul_add, Finset.sum_add_distrib]

theorem w904248 (c : L) (D : Derivation S.E L L) (P : S.G.v294081 L) :
    S.w911943 (c • D) P = c • S.w911943 D P := by
  funext a
  simp only [w389123, Pi.smul_apply, Derivation.coe_smul, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

def w772536 (P : S.G.v294081 L) : Derivation S.E L L →ₗ[L] (Fin S.ω.g → L) where
  toFun D := S.w911943 D P
  map_add' D D' := w866150 S D D' P
  map_smul' c D := w904248 S c D P

theorem w733622 (s : L ≃ₐ[S.k] L) (σ : S.E ≃+* S.E)
    (hs : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a)) (D : Derivation S.E L L) (Q : S.G.v294081 L)
    (a : Fin S.ω.g) :
    S.w911943 (conj S s.toRingEquiv σ hs D) (S.G.map S.homogeneous (s : L →ₐ[S.k] L) Q) a =
      s (S.w911943 D Q a) := by
  simp only [w192698.w911943]
  exact S.G.w096168 S.homogeneous (s : L →ₐ[S.k] L) a _ _ (fun t => by
    simp [v722547]) Q

end

theorem w539989 {E : Type} [Field E] (σ : E ≃+* E) (j : ℕ) (a : E) : (σ ^ j) a = σ^[j] a := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih => rw [pow_succ, Function.iterate_succ_apply, ← ih]; rfl

theorem w454106 (S : w192698) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K]
    [IsScalarTower S.k S.E K] (P : S.G.v294081 K) (Γ : Subgroup (S.E ≃ₐ[S.k] S.E))
    (hΓ : ∀ τ ∈ Γ, ∀ p, p ∈ S.w213036 P ↔ S.v089970 τ p ∈ S.w213036 P) {σ : S.E ≃ₐ[S.k] S.E} (hσ : σ ∈ Γ)
    (b : S.G.v294081 S.E) : b ∈ S.w885065 P ↔ S.v089970 σ b ∈ S.w885065 P := by
  have hinv : ∀ τ ∈ Γ, ∀ b, b ∈ S.w885065 P → S.v089970 τ b ∈ S.w885065 P := by
    intro τ hτ b hb
    rw [S.w594019] at hb ⊢
    intro p hp
    have h1 : S.v089970 τ (S.v089970 τ⁻¹ p) = p := by
      rw [← Module.End.mul_apply, ← S.w963817, mul_inv_cancel, S.v834731, Module.End.one_apply]
    have h2 := hb _ ((hΓ τ⁻¹ (inv_mem hτ) p).1 hp)
    rw [← h1, ← map_add]
    exact (hΓ τ hτ _).1 h2
  refine ⟨hinv σ hσ b, fun h => ?_⟩
  have := hinv σ⁻¹ (inv_mem hσ) _ h
  rwa [← Module.End.mul_apply, ← S.w963817, inv_mul_cancel, S.v834731, Module.End.one_apply] at this

theorem w687247 : w320174 := by
  intro w099240 hSub w678242 w902584 w670215 w147258 S K _ _ _ _ P hP
  classical
  haveI : Algebra.IsAlgebraic S.k S.E := IsAlgClosure.isAlgebraic
  obtain ⟨F₀, hF₀, w114290, -⟩ := w099240 S K P
  obtain ⟨m, p, e, lam, -, hN, w605702⟩ := S.w308571 P
  set C : Set S.E := Set.range fun w925231 : Fin p × Fin S.ω.g => lam w925231.1 w925231.2 with hC
  haveI : Finite C := Set.finite_range _ |>.to_subtype
  haveI : FiniteDimensional S.k (IntermediateField.adjoin S.k C) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨F₀ ⊔ IntermediateField.adjoin S.k C, inferInstance, ?_⟩
  intro σ hσ Φ hΦ A hA w454955
  have w001928 : ∀ x ∈ F₀ ⊔ IntermediateField.adjoin S.k C, σ x = x := (IntermediateField.mem_fixingSubgroup_iff _ _).1 hσ
  have w732630 : σ ∈ F₀.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).2 fun x hx => w001928 x (le_sup_left (a := F₀) hx)
  have w895419 : ∀ b a, σ (lam b a) = lam b a := fun b a =>
    w001928 _ (le_sup_right (a := F₀) (IntermediateField.subset_adjoin S.k C ⟨(b, a), rfl⟩))
  have hstab := w454106 S P _ w114290 w732630
  obtain ⟨Ψ, hn, h0, hΨ⟩ := w131308 (S.v089970 σ) (S.w885065 P) hstab hΦ
  obtain ⟨𝒰, w109899, w312969⟩ := w868822 S P hA.2
  obtain ⟨L, _, _, _, _, g, γ, hgs, hg, hγ, hloc, w619246⟩ := w670215 S (S.G.v294081 S.E) 𝒰
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap S.E L).injective
  obtain ⟨s, hsg, w063976⟩ := w619246 σ
  have w036893 : ∀ a, s (algebraMap S.E L a) = algebraMap S.E L (σ a) := by
    intro a
    have := hsg (algebraMap S.E _ a)
    rw [AlgHom.commutes] at this
    have h2 : (fun i => σ ((algebraMap S.E (S.G.v294081 S.E → S.E)) a i)) = algebraMap S.E _ (σ a) := by
      funext i
      simp
    rw [this, h2, AlgHom.commutes]
  have hz := fun t {q} {e} (hq : MvPolynomial.IsHomogeneous q e) => w000302 S 𝒰 g hg γ hγ t hq
  set ξ := γ id with hξ
  have w704338 : P.w440010 S.E ξ := by
    intro q e hq h0
    rw [hz id hq]
    filter_upwards [w109899] with t ht
    exact hA.1 ht q e hq h0
  have w202950 : ξ.w440010 S.E P := by
    intro q e hq h0
    by_contra w713276
    rw [hz id hq] at h0
    obtain ⟨t, h1, h2⟩ := (h0.and (w312969 q e hq w713276)).exists
    exact h2 h1
  have w692779 : ∀ B ∈ 𝒰, S.w785189 (A ∩ B) P := by
    intro B hB q e hq h0
    refine w202950 q e hq ((hz id hq).2 ?_)
    filter_upwards [Filter.inter_mem w109899 hB] with t ht
    exact h0 t ht
  have w005232 : ∀ (u : S.G.v294081 S.E → S.G.v294081 S.E) (X : Set (S.G.v294081 S.E)), (∀ᶠ t in (𝒰 : Filter _), u t ∈ X) →
      S.w785189 X (γ u) := by
    intro u X hu q e hq h0
    rw [hz u hq]
    filter_upwards [hu] with t ht using h0 _ ht
  obtain ⟨f, w484438⟩ := w192698.v129616.w026673 S hP w704338 w202950
  let w065576 : ℕ → S.G.v294081 L := fun i => γ fun t => (S.v089970 σ ^ i) t
  have w458178 : w065576 0 = ξ := by
    simp only [w065576, pow_zero, Module.End.one_apply]
    rfl
  have w887682 : ∀ i, S.G.map S.homogeneous (s : L →ₐ[S.k] L) (w065576 i) = w065576 (i + 1) := by
    intro i
    simp only [w065576]
    rw [w063976]
    congr 1
    funext t
    rw [pow_succ', Module.End.mul_apply]
  have w225853 : ∀ b (v : Fin S.ω.g → S.E), (∃ D, S.w911943 D P = fun a => algebraMap S.E K (v a)) →
      ∑ a, lam b a * v a = 0 := by
    intro b v w573381
    have h1 := (hN v).1 w573381
    have := (w605702 S.E v).2 (by simpa using h1) b
    simpa [smul_eq_mul] using this
  have hrel : ∀ (D : Derivation S.E L L) b, ∑ i ∈ Finset.range (Ψ.natDegree + 1),
      (Ψ.coeff i : L) * ∑ a, lam b a • S.w911943 D (w065576 i) a = 0 := by
    intro D b
    have w754823 : S.w785189 (S.w885065 P : Set _) (γ fun t => Polynomial.aeval (S.v089970 σ) Ψ t) :=
      w005232 _ _ (by filter_upwards [w109899] with t ht using hΨ t (w454955 t ht))
    have w789970 := w678242 S K L P _ hP w754823 (lam b) (w225853 b) D
    have hsum : (γ fun t => Polynomial.aeval (S.v089970 σ) Ψ t) =
        ∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • w065576 i := by
      have : (fun t => Polynomial.aeval (S.v089970 σ) Ψ t) =
          ∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • fun t => (S.v089970 σ ^ i) t := by
        funext t
        simp [Polynomial.aeval_eq_sum_range, Finset.sum_apply, LinearMap.sum_apply]
      rw [this, map_sum]
      simp only [map_zsmul, w065576]
    rw [hsum] at w789970
    have w573381 : ∀ a, S.w911943 D (∑ i ∈ Finset.range (Ψ.natDegree + 1), Ψ.coeff i • w065576 i) a =
        ∑ i ∈ Finset.range (Ψ.natDegree + 1), (Ψ.coeff i : L) * S.w911943 D (w065576 i) a := by
      intro a
      simp only [w192698.w911943, map_sum, map_zsmul, zsmul_eq_mul]
    simp only [w573381, Finset.smul_sum, Finset.mul_sum] at w789970 ⊢
    rw [Finset.sum_comm] at w789970
    rw [← w789970]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    simp only [Algebra.smul_def]
    ring
  let W : Derivation S.E L L →ₗ[L] (Fin Ψ.natDegree × Fin p → L) :=
    { toFun := fun D ib => ∑ a, lam ib.2 a • S.w911943 D (w065576 ib.1) a
      map_add' := fun D D' => by
        funext ib
        simp only [w866150, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c D => by
        funext ib
        simp only [w904248, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
        exact Finset.sum_congr rfl fun a _ => by rw [Algebra.smul_def, Algebra.smul_def]; ring }
  set w980156 : L ≃+* L := s.toRingEquiv with w048101
  set σR : S.E ≃+* S.E := σ.toRingEquiv with w289206
  have w442657 : ∀ a, w980156 (algebraMap S.E L a) = algebraMap S.E L (σR a) := w036893
  have w030478 : ∀ b a (x : L), s (lam b a • x) = lam b a • s x := by
    intro b a x
    rw [Algebra.smul_def, map_mul, w036893, w895419, ← Algebra.smul_def]
  have hvs : ∀ D i a, s (S.w911943 D (w065576 i) a) = S.w911943 (conj S w980156 σR w442657 D) (w065576 (i + 1)) a := by
    intro D i a
    rw [← w887682, w733622 S s σR w036893]
  have w424931 : ∀ D, (fun ib => s (W D ib)) =
      ((w573890 Ψ p).map (algebraMap ℚ L)).mulVec (W (conj S w980156 σR w442657 D)) := by
    intro D
    funext ib
    rw [w027152]
    simp only [W, LinearMap.coe_mk, AddHom.coe_mk, map_sum, w030478, hvs]
    split_ifs with h
    · rfl
    · have hi : (ib.1 : ℕ) + 1 = Ψ.natDegree := by omega
      have hr := hrel (conj S w980156 σR w442657 D) ib.2
      rw [Finset.sum_range_succ, ← Fin.sum_univ_eq_sum_range (fun i => (Ψ.coeff i : L) *
        ∑ a, lam ib.2 a • S.w911943 (conj S w980156 σR w442657 D) (w065576 i) a), Polynomial.coeff_natDegree] at hr
      have hlead : (Ψ.leadingCoeff : L) ≠ 0 := by
        have : Ψ ≠ 0 := by
          rintro rfl
          simp at hn
        exact_mod_cast Polynomial.leadingCoeff_ne_zero.2 this
      rw [hi, eq_div_iff hlead]
      linear_combination hr
  have hT : ∀ v ∈ LinearMap.range W, ∃ u ∈ LinearMap.range W,
      (fun i => w980156 (v i)) = ((w573890 Ψ p).map (algebraMap ℚ L)).mulVec u := by
    rintro v ⟨D, rfl⟩
    exact ⟨W (conj S w980156 σR w442657 D), ⟨_, rfl⟩, w424931 D⟩
  have w891304 : ∀ a, ∃ j : ℕ, j ≠ 0 ∧ σR^[j] a = a := fun a => w053317 σ a
  have hE := w147258 S.E σR (fun a => by
    obtain ⟨j, hj, h⟩ := w891304 a
    exact ⟨j, hj, by rw [w539989]; exact h⟩) (Fin Ψ.natDegree × Fin p) (w573890 Ψ p)
    (w598844 p h0)
  obtain ⟨j, hj, w415066⟩ := w983538 σR (w573890 Ψ p) hE 𝒰 g hgs hg w980156 hsg
  obtain ⟨Y, w722820, w594193⟩ := w902584 S L Ψ.natDegree p (fun i => w065576 i) lam
  have w804392 : ∀ y ∈ Y, w980156^[j] y = y := by
    intro y hy
    rw [← w539989]
    refine w722820 (w980156 ^ j) (fun D => ?_) y hy
    obtain ⟨D', hD'⟩ := w415066 _ hT (W D) ⟨D, rfl⟩
    refine ⟨D', ?_⟩
    funext i
    rw [w539989]
    exact (congrFun hD' i).symm
  have w150941 : ∀ (D : Derivation S.E L L) (v : Fin p → S.E),
      (∀ b, ∑ a, lam b a • S.w911943 D ξ a = algebraMap S.E L (v b)) → ∀ b, v b = 0 := by
    intro D v w573381 b
    obtain ⟨u', hu'⟩ := w773106 lam v (S.w911943 D ξ) w573381
    have hk : ∀ b, ∑ a, lam b a • (fun a => S.w911943 D ξ a - algebraMap S.E L (u' a)) a = 0 := by
      intro b
      have h1 : ∑ a, lam b a • algebraMap S.E L (u' a) = algebraMap S.E L (v b) := by
        rw [← hu' b, map_sum]
        simp only [Algebra.smul_def, map_mul]
      simp only [smul_sub, Finset.sum_sub_distrib, w573381 b, h1, sub_self]
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun L).1 ((w605702 L _).1 hk)
    have w681963 : ∀ i, ∃ w770960 : Derivation S.E L L, S.w911943 w770960 ξ = fun a => algebraMap S.E L (e i a) := by
      intro i
      rw [← w484438]
      exact (S.w791428 f P (e i)).2 ((hN (e i)).2 (Submodule.subset_span ⟨i, rfl⟩))
    choose w770960 w793388 using w681963
    have hconst : S.w911943 (D - ∑ i, c i • w770960 i) (S.G.map S.homogeneous (f.restrictScalars S.k) P) =
        fun a => algebraMap S.E L (u' a) := by
      rw [w484438]
      change w772536 S ξ (D - ∑ i, c i • w770960 i) = _
      rw [map_sub, map_sum]
      simp only [map_smul]
      change S.w911943 D ξ - ∑ i, c i • S.w911943 (w770960 i) ξ = _
      simp only [w793388]
      rw [hc]
      funext a
      simp
    have w909123 := (hN u').1 ((S.w791428 f P u').1 ⟨_, hconst⟩)
    have := (w605702 S.E u').2 (by simpa using w909123) b
    rw [← hu' b]
    simpa [smul_eq_mul] using this
  have hpos : 0 < Ψ.natDegree := hn
  let i0 : Fin Ψ.natDegree := ⟨0, hpos⟩
  have hμ : ∀ b, ∀ v : Fin Ψ.natDegree × Fin p → S.E, (∃ D, W D = fun i => algebraMap S.E L (v i)) →
      ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i * v i = 0 := by
    rintro b v ⟨D, hD⟩
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    refine w150941 D (fun b' => v (i0, b')) (fun b' => ?_) b
    have := congrFun hD (i0, b')
    change ∑ a, lam b' a • S.w911943 D (w065576 0) a = _ at this
    rwa [w458178] at this
  choose w219439 tb yb halg hrep using fun b => w594193 _ (hμ b)
  have hw0 : ∀ b D, ∑ i, (fun i' => if i' = (i0, b) then (1 : S.E) else 0) i • W D i =
      ∑ a, lam b a • S.w911943 D ξ a := by
    intro b D
    simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    change ∑ a, lam b a • S.w911943 D (w065576 0) a = _
    rw [w458178]
  have hr : ∀ b D, ∑ a, lam b a • S.w911943 D ξ a = ∑ k, tb b k * D (yb b k) :=
    fun b D => (hw0 b D).symm.trans (hrep b D)
  let Z : Finset L := Finset.univ.biUnion fun b => Finset.univ.image (tb b) ∪ Finset.univ.image (yb b)
  obtain ⟨J, w513829, w988594⟩ := w046038 σR w891304 w980156 w442657 Y hj w804392 Z (by
    intro z hz
    simp only [Z, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at hz
    obtain ⟨b, ⟨k, rfl⟩ | ⟨k, rfl⟩⟩ := hz
    · exact (halg b k).1
    · exact (halg b k).2)
  have ht : ∀ b k, w980156^[J] (tb b k) = tb b k := fun b k => w988594 _ (Finset.mem_biUnion.2
    ⟨b, Finset.mem_univ _, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have hy : ∀ b k, w980156^[J] (yb b k) = yb b k := fun b k => w988594 _ (Finset.mem_biUnion.2
    ⟨b, Finset.mem_univ _, Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩)
  have w453135 : ∀ (J : ℕ) (D : Derivation S.E L L) a,
      S.w911943 ((conj S w980156 σR w442657)^[J] D) (w065576 J) a = w980156^[J] (S.w911943 D ξ a) := by
    intro J
    induction J with
    | zero => intro D a; simp [w458178]
    | succ J ih =>
      intro D a
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, ← hvs]
      rfl
  have w985071 : ∀ (J : ℕ) (D : Derivation S.E L L) x,
      ((conj S w980156 σR w442657)^[J] D) (w980156^[J] x) = w980156^[J] (D x) := by
    intro J
    induction J with
    | zero => intro D x; rfl
    | succ J ih =>
      intro D x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply', v722547,
        RingEquiv.symm_apply_apply, ih]
  have w512575 : ∀ (J : ℕ) b a (x : L), w980156^[J] (lam b a • x) = lam b a • w980156^[J] x := by
    intro J b a
    induction J with
    | zero => intro x; rfl
    | succ J ih =>
      intro x
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      exact w030478 b a _
  have hfin : ∀ b (D' : Derivation S.E L L),
      ∑ a, lam b a • S.w911943 D' (w065576 J) a = ∑ a, lam b a • S.w911943 D' ξ a := by
    intro b D'
    obtain ⟨D, rfl⟩ := (w358389 S w980156 σR w442657).iterate J D'
    have e1 : ∑ a, lam b a • S.w911943 ((conj S w980156 σR w442657)^[J] D) (w065576 J) a =
        (w980156 ^ J) (∑ a, lam b a • S.w911943 D ξ a) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [w453135, w539989, w512575]
    rw [e1, hr b D, hr b, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, w539989, w539989, ht, ← w985071, hy]
  set δ := γ fun t => (S.v089970 σ ^ J) t - t with hδ
  have w472162 : δ = w065576 J - ξ := by
    rw [hδ, ← map_sub]
    rfl
  have w699849 : S.w788159 P δ := by
    intro w952561 w078144 D
    obtain ⟨c, hc⟩ := w812602 lam w952561 (fun v w573381 => w078144 v ((hN v).2 (by
      have := (w605702 S.E v).1 (fun b => by simpa [smul_eq_mul] using w573381 b)
      simpa using this)))
    have hsub : ∀ a, S.w911943 D (w065576 J - ξ) a = S.w911943 D (w065576 J) a - S.w911943 D ξ a := fun a => by
      simp only [w192698.w911943, map_sub]
    have key : ∀ Z : Fin S.ω.g → L, ∑ a, (∑ b, c b • lam b) a • Z a = ∑ b, c b • ∑ a, lam b a • Z a := by
      intro Z
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul, Finset.smul_sum, mul_smul]
      exact Finset.sum_comm
    rw [w472162, hc, key]
    refine Finset.sum_eq_zero fun b _ => ?_
    simp only [hsub, smul_sub, Finset.sum_sub_distrib, hfin b D, sub_self, smul_zero]
  have w580696 := hSub S K L P δ hP w699849
  obtain ⟨t₀, ht₀⟩ := (hloc fun t => (S.v089970 σ ^ J) t - t).exists
  refine ⟨J, (S.v089970 σ ^ J) t₀ - t₀, w513829, fun t ht => hA.1 ht.1, ?_⟩
  intro q e hq h0
  exact w692779 _ (hloc fun t => (S.v089970 σ ^ J) t - t) q e hq fun x hx => h0 x ⟨hx.1, w580696 _ hx.2 _ ht₀⟩

end w387988.w430892.w320174
