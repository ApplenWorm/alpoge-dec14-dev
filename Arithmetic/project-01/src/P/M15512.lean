import P.M13043

set_option autoImplicit false
noncomputable section
namespace w810138.w527224.w459039
open w810138.w250134 MvPolynomial Filter Topology
open w810138.w527224.w497977

variable {σ L : Type} [Field L] [CharZero L] {T : σ → L}

theorem w095943 (h : AlgebraicIndependent ℚ T) : w250134.w046834 (v436134 T) (w482091 T) :=
  w887750 h (w013606 _ (w176578 T) fun q => SubfieldClass.ratCast_mem _ q)
    fun i => Subfield.subset_closure ⟨X i, w146092 i⟩
theorem w993107 {F : Type} [Field F] [CharZero F] (φ : w377109 T →+* F) (q : ℚ) : val φ (q : L) = q := by
  have := w404673 φ (C q)
  rwa [w943288, w943288] at this
def w731930 {F : Type} [Field F] (φ : w377109 T →+* F) (g : L ≃ₐ[v436134 T] L) : w377109 T →+* F :=
  φ.comp ((g : L →+* L).restrict (w377109 T) (w377109 T) fun _ hx => w132351 _ (w521144 g) hx)
theorem w015458 {F : Type} [Field F] (φ : w377109 T →+* F) (g : L ≃ₐ[v436134 T] L) {a : L} (h : a ∈ w377109 T) :
    val (w731930 φ g) a = val φ (g a) := by
  rw [w273828 _ h, w273828 _ (show g a ∈ w377109 T from w132351 (g : L →+* L) (w521144 g) h)]; rfl

theorem w764469 (h0 : w250134.v019152) [Fintype σ] [IsAlgClosed L] (hT : IsTranscendenceBasis ℚ T) {κ : Type} [Fintype κ]
    {ξ : κ → L} (hξ : ∀ k, ξ k ∈ w377109 T) (φ₀ φ₁ : w377109 T →+* ℂ) (h : ∀ i, val φ₁ (T i) = val φ₀ (T i)) :
    ∃ g : L ≃ₐ[v436134 T] L, ∀ k, val φ₁ (g (ξ k)) = val φ₀ (ξ k) := by
  classical
  have := hT.isAlgebraic_field
  have := w732734 (K := v436134 T) (L := L)
  let E := IntermediateField.adjoin (v436134 T) (Set.range ξ)
  have : FiniteDimensional (v436134 T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let x : κ → E := fun k => ⟨ξ k, IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩⟩
  let p : (E →ₐ[v436134 T] L) → Subspace ℚ (κ → ℚ) := fun ι =>
    LinearMap.ker (Fintype.linearCombination ℚ fun k => val φ₁ (ι (x k)) - val φ₀ (ξ k))
  have w356495 : ∀ (φ : w377109 T →+* ℂ) (c : κ → ℚ) (y : κ → L), (∀ k, y k ∈ w377109 T) →
      val φ (∑ k, (c k : L) * y k) = ∑ k, c k • val φ (y k) := fun φ c y hy => by
    rw [v082918 φ _ fun k _ => mul_mem (w058158 T _) (hy k)]
    exact Finset.sum_congr rfl fun k _ => by rw [v939105 φ (w058158 T _) (hy k), w993107, Rat.smul_def]
  obtain ⟨ι, hι⟩ := Subspace.exists_eq_top_of_iUnion_eq_univ (p := p) (Set.eq_univ_of_forall fun c => by
    set u := ∑ k, (c k : L) * ξ k with hu
    have w871664 : u ∈ w377109 T := sum_mem fun k _ => mul_mem (w058158 T _) (hξ k)
    let P := (minpoly (v436134 T) u).map (algebraMap (v436134 T) L)
    have w929975 : ∀ i, P.coeff i ∈ w377109 T := fun i => by
      rw [Polynomial.coeff_map]; exact v616541 (w377109 T) (fun g => w132351 (g : L →+* L) (w521144 g) w871664) i
    have w879939 : ∀ i, val φ₁ (P.coeff i) = val φ₀ (P.coeff i) := fun i => by
      have := w929975 i
      rw [Polynomial.coeff_map] at this ⊢
      obtain ⟨f, hf⟩ := (w095943 hT.1).w298752 (w021587.1 this)
      rw [← hf, w404673, w404673, funext h]
    obtain ⟨a, -, w425014, va⟩ := (h0 σ L T hT ℂ).2 φ₁ P (val φ₀ u)
      ((minpoly.monic (Algebra.IsIntegral.isIntegral u)).map _) w929975 (by
        have e : P.eval u = 0 := by rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
        have := congrArg (val φ₀) e
        rw [Polynomial.eval_eq_sum_range, v082918 φ₀ _ fun i _ => mul_mem (w929975 i) (pow_mem w871664 i), v767216] at this
        rw [← this]
        exact Finset.sum_congr rfl fun i _ => by rw [w879939, v939105 φ₀ (w929975 i) (pow_mem w871664 i), v855644 φ₀ w871664])
    obtain ⟨g, rfl⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic (R := v436134 T) u)
      (x := a) (by rwa [Polynomial.eval_map_algebraMap] at w425014)
    refine Set.mem_iUnion.2 ⟨w250134.w398963 E g, ?_⟩
    have e : g u = ∑ k, (c k : L) * g (ξ k) := by simp [hu]
    rw [e, w356495 φ₁ c (fun k => g (ξ k)) fun k => w132351 (g : L →+* L) (w521144 g) (hξ k), hu, w356495 φ₀ c _ hξ, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at va
    simp only [← smul_sub] at va
    exact va)
  obtain ⟨g, hg⟩ := w386903 E ι
  refine ⟨g, fun k => ?_⟩
  have : (Pi.single k 1 : κ → ℚ) ∈ p ι := hι ▸ Submodule.mem_top
  rw [LinearMap.mem_ker, Fintype.linearCombination_apply_single, one_smul, sub_eq_zero, ← hg] at this
  exact this

theorem w489868 (f : MvPolynomial σ ℚ) : Continuous fun w : σ → ℂ => w482091 w f := by
  induction f using MvPolynomial.induction_on with
  | C q => simpa using continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, w146092]; exact hp.mul (continuous_apply i)
theorem w997405 {p : Polynomial ℂ} (hp : p.Monic) {x : ℂ} (h : p.IsRoot x) :
    ‖x‖ ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖ + 1 := by
  have := (h.norm_lt_cauchyBound hp.ne_zero).le
  rw [Polynomial.cauchyBound, hp.leadingCoeff, nnnorm_one, div_one] at this
  have b : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤ ∑ i ∈ Finset.range p.natDegree, ‖p.coeff i‖₊ :=
    Finset.sup_le fun i hi => Finset.single_le_sum (f := fun i => ‖p.coeff i‖₊) (fun _ _ => zero_le) hi
  simpa using NNReal.coe_le_coe.2 (this.trans (add_le_add_left b 1))

theorem w955998 (h0 : w250134.v019152) : w971083 := by
  intro σ κ _ _ L _ _ _ T hT ξ φ₀ hξ W hW
  choose φ hφ using (h0 σ L T hT ℂ).1
  refine Filter.mem_iff_ultrafilter.2 fun 𝒰 h𝒰 => ?_
  have w236842 : ∀ a : w377109 T, ∃ x, Tendsto (fun w => φ w a) 𝒰 (𝓝 x) := fun a => by
    obtain ⟨p, hp, e⟩ := w021587.1 a.2
    have c : Continuous fun w : σ → ℂ => ∑ i ∈ Finset.range p.natDegree, ‖w482091 w (p.coeff i)‖ + 1 :=
      (continuous_finsetSum _ fun i _ => (w489868 _).norm).add continuous_const
    obtain ⟨x, -, hx⟩ := (isCompact_closedBall (0 : ℂ) (∑ i ∈ Finset.range p.natDegree,
      ‖w482091 (fun i => val φ₀ (T i)) (p.coeff i)‖ + 1 + 1)).ultrafilter_le_nhds (𝒰.map fun w => φ w a)
      (le_principal_iff.2 ((((c.tendsto _).eventually_lt_const (lt_add_one _)).filter_mono h𝒰).mono fun w hw => by
        have r := w766869 (φ w) a.2 e
        rw [funext (hφ w), v013988, ← Polynomial.eval_map] at r
        have := w997405 (hp.map _) r
        simp only [hp.natDegree_map, Polynomial.coeff_map] at this
        exact mem_closedBall_zero_iff.2 (this.trans hw.le)))
    exact ⟨x, hx⟩
  choose f hf using w236842
  let φ₁ : w377109 T →+* ℂ :=
    { toFun := f
      map_one' := tendsto_nhds_unique (hf 1) (by simpa using tendsto_const_nhds)
      map_zero' := tendsto_nhds_unique (hf 0) (by simpa using tendsto_const_nhds)
      map_mul' := fun a b => tendsto_nhds_unique (hf (a * b)) (by simpa using (hf a).mul (hf b))
      map_add' := fun a b => tendsto_nhds_unique (hf (a + b)) (by simpa using (hf a).add (hf b)) }
  have lim : ∀ a ∈ w377109 T, Tendsto (fun w => val (φ w) a) 𝒰 (𝓝 (val φ₁ a)) := fun a ha => by
    simp only [w273828 _ ha]; exact hf _
  obtain ⟨g, hg⟩ := w764469 h0 hT hξ φ₀ φ₁ fun i => tendsto_nhds_unique (lim _ (w113124 T i)) (by
    simp only [hφ]; exact ((continuous_apply i).tendsto _).mono_left h𝒰)
  have : Tendsto (fun w k => val (w731930 (φ w) g) (ξ k)) 𝒰 (𝓝 fun k => val φ₀ (ξ k)) := tendsto_pi_nhds.2 fun k => by
    simp only [w015458 _ g (hξ k), ← hg]
    exact lim _ (w132351 (g : L →+* L) (w521144 g) (hξ k))
  exact mem_of_superset (this hW) fun w hw => ⟨_, fun i => by rw [w015458 _ g (w113124 T i), w521144, hφ], hw⟩

end w810138.w527224.w459039
