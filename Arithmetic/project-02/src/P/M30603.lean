module
public import P.M82260
public import P.M60378

@[expose] public section

noncomputable section
namespace w387988.w430892.w806713
open MvPolynomial Pointwise

variable (S : w192698) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]

private theorem w142486 {P : S.G.v294081 K} {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) (h : ∀ p ∈ S.w213036 P, aeval p.1.rep q = 0) : aeval P.1.rep q = 0 :=
  (S.w223748 P P).2 (fun _ _ _ h0 => h0) q e hq h

private theorem w201141 {P : S.G.v294081 K} {ι : Type} (s : Finset ι)
    (f : ι → MvPolynomial (Fin (S.r + 1)) S.E) (e : ι → ℕ) (hf : ∀ i ∈ s, (f i).IsHomogeneous (e i))
    (h : ∀ p ∈ S.w213036 P, aeval p.1.rep (∏ i ∈ s, f i) = 0) :
    ∃ i ∈ s, ∀ p ∈ S.w213036 P, aeval p.1.rep (f i) = 0 := by
  have h0 := w142486 S (IsHomogeneous.prod s f e hf) h
  rw [map_prod, Finset.prod_eq_zero_iff] at h0
  obtain ⟨i, hi, h0⟩ := h0
  exact ⟨i, hi, fun p hp => hp (f i) (e i) (hf i hi) h0⟩

private theorem w931704 {P : S.G.v294081 K} {p : S.G.v294081 S.E} (hp : p ∉ S.w213036 P) :
    ∃ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e ∧
      (∀ p' ∈ S.w213036 P, aeval p'.1.rep q = 0) ∧ aeval p.1.rep q ≠ 0 := by
  have h : ¬ S.w785189 (S.w213036 P) p := fun h => hp ((S.w223748 P p).1 h)
  unfold w192698.w785189 at h
  push_neg at h
  exact h

private theorem w160680 (τ : S.E ≃ₐ[S.k] S.E) (x : Fin (S.r + 1) → S.E)
    (q : MvPolynomial (Fin (S.r + 1)) S.E) :
    aeval (fun l => (τ : S.E →ₐ[S.k] S.E) (x l)) (map (τ : S.E →+* S.E) q) = τ (aeval x q) := by
  have h := eval₂_comp_left (τ : S.E →+* S.E) (algebraMap S.E S.E) x q
  rw [aeval_def, aeval_def, eval₂_map]
  refine Eq.trans ?_ h.symm
  congr 1

private theorem w394349 (τ : S.E ≃ₐ[S.k] S.E) (p : S.G.v294081 S.E)
    {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval (S.v089970 τ p).1.rep (map (τ : S.E →+* S.E) q) = 0 ↔ aeval p.1.rep q = 0 := by
  have hx : (S.v089970 τ p).v753664 fun l => (τ : S.E →ₐ[S.k] S.E) (p.1.rep l) :=
    S.G.w508735 S.homogeneous _ (w473788.v294081.w627354 p)
  obtain ⟨u, hu, hrep⟩ := w473788.v294081.v753664.w317189 hx (w473788.v294081.w627354 (S.v089970 τ p))
  rw [hrep, w883088.w465852 (hq.map _), mul_eq_zero,
    or_iff_right (pow_ne_zero _ hu)]
  rw [w160680, map_eq_zero_iff _ τ.injective]

private theorem w777856 {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ} (hq : q.IsHomogeneous e) :
    ∃ (O : Finset (MvPolynomial (Fin (S.r + 1)) S.E)) (N : MvPolynomial (Fin (S.r + 1)) S.k) (d : ℕ),
      q ∈ O ∧ (∀ q' ∈ O, ∃ τ : S.E ≃ₐ[S.k] S.E, q' = map (τ : S.E →+* S.E) q) ∧ N.IsHomogeneous d ∧
      map (algebraMap S.k S.E) N = ∏ q' ∈ O, q' := by
  classical
  have hfin : (Set.range fun τ : S.E ≃ₐ[S.k] S.E => map (τ : S.E →+* S.E) q).Finite := by
    refine Set.Finite.of_injOn (f := fun q' (m : q.support) => q'.coeff m.1)
      (t := Set.pi Set.univ fun m : q.support => (minpoly S.k (q.coeff m.1)).rootSet S.E) ?_ ?_
      (Set.Finite.pi fun _ => Polynomial.rootSet_finite _ _)
    · rintro _ ⟨τ, rfl⟩ m _
      have hint : IsIntegral S.k (q.coeff m.1) := Algebra.IsIntegral.isIntegral _
      rw [Polynomial.mem_rootSet]
      refine ⟨minpoly.ne_zero hint, ?_⟩
      have h := Polynomial.aeval_algHom_apply (τ : S.E →ₐ[S.k] S.E) (q.coeff m.1) (minpoly S.k (q.coeff m.1))
      rw [minpoly.aeval, map_zero] at h
      simpa [coeff_map] using h
    · rintro _ ⟨σ, rfl⟩ _ ⟨τ, rfl⟩ h
      ext m
      by_cases hm : m ∈ q.support
      · exact congrFun h ⟨m, hm⟩
      · rw [notMem_support_iff] at hm
        simp [coeff_map, hm]
  set O := hfin.toFinset with hO
  have hmem : ∀ q', q' ∈ O ↔ ∃ τ : S.E ≃ₐ[S.k] S.E, map (τ : S.E →+* S.E) q = q' := fun q' => by
    rw [hO, Set.Finite.mem_toFinset, Set.mem_range]
  have w966650 : q ∈ O := (hmem q).2 ⟨1, by ext m; simp [coeff_map]⟩
  have w428092 : ∀ σ : S.E ≃ₐ[S.k] S.E, ∀ q' ∈ O, map (σ : S.E →+* S.E) q' ∈ O := by
    intro σ q' hq'
    obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
    exact (hmem _).2 ⟨σ * τ, by ext m; simp [coeff_map]⟩
  have hfix : ∀ σ : S.E ≃ₐ[S.k] S.E, map (σ : S.E →+* S.E) (∏ q' ∈ O, q') = ∏ q' ∈ O, q' := by
    intro σ
    rw [map_prod]
    exact Finset.prod_nbij' (fun q' => map (σ : S.E →+* S.E) q') (fun q' => map ((σ⁻¹ : S.E ≃ₐ[S.k] S.E) : S.E →+* S.E) q')
      (w428092 σ) (w428092 σ⁻¹) (fun q' _ => by ext m; simp [coeff_map]) (fun q' _ => by ext m; simp [coeff_map])
      (fun _ _ => rfl)
  haveI : IsGalois S.k S.E := IsAlgClosure.isGalois S.k S.E
  obtain ⟨N, hN⟩ : (∏ q' ∈ O, q') ∈ Set.range (map (algebraMap S.k S.E)) := by
    rw [mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    have h1 : (∏ q' ∈ O, q').coeff m ∈ (⊥ : IntermediateField S.k S.E) := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, IntermediateField.mem_fixedField_iff]
      intro σ _
      have h := congrArg (fun P => P.coeff m) (hfix σ)
      simp only [coeff_map] at h
      exact h
    exact IntermediateField.mem_bot.1 h1
  have hhom : (∏ q' ∈ O, q').IsHomogeneous (∑ _q' ∈ O, e) :=
    IsHomogeneous.prod O (fun q' => q') (fun _ => e) fun q' hq' => by
      obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
      exact hq.map _
  refine ⟨O, N, ∑ _q' ∈ O, e, w966650, fun q' hq' => ?_, ?_, hN⟩
  · obtain ⟨τ, rfl⟩ := (hmem q').1 hq'
    exact ⟨τ, rfl⟩
  · intro m hm
    refine hhom ?_
    rw [← hN, coeff_map]
    exact (map_ne_zero_iff _ (algebraMap S.k S.E).injective).2 hm

theorem w389023 (hC : w366495) {P : S.G.v294081 K}
    (hk : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.k) (m : ℕ), q.IsHomogeneous m → aeval P.1.rep q = 0 →
      ∀ p : S.G.v294081 S.E, aeval p.1.rep q = 0) :
    ∃ H : AddSubgroup (S.G.v294081 S.E), S.w213036 P = (H : Set (S.G.v294081 S.E)) ∧
      ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ H, S.v089970 τ p ∈ H := by
  classical
  obtain ⟨G₀, hG₀⟩ := hC S ⊤ fun p _ => AddSubgroup.mem_top p
  obtain ⟨n, hn, w396298⟩ := w192698.w448409.w385762 S hG₀
  obtain ⟨-, hfi, w157548, K₀, _, _, _, _, Z, -, w512847⟩ := hG₀
  have hstab : ∀ τ : S.E ≃ₐ[S.k] S.E, ∀ p ∈ G₀, S.v089970 τ p ∈ G₀ := by
    intro τ p hp
    obtain ⟨p', -, rfl⟩ := w157548 n hn p hp
    rw [map_nsmul]
    exact w396298 _ (AddSubgroup.mem_top _)
  have w307406 : ∀ (q : MvPolynomial (Fin (S.r + 1)) S.E) (e : ℕ), q.IsHomogeneous e → aeval P.1.rep q = 0 →
      ∀ g ∈ G₀, aeval g.1.rep q = 0 := by
    intro q e hq hP0 g hg
    obtain ⟨O, N, d, w966650, hO, hN, hNO⟩ := w777856 S hq
    have w003307 : aeval P.1.rep N = 0 := by
      have h := aeval_map_algebraMap (R := S.k) (A := S.E) P.1.rep N
      rw [← h, hNO, map_prod]
      exact Finset.prod_eq_zero w966650 hP0
    have w728137 : ∀ p ∈ S.w213036 Z, aeval p.1.rep (∏ q' ∈ O, q') = 0 := fun p _ => by
      rw [← hNO, aeval_map_algebraMap]
      exact hk N d hN w003307 p
    obtain ⟨q', w475131, hq'⟩ := w201141 S O (fun q' => q') (fun _ => e)
      (fun q' h => by obtain ⟨τ, rfl⟩ := hO q' h; exact hq.map _) w728137
    obtain ⟨τ, rfl⟩ := hO q' w475131
    rw [← w394349 S τ g hq]
    refine hq' _ ?_
    rw [w512847]
    exact hstab τ g hg
  have hsub : ∀ g ∈ G₀, g ∈ S.w213036 P := by
    intro g hg
    by_contra w220496
    obtain ⟨q, e, hq, w715305, w377427⟩ := w931704 S w220496
    exact w377427 (w307406 q e hq (w142486 S hq w715305) g hg)
  have hrel : G₀.relIndex ⊤ ≠ 0 := hfi.index_ne_zero
  rw [AddSubgroup.relIndex_top_right] at hrel
  haveI : G₀.FiniteIndex := ⟨hrel⟩
  haveI : Fintype (S.G.v294081 S.E ⧸ G₀) := Fintype.ofFinite _
  have w421624 : ∀ c p : S.G.v294081 S.E, p ∈ S.w213036 (Z + S.const K₀ c) ↔ -c + p ∈ G₀ := by
    intro c p
    rw [w192698.w686111.w149171, w512847]
    constructor
    · rintro ⟨x, hx, rfl⟩
      simpa using hx
    · intro h
      exact ⟨-c + p, h, by simp⟩
  have w313712 : ∃ c : S.G.v294081 S.E, ∀ y ∈ S.w213036 P, -c + y ∈ G₀ := by
    by_contra hno
    push_neg at hno
    choose y w883883 hyc using hno
    choose q e hq hqc w566506 using fun c => w931704 S ((w421624 c (y c)).not.2 (hyc c))
    let T := (Finset.univ : Finset (S.G.v294081 S.E ⧸ G₀)).image Quotient.out
    have w728137 : ∀ p ∈ S.w213036 P, aeval p.1.rep (∏ c ∈ T, q c) = 0 := by
      intro p _
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_image_of_mem _ (Finset.mem_univ (p : S.G.v294081 S.E ⧸ G₀)))
        (hqc _ p ((w421624 _ p).2 ?_))
      exact QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
    obtain ⟨c, -, hc⟩ := w201141 S T q e (fun c _ => hq c) w728137
    exact w566506 c (hc _ (w883883 c))
  obtain ⟨c, hc⟩ := w313712
  have hc0 : -c ∈ G₀ := by simpa using hc 0 (hsub 0 G₀.zero_mem)
  refine ⟨G₀, Set.Subset.antisymm (fun y hy => ?_) hsub, hstab⟩
  simpa using G₀.add_mem (G₀.neg_mem hc0) (hc y hy)

end w387988.w430892.w806713
