import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w687172

variable {M : v827334}

theorem w835835 {ψ : M.K} {P : ValuationSubring M.K} (hP : Over M.F P) (hψ : ψ ∉ P)
    {b : M.K} (hb : b ∈ v911682 M.F ψ⁻¹) : b ∈ P := by
  have hinv : ψ⁻¹ ∈ P := (P.mem_or_inv_mem ψ).resolve_left hψ
  let P' : Subalgebra M.F M.K :=
    { carrier := P
      mul_mem' := fun hx hy => P.mul_mem _ _ hx hy
      add_mem' := fun hx hy => P.add_mem _ _ hx hy
      algebraMap_mem' := hP }
  have hle : Algebra.adjoin M.F {ψ⁻¹} ≤ P' := Algebra.adjoin_le (by simpa [P'] using hinv)
  have hsub : ∀ x ∈ Algebra.adjoin M.F {ψ⁻¹}, x ∈ P := fun x hx => by simpa [P'] using hle hx
  let _ : Algebra (Algebra.adjoin M.F {ψ⁻¹}) P := RingHom.toAlgebra
    ((Algebra.adjoin M.F {ψ⁻¹}).val.toRingHom.codRestrict P.toSubring (fun x => hsub _ x.2))
  have : IsScalarTower (Algebra.adjoin M.F {ψ⁻¹}) P M.K :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have h1 : IsIntegral (Algebra.adjoin M.F {ψ⁻¹}) b := hb
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp (h1.tower_top (A := P))
  exact y.2

theorem w825837 {ψ x y : M.K} {A : Subalgebra M.O M.K} (hx : w138053 ψ A x)
    (hy : w138053 ψ A y) : w138053 ψ A (x + y) := fun P hP hA hψ => by
  rw [mul_add]; exact P.add_mem _ _ (hx P hP hA hψ) (hy P hP hA hψ)

theorem w211602 {ψ r : M.K} {A : Subalgebra M.O M.K} (hr : r ∈ v911682 M.F ψ⁻¹) :
    w138053 ψ A (ψ⁻¹ * r) := fun P hP _ hψ => by
  have h0 : ψ ≠ 0 := fun h => hψ (h ▸ P.zero_mem)
  rw [← mul_assoc, mul_inv_cancel₀ h0, one_mul]; exact w835835 hP hψ hr

def S (A : Subalgebra M.O M.K) (ψ : M.K) : Subalgebra M.O (v911682 M.F ψ⁻¹) where
  carrier := {b | ∃ a ∈ A, w138053 ψ A (b.1 - a)}
  mul_mem' := by
    rintro b b' ⟨a, ha, hb⟩ ⟨a', ha', hb'⟩
    refine ⟨a * a', A.mul_mem ha ha', fun P hP hA hψ => ?_⟩
    have e : ψ * ((b * b').1 - a * a') = b.1 * (ψ * (b'.1 - a')) + a' * (ψ * (b.1 - a)) := by
      simp only [Subalgebra.coe_mul]; ring
    rw [e]
    exact P.add_mem _ _ (P.mul_mem _ _ (w835835 hP hψ b.2) (hb' P hP hA hψ))
      (P.mul_mem _ _ (hA ha') (hb P hP hA hψ))
  add_mem' := by
    rintro b b' ⟨a, ha, hb⟩ ⟨a', ha', hb'⟩
    refine ⟨a + a', A.add_mem ha ha', ?_⟩
    have e : (b + b').1 - (a + a') = (b.1 - a) + (b'.1 - a') := by
      simp only [Subalgebra.coe_add]; ring
    rw [e]; exact w825837 hb hb'
  algebraMap_mem' c := by
    refine ⟨algebraMap M.O M.K c, A.algebraMap_mem c, fun P _ _ _ => ?_⟩
    rw [Subalgebra.coe_algebraMap, sub_self, mul_zero]
    exact P.zero_mem

theorem v400669 (ψ : M.K) : ψ⁻¹ ∈ v911682 M.F ψ⁻¹ := by
  show IsIntegral (Algebra.adjoin M.F {ψ⁻¹}) ψ⁻¹
  exact isIntegral_algebraMap (x := (⟨ψ⁻¹, Algebra.subset_adjoin (Set.mem_singleton _)⟩ :
    Algebra.adjoin M.F {ψ⁻¹}))

abbrev I (ψ : M.K) : Ideal (v911682 M.F ψ⁻¹) := Ideal.span {⟨ψ⁻¹, v400669 ψ⟩}

theorem w000481 {A : Subalgebra M.O M.K} {ψ : M.K} {b : v911682 M.F ψ⁻¹} :
    b ∈ S A ψ ↔ ∃ a ∈ A, w138053 ψ A (b.1 - a) := Iff.rfl

theorem w420302 {A : Subalgebra M.O M.K} {ψ : M.K} {b : v911682 M.F ψ⁻¹} (hb : b ∈ I ψ) :
    b ∈ S A ψ := by
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp hb
  refine ⟨0, A.zero_mem, ?_⟩
  rw [sub_zero, Subalgebra.coe_mul, mul_comm]
  exact w211602 r.2

end w687172

theorem w687172 : w011095 := by
  intro w143018 w047115 w230038 w319278 w566207 w805368 M ι _ Γ Q A ψ hA hinj hψ a ha
  have hψ' : Transcendental M.F ψ⁻¹ := fun h => hψ (IsAlgebraic.inv_iff.mp h)
  let R := v911682 M.F ψ⁻¹
  let E := R ⧸ w687172.I ψ
  have hfin : FiniteDimensional M.F E := by
    have hK := (w143018 M.F M.K M.function.1).1 _ hψ'
    have hr := ((w047115 M.F M.K M.function.1) _ hψ').2.2.2.2
    have hpos : 0 < Module.finrank M.F (Quot (v911682 M.F ψ⁻¹).toSubmodule
        ((v911682 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹))) := by
      rw [hr]; exact Module.finrank_pos
    have := Module.finite_of_finrank_pos hpos
    let f : (v911682 M.F ψ⁻¹).toSubmodule →ₗ[M.F] E :=
      (Ideal.Quotient.mkₐ M.F (w687172.I ψ)).toLinearMap ∘ₗ
        { toFun := fun x => ⟨x.1, x.2⟩, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    have hf : ((v911682 M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹)).submoduleOf
        (v911682 M.F ψ⁻¹).toSubmodule ≤ LinearMap.ker f := by
      rintro ⟨x, hx⟩ h
      obtain ⟨z, hz, hzx⟩ := Submodule.mem_map.mp h
      simp only [LinearMap.mem_ker, f, LinearMap.coe_comp, Function.comp_apply,
        AlgHom.toLinearMap_apply, LinearMap.coe_mk, AddHom.coe_mk, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine Ideal.mem_span_singleton'.mpr ⟨(⟨z, hz⟩ : v911682 M.F ψ⁻¹), Subtype.ext ?_⟩
      simp only [Subalgebra.coe_mul]
      rw [mul_comm]; exact hzx
    refine Module.Finite.of_surjective (Submodule.liftQ _ f hf) ?_
    intro e
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective e
    exact ⟨Submodule.Quotient.mk ⟨b.1, b.2⟩, rfl⟩
  let C : ι → Subalgebra M.O E := fun i =>
    (w687172.S (A i) ψ).map (Ideal.Quotient.mkₐ M.O (w687172.I ψ))
  have w266882 : ∀ i (b : v911682 M.F ψ⁻¹), Ideal.Quotient.mk (w687172.I ψ) b ∈ C i →
      b ∈ w687172.S (A i) ψ := by
    intro i b hb
    obtain ⟨s, hs, w718680⟩ := Subalgebra.mem_map.mp hb
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq] at w718680
    have h1 := Subalgebra.sub_mem _ hs (w687172.w420302 (A := A i) w718680)
    rwa [sub_sub_cancel] at h1
  have w477261 : ∀ i (e : E), ∃ c : M.O, c ≠ 0 ∧ c • e ∈ C i := by
    intro i e
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective e
    obtain ⟨c, hc, a', ha', w573381⟩ := (w566207 M (Γ i) (Q i) (A i) ψ (hA i) hψ).1 b.1 b.2
    refine ⟨c, hc, Subalgebra.mem_map.mpr ⟨c • b, w687172.w000481.mpr ⟨a', ha', ?_⟩, ?_⟩⟩
    · rw [Subalgebra.coe_smul]; exact w573381
    · exact map_smul (Ideal.Quotient.mkₐ M.O (w687172.I ψ)) c b
  have w286148 : Pairwise fun i j => C i ⊔ C j = ⊤ := by
    intro i j hij
    by_contra w713276
    obtain ⟨Ω, _, χ, w, hχ, hD, hm⟩ := w319278 M.O M.F E (C i ⊔ C j)
      (fun e => (w477261 i e).imp fun c hc => ⟨hc.1, le_sup_left (a := C i) hc.2⟩) w713276
    apply hij; apply hinj
    refine w805368 M (Γ i) (Γ j) (Q i) (Q j) (A i) (A j) ψ Ω (χ.comp (Ideal.Quotient.mk _)) w
      (hA i) (hA j) hψ (hχ.comp Ideal.Quotient.mk_surjective) ?_ ?_ ?_ ?_
    · intro b hb
      have : b = ⟨ψ⁻¹, w687172.v400669 ψ⟩ := Subtype.ext hb
      subst this
      show χ (Ideal.Quotient.mk _ _) = 0
      have h0 : Ideal.Quotient.mk (w687172.I ψ) ⟨ψ⁻¹, w687172.v400669 ψ⟩ = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [h0, map_zero]
    · intro b c hc hb
      have : b = algebraMap M.O (v911682 M.F ψ⁻¹) c :=
        Subtype.ext (by rw [hb, Subalgebra.coe_algebraMap])
      subst this
      rw [RingHom.comp_apply, Ideal.Quotient.mk_algebraMap]; exact hm c hc
    · intro b a' ha' w573381
      exact hD _ (le_sup_left (a := C i) (Subalgebra.mem_map.mpr
        ⟨b, w687172.w000481.mpr ⟨a', ha', w573381⟩, rfl⟩))
    · intro b a' ha' w573381
      exact hD _ (le_sup_right (a := C i) (Subalgebra.mem_map.mpr
        ⟨b, w687172.w000481.mpr ⟨a', ha', w573381⟩, rfl⟩))
  choose c hc hca using ha
  choose b hb w573381 _ using fun i =>
    (w566207 M (Γ i) (Q i) (A i) ψ (hA i) hψ).2 (a i) (c i) 0 (hc i) (hca i)
  obtain ⟨e, he⟩ := w230038 M.O M.F E ι C w477261 w286148
    (fun i => Ideal.Quotient.mk (w687172.I ψ) ⟨b i, hb i⟩)
  obtain ⟨w277002, rfl⟩ := Ideal.Quotient.mk_surjective e
  refine ⟨w277002.1, w277002.2, fun i => ?_⟩
  have h1 := w266882 i (w277002 - ⟨b i, hb i⟩) (by rw [map_sub]; exact he i)
  obtain ⟨a', ha', hv'⟩ := w687172.w000481.mp h1
  refine ⟨a', ha', ?_⟩
  have h2 := w687172.w825837 hv' (w573381 i)
  convert h2 using 1
  rw [AddSubgroupClass.coe_sub]; ring

end w439130.w285463
