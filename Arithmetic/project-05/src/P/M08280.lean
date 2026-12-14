module
public import P.M82260
public import P.M78470
public import P.M04533

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w473788

theorem w058790 : w366495 := by
  intro S H hH
  classical
  obtain ⟨d, L, _, _, _, _, W, b, y, hb, hy, hW, w163277, hd⟩ :=
    w366495.w470683 S (H : Set (S.G.v294081 S.E)) H.zero_mem
  have w713276 : (S.w213036 W).Nonempty := by
    by_contra hem
    rw [Set.not_nonempty_iff_eq_empty] at hem
    have h1 : S.w785189 (S.w213036 W) W := (w192698.w382609.w223748 S W W).2 fun _ _ _ h => h
    rw [hem] at h1
    have h2 := h1 (X b) 1 (isHomogeneous_X S.E b) (by simp)
    obtain ⟨u, hu, hrep⟩ := hy.w317189 (v294081.w627354 W)
    rw [hrep] at h2
    simp [hb.2.1, hu] at h2
  obtain ⟨p₀, hp₀⟩ := w713276
  have w649862 : p₀ ∈ H := w366495.w467183 S hH hW hp₀
  set Z := W + S.const L (-p₀) with w508491
  have w512847 : S.w785189 (H : Set (S.G.v294081 S.E)) Z := w366495.w929981 S H hW (H.neg_mem w649862)
  have h0 : (0 : S.G.v294081 S.E) ∈ S.w213036 Z := by
    have h := w192698.w382609.w130611 S hp₀ (-p₀)
    rwa [show S.const S.E (-p₀) = -p₀ from S.G.v999108 S.homogeneous (-p₀), add_neg_cancel] at h
  obtain ⟨b', y', hb', hy'⟩ := v294081.w940428 S.homogeneous Z
  have w522437 : (d : Cardinal) ≤ Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range y')) := by
    obtain ⟨b'', v, w549568, w573381⟩ := v294081.w940428 S.homogeneous (-W)
    have e1 := w736352.w488274 (E := S.E) S.G S.homogeneous w573381 0
      (by rw [map_zero, zero_sub, neg_neg]; exact hy) hb.2.1
    have hv' : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (-p₀) - Z).v753664 v := by
      have : S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E L) (-p₀) - Z = -W := by
        rw [w508491]
        show S.const L (-p₀) - (W + S.const L (-p₀)) = -W
        abel
      rw [this]
      exact w573381
    exact w163277.trans (e1.trans (w736352.w488274 (E := S.E) S.G S.homogeneous hy' (-p₀) hv' w549568.2.1))
  have hsub : ∀ z ∈ S.w213036 Z, ∀ w ∈ S.w213036 Z, ∀ c ∈ S.w213036 Z, z + w - c ∈ S.w213036 Z := fun z hz w hw c hc =>
    w366495.w161659 S H hH hd w512847 hy' hb' w522437 w512847 hz hw hc
  let H₀ : AddSubgroup (S.G.v294081 S.E) :=
    { carrier := S.w213036 Z
      zero_mem' := h0
      add_mem' := fun {a c} ha hc => by simpa using hsub a ha c hc 0 h0
      neg_mem' := fun {a} ha => by simpa using hsub 0 h0 0 h0 a ha }
  have w004413 : S.w213036 Z = H₀ := rfl
  obtain ⟨K₀, P₀, hgen, w428092⟩ := w192698.w382609.w057218 S Z
  refine ⟨H₀, fun p hp => w366495.w467183 S hH w512847 hp, ?_,
    w366495.w148037 S H hH hd w512847 hy' hb' w522437 H₀ w004413, K₀, inferInstance, inferInstance,
    inferInstance, inferInstance, P₀, hgen, ?_⟩
  · obtain ⟨n, C, hcov, hC⟩ := w366495.w575774 S (H : Set (S.G.v294081 S.E))
    have w618489 : ∀ j, ∀ c ∈ C j, c ∈ H := fun j c hc => by
      obtain ⟨K, _, _, _, _, η, hη, w715337⟩ := hC j
      exact w366495.w467183 S hH hη (w715337 ▸ hc)
    have w858106 : ∀ j, ∀ w ∈ C j, ∀ c ∈ C j, w - c ∈ H₀ := fun j w hw c hc => by
      obtain ⟨K, _, _, _, _, η, hη, w715337⟩ := hC j
      rw [w715337] at hw hc
      have := w366495.w161659 S H hH hd w512847 hy' hb' w522437 hη h0 hw hc
      rwa [zero_add] at this
    let f : Fin n → ↥H ⧸ H₀.addSubgroupOf H := fun j =>
      if h : (C j).Nonempty then QuotientAddGroup.mk ⟨h.some, w618489 j _ h.some_mem⟩ else 0
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨p, rfl⟩ := QuotientAddGroup.mk_surjective x
      obtain ⟨j, hj⟩ := hcov p p.2
      have w713276 : (C j).Nonempty := ⟨p, hj⟩
      refine ⟨j, ?_⟩
      simp only [f, dif_pos w713276]
      rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf]
      have := w858106 j p hj w713276.some w713276.some_mem
      simpa [neg_add_eq_sub] using this
    haveI : Finite (↥H ⧸ H₀.addSubgroupOf H) := Finite.of_surjective f hf
    exact AddSubgroup.finiteIndex_of_finite_quotient
  · rw [← w192698.w382609.w052213 S K₀.val P₀, w428092]; exact w004413

end w387988.w430892
