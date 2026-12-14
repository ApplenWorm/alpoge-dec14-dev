import P.M66415

noncomputable section

open Set Filter Topology

namespace w439130.w705092.Core

section w657308
variable {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} {x : X}

private lemma w166840.w750543.comp {f : X → ℂ} (h : U.w750543 f) : (U.comp x).w750543 f :=
  fun O σ hσ => h O σ ⟨hσ.1, hσ.2.1, fun ξ hξ => ⟨connectedComponentIn_subset _ _ (hσ.2.2 ξ hξ).1, (hσ.2.2 ξ hξ).2⟩⟩

private lemma w166840.w418478.comp {f : X → ℂ} (h : U.w418478 f) : (U.comp x).w418478 f := by
  obtain ⟨hf, a, C, hC⟩ := h
  exact ⟨w166840.w750543.comp hf, a, C, fun y hy => hC y (connectedComponentIn_subset _ _ hy)⟩

private lemma w166840.w026923.comp {B : X → ℝ} (h : U.w026923 B) : (U.comp x).w026923 B := by
  obtain ⟨r, W, hW, hB⟩ := h
  exact ⟨r, W, fun i => w166840.w418478.comp (hW i), fun y hy => hB y (connectedComponentIn_subset _ _ hy)⟩

private lemma w166840.w021741.comp {φ : X → ℝ} (h : U.w021741 φ) : (U.comp x).w021741 φ :=
  Submodule.span_mono (fun _ hB => w166840.w026923.comp hB) h

private lemma w166840.v414791.comp {φ : X → ℝ} (h : U.v414791 φ) : (U.comp x).v414791 φ := by
  obtain ⟨B, B', hB, hB', hφ⟩ := h
  exact ⟨B, B', w166840.w026923.comp hB, w166840.w026923.comp hB', hφ⟩

private lemma w533042 {Z : Type*} [TopologicalSpace Z] {Ω W : Set Z}
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hW : IsOpen W) (w432650 : W ⊆ Ω) (x : Z) : IsOpen (connectedComponentIn W x) := by
  rw [isOpen_iff_mem_nhds]
  intro v w573381
  have w002246 : v ∈ W := connectedComponentIn_subset W x w573381
  obtain ⟨N, w493987, hN, w606045⟩ := hloc v (w432650 w002246) W (hW.mem_nhds w002246)
  rw [connectedComponentIn_eq w573381]
  exact Filter.mem_of_superset w606045 (hN.subset_connectedComponentIn (mem_of_mem_nhds w606045) w493987)

private lemma w978146 {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] (f : Y → Z) (P : Set Y) (Ω : Set Z) (w976298 : IsOpen Ω)
    (hloc : ∀ x ∈ Ω, ∀ N ∈ 𝓝 x, ∃ V ⊆ N, IsPreconnected V ∧ V ∈ 𝓝 x)
    (hf : IsCoveringMapOn (P.domRestrict f) Ω) (w878639 : ∀ y ∈ P, f y ∈ Ω) (z : Y) :
    IsCoveringMapOn ((connectedComponentIn P z).domRestrict f) Ω := by
  set C := connectedComponentIn P z with hC
  set g : C → Z := C.domRestrict f with hg
  have w095606 : C ⊆ P := connectedComponentIn_subset _ _
  have w783857 : Continuous g := continuous_iff_continuousAt.2 fun c =>
    (hf.continuousAt (w878639 _ (w095606 c.2))).comp (continuous_inclusion w095606).continuousAt
  intro x hx
  obtain ⟨inst, U, hxU, hU, -, H, hH⟩ := hf x hx
  set V := connectedComponentIn (U ∩ Ω) x
  have hVo : IsOpen V := w533042 hloc (hU.inter w976298) inter_subset_right x
  have hxV : x ∈ V := mem_connectedComponentIn ⟨hxU, hx⟩
  have hVU : V ⊆ U ∩ Ω := connectedComponentIn_subset _ _
  have w534393 : IsPreconnected V := isPreconnected_connectedComponentIn
  let s : (P.domRestrict f ⁻¹' {x}) → V → P := fun j v => (H.symm (⟨v.1, (hVU v.2).1⟩, j)).1
  have w061617 : ∀ j v, f (s j v).1 = v.1 := fun j v => by
    have := hH (H.symm (⟨v.1, (hVU v.2).1⟩, j))
    simp only [Homeomorph.apply_symm_apply] at this
    exact this.symm
  have w832414 : ∀ j v h, (H ⟨s j v, h⟩).2 = j := fun j v h => by
    change (H (H.symm (⟨v.1, (hVU v.2).1⟩, j))).2 = j
    rw [Homeomorph.apply_symm_apply]
  have w429826 : ∀ j, Continuous fun v => (s j v).1 := fun j => continuous_subtype_val.comp
    (continuous_subtype_val.comp (H.symm.continuous.comp (Continuous.prodMk
      ((continuous_subtype_val).subtype_mk _) continuous_const)))
  have w793227 : ∀ j (v w : V), (s j v).1 ∈ C → (s j w).1 ∈ C := by
    intro j v w w573381
    have : PreconnectedSpace V := Subtype.preconnectedSpace w534393
    have hR : IsPreconnected (range fun v => (s j v).1) := isPreconnected_range (w429826 j)
    rw [hC, connectedComponentIn_eq w573381]
    exact hR.subset_connectedComponentIn (mem_range_self v) (range_subset_iff.2 fun v => (s j v).2)
      (mem_range_self w)
  have w141672 : ∀ (y : P) (hy : f y ∈ V), s (H ⟨y, (hVU hy).1⟩).2 ⟨f y, hy⟩ = y := by
    intro y hy
    have h1 : H ⟨y, (hVU hy).1⟩ = (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2) :=
      Prod.ext (Subtype.ext (hH _)) rfl
    change (H.symm (⟨f y, (hVU hy).1⟩, (H ⟨y, (hVU hy).1⟩).2)).1 = y
    rw [← h1, Homeomorph.symm_apply_apply]
  let J : Set (P.domRestrict f ⁻¹' {x}) := {j | (s j ⟨x, hxV⟩).1 ∈ C}
  have w513829 : ∀ (c : C) (hc : f c.1 ∈ V), (H ⟨⟨c.1, w095606 c.2⟩, (hVU hc).1⟩).2 ∈ J := fun c hc =>
    w793227 _ ⟨f c.1, hc⟩ ⟨x, hxV⟩
      ((congrArg (· ∈ C) (congrArg Subtype.val (w141672 ⟨c.1, w095606 c.2⟩ hc))).mpr c.2)
  have : DiscreteTopology J := by have := inst; infer_instance
  let H' : g ⁻¹' V ≃ₜ V × J :=
    { toFun := fun c => (⟨g c.1, c.2⟩, ⟨(H ⟨⟨c.1.1, w095606 c.1.2⟩, (hVU c.2).1⟩).2, w513829 c.1 c.2⟩)
      invFun := fun p => ⟨⟨(s p.2.1 p.1).1, w793227 _ ⟨x, hxV⟩ p.1 p.2.2⟩,
        show f (s _ _).1 ∈ V by rw [w061617]; exact p.1.2⟩
      left_inv := fun c => by
        apply Subtype.ext
        apply Subtype.ext
        have h := congrArg Subtype.val (w141672 ⟨c.1.1, w095606 c.1.2⟩ c.2)
        exact h
      right_inv := fun p => Prod.ext (Subtype.ext (w061617 _ _)) (Subtype.ext (w832414 _ _ _))
      continuous_toFun := by
        refine Continuous.prodMk ((w783857.comp continuous_subtype_val).subtype_mk _) ?_
        exact (continuous_snd.comp (H.continuous.comp
          (((continuous_inclusion w095606).comp continuous_subtype_val).subtype_mk _))).subtype_mk _
      continuous_invFun := by
        refine ((continuous_subtype_val.comp (continuous_subtype_val.comp (H.symm.continuous.comp
          (Continuous.prodMk ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
            (continuous_subtype_val.comp continuous_snd))))).subtype_mk _).subtype_mk _ }
  exact (show IsEvenlyCovered g x J from
    ⟨inferInstance, V, hxV, hVo, hVo.preimage w783857, H', fun _ => rfl⟩).to_isEvenlyCovered_preimage

private lemma w101348 (hU : U.w169128) (x : X) :
    IsCoveringMapOn ((U.comp x).Ω.domRestrict (U.comp x).p) {ξ | MvPolynomial.eval ξ (U.comp x).Δ ≠ 0} := by
  have hopen : IsOpen {ξ : w772194.v506607 n | MvPolynomial.eval ξ U.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval _) continuous_const
  refine w978146 U.p U.Ω _ hopen (fun ξ _ N hN => ?_) hU.2.2.1 hU.2.1 x
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  exact ⟨Metric.ball ξ ε, hball, (convex_ball ξ ε).isPreconnected, Metric.ball_mem_nhds ξ hε⟩

private lemma w712949 (hU : U.w169128) (hx : x ∈ U.Ω) : (U.comp x).w712291 := by
  have hsub : (U.comp x).Ω ⊆ U.Ω := connectedComponentIn_subset _ _
  refine ⟨⟨hU.1, fun y hy => hU.2.1 y (hsub hy), w101348 hU x, fun ξ => ?_⟩,
    isConnected_connectedComponentIn_iff.2 hx⟩
  exact (hU.2.2.2 ξ).subset (inter_subset_inter_left _ hsub)

end w657308

private lemma w693908 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} {φ : X → ℝ}
    (h : U.v414791 φ) : U.w021741 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma w372853 (n μ : ℕ) (hμ : 0 < μ) :
    1 ≤ ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ∧
      ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ≤ (1 + n / μ) ^ (n + 1) := by
  have hd : ((n + 1).factorial : ℝ) * ((μ + n).choose (n + 1) : ℝ) = ((μ + n).descFactorial (n + 1) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
  have w800715 : (μ : ℝ) ^ (n + 1) ≤ ((μ + n).descFactorial (n + 1) : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial (μ + n) (n + 1)
    rw [show μ + n + 1 - (n + 1) = μ by omega] at h
    exact_mod_cast h
  have w539582 : ((μ + n).descFactorial (n + 1) : ℝ) ≤ ((μ : ℝ) + n) ^ (n + 1) := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hpos : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
  rw [← mul_div_assoc, hd]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos, ← mul_pow]
    convert w539582 using 2
    field_simp

private lemma w176637 (n : ℕ) :
    Tendsto (fun μ : ℕ => ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1))) atTop
      (𝓝 1) := by
  have w974735 : Tendsto (fun μ : ℕ => (1 + (n : ℝ) / μ) ^ (n + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_add 1).pow (n + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w974735 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (w372853 n μ hμ).1
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (w372853 n μ hμ).2

theorem w306390 : w895605 := by
  intro w727006 w436464 levels w054922 star components n X _ A U ψ L w329077 hbound w038884 hψ hL η hη
  obtain ⟨c, hc⟩ := w054922 n X A U w329077 w038884
  set φ₀ : X → ℝ := L - (1 / 2 : ℝ) • ψ with hφ₀
  have w788170 : U.w021741 L := w693908 hL
  obtain ⟨-, -, -, -, -, -, w248438, -⟩ := w727006.w998366 (n + 1) X U w329077.1
  have hαt : U.w021741 U.α := Submodule.subset_span w248438
  have w111781 : U.w021741 φ₀ := Submodule.sub_mem _ w788170 (Submodule.smul_mem _ _ hψ)
  have htend : Tendsto (fun t : ℕ => ((c : ℝ) + 1) / t) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_div_atTop_nhds_zero_nat _,
      (eventually_gt_atTop 0).mono fun t ht => Set.mem_Ioi.2 (div_pos (by positivity) (Nat.cast_pos.2 ht))⟩
  have w151793 : ∀ᶠ t : ℕ in atTop, 0 < t ∧ U.w907786 (φ₀ + (((c : ℝ) + 1) / t) • U.α) < U.w907786 φ₀ + η / 3 :=
    (eventually_gt_atTop 0).and
      (((w436464.w118515 n X U φ₀ w329077 w111781).2.2.1.comp htend).eventually (gt_mem_nhds (by linarith)))
  obtain ⟨t, ht, htV⟩ := w151793.exists
  set φ : X → ℝ := φ₀ + (((c : ℝ) + 1) / t) • U.α with hφ
  have hφt : U.w021741 φ := Submodule.add_mem _ w111781 (Submodule.smul_mem _ _ hαt)
  have w450361 : ∀ᶠ μ : ℕ in atTop, 0 < μ ∧ ((n + 1).factorial : ℝ) *
      (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) * U.w907786 φ < U.w907786 φ + η / 3 := by
    refine (eventually_gt_atTop 0).and ?_
    have h := (w176637 n).mul_const (U.w907786 φ)
    rw [one_mul] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨μ, hμ, w853659⟩ := w450361.exists
  set K : ℝ := ((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1) with hK
  obtain ⟨i, z, hz, w615373⟩ := hc (t * μ)
  set V := (U.pull (A.proj i)).comp z with hV
  obtain ⟨-, w272327, -⟩ := levels X A i
  have hcov := w727006.cover (n + 1) X (A.v752461 i) U (A.proj i) _ w329077.1 (w272327 (n + 1) U)
  have w569618 : V.w712291 := w712949 hcov.1 hz
  have w136981 : MapsTo (A.proj i) V.Ω U.Ω := fun w hw => connectedComponentIn_subset (A.proj i ⁻¹' U.Ω) z hw
  have w517667 : V.w021741 (ψ ∘ A.proj i) := w166840.w021741.comp (hcov.2.2.2.2.2.1 ψ hψ)
  have w403742 : V.v414791 (L ∘ A.proj i) := by
    obtain ⟨B, B', hB, hB', w493937⟩ := hL
    exact w166840.v414791.comp ⟨B ∘ A.proj i, B' ∘ A.proj i, hcov.2.2.2.2.1 B hB, hcov.2.2.2.2.1 B' hB',
      by rw [w493937]; rfl⟩
  obtain ⟨r, hr, w489367⟩ := components n i X A U z w329077 hz
  set η' : ℝ := η / (3 * (n + 1).factorial) with w539508
  have w018422 : 0 < η' := by positivity
  have w254445 := star n c μ t i X A U ψ V (L ∘ A.proj i) hbound w569618 w136981 rfl w517667 w403742 hμ ht w615373 η' w018422
  have hw : L ∘ A.proj i - (1 / 2 : ℝ) • (ψ ∘ A.proj i) + (((c : ℝ) + 1) / t) • V.α = φ ∘ A.proj i := rfl
  have w238044 := w436464.w872865 n X (A.v752461 i) U (A.proj i) _ φ w329077 (w272327 (n + 1) U) hφt
  have w480489 := (w489367 φ hφt).1
  filter_upwards [w254445, eventually_ge_atTop i] with j hj hij
  obtain ⟨-, -, -, -, -, w663428⟩ := levels X A j
  have w162880 : (L ∘ A.proj i) ∘ A.v791119 hij = L ∘ A.proj j := by
    rw [Function.comp_assoc, (w663428 i hij).1]
  have w057965 := hj hij
  rw [w162880, hw] at w057965
  have hdim := (w489367 L w788170).2 j hij
  have hidx : (A.N j).relIndex (A.N i) * (A.N i).index = (A.N j).index :=
    Subgroup.relIndex_mul_index (A.anti hij)
  have hF : (0 : ℝ) < (n + 1).factorial := by positivity
  have w254044 : ((n + 1).factorial : ℝ) * η' = η / 3 := by
    rw [w539508]
    field_simp
  have hK0 : 0 ≤ ((n + 1).factorial : ℝ) * K := by positivity
  have hD : (dim ((U.pull (A.proj j)).v832321 (L ∘ A.proj j)) : ℝ) ≤
      r * dim ((V.pull (A.v791119 hij)).v832321 (L ∘ A.proj j)) := by exact_mod_cast hdim
  have w059618 : (r : ℝ) ≤ (A.N i).index := by exact_mod_cast hr
  calc ((n + 1).factorial * dim ((U.pull (A.proj j)).v832321 (L ∘ A.proj j)) : ℝ)
      ≤ (n + 1).factorial * (r * dim ((V.pull (A.v791119 hij)).v832321 (L ∘ A.proj j))) :=
        mul_le_mul_of_nonneg_left hD hF.le
    _ ≤ (n + 1).factorial * (r * ((A.N j).relIndex (A.N i) * (K * V.w907786 (φ ∘ A.proj i) + η'))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w057965 (Nat.cast_nonneg r)) hF.le
    _ = (A.N j).relIndex (A.N i) * (((n + 1).factorial * K) * (r * V.w907786 (φ ∘ A.proj i)) +
        r * ((n + 1).factorial * η')) := by ring
    _ ≤ (A.N j).relIndex (A.N i) * (((n + 1).factorial * K) * ((A.N i).index * U.w907786 φ) +
        (A.N i).index * (η / 3)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (Nat.cast_nonneg _)
        · exact mul_le_mul_of_nonneg_left (w480489.trans w238044) hK0
        · rw [w254044]
          exact mul_le_mul_of_nonneg_right w059618 (by positivity)
    _ = ((A.N j).relIndex (A.N i) * (A.N i).index : ℕ) * ((n + 1).factorial * K * U.w907786 φ + η / 3) := by
        push_cast
        ring
    _ ≤ (A.N j).index * (U.w907786 (L - (1 / 2 : ℝ) • ψ) + η) := by
        rw [hidx]
        exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)

end w439130.w705092.Core
