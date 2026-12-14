module
public import P.M85910
public import P.M01681
public import P.M40893
public import P.M26432
public import P.M07387
public import P.M10674

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field.w234940
open w357961 w357961.w080701 w903466 w883580.Field

namespace w165532

theorem w290311 {R : Type} [CommRing R] {M : v747052 R} {U V : Set (M.Sub Unit)} (hUV : U ⊆ V) {ι : Type}
    [Fintype ι] {S : M.Sub ι} (hS : v747052.v968609 U ι S) : v747052.v968609 V ι S := by
  induction hS with
  | gen hU => exact .gen (hUV hU)
  | bot ι => exact .bot ι
  | inf _ _ ha hb => exact .inf ha hb
  | sup _ _ ha hb => exact .sup ha hb
  | map t _ ha => exact .map t ha
  | comap t _ hb => exact .comap t hb

theorem w066692 {R : Type} [CommRing R] {M N : v747052 R} (φ : M.Hom N) {U : Set (M.Sub Unit)}
    {V : Set (N.Sub Unit)} (hUV : ∀ S ∈ U, φ.app Unit S ∈ V) {ι : Type} [Fintype ι] {S : M.Sub ι}
    (hS : v747052.v968609 U ι S) : v747052.v968609 V ι (φ.app ι S) := by
  induction hS with
  | gen hU => exact .gen (hUV _ hU)
  | bot ι => rw [map_bot]; exact .bot ι
  | inf _ _ ha hb => rw [map_inf]; exact .inf ha hb
  | sup _ _ ha hb => rw [map_sup]; exact .sup ha hb
  | map t _ ha => rw [φ.w169061]; exact .map t ha
  | comap t _ hb => rw [φ.w884161]; exact .comap t hb

end w165532

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w596493 (y : h.W.M.F) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset v642603) (y' : h.W.M.F), dist y y' < ε ∧ h.w152852 y' ∧
      ∀ a, v747052.v968609 (w127576 w142571.v818032 h.W.F I) Unit (y'.step a) := by
  classical
  have hD := w560912.w564720 (L := h.W.M.Sub Unit) (𝒟 := {S | h.W.v968609 S})
    (v747052.v968609.gen h.W.w558743) (v747052.v968609.bot Unit) (fun _ ha _ hb => v747052.v968609.sup ha hb)
    (fun a ε hε => by
      obtain ⟨b, hb, hd⟩ := h.dense Unit a ε hε
      exact ⟨b, hb, hd⟩)
  obtain ⟨y', ⟨hfin, hw⟩, hd⟩ := hD.exists_dist_lt y hε
  haveI := hfin.fintype
  have hon : ∀ S : Set.range y'.step, ∃ I, v747052.v968609 (w127576 w142571.v818032 h.W.F I) Unit S.1 := fun S => by
    obtain ⟨a, ha⟩ := S.2
    exact w885144 (W := h.W) (ha ▸ hw a)
  choose J w513829 using hon
  refine ⟨Finset.univ.biUnion J, y', hd, ⟨hfin, hw⟩, fun a => ?_⟩
  exact w165532.w290311
    (w345894 (Finset.subset_biUnion_of_mem J (Finset.mem_univ ⟨y'.step a, a, rfl⟩)))
    (w513829 ⟨y'.step a, a, rfl⟩)

theorem w492426
    (hip : ∀ (I J : Finset v642603), Disjoint I J → ∀ (y u : h.W.M.F), h.w152852 y → h.w152852 u →
      (∀ a, v747052.v968609 (w127576 w142571.v818032 h.W.F I) Unit (y.step a)) →
      (∀ a, v747052.v968609 (w127576 w142571.v818032 h.W.F J) Unit (u.step a)) →
      ∑ᶠ σ : L ≃ₐ[ℚ] L, w530770 y (h.w708684 σ u) = Fintype.card h.D * y.v463997 * u.v463997)
    (p : h.W.M.F) (hp : w610132 p) (y : h.W.M.F) :
    ∑ᶠ σ : L ≃ₐ[ℚ] L, w530770 y (h.w708684 σ p) = Fintype.card h.D * y.v463997 * p.v463997 := by
  classical
  let Φ : h.W.M.F × h.W.M.F → ℝ := fun q =>
    ∑ σ : L ≃ₐ[ℚ] L, w530770 q.1 (h.w708684 σ q.2) - Fintype.card h.D * q.1.v463997 * q.2.v463997
  have hΦ : Continuous Φ := by
    refine (continuous_finset_sum _ fun σ _ => ?_).sub ?_
    · exact w903466.w491093.comp
        (continuous_fst.prodMk ((Isometry.of_dist_eq (h.w482967 σ)).continuous.comp continuous_snd))
    · exact (continuous_const.mul (w560912.w395044.comp continuous_fst)).mul
        (w560912.w395044.comp continuous_snd)
  have hmem : (y, p) ∈ closure (Φ ⁻¹' {0}) := by
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨I, y', hyy', w859704, w435375⟩ := w596493 h y hε
    obtain ⟨J, q, hpq, w674725, w768266⟩ := w596493 h p hε
    obtain ⟨I', g, hdisj, -, hf, ho⟩ := w357961.w946979.w596407 (I ∪ J)
    have w052753 : ∀ a, v747052.v968609 (w127576 w142571.v818032 h.W.F I') Unit ((g • q).step a) := fun a => by
      rw [w760627]
      exact w165532.w066692 _ (fun S hS => w119323 hf ho hS)
        (w165532.w290311 (w345894 Finset.subset_union_right) (w768266 a))
    have huF : h.w152852 (g • q) := by
      refine ⟨(w674725.1.image ((h.W.act.hom g).app Unit)).subset ?_, fun a => ?_⟩
      · rintro _ ⟨a, rfl⟩
        exact ⟨q.step a, ⟨a, rfl⟩, (w760627 g q a).symm⟩
      · rw [w760627]
        exact (w674725.2 a).v089970 g
    have w005810 : Disjoint I I' := Finset.disjoint_of_subset_left Finset.subset_union_left hdisj
    have hz := hip I I' w005810 y' (g • q) w859704 huF w435375 w052753
    rw [finsum_eq_sum_of_fintype] at hz
    refine ⟨(y', g • q), ?_, ?_⟩
    · simp only [Φ, Set.mem_preimage, Set.mem_singleton_iff]
      rw [hz]
      ring
    · have hpu : dist p (g • q) = dist p q := by
        conv_lhs => rw [← hp g]
        exact dist_smul g p q
      rw [Prod.dist_eq]
      exact max_lt hyy' (hpu ▸ hpq)
  rw [(isClosed_singleton.preimage hΦ).closure_eq] at hmem
  simp only [Φ, Set.mem_preimage, Set.mem_singleton_iff] at hmem
  rw [finsum_eq_sum_of_fintype]
  linarith

end w883580.Field.w234940
