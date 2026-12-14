import P.M66415

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.Core.w458286
open w772194 (v506607 w142498)

variable {X : Type} [TopologicalSpace X]

private lemma w811651 {Y : Type} [TopologicalSpace Y] {m : ℕ} {W : w166840 Y m} {f g : Y → ℂ} (hf : W.w750543 f)
    (h : ∀ y ∈ W.Ω, f y = g y) : W.w750543 g := fun O σ hσ =>
  (hf O σ hσ).congr fun ξ hξ => (h _ (hσ.2.2 ξ hξ).1).symm

theorem w591077 (hl : v602443) (hT : v621234) {n r : ℕ} {X' : Type} [TopologicalSpace X']
    {U V : w166840 X (n + 1)} {J : X → ℂ} (hU : U.w712291) (hUV : U.w575226 V J) (x : Fin r → X)
    (hxU : ∀ i, x i ∈ U.Ω) (π : X' → X) (d μ : ℕ) (hπ : U.v372544 π d) {L : X → ℝ} (hL : U.w021741 L)
    {φ : X' → ℝ} (hφ : (V.pull π).w021741 φ)
    (hB : ∀ f ∈ (U.pull π).v832321 (L ∘ π), (∀ i z, π z = x i → (U.pull π).w593040 f z μ) →
      ∃ C : ℝ, ∀ w ∈ π ⁻¹' V.Ω, ‖f w‖ ^ 2 ≤ C * Real.exp (φ w)) :
    dim ((U.pull π).v832321 (L ∘ π)) ≤ dim ((V.pull π).v832321 φ) + r * (d * (μ + n).choose (n + 1)) := by
  classical
  have w034789 := hl.cover (n + 1) X X' U π d hU.1 hπ
  have hU' : (U.pull π).w169128 := w034789.1
  have w404400 : (U.pull π).w021741 (L ∘ π) := w034789.2.2.2.2.2.1 L hL
  have hLc : ContinuousOn (L ∘ π) (π ⁻¹' U.Ω) :=
    ((hl.w998366 (n + 1) X' (U.pull π) hU').2.2.2.2.2.2.2.2 _ w404400).1
  obtain ⟨w569618, -, -, w879032⟩ := hl.change (n + 1) X U V J hU hUV
  obtain ⟨w636878, w903666, -, -, hφc⟩ := w879032 X' π d hπ
  obtain ⟨-, w855606, -, w797508⟩ := hφc (L ∘ π) hLc
  have hV' : (V.pull π).w169128 := (hl.cover (n + 1) X X' V π d w569618.1 w636878).1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨_, _, ⟨h, _, w976298, _⟩, _⟩ := hUV
    rw [w976298]; exact fun w hw => hw.1
  set A := Submodule.span ℂ ((U.pull π).v832321 (L ∘ π)) with w948971
  set B := Submodule.span ℂ ((V.pull π).v832321 φ) with w332491
  have w703860 : (A : Set (X' → ℂ)) = (U.pull π).v832321 (L ∘ π) :=
    (hl.mass (n + 1) X' (U.pull π) hU').2.2.1 _
  have w546687 : Module.Finite ℂ A := ((hl.w329465 (n + 1) X' (U.pull π) hU').2 _ w404400).2.1
  have w351264 : Module.Finite ℂ B := ((hl.w329465 (n + 1) X' (V.pull π) hV').2 _ hφ).2.1
  have w207513 : ∀ f : A, (f : X' → ℂ) ∈ (U.pull π).v832321 (L ∘ π) := fun f => by
    rw [← w703860]; exact f.2
  let R : (X' → ℂ) →ₗ[ℂ] (X' → ℂ) :=
    { toFun := fun f => (π ⁻¹' V.Ω).indicator f
      map_add' := fun f g => by
        ext w; simp only [Set.indicator_apply, Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c f => by
        ext w; simp only [Set.indicator_apply, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hR : ∀ f w, R f w = (π ⁻¹' V.Ω).indicator f w := fun _ _ => rfl
  have w813228 : ∀ f, (U.pull π).w750543 f → (V.pull π).w750543 (R f) := fun f hf =>
    w811651 (w903666 f hf) fun y hy => (Set.indicator_of_mem (s := π ⁻¹' V.Ω) hy f).symm
  have w090005 : ∀ f, ∀ w ∉ (V.pull π).Ω, R f w = 0 := fun f w hw => by
    exact Set.indicator_of_notMem (s := π ⁻¹' V.Ω) hw f
  let w379299 := R ∘ₗ A.subtype
  have hrange : LinearMap.range w379299 = Submodule.span ℂ ((V.pull π).v832321 (L ∘ π)) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      apply Submodule.subset_span
      obtain ⟨hfh, -, C, hC⟩ := w207513 f
      refine ⟨w813228 _ hfh, w090005 _, C, fun w hw => ?_⟩
      simp only [w379299, LinearMap.comp_apply, Submodule.subtype_apply, hR]
      rw [Set.indicator_of_mem (s := π ⁻¹' V.Ω) hw]
      exact hC w (hVU hw)
    · rw [Submodule.span_le]
      intro g hg
      obtain ⟨f, hf, hfg⟩ := w855606 g hg
      refine ⟨⟨f, by rw [← SetLike.mem_coe, w703860]; exact hf⟩, ?_⟩
      ext w
      simp only [w379299, LinearMap.comp_apply, Submodule.subtype_apply, hR, Set.indicator_apply]
      split_ifs with hw
      · exact hfg hw
      · exact (hg.2.1 w hw).symm
  have hinj : Function.Injective w379299 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker w379299
    rw [hrange] at h1
    have h2 : Module.finrank ℂ (Submodule.span ℂ ((V.pull π).v832321 (L ∘ π))) = Module.finrank ℂ A := w797508
    rw [h2] at h1
    have h3 : Module.finrank ℂ (LinearMap.ker w379299) = 0 := by omega
    rw [← LinearMap.ker_eq_bot]
    exact Submodule.finrank_eq_zero.mp h3
  have hfin : ∀ i, (π ⁻¹' {x i}).Finite := fun i => Set.finite_of_encard_eq_coe (hπ.2 (x i) (hxU i))
  have hcard : ∀ i, Nat.card (π ⁻¹' {x i}) = d := fun i => by
    rw [Nat.card_coe_set_eq, Set.ncard_def, hπ.2 (x i) (hxU i)]; rfl
  have : ∀ i, Finite (π ⁻¹' {x i}) := fun i => (hfin i).to_subtype
  let I := Σ i : Fin r, (π ⁻¹' {x i})
  have : Fintype I := Fintype.ofFinite I
  have w173407 : ∀ f ∈ A, (U.pull π).w750543 f := fun f hf => by
    rw [← SetLike.mem_coe, w703860] at hf; exact hf.1
  have w560890 : ∀ p : I, ∃ l : A →ₗ[ℂ] (Fin ((μ + (n + 1) - 1).choose (n + 1)) → ℂ),
      ∀ f, l f = 0 → (U.pull π).w593040 f.1 p.2.1 μ := by
    rintro ⟨i, z, hz⟩
    have w646642 : z ∈ (U.pull π).Ω := by
      show π z ∈ U.Ω
      rw [show π z = x i from hz]; exact hxU i
    exact (hT (n + 1) μ X' (U.pull π) hU' z w646642).2.2 A w173407
  choose l hlv using w560890
  let Φ : A →ₗ[ℂ] (I → Fin ((μ + (n + 1) - 1).choose (n + 1)) → ℂ) := LinearMap.pi l
  let K := LinearMap.ker Φ
  let T := w379299 ∘ₗ K.subtype
  have w249976 : Function.Injective T := hinj.comp Subtype.val_injective
  have w703352 : LinearMap.range T ≤ B := by
    rintro _ ⟨f, rfl⟩
    apply Submodule.subset_span
    have w029106 : ∀ p, l p f.1 = 0 := fun p => by
      have := congrFun (LinearMap.mem_ker.mp f.2) p
      simpa [Φ] using this
    have w307406 : ∀ i z, π z = x i → (U.pull π).w593040 (f.1 : X' → ℂ) z μ := fun i z hz =>
      hlv ⟨i, z, hz⟩ f.1 (w029106 _)
    obtain ⟨C, hC⟩ := hB _ (w207513 f.1) w307406
    refine ⟨w813228 _ (w207513 f.1).1, w090005 _, C, fun w hw => ?_⟩
    simp only [T, w379299, LinearMap.comp_apply, Submodule.subtype_apply, hR]
    rw [Set.indicator_of_mem (s := π ⁻¹' V.Ω) hw]
    exact hC w hw
  have hK : Module.finrank ℂ K ≤ Module.finrank ℂ B := by
    rw [← LinearMap.finrank_range_of_inj w249976]
    exact Submodule.finrank_mono w703352
  have hΦ : Module.finrank ℂ (LinearMap.range Φ) ≤ r * (d * (μ + n).choose (n + 1)) := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_pi_fintype]
    simp only [Module.finrank_fin_fun, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [Fintype.card_eq_nat_card, Nat.card_sigma]
    simp only [hcard, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    rw [show μ + (n + 1) - 1 = μ + n by omega]; ring
  have hrn : Module.finrank ℂ (LinearMap.range Φ) + Module.finrank ℂ K = Module.finrank ℂ A :=
    LinearMap.finrank_range_add_finrank_ker Φ
  show Module.finrank ℂ A ≤ Module.finrank ℂ B + _
  omega

end w439130.w705092.Core.w458286
