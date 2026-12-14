import P.M61363
import P.M10816
import P.M04709
import P.M34795

open MeasureTheory Metric Set Filter Topology Complex Module
open scoped ContDiff

namespace w439130.w772194

open w645604

private lemma w165605 {N : ℕ} {ι : Type} [Fintype ι] (e : ι → v506607 N → ℝ) (p : ι → ℝ) (y V : v506607 N)
    (he : ∀ i, ContDiffAt ℝ 2 (e i) y) :
    w292380 (fun z => ∑ i, p i * e i z) y V = ∑ i, p i * w292380 (e i) y V := by
  have hd : ∀ᶠ z in 𝓝 y, ∀ i, DifferentiableAt ℝ (e i) z := by
    rw [eventually_all]
    intro i
    filter_upwards [(he i).eventually (by simp)] with z hz
    exact hz.differentiableAt (by norm_num)
  have h1 : fderiv ℝ (fun z => ∑ i, p i * e i z) =ᶠ[𝓝 y] fun z => ∑ i, p i • fderiv ℝ (e i) z := by
    filter_upwards [hd] with z hz
    exact (HasFDerivAt.fun_sum fun i _ => ((hz i).hasFDerivAt.const_mul (p i))).fderiv
  have h2 : HasFDerivAt (fun z => ∑ i, p i • fderiv ℝ (e i) z) (∑ i, p i • fderiv ℝ (fderiv ℝ (e i)) y) y :=
    HasFDerivAt.fun_sum fun i _ =>
      (((he i).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt.const_smul (p i)
  simp only [w292380, h1.fderiv_eq, h2.fderiv, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, Finset.sum_add_distrib.symm, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

private lemma w947776 {N n : ℕ} {ψ : v506607 N → ℝ} (hψ : v935088 ψ) {χ : v506607 n → v506607 N}
    {t : v506607 n} (hχ : AnalyticAt ℂ χ t) (h0 : χ t ≠ 0) : ContDiffAt ℝ ∞ (ψ ∘ χ) t :=
  ((hψ.1.contDiffAt (isOpen_compl_singleton.mem_nhds h0))).comp t
    ((hχ.contDiffAt (n := ∞)).restrict_scalars ℝ)

private lemma w302736 {N : ℕ} {h : v506607 N → ℝ} (hh : v935088 h) {c : ℂ} (hc : c ≠ 0)
    {x : v506607 N} (hx : x ≠ 0) (W : v506607 N) : fderiv ℝ h x W = fderiv ℝ h (c • x) (c • W) := by
  let M : v506607 N →L[ℝ] v506607 N := (c • ContinuousLinearMap.id ℂ (v506607 N)).restrictScalars ℝ
  have hcx : c • x ≠ 0 := smul_ne_zero hc hx
  have hd : DifferentiableAt ℝ h (c • x) :=
    ((hh.1.contDiffAt (isOpen_compl_singleton.mem_nhds hcx)).differentiableAt (by simp))
  have H : HasFDerivAt (h ∘ M) ((fderiv ℝ h (c • x)).comp M) x :=
    (show HasFDerivAt h (fderiv ℝ h (c • x)) (M x) from hd.hasFDerivAt).comp x M.hasFDerivAt
  have he : h ∘ M = h := funext fun z => by simpa [M] using hh.2 c z hc
  rw [he] at H
  rw [H.fderiv]
  simp [M]

private lemma w590817 {N n : ℕ} (C : Cone N n) {χ : v506607 n → v506607 N} {t : v506607 n}
    (hF : C.w012146 (χ t) (w926074 χ t)) (e : v506607 n) : C.v864413 (χ t) (fderiv ℂ χ t e) := by
  intro j
  have he : e = ∑ k, e k • w984732 k := by
    ext m
    simp [w984732, Finset.sum_apply, Pi.single_apply]
  rw [he, map_sum, dotProduct_sum]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [map_smul, dotProduct_smul]
  have := hF.2.1 k.succ j
  simp only [w926074, Fin.cons_succ] at this
  rw [this, smul_zero]

private noncomputable def w608249 {N : ℕ} (p : Fin N × Fin N × Bool → ℝ) (y : v506607 N) : ℝ :=
  ∑ i, p i * w259989 i y

private lemma w119837 {N : ℕ} (p : Fin N × Fin N × Bool → ℝ) :
    v935088 (w608249 p) := by
  refine ⟨ContDiffOn.sum fun i _ => contDiffOn_const.mul (w069216 i).1, fun c y hc => ?_⟩
  simp [w608249, (w069216 _).2 c y hc]

private lemma w139547 {N : ℕ} {f g : v506607 N → ℝ} (hf : v935088 f) (hg : v935088 g) :
    v935088 (f + g) :=
  ⟨hf.1.add hg.1, fun c y hc => by simp [hf.2 c y hc, hg.2 c y hc]⟩

private lemma w817828 {n : ℕ} :
    finrank ℝ (v506607 n) < finrank ℝ (ℝ × (v506607 n →L[ℝ] ℝ)) := by
  have h1 : finrank ℝ (v506607 n →L[ℝ] ℝ) = finrank ℝ (v506607 n) := by
    rw [← (LinearMap.toContinuousLinearMap : (v506607 n →ₗ[ℝ] ℝ) ≃ₗ[ℝ] _).finrank_eq,
      Module.finrank_linearMap_self]
  rw [Module.finrank_prod, h1, Module.finrank_self]
  omega

private lemma w968427 {N n : ℕ} (C : Cone N n) (hC : w889430)
    (f : v506607 N → ℝ) (hf : v935088 f)
    (y₀ : v506607 N) (hy₀ : y₀ ∈ C.w715738) : ∃ S ∈ 𝓝[C.w715738] y₀, volume {p : Fin N × Fin N × Bool → ℝ |
      ∃ y ∈ C.w715738 ∩ S, f y + w608249 p y = 0 ∧
        ∀ V, C.v864413 y V → fderiv ℝ (f + w608249 p) y V = 0} = 0 := by
  obtain ⟨-, -, hloc⟩ := hC N n C
  obtain ⟨-, ⟨V₀, w846249⟩, -, w484628, hcov⟩ := hloc y₀ hy₀
  obtain ⟨χ, w859501, w549795, w038721⟩ := w484628 V₀ w846249
  have w221749 : χ 0 = y₀ := by simpa [w926074] using congrFun w549795 0
  set U := interior {t | AnalyticAt ℂ χ t ∧ C.w012146 (χ t) (w926074 χ t)}
  have w416294 : U ∈ 𝓝 0 := interior_mem_nhds.2 (w859501.eventually_analyticAt.and w038721)
  have hUt : ∀ t ∈ U, AnalyticAt ℂ χ t ∧ C.w012146 (χ t) (w926074 χ t) := fun t ht =>
    (interior_subset ht : t ∈ {t | AnalyticAt ℂ χ t ∧ C.w012146 (χ t) (w926074 χ t)})
  refine ⟨{z | ∃ t ∈ U, ∃ c : ℂ, z = c • χ t}, hcov χ 0 w859501 w221749 w038721 U w416294, ?_⟩
  have w387345 : ∀ t ∈ U, ∀ ψ : v506607 N → ℝ, v935088 ψ → ContDiffAt ℝ ∞ (ψ ∘ χ) t :=
    fun t ht ψ hψ => w947776 hψ (hUt t ht).1 (hUt t ht).2.1.1
  let a : v506607 n → ℝ × (v506607 n →L[ℝ] ℝ) := fun t => (f (χ t), fderiv ℝ (f ∘ χ) t)
  let v : Fin N × Fin N × Bool → v506607 n → ℝ × (v506607 n →L[ℝ] ℝ) :=
    fun i t => (w259989 i (χ t), fderiv ℝ (w259989 i ∘ χ) t)
  let L : v506607 n → (Fin N × Fin N × Bool → ℝ) →L[ℝ] ℝ × (v506607 n →L[ℝ] ℝ) :=
    fun t => ∑ i, (ContinuousLinearMap.proj i).smulRight (v i t)
  have w006666 : ∀ t ∈ U, ∀ p, L t p = (w608249 p (χ t), fderiv ℝ (w608249 p ∘ χ) t) := by
    intro t ht p
    have hd : HasFDerivAt (w608249 p ∘ χ) (∑ i, p i • fderiv ℝ (w259989 i ∘ χ) t) t :=
      HasFDerivAt.fun_sum fun i _ =>
        (((w387345 t ht _ (w069216 i)).differentiableAt (by simp)).hasFDerivAt.const_mul (p i))
    rw [hd.fderiv]
    simp [L, v, w608249, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum]
  have ha : ∀ t ∈ U, ContDiffAt ℝ 1 a t := fun t ht =>
    ((w387345 t ht f hf).of_le (by simp)).prodMk ((w387345 t ht f hf).fderiv_right (by simp))
  have w573381 : ∀ i, ∀ t ∈ U, ContDiffAt ℝ 1 (v i) t := fun i t ht =>
    ((w387345 t ht _ (w069216 i)).of_le (by simp)).prodMk
      ((w387345 t ht _ (w069216 i)).fderiv_right (by simp))
  have hLc : ∀ t ∈ U, ContDiffAt ℝ 1 L t := fun t ht =>
    ContDiffAt.sum fun i _ => contDiffAt_const.smulRight (w573381 i t ht)
  have hsurj : ∀ t ∈ U, Function.Surjective (L t) := by
    intro t ht ⟨r, l⟩
    have hF := (hUt t ht).2
    have hx : χ t ≠ 0 := hF.1.1
    obtain ⟨u, hu⟩ := w108021 (w926074 χ t) hF.2.2
      (Fin.cons 0 fun j => (l (w984732 j) : ℂ) - I * l (I • w984732 j))
    have hw : star (star u) ⬝ᵥ χ t = 0 := by simpa [w926074] using hu 0
    obtain ⟨q, w190203, w146431⟩ := w075917 (χ t) (star u) hx hw
    let q₁ : Fin N × Fin N × Bool → ℝ := fun i => if i.1 = i.2.1 ∧ i.2.2 = false then 1 else 0
    have hq₁ : ∀ y, y ≠ 0 → w608249 q₁ y = 1 := fun y hy => by
      rw [← w224051 y hy]
      simp [w608249, q₁, Fintype.sum_prod_type]
    have hL₁ : L t q₁ = (1, 0) := by
      rw [w006666 t ht]
      have w000881 : w608249 q₁ ∘ χ =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
        filter_upwards [(hUt t ht).1.continuousAt.eventually_ne hx] with s hs
        exact hq₁ _ hs
      rw [w000881.fderiv_eq, hq₁ _ hx]
      simp
    have hL₂ : L t q = (0, l) := by
      rw [w006666 t ht]
      refine Prod.ext (by simpa [w608249] using w190203) ?_
      ext e
      have w877104 : DifferentiableAt ℝ (w608249 q) (χ t) :=
        ((w119837 q).1.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
      have w376265 : HasFDerivAt χ ((fderiv ℂ χ t).restrictScalars ℝ) t :=
        (hUt t ht).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
      rw [(w877104.hasFDerivAt.comp t w376265).fderiv]
      change fderiv ℝ (fun y => ∑ i, q i * w259989 i y) (χ t) (fderiv ℂ χ t e) = l e
      rw [w146431, star_star]
      have he : e = ∑ k, e k • w984732 k := by
        ext m
        simp [w984732, Finset.sum_apply, Pi.single_apply]
      have hle : l e = ∑ k, ((e k).re * l (w984732 k) + (e k).im * l (I • w984732 k)) := by
        conv_lhs => rw [he]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hk : e k • w984732 k = (e k).re • w984732 k + (e k).im • (I • w984732 k) := by
          ext m
          simp only [w984732, Pi.add_apply, Pi.smul_apply, Pi.single_apply]
          split_ifs <;> simp
        rw [hk, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rw [hle]
      conv_lhs => rw [he]
      rw [map_sum, dotProduct_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_smul, dotProduct_smul, smul_eq_mul]
      have hk := hu k.succ
      simp only [w926074, Fin.cons_succ] at hk
      rw [hk]
      simp [Complex.mul_re]
    refine ⟨r • q₁ + q, ?_⟩
    rw [map_add, map_smul, hL₁, hL₂]
    simp
  refine measure_mono_null ?_ (w899848.w378764 U isOpen_interior a L ha hLc hsurj
    w817828)
  rintro p ⟨y, ⟨hy, t, ht, c, rfl⟩, h0, hT⟩
  have hF := (hUt t ht).2
  have hx : χ t ≠ 0 := hF.1.1
  have hc : c ≠ 0 := by
    rintro rfl
    exact hy.1 (zero_smul ℂ _)
  have hh := w139547 hf (w119837 p)
  refine ⟨t, ht, ?_⟩
  have w641150 := ((w387345 t ht f hf).differentiableAt (by simp))
  have w375690 := ((w387345 t ht _ (w119837 p)).differentiableAt (by simp))
  have hcomp : (f + w608249 p) ∘ χ = f ∘ χ + w608249 p ∘ χ := rfl
  have w954294 : DifferentiableAt ℝ (f + w608249 p) (χ t) :=
    (hh.1.contDiffAt (isOpen_compl_singleton.mem_nhds hx)).differentiableAt (by simp)
  have w376265 : HasFDerivAt χ ((fderiv ℂ χ t).restrictScalars ℝ) t :=
    (hUt t ht).1.differentiableAt.hasFDerivAt.restrictScalars ℝ
  rw [w006666 t ht p]
  refine Prod.ext ?_ ?_
  · have := h0
    rw [hf.2 c _ hc, (w119837 p).2 c _ hc] at this
    simpa [a] using this
  · ext e
    have h1 : fderiv ℝ (f ∘ χ) t + fderiv ℝ (w608249 p ∘ χ) t =
        fderiv ℝ ((f + w608249 p) ∘ χ) t := by
      rw [hcomp, fderiv_add w641150 w375690]
    have h2 : fderiv ℝ ((f + w608249 p) ∘ χ) t e =
        fderiv ℝ (f + w608249 p) (χ t) (fderiv ℂ χ t e) := by
      rw [(w954294.hasFDerivAt.comp t w376265).fderiv]
      rfl
    have hW := w590817 C hF e
    have hW' := ((hloc (χ t) hF.1).1 c hc).2 _ hW
    have hT' : C.v864413 (c • χ t) (c • fderiv ℂ χ t e) := fun j => by rw [dotProduct_smul, hW' j, smul_zero]
    simp only [a, Prod.snd_add]
    rw [h1, h2, w302736 hh hc hx, hT _ hT']
    rfl

theorem w604412 : w300884 := by
  intro hL hG hC N n C f hf η hη
  choose K hK using fun i : Fin N × Fin N × Bool =>
    w688134.w289718 hL hG _ (w069216 i)
  set ρ := η / (Fintype.card (Fin N × Fin N × Bool) + ∑ i, |K i| + 1) with w782590
  have hden : 0 < (Fintype.card (Fin N × Fin N × Bool) : ℝ) + ∑ i, |K i| + 1 := by positivity
  have hρ : 0 < ρ := div_pos hη hden
  have w289930 : ((Fintype.card (Fin N × Fin N × Bool) : ℝ) + ∑ i, |K i| + 1) * ρ = η := by
    rw [w782590]
    field_simp
  set w839332 := {p : Fin N × Fin N × Bool → ℝ | ∃ y ∈ C.w715738, f y + w608249 p y = 0 ∧
    ∀ V, C.v864413 y V → fderiv ℝ (f + w608249 p) y V = 0}
  have w967068 : volume w839332 = 0 := by
    choose! S hS hSn using fun y (hy : y ∈ C.w715738) => w968427 C hC f hf y hy
    obtain ⟨T, hTs, w236722, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin hS
    refine measure_mono_null ?_ ((measure_biUnion_null_iff w236722).2 fun y₀ hy₀ => hSn y₀ (hTs hy₀))
    rintro p ⟨y, hy, h0, hT⟩
    obtain ⟨y₀, w889835, hyS⟩ := mem_iUnion₂.1 (hcov hy)
    exact mem_iUnion₂.2 ⟨y₀, w889835, y, ⟨hy, hyS⟩, h0, hT⟩
  obtain ⟨p, hp, w386718⟩ : ∃ p ∈ ball (0 : Fin N × Fin N × Bool → ℝ) ρ, p ∉ w839332 := by
    by_contra hcon
    push Not at hcon
    exact (measure_ball_pos volume _ hρ).ne' (measure_mono_null hcon w967068)
  have hpi : ∀ i, |p i| ≤ ρ := fun i => by
    have h1 := norm_le_pi_norm p i
    rw [mem_ball, dist_zero_right] at hp
    rw [← Real.norm_eq_abs]
    linarith
  refine ⟨w608249 p, w119837 p, fun y hy => ⟨?_, fun V => ?_⟩, fun y hy h0 => ?_⟩
  · calc |w608249 p y| ≤ ∑ i, |p i * w259989 i y| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N × Fin N × Bool, ρ := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          exact (mul_le_mul (hpi i) (w609862 i y) (abs_nonneg _) hρ.le).trans_eq (mul_one ρ)
      _ = Fintype.card (Fin N × Fin N × Bool) * ρ := by simp
      _ ≤ η := by
          rw [← w289930]
          nlinarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => abs_nonneg (K i)]
  · have w687821 : 0 ≤ w189011 y V := ((hG N 0).2 y hy).2 V |>.2.1
    have w387345 : ∀ i, ContDiffAt ℝ 2 (w259989 i) y := fun i =>
      ((w069216 i).1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)
    change |w292380 (fun z => ∑ i, p i * w259989 i z) y V| ≤ η * w189011 y V
    rw [w165605 _ p y V w387345]
    calc |∑ i, p i * w292380 (w259989 i) y V| ≤ ∑ i, |p i * w292380 (w259989 i) y V| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ρ * (|K i| * w189011 y V) := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]
          refine mul_le_mul (hpi i) (((hK i y hy V).trans ?_)) (abs_nonneg _) hρ.le
          exact mul_le_mul_of_nonneg_right (le_abs_self _) w687821
      _ = (∑ i, |K i|) * ρ * w189011 y V := by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ η * w189011 y V := by
          refine mul_le_mul_of_nonneg_right ?_ w687821
          rw [← w289930]
          nlinarith
  · by_contra hcon
    push Not at hcon
    exact w386718 ⟨y, hy, h0, hcon⟩

end w439130.w772194
