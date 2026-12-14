module

public import P.M82827
public import P.M19270

@[expose] public section

open Finset Filter Topology

namespace w357961.w046433

variable {P : Type} (G : v412880 P) (ι : v297605 → P) (c : v297605)

noncomputable def w243281 : v412880 v297605 := G.v663963 fun p => ι (c + p)

noncomputable def w921442 (s : ℝ) : v412880 v297605 :=
  ((w243281 G ι c).v663963 fun p => s • p).v563462 |s|⁻¹ (inv_nonneg.2 (abs_nonneg s))

theorem w918399 {s : ℝ} (hs : 0 < s) (x : w048932 v297605) :
    (w921442 G ι c s).val x = s⁻¹ * (w243281 G ι c).val (w156992 x.T fun v => s • x.y v) := by
  rw [w921442, v412880.w068595, abs_of_pos hs]
  rfl

theorem w614439 {O : w724855} (h : G.v974137 O) (s : ℝ) : (w921442 G ι c s).v974137 O :=
  v412880.v974137.v563462 (v412880.v974137.v663963 (v412880.v974137.v663963 h _) _) _ _

theorem w396907 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : w048932 v297605) :
    (w921442 G ι c s).val (w156992 x.T fun v => t • x.y v) = t * (w921442 G ι c (s * t)).val x := by
  rw [w918399 G ι c hs, w918399 G ι c (mul_pos hs ht), ← mul_assoc t, mul_inv_rev,
    mul_inv_cancel_left₀ ht.ne']
  simp only [smul_smul]

variable {ι c} {H : Set v297605}

theorem v906964 (hc : H ∈ 𝓝 c) (p : v297605) : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H := by
  have h : Continuous fun s : ℝ => c + s • p := by fun_prop
  exact nhdsWithin_le_nhds (h.tendsto' 0 c (by simp) hc)

theorem w817136 (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : w048932 v297605) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (w243281 G ι c).val (w156992 x.T fun v => r • x.y v) ≤ r * (w243281 G ι c).val x := by
  have h := G.v964276 x.T (fun _ => ι c) (fun v => ι (c + x.y v)) (fun v => ι (c + r • x.y v)) hr fun v => by
    have hm : c + r • x.y v ∈ H := hH.add_smul_mem hc (hx v) hr
    rw [hι _ hc _ hm, hι _ hc _ (hx v), hι _ hm _ (hx v), dist_self_add_right, dist_self_add_right, dist_add_left,
      dist_comm, dist_eq_norm, show x.y v - r • x.y v = (1 - r) • x.y v by module, norm_smul, norm_smul,
      Real.norm_of_nonneg hr.1, Real.norm_of_nonneg (sub_nonneg.2 hr.2)]
    exact ⟨rfl, rfl⟩
  rw [G.w995867 x.T (fun _ => ι c) fun _ _ => rfl, mul_zero, zero_add] at h
  exact h

theorem w999113 (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : w048932 v297605) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (w921442 G ι c r).val x ≤ (w243281 G ι c).val x := by
  rw [w918399 G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact w817136 G hH hc hι x hx ⟨hr.1.le, hr.2⟩

theorem w398137 (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : w048932 v297605) : ∃ a, Tendsto (fun s => (w921442 G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨s₀, hs₀, hmem⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (eventually_all.2 fun v => v906964 hc (x.y v))
  refine ⟨_, MonotoneOn.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hs₀) (fun s hs t ht hst => ?_)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact v412880.v479103 ..⟩⟩
  have hr : s / t ∈ Set.Ioc (0 : ℝ) 1 := ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
  have h := w999113 G hH (mem_of_mem_nhds hc) hι (w156992 x.T fun v => t • x.y v) (hmem ht) hr
  rw [w396907 G ι c hr.1 ht.1, div_mul_cancel₀ _ ht.1.ne'] at h
  show (w921442 G ι c s).val x ≤ (w921442 G ι c t).val x
  rwa [w918399 G ι c ht.1, le_inv_mul_iff₀ ht.1]

theorem w798454 (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) (p q : v297605) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (w921442 G ι c s).d p q = dist p q := by
  filter_upwards [v906964 hc p, v906964 hc q, self_mem_nhdsWithin] with s hp hq hs
  rw [w921442, w243281, v412880.w622924, v412880.w153851, v412880.w153851, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, inv_mul_cancel_left₀ (abs_pos.2 (ne_of_gt hs)).ne']

theorem w425776 (F : Flat) (h : ∀ x, Tendsto (fun s => (w921442 G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.w735106 := fun x t ht => by
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]
    exact F.w995867 x.T _ fun u v => by simp
  have hmul : Tendsto (fun s : ℝ => s * t) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_mul_const t).tendsto' 0 0 (zero_mul t)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h _) ((((h x).comp hmul).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (w396907 G ι c hs ht x).symm

theorem w176180 (hH : Convex ℝ H) (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.w735106 ∧ (∀ O, G.v974137 O → F.v974137 O) ∧
      ∀ x : w048932 v297605, (∀ v, c + x.y v ∈ H) → F.val x ≤ (w243281 G ι c).val x := by
  choose f hf using w398137 G hH hc hι
  obtain ⟨F, rfl, w245098⟩ := v412880.w012947 (w921442 G ι c) f hf
  have w511228 : ∀ p q, F.d p q = dist p q := fun p q =>
    tendsto_nhds_unique (v412880.w229311 hf p q)
      (tendsto_const_nhds.congr' ((w798454 G hc hι p q).mono fun _ h => h.symm))
  refine ⟨⟨F, w511228⟩, w425776 G _ hf, fun O hO => w245098 O (.of_forall (w614439 G ι c hO)),
    fun x hx => le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  exact w999113 G hH (mem_of_mem_nhds hc) hι x hx hs

end w357961.w046433
