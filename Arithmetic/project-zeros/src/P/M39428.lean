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
  rw [w921442, v412880.w068595, abs_of_pos hs]; rfl

theorem w396907 {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : w048932 v297605) :
    (w921442 G ι c s).val (w156992 x.T fun v => t • x.y v) = t * (w921442 G ι c (s * t)).val x := by
  simp only [w918399 G ι c hs, w918399 G ι c (mul_pos hs ht), mul_smul]
  field_simp

variable {ι c} {H : Set v297605}

theorem v906964 (hc : H ∈ 𝓝 c) (p : v297605) : ∀ᶠ s : ℝ in 𝓝[>] 0, c + s • p ∈ H :=
  nhdsWithin_le_nhds <| (by fun_prop : Continuous fun s : ℝ => c + s • p).tendsto' 0 c (by simp) hc

theorem w999113 (hH : Convex ℝ H) (hc : c ∈ H) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : w048932 v297605) (hx : ∀ v, c + x.y v ∈ H) {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    (w921442 G ι c r).val x ≤ (w243281 G ι c).val x := by
  have hd : ∀ v, ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ b ∈ Set.Icc (0 : ℝ) 1,
      G.d (ι (c + a • x.y v)) (ι (c + b • x.y v)) = |a - b| * ‖x.y v‖ := fun v a ha b hb => by
    rw [hι _ (hH.add_smul_mem hc (hx v) ha) _ (hH.add_smul_mem hc (hx v) hb), dist_add_left,
      dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs]
  have hr' := Set.Ioc_subset_Icc_self hr
  have h := G.v964276 x.T (fun v => ι (c + (0 : ℝ) • x.y v)) (fun v => ι (c + (1 : ℝ) • x.y v))
    (fun v => ι (c + r • x.y v)) hr' fun v => by
      rw [hd v 0 (by norm_num) r hr', hd v r hr' 1 (by norm_num),
        hd v 0 (by norm_num) 1 (by norm_num), abs_sub_comm r, abs_of_nonneg (sub_nonneg.2 hr.2)]
      exact ⟨by simp [abs_of_pos hr.1], by simp⟩
  rw [G.w995867 x.T (fun v => ι (c + (0 : ℝ) • x.y v)) fun _ _ => by simp, mul_zero,
    zero_add] at h
  simp only [one_smul] at h
  rw [w918399 G ι c hr.1, inv_mul_le_iff₀ hr.1]
  exact h

theorem w398137 (hH : Convex ℝ H) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (x : w048932 v297605) : ∃ a, Tendsto (fun s => (w921442 G ι c s).val x) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1
    (eventually_all.2 fun v => v906964 hc (x.y v))
  have mono : MonotoneOn (fun s => (w921442 G ι c s).val x) (Set.Ioo 0 u) := fun s hs t ht hst => by
    have := w999113 G hH (mem_of_mem_nhds hc) hι (w156992 x.T fun v => t • x.y v) (hsub ht)
      (r := s / t) ⟨div_pos hs.1 ht.1, (div_le_one ht.1).2 hst⟩
    rw [w396907 G ι c (div_pos hs.1 ht.1) ht.1, div_mul_cancel₀ _ ht.1.ne'] at this
    simp only [w918399 G ι c ht.1, le_inv_mul_iff₀ ht.1]
    exact this
  exact ⟨_, mono.tendsto_nhdsWithin_Ioo_right (Set.nonempty_Ioo.2 hu)
    ⟨0, by rintro _ ⟨s, -, rfl⟩; exact (w921442 G ι c s).v479103 x⟩⟩

theorem w798454 (hc : H ∈ 𝓝 c) (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q)
    (p q : v297605) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (w921442 G ι c s).d p q = dist p q := by
  filter_upwards [v906964 hc p, v906964 hc q, self_mem_nhdsWithin]
    with s hp hq (hs : 0 < s)
  simp only [w921442, v412880.w622924, w243281, v412880.w153851, hι _ hp _ hq, dist_add_left, dist_smul₀,
    Real.norm_eq_abs, abs_of_pos hs, inv_mul_cancel_left₀ hs.ne']

theorem w425776 (F : Flat)
    (h : ∀ x, Tendsto (fun s => (w921442 G ι c s).val x) (𝓝[>] 0) (𝓝 (F.val x))) :
    F.w735106 := by
  intro x t ht
  rcases ht.eq_or_lt with rfl | ht
  · rw [zero_mul]; exact F.w995867 x.T _ fun _ _ => by simp
  have hst : Tendsto (· * t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := tendsto_nhdsWithin_iff.2
    ⟨((by fun_prop : Continuous fun s : ℝ => s * t).tendsto' 0 0 (zero_mul t)).mono_left
      nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun s hs => mul_pos hs ht⟩
  refine tendsto_nhds_unique (h (w156992 x.T fun v => t • x.y v))
    ((((h x).comp hst).const_mul t).congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (w396907 G ι c hs ht x).symm

theorem w176180 (hH : Convex ℝ H) (hc : H ∈ 𝓝 c)
    (hι : ∀ p ∈ H, ∀ q ∈ H, G.d (ι p) (ι q) = dist p q) :
    ∃ F : Flat, F.w735106 ∧ (∀ O, G.v974137 O → F.v974137 O) ∧
      ∀ x : w048932 v297605, (∀ v, c + x.y v ∈ H) → F.val x ≤ (w243281 G ι c).val x := by
  choose f hf using w398137 G hH hc hι
  obtain ⟨F, rfl, hF⟩ := v412880.w012947 (w921442 G ι c) f hf
  have w749239 : ∀ p q, F.d p q = dist p q := fun p q => tendsto_nhds_unique (v412880.w229311 hf p q)
    (tendsto_const_nhds.congr' ((w798454 G hc hι p q).mono fun _ h => h.symm))
  refine ⟨⟨F, w749239⟩, w425776 G ⟨F, w749239⟩ hf,
    fun O hO => hF O (.of_forall fun s =>
      v412880.v974137.v563462 (v412880.v974137.v663963 (v412880.v974137.v663963 hO _) _) _ _),
    fun x hx => le_of_tendsto (hf x) ?_⟩
  filter_upwards [Ioc_mem_nhdsGT one_pos] with r hr
  exact w999113 G hH (mem_of_mem_nhds hc) hι x hx hr

end w357961.w046433
