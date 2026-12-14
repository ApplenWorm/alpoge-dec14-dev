import P.M40020

noncomputable section

open Filter Set Topology

namespace w439130.w705092.Order
open w772194 (v506607 w142498)

private theorem w693908 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} {L : X → ℝ}
    (hL : U.v414791 L) : U.w021741 L := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hL
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private theorem w545749 (w727006 : v602443) {n : ℕ} {X : Type} [TopologicalSpace X] {U : w166840 X n}
    {L : X → ℝ} {K K' : Set (v506607 n)} {C₀ C₁ c : ℝ} (hU : U.w712291) (hL : U.v414791 L)
    (hbound : ∀ (X' : Type) [TopologicalSpace X'] (π : X' → X) (e : ℕ) (b : ℝ), U.v372544 π e → 0 ≤ b →
      ∀ f ∈ (U.pull π).v832321 (L ∘ π), (∀ ξ ∈ K, ∑ᶠ z ∈ (U.pull π).v288850 ξ, ‖f z‖ ^ 2 ≤ b) →
        ∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) → ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C₀ * b * Real.exp (L x))
    (w217363 : ∀ (X : Type) [TopologicalSpace X] (U' : w166840 X n) (V : Submodule ℂ (X → ℂ)), U'.w169128 →
      U'.Δ = U.Δ → Module.Finite ℂ V → V ≠ ⊥ →
      (∀ f ∈ V, U'.w750543 f ∧ ((∀ x ∈ U'.Ω, U'.p x ∈ K → f x = 0) → f = 0)) → ∃ f ∈ V,
        (∀ ξ ∈ K, ∑ᶠ x ∈ U'.v288850 ξ, ‖f x‖ ^ 2 ≤ 1) ∧
        ∃ x ∈ U'.Ω, U'.p x ∈ K' ∧ (Module.finrank ℂ V : ℝ) ≤ C₁ * U'.v957260 * ‖f x‖ ^ 2)
    {X' : Type} [TopologicalSpace X'] {π : X' → X} {e : ℕ} (he : 0 < e) (hπ : U.v372544 π e) (hc : 0 < c)
    (hdim : c * e ≤ dim ((U.pull π).v832321 (L ∘ π))) :
    ∃ f ∈ (U.pull π).v832321 (L ∘ π), (∀ x ∈ U.Ω, ∀ A : Finset X', (∀ z ∈ A, π z = x) →
        ∑ z ∈ A, ‖f z‖ ^ 2 ≤ C₀ * Real.exp (L x)) ∧
      ∃ w, π w ∈ U.Ω ∧ U.p (π w) ∈ K' ∧ c ≤ C₁ * U.v957260 * ‖f w‖ ^ 2 := by
  have hcov := w727006.cover n X X' U π e hU.1 hπ
  have w660042 : (U.pull π).w169128 := hcov.1
  have w123776 : (U.pull π).w021741 (L ∘ π) := hcov.2.2.2.2.2.1 L (w693908 hL)
  have hfin := ((w727006.w329465 n X' (U.pull π) w660042).2 (L ∘ π) w123776).2.1
  have w477261 := (w727006.mass n X' (U.pull π) w660042).2.2.1 (L ∘ π)
  set V := Submodule.span ℂ ((U.pull π).v832321 (L ∘ π)) with hV
  have hmem : ∀ f ∈ V, f ∈ (U.pull π).v832321 (L ∘ π) := fun f hf => (Set.ext_iff.1 w477261 f).1 hf
  have w579418 : ∀ f ∈ (U.pull π).v832321 (L ∘ π), (∀ x ∈ (U.pull π).Ω, (U.pull π).p x ∈ K → f x = 0) → f = 0 := by
    intro f hf w307406
    have h0 := hbound X' π e 0 hπ le_rfl f hf (fun ξ hξ => by
      refine le_of_eq (finsum_mem_eq_zero_of_forall_eq_zero fun z hz => ?_)
      have w769612 : (U.pull π).p z ∈ K := (show (U.pull π).p z = ξ from hz.2) ▸ hξ
      simp [w307406 z hz.1 w769612])
    funext z
    by_cases hz : π z ∈ U.Ω
    · have h1 := h0 (π z) hz {z} (by simp)
      simpa using h1
    · exact hf.2.1 z hz
  have hV0 : V ≠ ⊥ := by
    intro hbot
    have h1 : (dim ((U.pull π).v832321 (L ∘ π)) : ℝ) = 0 := by
      simp [dim, ← hV, hbot]
    have h2 : 0 < c * e := mul_pos hc (Nat.cast_pos.2 he)
    linarith
  obtain ⟨f, w118556, hK1, w, hw, w653313, hrank⟩ := w217363 X' (U.pull π) V w660042 rfl hfin hV0
    fun f hf => ⟨(hmem f hf).1, w579418 f (hmem f hf)⟩
  have hfb := hmem f w118556
  refine ⟨f, hfb, fun x hx A hA => by simpa using hbound X' π e 1 hπ zero_le_one f hfb hK1 x hx A hA,
    w, hw, w653313, ?_⟩
  have w795580 : ((U.pull π).v957260 : ℝ) = e * U.v957260 := by rw [hcov.2.1]; push_cast; ring
  have h1 : (e : ℝ) * c ≤ e * (C₁ * U.v957260 * ‖f w‖ ^ 2) := by
    calc (e : ℝ) * c = c * e := by ring
      _ ≤ Module.finrank ℂ V := hdim
      _ ≤ C₁ * (U.pull π).v957260 * ‖f w‖ ^ 2 := hrank
      _ = e * (C₁ * U.v957260 * ‖f w‖ ^ 2) := by rw [w795580]; ring
  exact le_of_mul_le_mul_left h1 (Nat.cast_pos.2 he)

theorem w683460 : w914583 := by
  intro w727006 w345046 w109544 w231953 w941772 n d A X Z w962335 w729652 w479179 U y π ι L c hU hy hinj w275348 hL hc w450980
  classical
  obtain ⟨K, C₀, hK, hbound⟩ := w109544 n X U L hU hL
  obtain ⟨K', C₁, hK', w217363⟩ := w231953 n U.Δ K hK
  have hcover : ∀ j, U.v372544 ((A.F j).proj y) (A.F j).deg := fun j => (w345046 d X y hy hinj).1 (A.F j) n U
  have w114966 : ∀ j, ∃ f : (A.F j).Over y → ℂ, f ∈ (U.pull ((A.F j).proj y)).v832321 (L ∘ (A.F j).proj y) ∧
      (∀ x ∈ U.Ω, ∀ B : Finset ((A.F j).Over y), (∀ z ∈ B, (A.F j).proj y z = x) →
        ∑ z ∈ B, ‖f z‖ ^ 2 ≤ max C₀ 0 * Real.exp (L x)) ∧
      (c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).v832321 (L ∘ (A.F j).proj y)) →
        ∃ w, (A.F j).proj y w ∈ U.Ω ∧ U.p ((A.F j).proj y w) ∈ K' ∧ c ≤ C₁ * U.v957260 * ‖f w‖ ^ 2) := by
    intro j
    by_cases hj : c * (A.F j).deg ≤ dim ((U.pull ((A.F j).proj y)).v832321 (L ∘ (A.F j).proj y))
    · obtain ⟨f, hf, hb, hw⟩ :=
        w545749 w727006 hU hL hbound w217363 (A.F j).deg_pos (hcover j) hc hj
      exact ⟨f, hf, fun x hx B hB => (hb x hx B hB).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), fun _ => hw⟩
    · refine ⟨0, ⟨fun O σ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩,
        fun x _ B _ => by simpa using mul_nonneg (le_max_right C₀ 0) (Real.exp_pos (L x)).le,
        fun h => absurd h hj⟩
  choose f hfb w720677 w703174 using w114966
  have hq : ∀ j (z : Z), y (π z) = (A.F j).q (A.r j (ι z)) := fun j z => by
    rw [(A.quotient j).2.2.1 (ι z)]; exact (w275348.2.2.2 z).symm
  let φ : ∀ j, Z → (A.F j).Over y := fun j z => ⟨(π z, A.r j (ι z)), hq j z⟩
  let s : ℕ → Z → ℂ := fun j z => f j (φ j z)
  have w300189 : v431334 A.G π U.Ω :=
    { covering := fun x _ => w275348.1.covering x (mem_univ x)
      cont := w275348.1.cont
      inv := w275348.1.inv
      surj := fun x _ => w275348.1.surj x (mem_univ x)
      trans := fun z z' _ h => w275348.1.trans z z' (mem_univ _) h }
  have w684597 : Continuous π := continuousOn_univ.1 (by simpa using w275348.1.covering.continuousOn)
  have w640410 : ContinuousOn L U.Ω :=
    ((w727006.w998366 n X U hU.1).2.2.2.2.2.2.2.2 L (w693908 hL)).1
  have w938110 : ∀ j, (U.pull π).w750543 (s j) := by
    intro j O σ hσ
    have hφ : Continuous (φ j) := (w684597.prodMk ((A.quotient j).1.comp w275348.2.1)).subtype_mk (hq j)
    have w291618 : (U.pull ((A.F j).proj y)).w166675 O (φ j ∘ σ) :=
      ⟨hσ.1, hφ.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
    exact (hfb j).1 O (φ j ∘ σ) w291618
  have hsum : ∀ B : Finset A.G, ∀ᶠ j in atTop, ∀ (k : A.G) z, π z ∈ U.Ω →
      ∑ g ∈ B, ‖s j ((k * g) • z)‖ ^ 2 ≤ max C₀ 0 * Real.exp (L (π z)) := by
    intro B
    have w286148 : ∀ p ∈ B ×ˢ B, ∀ᶠ j in atTop, p.1 ≠ p.2 → p.1 * p.2⁻¹ ∉ A.N j := by
      intro p _
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ h => absurd hp h
      · exact (A.residual.2 _ (by rwa [Ne, mul_inv_eq_one])).mono fun _ h _ => h
    filter_upwards [(eventually_all_finset _).2 w286148] with j hj k z hz
    have w366788 : Set.InjOn (fun g => φ j ((k * g) • z)) B := by
      intro g hg g' hg' heq
      by_contra w713276
      refine hj (g, g') (Finset.mk_mem_product hg hg') w713276 ?_
      have h1 : A.r j (ι ((k * g) • z)) = A.r j (ι ((k * g') • z)) :=
        congrArg (fun w : (A.F j).Over y => w.1.2) heq
      simp only [w275348.2.2.1] at h1
      have h2 : A.r j (((k * g) * (k * g')⁻¹) • ((k * g') • ι z)) = A.r j ((k * g') • ι z) := by
        rw [smul_smul, inv_mul_cancel_right]; exact h1
      have h3 := (A.quotient j).2.2.2 _ _ h2
      have h4 := (A.residual.1 j).1.conj_mem _ h3 k⁻¹
      have h5 : g * g'⁻¹ = k⁻¹ * ((k * g) * (k * g')⁻¹) * k⁻¹⁻¹ := by group
      rw [h5]; exact h4
    have hB : ∀ w ∈ B.image (fun g => φ j ((k * g) • z)), (A.F j).proj y w = π z := by
      intro w hw
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
      exact w275348.1.inv _ _
    calc ∑ g ∈ B, ‖s j ((k * g) • z)‖ ^ 2 = ∑ w ∈ B.image (fun g => φ j ((k * g) • z)), ‖f j w‖ ^ 2 :=
          (Finset.sum_image (f := fun w => ‖f j w‖ ^ 2) w366788).symm
      _ ≤ max C₀ 0 * Real.exp (L (π z)) := w720677 j (π z) hz _ hB
  have hM : 0 < C₁ * U.v957260 := by
    obtain ⟨j, hj⟩ := w450980.exists
    obtain ⟨w, -, -, hw⟩ := w703174 j hj
    by_contra hneg
    have : C₁ * U.v957260 * ‖f j w‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (sq_nonneg _)
    linarith
  have hc' : 0 < Real.sqrt (c / (C₁ * U.v957260)) := Real.sqrt_pos.2 (div_pos hc hM)
  have w657095 : ∃ᶠ j in atTop, ∃ z, π z ∈ U.Ω ∧ U.p (π z) ∈ K' ∧ Real.sqrt (c / (C₁ * U.v957260)) ≤ ‖s j z‖ := by
    refine w450980.mono fun j hj => ?_
    obtain ⟨w, w810307, hwK, hwc⟩ := w703174 j hj
    obtain ⟨z₀, hz₀⟩ := w275348.1.surj ((A.F j).proj y w) (mem_univ _)
    obtain ⟨e, he⟩ := (A.quotient j).2.1 w.1.2
    have w221290 : A.q e = A.q (ι z₀) := by
      rw [← (A.quotient j).2.2.1 e, he, w275348.2.2.2 z₀, hz₀]; exact w.2.symm
    obtain ⟨g, hg, -⟩ := A.principal.trans (ι z₀) e (by rw [w275348.2.2.2 z₀]; exact hinj _) w221290
    have hφw : φ j (g • z₀) = w := by
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · exact (w275348.1.inv g z₀).trans hz₀
      · change A.r j (ι (g • z₀)) = w.1.2
        rw [w275348.2.2.1, hg, he]
    refine ⟨g • z₀, ?_, ?_, ?_⟩
    · rw [w275348.1.inv]; rw [hz₀]; exact w810307
    · rw [w275348.1.inv]; rw [hz₀]; exact hwK
    · change Real.sqrt (c / (C₁ * U.v957260)) ≤ ‖f j (φ j (g • z₀))‖
      rw [hφw]
      have hle : c / (C₁ * U.v957260) ≤ ‖f j w‖ ^ 2 := by
        rw [div_le_iff₀ hM]; linarith
      exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
  exact w941772 n X Z A.G U π L K' (max C₀ 0) (Real.sqrt (c / (C₁ * U.v957260))) s hU.1 w300189 w640410 hK' hc' w938110
    hsum w657095

end w439130.w705092.Order
