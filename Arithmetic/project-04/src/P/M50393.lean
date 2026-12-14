import P.M51216

noncomputable section

open Filter Set Topology w439130.w705092.Order

namespace w439130.w705092.w057328
open w772194 (v506607)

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

theorem w747072 : w999662 := by
  intro w727006 w109544 w231953 w941772 w257914 X w962335 A i k V L c hV hL hc w450980
  classical
  obtain ⟨K, C₀, hK, hbound⟩ := w109544 k (A.v752461 i) V L hV hL
  obtain ⟨K', C₁, hK', w217363⟩ := w231953 k V.Δ K hK
  have hcover : ∀ j (h : i ≤ j), V.v372544 (A.v791119 h) ((A.N j).relIndex (A.N i)) :=
    fun j h => ((w257914 X A j).2.2.2.2.2 i h).2.2 k V
  have hrel : ∀ j, i ≤ j → 0 < (A.N j).relIndex (A.N i) ∧
      ((A.N j).relIndex (A.N i) : ℝ) ≤ (A.N j).index := by
    intro j h
    have hmul := Subgroup.relIndex_mul_index (A.anti h)
    have hj := (w257914 X A j).1
    have hi := (w257914 X A i).1
    refine ⟨Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_mul] at hmul; omega, ?_⟩
    rw [← hmul]; exact_mod_cast Nat.le_mul_of_pos_right _ hi
  have w114966 : ∀ j, ∃ f : A.v752461 j → ℂ, (¬ i ≤ j → f = 0) ∧ ∀ h : i ≤ j,
      f ∈ (V.pull (A.v791119 h)).v832321 (L ∘ A.v791119 h) ∧
      (∀ x ∈ V.Ω, ∀ B : Finset (A.v752461 j), (∀ w ∈ B, A.v791119 h w = x) →
        ∑ w ∈ B, ‖f w‖ ^ 2 ≤ max C₀ 0 * Real.exp (L x)) ∧
      (c * (A.N j).index ≤ dim ((V.pull (A.v791119 h)).v832321 (L ∘ A.v791119 h)) →
        ∃ w, A.v791119 h w ∈ V.Ω ∧ V.p (A.v791119 h w) ∈ K' ∧ c ≤ C₁ * V.v957260 * ‖f w‖ ^ 2) := by
    intro j
    by_cases hj : ∃ h : i ≤ j, c * (A.N j).index ≤ dim ((V.pull (A.v791119 h)).v832321 (L ∘ A.v791119 h))
    · obtain ⟨h, hdim⟩ := hj
      obtain ⟨he, hle⟩ := hrel j h
      obtain ⟨f, hf, hb, hw⟩ := w545749 w727006 hV hL hbound w217363 he (hcover j h) hc
        ((mul_le_mul_of_nonneg_left hle hc.le).trans hdim)
      exact ⟨f, fun hn => absurd h hn, fun _ => ⟨hf, fun x hx B hB => (hb x hx B hB).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le), fun _ => hw⟩⟩
    · refine ⟨0, fun _ => rfl, fun h => ⟨⟨fun O σ _ => differentiableOn_const 0, fun _ _ => rfl, 0, fun _ _ => by simp⟩,
        fun x _ B _ => by simpa using mul_nonneg (le_max_right C₀ 0) (Real.exp_pos (L x)).le,
        fun hd => absurd ⟨h, hd⟩ hj⟩⟩
  choose f w029106 hf using w114966
  let s : ℕ → A.Z → ℂ := fun j z => f j (Quotient.mk'' z)
  have w085727 := (w257914 X A i).2.2.2.1
  have w300189 : v431334 (A.N i) (Quotient.mk'' : A.Z → A.v752461 i) V.Ω :=
    { covering := fun x _ => w085727.covering x (mem_univ x)
      cont := w085727.cont
      inv := w085727.inv
      surj := fun x _ => w085727.surj x (mem_univ x)
      trans := fun z z' _ h => w085727.trans z z' (mem_univ _) h }
  have w640410 : ContinuousOn L V.Ω :=
    ((w727006.w998366 k (A.v752461 i) V hV.1).2.2.2.2.2.2.2.2 L (w693908 hL)).1
  have w938110 : ∀ j, (V.pull (Quotient.mk'' : A.Z → A.v752461 i)).w750543 (s j) := by
    intro j O σ hσ
    by_cases hij : i ≤ j
    · have w062960 : Continuous (Quotient.mk'' : A.Z → A.v752461 j) := continuous_quotient_mk'
      have w291618 : (V.pull (A.v791119 hij)).w166675 O ((Quotient.mk'' : A.Z → A.v752461 j) ∘ σ) :=
        ⟨hσ.1, w062960.comp_continuousOn hσ.2.1, fun ξ hξ => hσ.2.2 ξ hξ⟩
      exact ((hf j hij).1).1 O _ w291618
    · have h0 : s j = 0 := funext fun z => by simp [s, w029106 j hij]
      rw [h0]; exact differentiableOn_const 0
  have hsum : ∀ B : Finset (A.N i), ∀ᶠ j in atTop, ∀ (a : A.N i) z, (Quotient.mk'' z : A.v752461 i) ∈ V.Ω →
      ∑ g ∈ B, ‖s j ((a * g) • z)‖ ^ 2 ≤ max C₀ 0 * Real.exp (L (Quotient.mk'' z)) := by
    intro B
    have w286148 : ∀ p ∈ B ×ˢ B, ∀ᶠ j in atTop, p.1 ≠ p.2 → (p.1 : A.G) * (p.2 : A.G)⁻¹ ∉ A.N j := by
      intro p _
      by_cases hp : p.1 = p.2
      · exact Eventually.of_forall fun _ h => absurd hp h
      · refine (A.residual.2 _ ?_).mono fun _ h _ => h
        rw [Ne, mul_inv_eq_one]; exact fun h => hp (Subtype.ext h)
    filter_upwards [eventually_ge_atTop i, (eventually_all_finset _).2 w286148] with j hij hj a z hz
    have w366788 : Set.InjOn (fun g : A.N i => (Quotient.mk'' ((a * g) • z) : A.v752461 j)) B := by
      intro g hg g' hg' heq
      by_contra w713276
      refine hj (g, g') (Finset.mk_mem_product hg hg') w713276 ?_
      obtain ⟨m, hm⟩ := Quotient.exact heq
      have h1 : ((m : A.G) * ((a * g' : A.N i) : A.G)) • z = ((a * g : A.N i) : A.G) • z := by
        rw [mul_smul]; exact hm
      have h2 := (A.principal.trans z (((a * g : A.N i) : A.G) • z) (mem_univ _)
        (A.principal.inv _ z)).unique h1 rfl
      have h3 : (m : A.G) = (a : A.G) * ((g : A.G) * (g' : A.G)⁻¹) * (a : A.G)⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq.2 h2, Subgroup.coe_mul, Subgroup.coe_mul]; group
      have h4 := (A.residual.1 j).1.conj_mem _ (h3 ▸ m.2) (a : A.G)⁻¹
      simpa [mul_assoc] using h4
    have hB : ∀ w ∈ B.image (fun g : A.N i => (Quotient.mk'' ((a * g) • z) : A.v752461 j)),
        A.v791119 hij w = Quotient.mk'' z := by
      intro w hw
      obtain ⟨g, -, rfl⟩ := Finset.mem_image.1 hw
      exact w085727.inv _ _
    calc ∑ g ∈ B, ‖s j ((a * g) • z)‖ ^ 2
          = ∑ w ∈ B.image (fun g : A.N i => (Quotient.mk'' ((a * g) • z) : A.v752461 j)), ‖f j w‖ ^ 2 :=
          (Finset.sum_image (f := fun w => ‖f j w‖ ^ 2) w366788).symm
      _ ≤ max C₀ 0 * Real.exp (L (Quotient.mk'' z)) := ((hf j hij).2.1) _ hz _ hB
  have hM : 0 < C₁ * V.v957260 := by
    obtain ⟨j, h, hd⟩ := w450980.exists
    obtain ⟨w, -, -, hw⟩ := (hf j h).2.2 hd
    by_contra hneg
    have : C₁ * V.v957260 * ‖f j w‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (sq_nonneg _)
    linarith
  have hc' : 0 < Real.sqrt (c / (C₁ * V.v957260)) := Real.sqrt_pos.2 (div_pos hc hM)
  have w657095 : ∃ᶠ j in atTop, ∃ z, (Quotient.mk'' z : A.v752461 i) ∈ V.Ω ∧ V.p (Quotient.mk'' z) ∈ K' ∧
      Real.sqrt (c / (C₁ * V.v957260)) ≤ ‖s j z‖ := by
    refine w450980.mono fun j ⟨h, hd⟩ => ?_
    obtain ⟨w, w810307, hwK, hwc⟩ := (hf j h).2.2 hd
    obtain ⟨z, rfl⟩ := Quotient.mk''_surjective w
    refine ⟨z, w810307, hwK, ?_⟩
    have hle : c / (C₁ * V.v957260) ≤ ‖f j (Quotient.mk'' z)‖ ^ 2 := by
      rw [div_le_iff₀ hM]; linarith
    exact (Real.sqrt_le_sqrt hle).trans_eq (Real.sqrt_sq (norm_nonneg _))
  exact w941772 k (A.v752461 i) A.Z (A.N i) V Quotient.mk'' L K' (max C₀ 0) (Real.sqrt (c / (C₁ * V.v957260))) s hV.1
    w300189 w640410 hK' hc' w938110 hsum w657095

end w439130.w705092.w057328
