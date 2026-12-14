import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w528630
open MvPolynomial IntermediateField Height Filter Module

theorem w711162 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (M : IntermediateField K Ω)
    (S : Set M) (h : adjoin K (Subtype.val '' S) = M) : adjoin K S = ⊤ :=
  lift_injective M (by rw [lift_adjoin, IntermediateField.lift_top, h])

theorem w185254 {ι R S : Type} [CommRing R] [CommRing S] (P : Polynomial (MvPolynomial ι ℤ))
    (W : ι → R) (f : R →+* S) :
    (P.map (eval₂Hom (Int.castRingHom R) W)).map f =
      P.map (eval₂Hom (Int.castRingHom S) fun i => f (W i)) := by
  rw [Polynomial.map_map, comp_eval₂Hom,
    RingHom.ext_int (f.comp (Int.castRingHom R)) (Int.castRingHom S)]

theorem w339151 {E : Type} [Field E] [NumberField E] (G : MvPolynomial (Fin 2) E)
    (s : Finset (Fin 2 →₀ ℕ)) : ∑ m ∈ s, logHeight₁ (G.coeff m) ≤ w338772 G := by
  classical
  calc ∑ m ∈ s, logHeight₁ (G.coeff m) ≤ ∑ m ∈ s ∪ G.support, logHeight₁ (G.coeff m) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun _ _ _ => zero_le_logHeight₁ _)
    _ = w338772 G := by
      unfold w338772
      symm
      apply Finset.sum_subset Finset.subset_union_right
      intro m _ hm
      rw [notMem_support_iff.mp hm, logHeight₁_zero]

section
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

structure w839332 (g a : A) (w : B) (n k : ℕ) : Type 1 where
  E : Type
  L : Type
  [w864189 : Field E]
  [w652317 : NumberField E]
  [fL : Field L]
  [w433010 : Algebra E L]
  t : A →+* E
  ρ : B →+* L
  z : Fin 2 → L
  G : MvPolynomial (Fin 2) E
  tr : Algebra.Transcendental E L
  gen : v129616 t ρ
  hw : ρ w ≠ 0
  hg : t g ≠ 0
  pl : w486150 n z G
  w641148 : (k : ℝ) * (w338772 G + finrank ℚ E) < logHeight₁ (t a)

attribute [instance] w839332.w864189 w839332.w652317 w839332.fL w839332.w433010

theorem v044035 (hLE : w093046) (hLP : w714337) (w098367 : w272934) (w902584 : v722125)
    (w773021 : v462320) (w051453 : w210951) (g a : A) (u w : B) (N n : ℕ)
    (hft : Algebra.FiniteType A B) (w795580 : w580764 A u w N) (w315002 : w833705 B g)
    (hb : ∀ k, Nonempty (w839332 g a w n k)) : False := by
  let X : ∀ k, w839332 g a w n k := fun k => Classical.choice (hb k)
  let 𝒰 : Ultrafilter ℕ := hyperfilter ℕ
  obtain ⟨K, _, e, he⟩ := (hLE 𝒰 (fun k => (X k).E)).1
  obtain ⟨Ω, _, ℓ, hℓ⟩ := (hLE 𝒰 (fun k => (X k).L)).1
  obtain ⟨hK0, ψ, hψ⟩ := (hLE 𝒰 (fun k => (X k).L)).2 (fun k => (X k).E) K Ω e ℓ
    (fun k => algebraMap (X k).E (X k).L) he hℓ
  have : CharZero K := hK0 (fun k => inferInstance)
  let _ : Algebra K Ω := ψ.toAlgebra
  have w119278 : ∀ v, algebraMap K Ω (e v) = ℓ fun k => algebraMap (X k).E (X k).L (v k) := hψ
  obtain ⟨H, w152520, w403624, w360295, w602727⟩ := hLP 𝒰 (fun k => (X k).E) (fun k => (X k).L) K Ω e ℓ
    he hℓ w119278 n (fun k => (X k).G) (fun k => ⟨(X k).pl.2.1, (X k).pl.2.2.2⟩)
  obtain ⟨⟨j, hj⟩, hadj⟩ := w098367 𝒰 (fun k => (X k).E) (fun k => (X k).L) K Ω e ℓ he hℓ w119278
    A B u w N n (fun k => (X k).t) (fun k => (X k).ρ) (fun i k => (X k).z i) (fun k => (X k).G)
    hft w795580 (fun k => ⟨(X k).tr, (X k).gen, (X k).hw, (X k).pl⟩)
  let w108872 : B →+* Ω := ℓ.comp (RingHom.pi fun k => (X k).ρ)
  let w109547 : A →+* K := e.comp (RingHom.pi fun k => (X k).t)
  let M : IntermediateField K Ω := adjoin K (Set.range w108872)
  have w322553 : M = adjoin K (Set.range fun i => ℓ fun k => (X k).z i) := hadj
  have w926280 : ∀ i, (ℓ fun k => (X k).z i) ∈ M := fun i => by
    rw [w322553]; exact subset_adjoin _ _ ⟨i, rfl⟩
  let w174531 : Fin 2 → M := fun i => ⟨_, w926280 i⟩
  let ρ' : B →+* M := w108872.codRestrict M (fun b => subset_adjoin _ _ ⟨b, rfl⟩)
  have hgen : v129616 w109547 ρ' := by
    refine ⟨RingHom.ext fun x => Subtype.ext ?_, w711162 M _ ?_⟩
    · have hx := fun k => RingHom.congr_fun (X k).gen.1 x
      show (ℓ fun k => (X k).ρ (algebraMap A B x)) = algebraMap K Ω (e fun k => (X k).t x)
      rw [w119278]
      congr 1
      funext k
      exact hx k
    · rw [← Set.range_comp]
      rfl
  have w829438 : w486150 n w174531 H := by
    refine ⟨w711162 M _ ?_, w152520, ?_, w403624⟩
    · rw [← Set.range_comp]
      exact w322553.symm
    · apply Subtype.val_injective
      have h1 := comp_aeval_apply w174531 M.val H
      have h2 := w602727 (fun i k => (X k).z i)
      have h3 : (fun k => aeval (fun i => (X k).z i) (X k).G) = 0 := funext fun k => (X k).pl.2.2.1
      show M.val (aeval w174531 H) = M.val 0
      rw [h1, map_zero]
      exact h2.trans (by rw [h3, map_zero])
  have w592256 : Algebra.Transcendental K M :=
    ⟨⟨w174531 j, fun h => hj ((isAlgebraic_algHom_iff M.val Subtype.val_injective).mpr h)⟩⟩
  have w111155 : w109547 g ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := ((he.2 _).1 h).exists
    exact (X k).hg hk
  let ι := (↑H.support : Type)
  let W : ι → ∀ k, (X k).E := fun m k => ((X k).G).coeff m.1
  let w454046 : ι → K := fun m => e (W m)
  let w219224 : Subfield K := Subfield.closure (Set.range w454046)
  have hcoeff : ∀ m, H.coeff m ∈ w219224 := by
    intro m
    by_cases hm : m ∈ H.support
    · rw [w360295 m]
      exact Subfield.subset_closure ⟨⟨m, hm⟩, rfl⟩
    · rw [notMem_support_iff.mp hm]
      exact zero_mem _
  have halg := w902584 A B K M g a w109547 ρ' n w174531 H w219224 w315002 w592256 w111155 hgen w829438 hcoeff
  obtain ⟨P, hP0, w240754⟩ := w773021 ι K w454046 (w109547 a) halg
  obtain ⟨c, hc⟩ := w051453 ι P
  let Q := P.map (eval₂Hom (Int.castRingHom (∀ k, (X k).E)) W)
  have hQe : P.map (eval₂Hom (Int.castRingHom K) w454046) = Q.map e := (w185254 P W e).symm
  have w305288 : ∀ k, Q.map (Pi.evalRingHom (fun k => (X k).E) k) =
      P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k) := fun k =>
    w185254 P W _
  let T : ∀ k, (X k).E := fun k => (X k).t a
  have w432456 : ∀ᶠ k in (𝒰 : Filter ℕ),
      (P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k)).IsRoot ((X k).t a) := by
    rw [hQe] at w240754
    have h0 : e (Q.eval T) = 0 := by
      rw [← Polynomial.eval₂_at_apply, ← Polynomial.eval_map]
      exact w240754
    filter_upwards [(he.2 _).1 h0] with k hk
    rw [← w305288 k, Polynomial.IsRoot, Polynomial.eval_map]
    show Polynomial.eval₂ (Pi.evalRingHom _ k) (Pi.evalRingHom _ k T) Q = 0
    rw [Polynomial.eval₂_at_apply]
    exact hk
  have hnz : ∀ᶠ k in (𝒰 : Filter ℕ),
      P.map (eval₂Hom (Int.castRingHom (X k).E) fun m => W m k) ≠ 0 := by
    rw [hQe] at hP0
    obtain ⟨i, hi⟩ : ∃ i, (Q.map e).coeff i ≠ 0 := by
      by_contra hh
      apply hP0
      ext i
      rw [Polynomial.coeff_zero]
      by_contra h'
      exact hh ⟨i, h'⟩
    rw [Polynomial.coeff_map] at hi
    have w000881 : ∀ᶠ k in 𝒰, ¬ Q.coeff i k = 0 :=
      Ultrafilter.eventually_not.mpr fun hh => hi ((he.2 _).2 hh)
    filter_upwards [w000881] with k hk w579418
    apply hk
    have := congrArg (fun p => Polynomial.coeff p i) ((w305288 k).trans w579418)
    simpa [Polynomial.coeff_map] using this
  have w657095 : ∀ᶠ k : ℕ in (𝒰 : Filter ℕ), |c| < (k : ℝ) :=
    Nat.hyperfilter_le_atTop (tendsto_natCast_atTop_atTop.eventually_gt_atTop |c|)
  obtain ⟨k, w578897, w053627, w809222⟩ := (w432456.and (hnz.and w657095)).exists
  have hb1 := hc (X k).E (fun m => W m k) ((X k).t a) w053627 w578897
  have hb2 := (X k).w641148
  have hS : ∑ i : ι, logHeight₁ (W i k) ≤ w338772 (X k).G := by
    have := w339151 (X k).G H.support
    rwa [← Finset.sum_coe_sort H.support] at this
  have hS0 : 0 ≤ ∑ i : ι, logHeight₁ (W i k) := Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _
  have hd : (1 : ℝ) ≤ finrank ℚ (X k).E := Nat.one_le_cast.mpr finrank_pos
  have e1 : c * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) ≤
      |c| * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) :=
    mul_le_mul_of_nonneg_right (le_abs_self c) (by linarith)
  have e2 : |c| * (∑ i : ι, logHeight₁ (W i k) + finrank ℚ (X k).E) ≤
      |c| * (w338772 (X k).G + finrank ℚ (X k).E) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg c)
  have w694113 : |c| * (w338772 (X k).G + finrank ℚ (X k).E) <
      k * (w338772 (X k).G + finrank ℚ (X k).E) :=
    mul_lt_mul_of_pos_right w809222 (by linarith)
  linarith

end

end w528630

theorem w528630 : w487664 := by
  intro _ hLE hLP w098367 w902584 w773021 w051453 A B _ _ _ g a u w N n hft w795580 w315002
  by_contra w713276
  refine _root_.w439130.w285463.v861911.w528630.v044035 hLE hLP w098367 w902584 w773021 w051453
    g a u w N n hft w795580 w315002 fun k => ?_
  by_contra hk
  apply w713276
  refine ⟨k, fun E L _ _ _ _ t ρ z G w592256 hgen hw hg w618899 => ?_⟩
  by_contra hlt
  exact hk ⟨⟨E, L, t, ρ, z, G, w592256, hgen, hw, hg, w618899, not_le.mp hlt⟩⟩

end w439130.w285463.v861911
