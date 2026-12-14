import Mathlib
import P.M52385
import P.M19542
import P.M61749
import P.M50828
import P.M27385
import P.M34245
import P.M54198
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix Complex Set Filter Topology Module
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem w630612 {𝔩 : Lie g} (h : w522554 𝔩) {Y : v460876 g ℝ} (hY : Y ∈ w398963 𝔩) : w238469 Y := by
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have hA' := congrArg (Rat.castHom ℝ).mapMatrix
      (show Aᵀ * J (Fin g) ℚ + J (Fin g) ℚ * A = 0 from h A hA)
    rw [map_add, map_mul, map_mul, map_zero] at hA'
    have w513829 : (Rat.castHom ℝ).mapMatrix (J (Fin g) ℚ) = J (Fin g) ℝ := by
      simp only [RingHom.mapMatrix_apply, Matrix.J, Matrix.fromBlocks_map, Matrix.map_zero _ (map_zero _)]
      congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [one_apply, hij]
    have hT : (Rat.castHom ℝ).mapMatrix Aᵀ = (A.map (Rat.cast : ℚ → ℝ))ᵀ := by
      simp [Matrix.transpose_map]
    have hA : (Rat.castHom ℝ).mapMatrix A = A.map (Rat.cast : ℚ → ℝ) := by
      simp
    rw [w513829, hT, hA] at hA'
    exact hA'
  | zero => simp [w238469]
  | add x y _ _ hx hy =>
    unfold w238469 at *
    rw [transpose_add, add_mul, mul_add, add_add_add_comm, hx, hy, add_zero]
  | smul a x _ hx =>
    unfold w238469 at *
    rw [transpose_smul, smul_mul, Matrix.mul_smul, ← smul_add, hx, smul_zero]

private theorem w148950 (𝔩 : Lie g) : IsClosed (w398963 𝔩 : Set (v460876 g ℝ)) :=
  Submodule.closed_of_finiteDimensional (w398963 𝔩)

private theorem w087785 (𝔩 : Lie g) (τ₀ : w300491 g) {τ : w300491 g} (hτ : τ ∈ w499241 g)
    (hc : τ ∈ closure (v460018 𝔩 τ₀)) : τ ∈ v460018 𝔩 τ₀ := by
  have hcont : ContinuousWithinAt (fun τ => w040329 τ - w040329 τ₀) (v460018 𝔩 τ₀) τ :=
    (((w550940 g).2.2.1 τ hτ).mono fun x hx => hx.1).sub continuousWithinAt_const
  have hsub : (fun τ => w040329 τ - w040329 τ₀) '' v460018 𝔩 τ₀ ⊆ w398963 𝔩 := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx.2
  exact ⟨hτ, (w148950 𝔩).closure_subset_iff.2 hsub (hcont.mem_closure_image hc)⟩

private theorem w426564 {𝔩 : Lie g} {τ₀ τ : w300491 g} (h : w496948 𝔩 τ₀) (hτ : τ ∈ v460018 𝔩 τ₀) :
    w496948 𝔩 τ := by
  obtain ⟨-, w217862, hn⟩ := h
  refine ⟨hτ.1, w217862, fun A hA => ?_⟩
  have hb := ((w495906 g).2.2 𝔩).2.2.1 _ hτ.2 _ (Submodule.subset_span ⟨A, hA, rfl⟩)
  have he : w040329 τ * toR A - toR A * w040329 τ = (w040329 τ₀ * toR A - toR A * w040329 τ₀) +
      ((w040329 τ - w040329 τ₀) * toR A - toR A * (w040329 τ - w040329 τ₀)) := by
    simp only [sub_mul, mul_sub]
    abel
  rw [he]
  exact add_mem (hn A hA) hb

private theorem w336078 {𝔩 : Lie g} {τ₀ τ : w300491 g} (hτ : τ ∈ v460018 𝔩 τ₀) :
    v460018 𝔩 τ = v460018 𝔩 τ₀ := by
  ext τ'
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using add_mem h2 hτ.2
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simpa using sub_mem h2 hτ.2

private theorem w018746 {τ₁ : w300491 g} (h₁ : τ₁ ∈ w499241 g) {s : w300491 g} (hs : s.IsSymm)
    {U : Set (w300491 g)} (hU : IsOpen U) (hτ₁ : τ₁ ∈ U) :
    ∃ ε : ℝ, ε ≠ 0 ∧ (ε : ℂ) • s ∈ w739387 τ₁ ∧ w840275 τ₁ ((ε : ℂ) • s) ∈ U := by
  obtain ⟨w340827, -, w320212, -, ⟨O, hO, hdisc⟩, -, w399657⟩ := w083142 g τ₁ h₁
  have h0 : (0 : w300491 g) ∈ w739387 τ₁ := by
    have := (w340827 τ₁ h₁).1
    rwa [w320212] at this
  have w750965 : w840275 τ₁ 0 = τ₁ := by
    have := (w340827 τ₁ h₁).2
    rwa [w320212] at this
  have hc : Continuous fun t : ℝ => (t : ℂ) • s := by fun_prop
  have w121756 : (0 : w300491 g) ∈ O := by
    rw [hdisc] at h0
    exact h0.1
  have w039659 : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) • s ∈ w739387 τ₁ := by
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, (t : ℂ) • s ∈ O := by
      apply hc.continuousAt.preimage_mem_nhds
      simpa using hO.mem_nhds w121756
    filter_upwards [hmem] with t ht
    rw [hdisc]
    exact ⟨ht, hs.smul _⟩
  have htend : Tendsto (fun t : ℝ => (t : ℂ) • s) (𝓝 0) (𝓝[w739387 τ₁] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, w039659⟩
    simpa using hc.tendsto 0
  have w699822 : ∀ᶠ t : ℝ in 𝓝 0, w840275 τ₁ ((t : ℂ) • s) ∈ U := by
    have hw := (w399657 0 h0).tendsto.comp htend
    rw [w750965] at hw
    exact hw (hU.mem_nhds hτ₁)
  have w000881 : ∀ᶠ t : ℝ in 𝓝[≠] 0, ((t : ℂ) • s ∈ w739387 τ₁ ∧ w840275 τ₁ ((t : ℂ) • s) ∈ U) ∧ t ≠ 0 :=
    ((w039659.and w699822).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
  obtain ⟨ε, ⟨hd, hu⟩, hε⟩ := w000881.exists
  exact ⟨ε, hε, hd, hu⟩

private theorem w482307 {𝔩 w431854 : Lie g} {τ₀ : w300491 g} (h : w496948 𝔩 τ₀) (h' : w496948 w431854 τ₀)
    (hle : w398963 𝔩 ⊓ v034485 τ₀ ≤ w398963 w431854) : v460018 𝔩 τ₀ ⊆ v460018 w431854 τ₀ := by
  intro τ hτ
  have hs := (w322059 g 𝔩 τ₀ h τ hτ.1).1 hτ
  obtain ⟨hsym, hY⟩ := (((w070936 g τ₀ h.1).2.2.2 𝔩 h).1 (co τ₀ τ)).1 hs
  have hanti := ((w070936 g τ₀ h.1).1 (co τ₀ τ) hsym).2
  have hs' : co τ₀ τ ∈ slice w431854 τ₀ :=
    (((w070936 g τ₀ h'.1).2.2.2 w431854 h').1 (co τ₀ τ)).2 ⟨hsym, hle ⟨hY, hanti⟩⟩
  exact (w322059 g w431854 τ₀ h' τ hτ.1).2 hs'

private theorem w751836 (τ₀ s : w300491 g) (ε : ℝ) : w237774 τ₀ ((ε : ℂ) • s) = ε • w237774 τ₀ s := by
  ext i j
  simp [w237774, w596062, Matrix.mul_smul, Matrix.smul_mul]
  ring

private theorem w676406 {𝔩 w431854 : Lie g} {τ₁ : w300491 g} (h : w496948 𝔩 τ₁) (h' : w496948 w431854 τ₁)
    (hle : ¬ w398963 𝔩 ⊓ v034485 τ₁ ≤ w398963 w431854) {U : Set (w300491 g)} (hU : IsOpen U) (hτ₁ : τ₁ ∈ U) :
    ∃ τ ∈ U ∩ v460018 𝔩 τ₁, τ ∉ v460018 w431854 τ₁ := by
  obtain ⟨Y, w703501, w515559⟩ := SetLike.not_le_iff_exists.1 hle
  obtain ⟨w107008, w817816⟩ := Submodule.mem_inf.1 w703501
  have h7 := w070936 g τ₁ h.1
  obtain ⟨s, ⟨hsym, hsY⟩, -⟩ := h7.2.1 Y w817816 (w630612 h.2.1 w107008)
  obtain ⟨ε, hε, hd, hU'⟩ := w018746 h.1 hsym hU hτ₁
  obtain ⟨w297726, w734129, -⟩ := (w083142 g τ₁ h.1).2.1 _ hd
  have w721173 : s ∈ slice 𝔩 τ₁ := ((h7.2.2.2 𝔩 h).1 s).2 ⟨hsym, hsY ▸ w107008⟩
  refine ⟨w840275 τ₁ ((ε : ℂ) • s), ⟨hU', ?_⟩, fun w660186 => w515559 ?_⟩
  · refine (w322059 g 𝔩 τ₁ h _ w297726).2 ?_
    rw [w734129]
    exact (slice 𝔩 τ₁).smul_mem _ w721173
  · have hsl' := (w322059 g w431854 τ₁ h' _ w297726).1 w660186
    rw [w734129] at hsl'
    have hr := ((((w070936 g τ₁ h'.1).2.2.2 w431854 h').1 _).1 hsl').2
    rw [w751836, hsY] at hr
    exact (Submodule.smul_mem_iff _ hε).1 hr

private theorem w104200 (𝔩 : Lie g) : ∃ F : v460876 g ℝ → ℝ, Continuous F ∧
    ∀ τ, w496948 𝔩 τ → F (w040329 τ) = finrank ℝ ↥(w398963 𝔩 ⊓ v034485 τ) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (w398963 𝔩)
  set P : v460876 g ℝ →ₗ[ℝ] v460876 g ℝ := (w398963 𝔩).subtype ∘ₗ (w398963 𝔩).projectionOnto q hq with hP
  have w224487 : ∀ Z, P Z ∈ w398963 𝔩 := fun Z => (((w398963 𝔩).projectionOnto q hq) Z).2
  have w739179 : ∀ Z ∈ w398963 𝔩, P Z = Z := fun Z w512847 => by
    simp [hP, Submodule.projectionOnto_apply_left hq ⟨Z, w512847⟩]
  let T : v460876 g ℝ → (v460876 g ℝ →ₗ[ℝ] v460876 g ℝ) := fun M =>
    ((1 / 2 : ℝ) • (LinearMap.id + LinearMap.mulLeft ℝ M ∘ₗ LinearMap.mulRight ℝ M)) ∘ₗ P
  have hT : ∀ M Z, T M Z = (1 / 2 : ℝ) • (P Z + M * P Z * M) := by
    intro M Z
    simp [T, mul_assoc]
  let b := Module.finBasis ℝ (v460876 g ℝ)
  refine ⟨fun M => ∑ i, b.coord i (T M (b i)), ?_, ?_⟩
  · refine continuous_finsetSum _ fun i _ => ?_
    have hc : Continuous (b.coord i) := (b.coord i).continuous_of_finiteDimensional
    refine hc.comp ?_
    simp only [hT]
    exact (continuous_const : Continuous fun _ : v460876 g ℝ => (1 / 2 : ℝ)).smul
      (continuous_const.add (Continuous.matrix_mul
      (Continuous.matrix_mul continuous_id (continuous_const : Continuous fun _ : v460876 g ℝ => P (b i)))
      continuous_id))
  · intro τ hN
    have w513829 : w040329 τ * w040329 τ = -1 := ((w550940 g).1 τ hN.1).1
    have h5 := (w085930 g 𝔩 τ hN).1
    have w424751 : LinearMap.IsProj (w398963 𝔩 ⊓ v034485 τ) (T (w040329 τ)) := by
      constructor
      · intro Z
        rw [hT]
        refine ⟨(w398963 𝔩).smul_mem _ ((w398963 𝔩).add_mem (w224487 Z) (h5 _ (w224487 Z))), ?_⟩
        show _ ∈ LinearMap.ker _
        rw [LinearMap.mem_ker]
        simp only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
        set W := P Z
        have e1 : w040329 τ * (w040329 τ * W * w040329 τ) = -(W * w040329 τ) := by
          rw [show w040329 τ * (w040329 τ * W * w040329 τ) = (w040329 τ * w040329 τ) * W * w040329 τ by noncomm_ring, w513829]
          noncomm_ring
        have e2 : w040329 τ * W * w040329 τ * w040329 τ = -(w040329 τ * W) := by
          rw [show w040329 τ * W * w040329 τ * w040329 τ = w040329 τ * W * (w040329 τ * w040329 τ) by noncomm_ring, w513829]
          noncomm_ring
        rw [mul_smul_comm, smul_mul_assoc, ← smul_add, mul_add, add_mul, e1, e2,
          show w040329 τ * W + -(W * w040329 τ) + (W * w040329 τ + -(w040329 τ * W)) = 0 by abel, smul_zero]
      · rintro Z ⟨w081952, hZ2⟩
        rw [hT, w739179 Z w081952]
        have w512847 : w040329 τ * Z + Z * w040329 τ = 0 := by
          have := LinearMap.mem_ker.1 hZ2
          simpa only [LinearMap.add_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
            using this
        have w694113 : w040329 τ * Z * w040329 τ = Z := by
          have : w040329 τ * Z = -(Z * w040329 τ) := eq_neg_of_add_eq_zero_left w512847
          rw [this, neg_mul, mul_assoc, w513829]
          simp
        rw [w694113, ← two_smul ℝ Z, smul_smul]
        norm_num
    rw [← w424751.trace, LinearMap.trace_eq_matrix_trace ℝ b]
    simp [Matrix.trace, LinearMap.toMatrix_apply, Module.Basis.coord_apply]

private theorem w737664 {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, f t = n) : f 0 = f 1 := by
  obtain ⟨a, ha⟩ := hn 0 ⟨le_rfl, zero_le_one⟩
  obtain ⟨c, hc⟩ := hn 1 ⟨zero_le_one, le_rfl⟩
  have w755921 : ∀ n m : ℕ, (n : ℝ) ≠ m + 1 / 2 := by
    intro n m e
    have e' : ((2 * n : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) := by push_cast; linarith
    have := Nat.cast_injective e'
    omega
  rw [ha, hc]
  rcases lt_trichotomy a c with hlt | heq | hlt
  · have hmem : (a : ℝ) + 1 / 2 ∈ Icc (f 0) (f 1) := by
      rw [ha, hc]
      have : (a : ℝ) + 1 ≤ c := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc zero_le_one hf hmem
    obtain ⟨n, hn'⟩ := hn t ht
    exact absurd (hn' ▸ hft) (w755921 n a)
  · rw [heq]
  · have hmem : (c : ℝ) + 1 / 2 ∈ Icc (f 1) (f 0) := by
      rw [ha, hc]
      have : (c : ℝ) + 1 ≤ a := by exact_mod_cast hlt
      constructor <;> linarith
    obtain ⟨t, ht, hft⟩ := intermediate_value_Icc' zero_le_one hf hmem
    obtain ⟨n, hn'⟩ := hn t ht
    exact absurd (hn' ▸ hft) (w755921 n c)

private theorem w787191 {𝔩 : Lie g} {τ₀ τ : w300491 g} (h : w496948 𝔩 τ₀) (hτ : τ ∈ v460018 𝔩 τ₀) :
    finrank ℝ ↥(w398963 𝔩 ⊓ v034485 τ) = finrank ℝ ↥(w398963 𝔩 ⊓ v034485 τ₀) := by
  obtain ⟨F, hF, w804405⟩ := w104200 𝔩
  obtain ⟨w340827, w588720, w320212, w875867, -, -, w299568⟩ := w083142 g τ₀ h.1
  have w376869 := w322059 g 𝔩 τ₀ h
  have w925897 : τ ∈ w499241 g := hτ.1
  set s := co τ₀ τ
  have hs : s ∈ slice 𝔩 τ₀ := (w376869 τ w925897).1 hτ
  have w361782 : s ∈ w739387 τ₀ := (w340827 τ w925897).1
  have h0 : (0 : w300491 g) ∈ w739387 τ₀ := by
    rw [← w320212]
    exact (w340827 τ₀ h.1).1
  have w689599 : ∀ t ∈ Icc (0 : ℝ) 1, t • s ∈ w739387 τ₀ := fun t ht =>
    w875867.smul_mem_of_zero_mem h0 w361782 ht
  have hws : ∀ t ∈ Icc (0 : ℝ) 1, w840275 τ₀ (t • s) ∈ v460018 𝔩 τ₀ := by
    intro t ht
    obtain ⟨w297726, w734129, -⟩ := w588720 _ (w689599 t ht)
    refine (w376869 _ w297726).2 ?_
    rw [w734129]
    exact Submodule.smul_of_tower_mem _ t hs
  have hf : ContinuousOn (fun t : ℝ => F (w040329 (w840275 τ₀ (t • s)))) (Icc 0 1) := by
    refine hF.comp_continuousOn ((w550940 g).2.2.1.comp ?_ fun t ht => (hws t ht).1)
    exact w299568.comp (continuous_id.smul continuous_const).continuousOn fun t ht => w689599 t ht
  have hn : ∀ t ∈ Icc (0 : ℝ) 1, ∃ n : ℕ, F (w040329 (w840275 τ₀ (t • s))) = n := fun t ht =>
    ⟨_, w804405 _ (w426564 h (hws t ht))⟩
  have key := w737664 hf hn
  have e0 : w840275 τ₀ ((0 : ℝ) • s) = τ₀ := by
    rw [zero_smul, ← w320212]
    exact (w340827 τ₀ h.1).2
  have e1 : w840275 τ₀ ((1 : ℝ) • s) = τ := by
    rw [one_smul]
    exact (w340827 τ w925897).2
  simp only [e0, e1] at key
  rw [w804405 τ₀ h, w804405 τ (w426564 h hτ)] at key
  exact_mod_cast key.symm

private theorem w107171 {𝔩 : Lie g} {τ₀ : w300491 g} (h : w496948 𝔩 τ₀)
    (𝒳 : Finset (Set (w300491 g))) (w283097 : ∀ X ∈ 𝒳, (∃ w431854 τ', w496948 w431854 τ' ∧ X = v460018 w431854 τ') ∧ ¬ v460018 𝔩 τ₀ ⊆ X)
    {U : Set (w300491 g)} (hU : IsOpen U) (w713276 : (U ∩ v460018 𝔩 τ₀).Nonempty) :
    ∃ τ ∈ U ∩ v460018 𝔩 τ₀, τ ∉ ⋃₀ (𝒳 : Set (Set (w300491 g))) := by
  classical
  induction 𝒳 using Finset.induction_on generalizing U with
  | empty =>
    obtain ⟨τ, hτ⟩ := w713276
    exact ⟨τ, hτ, by simp⟩
  | insert X 𝒴 _ ih =>
    obtain ⟨⟨w431854, τ', hN', rfl⟩, hns⟩ := w283097 _ (Finset.mem_insert_self _ _)
    obtain ⟨τ₁, w813522, w152000⟩ := w713276
    have hfind : ∃ τ₂ ∈ U ∩ v460018 𝔩 τ₀, τ₂ ∉ v460018 w431854 τ' := by
      by_cases w660186 : τ₁ ∈ v460018 w431854 τ'
      · have hN1 := w426564 h w152000
        have w061437 := w426564 hN' w660186
        have e1 := w336078 w152000
        have e2 := w336078 w660186
        have hle : ¬ w398963 𝔩 ⊓ v034485 τ₁ ≤ w398963 w431854 := fun hle => hns (by
          rw [← e1, ← e2]
          exact w482307 hN1 w061437 hle)
        obtain ⟨τ₂, ⟨w315701, w390048⟩, hn2⟩ := w676406 hN1 w061437 hle hU w813522
        rw [e1] at w390048
        rw [e2] at hn2
        exact ⟨τ₂, ⟨w315701, w390048⟩, hn2⟩
      · exact ⟨τ₁, ⟨w813522, w152000⟩, w660186⟩
    obtain ⟨τ₂, ⟨w315701, w390048⟩, hn2⟩ := hfind
    have w005232 : τ₂ ∉ closure (v460018 w431854 τ') := fun hc => hn2 (w087785 w431854 τ' w390048.1 hc)
    obtain ⟨τ, ⟨w619907, w727537⟩, w147330⟩ := ih (fun Y hY => w283097 Y (Finset.mem_insert_of_mem hY))
      (hU.inter isClosed_closure.isOpen_compl) ⟨τ₂, ⟨w315701, w005232⟩, w390048⟩
    refine ⟨τ, ⟨w619907.1, w727537⟩, ?_⟩
    rw [Finset.coe_insert, sUnion_insert]
    rintro (h1 | h1)
    · exact w619907.2 (subset_closure h1)
    · exact w147330 h1

theorem w504161 : w973823 := by
  intro g 𝔩 τ₀ h
  have w547274 : τ₀ ∈ v460018 𝔩 τ₀ := ⟨h.1, by simp⟩
  refine ⟨w547274, fun τ hτ => ⟨w426564 h hτ, w336078 hτ, ?_⟩,
    fun τ hτ hc => w087785 𝔩 τ₀ hτ hc, fun w431854 h' => ?_, ?_⟩
  · unfold w457948
    rw [w787191 h hτ]
  · have key : v460018 𝔩 τ₀ ⊆ v460018 w431854 τ₀ ↔ w398963 𝔩 ⊓ v034485 τ₀ ≤ w398963 w431854 := by
      refine ⟨fun hsub => ?_, w482307 h h'⟩
      by_contra hle
      obtain ⟨τ, ⟨-, hτ⟩, hτ'⟩ := w676406 h h' hle isOpen_univ (mem_univ τ₀)
      exact hτ' (hsub hτ)
    refine ⟨key, fun hsub => ?_⟩
    have hle : w398963 𝔩 ⊓ v034485 τ₀ ≤ w398963 w431854 ⊓ v034485 τ₀ := le_inf (key.1 hsub) inf_le_right
    have h2 := (w070936 g τ₀ h.1).2.2.2 𝔩 h
    have h2' := (w070936 g τ₀ h.1).2.2.2 w431854 h'
    have hmono := Submodule.finrank_mono hle
    refine ⟨by omega, fun w424745 => Subset.antisymm hsub (w482307 h' h ?_)⟩
    have heq := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    rw [← heq]
    exact inf_le_left
  · intro O 𝒳 hO w242663 hfin w365541 hcov
    by_contra hno
    push Not at hno
    obtain ⟨F, rfl⟩ := hfin.exists_finset_coe
    obtain ⟨τ, hτ, w147330⟩ := w107171 h F
      (fun X hX => ⟨w365541 X hX, hno X hX⟩) hO ⟨τ₀, w242663, w547274⟩
    exact w147330 (hcov hτ)

end w810138
