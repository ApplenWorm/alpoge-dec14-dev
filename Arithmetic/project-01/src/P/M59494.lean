import Mathlib
import P.M17692
import P.M80857
set_option autoImplicit false

noncomputable section
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w810138.w231670
variable {g : ℕ}

private theorem w126646 (hL2 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 γ.1 τ ∈ w499241 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private theorem w201717 (hL2 : v972529) (a b : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (a * b).1 τ = v089970 a.1 (v089970 b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have hq : v886128 (a * b).1 = v886128 a.1 * v886128 b.1 := by
    show (a.1 * b.1).map (Int.castRingHom ℚ) = a.1.map (Int.castRingHom ℚ) * b.1.map (Int.castRingHom ℚ)
    exact Matrix.map_mul
  rw [h1, h1, h1, hq, ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1]

private theorem w010344 (hL2 : v972529) (τ : w300491 g) : v089970 (1 : w467740 g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL2 g
  have hq : v886128 (1 : w467740 g).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [h1, hq, (h3 τ).1]

private theorem w897725 (hL2 : v972529) {Γ : Subgroup (w467740 g)} {δ : w467740 g} (hδ : δ ∈ Γ)
    {D : Set (w300491 g)} (hD : D ⊆ w499241 g) : v089970 δ.1 '' w059429 Γ D = w059429 Γ D := by
  ext x
  constructor
  · rintro ⟨_, ⟨η, hη, y, hy, rfl⟩, rfl⟩
    exact ⟨δ * η, Γ.mul_mem hδ hη, y, hy, (w201717 hL2 δ η (hD hy)).symm⟩
  · rintro ⟨η, hη, y, hy, rfl⟩
    refine ⟨v089970 (δ⁻¹ * η).1 y, ⟨δ⁻¹ * η, Γ.mul_mem (Γ.inv_mem hδ) hη, y, hy, rfl⟩, ?_⟩
    rw [← w201717 hL2 _ _ (hD hy), mul_inv_cancel_left]

private theorem w873157 (hL2 : v972529) {Γ : Subgroup (w467740 g)} (hΓ : Γ.Normal) (γ : w467740 g)
    {D : Set (w300491 g)} (hD : D ⊆ w499241 g) : w059429 Γ D = v089970 γ⁻¹.1 '' w059429 Γ (v089970 γ.1 '' D) := by
  ext x
  constructor
  · rintro ⟨η, hη, y, hy, rfl⟩
    refine ⟨v089970 (γ * η * γ⁻¹).1 (v089970 γ.1 y),
      ⟨γ * η * γ⁻¹, hΓ.conj_mem η hη γ, v089970 γ.1 y, ⟨y, hy, rfl⟩, rfl⟩, ?_⟩
    rw [← w201717 hL2 _ _ (hD hy), ← w201717 hL2 _ _ (hD hy)]
    congr 2
    group
  · rintro ⟨_, ⟨η, hη, _, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
    refine ⟨γ⁻¹ * η * γ, by simpa using hΓ.conj_mem η hη γ⁻¹, y, hy, ?_⟩
    rw [← w201717 hL2 _ _ (hD hy), ← w201717 hL2 _ _ (hD hy), mul_assoc]

private theorem w659931 (hL2 : v972529) {Γ : Subgroup (w467740 g)} {ρ ρ' : w467740 g}
    (h : (QuotientGroup.mk ρ : w467740 g ⧸ Γ) = QuotientGroup.mk ρ') {D : Set (w300491 g)} (hD : D ⊆ w499241 g) :
    v089970 ρ.1 '' w059429 Γ D = v089970 ρ'.1 '' w059429 Γ D := by
  have hδ : ρ⁻¹ * ρ' ∈ Γ := QuotientGroup.eq.1 h
  have hO : w059429 Γ D ⊆ w499241 g := by
    rintro _ ⟨η, -, y, hy, rfl⟩
    exact w126646 hL2 η (hD hy)
  calc v089970 ρ.1 '' w059429 Γ D = v089970 ρ.1 '' (v089970 (ρ⁻¹ * ρ').1 '' w059429 Γ D) := by
        rw [w897725 hL2 hδ hD]
    _ = v089970 (ρ * (ρ⁻¹ * ρ')).1 '' w059429 Γ D := by
        rw [Set.image_image]
        exact Set.image_congr fun x hx => (w201717 hL2 _ _ (hO hx)).symm
    _ = v089970 ρ'.1 '' w059429 Γ D := by rw [mul_inv_cancel_left]

private theorem w231062 {M : ℕ} {c : ℝ} {𝒯 : Finset (Finset (w529675 g M))}
    (hB : Base g M c 𝒯) (P : MvPolynomial (w529675 g M) ℂ) :
    ContinuousOn (fun τ : w300491 g => eval (w814753 M τ) P) (w499241 g) := by
  have h : ContinuousOn (fun τ : w300491 g => w814753 M τ) (w499241 g) :=
    continuousOn_pi.2 fun i => (hB.w499379 i).continuousOn
  exact (MvPolynomial.continuous_eval P).comp_continuousOn h

end w810138.w231670

open w810138 w810138.w231670

theorem w810138.w231670.w358785 : w810138.v804937 → w810138.v972529 → w810138.w973823 → w810138.w753698 → w810138.w997614 → w810138.w406020 → w810138.w298796 → w810138.v011509 → w810138.w773193 → w810138.F.w513889 → w810138.w573373 → w810138.w744651 → w810138.w321718 → w810138.w611102 := by
  intro w831488 hL2 _ w624923 w828501 w991166 w630775 hA2 w673981 w053404 w850027 w404670 w155431 g M 𝒯 hl w779677
  obtain ⟨hM, -, c, c', -, hc', hcc, -, w418967, -, hB⟩ := id hl
  obtain ⟨hstab, hnormal, w219502, w713276, -, w168412, -, -⟩ := hA2 g M 𝒯 hl
  obtain ⟨h1, h2, -, h4⟩ := hL2 g
  have w539860 : ∀ 𝔥 : Lie g, v232593 𝔥 ⊆ w499241 g := fun _ _ hx => hx.1
  have w799057 : ∀ 𝔥 : Lie g, F.w174506 (w814753 M) F.w340002 (w059429 (w006465 g M) (v232593 𝔥)) := by
    intro 𝔥
    refine (w053404 (w300491 g) (w529675 g M) (w499241 g) (w814753 M)).2 F.w340002 _ {x ∈ w059429 (w006465 g M) (v232593 𝔥) | w296332 x}
      (fun x hx => hx.1) (fun x hx => ⟨w713276 x hx.2.1, fun c₀ c => (w404670 g M hM w779677).2 x hx.2 c₀ c⟩) ?_
    rintro f ⟨k, P, -, -, rfl⟩ hf _ ⟨γ, hγ, τ', hτ', rfl⟩
    obtain ⟨w464101, w223311, hdom⟩ := (w624923 g τ').1 𝔥 hτ'
    have w682047 := w991166 g w464101 τ' w223311
    rw [hdom] at w682047
    have hact : v089970 γ.1 = w913766 (v886128 γ.1) := funext (h1 γ.1)
    have hcont : ContinuousOn (fun x => eval (w814753 M (v089970 γ.1 x)) P) (w499241 g) := by
      rw [hact]
      exact (w810138.w231670.w231062 hB P).comp ((h4 _ (h2 γ).1).1)
        fun x hx => ((h4 _ (h2 γ).1).2 x hx).1
    have w512847 : {x ∈ v232593 𝔥 | w296332 x} ⊆ w499241 g := fun x hx => hx.1.1
    have hmem := ContinuousWithinAt.mem_closure_image ((hcont τ' (w539860 𝔥 hτ')).mono w512847) w682047
    have hsub : (fun x => eval (w814753 M (v089970 γ.1 x)) P) '' {x ∈ v232593 𝔥 | w296332 x} ⊆ {0} := by
      rintro _ ⟨x, ⟨hx, w356448⟩, rfl⟩
      refine hf (v089970 γ.1 x) ⟨⟨γ, hγ, x, hx, rfl⟩, ?_⟩
      rw [hact]
      exact ((w828501 g _ (h2 γ).1).2.1 x hx.1).2.2 w356448
    have h0 := closure_mono hsub hmem
    rw [closure_singleton] at h0
    exact h0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    obtain ⟨τ₀, w242663⟩ := ((w831488 g).2.2.2 : (w499241 g).Nonempty)
    obtain ⟨𝔰, -, hdom, -⟩ := ((w624923 g τ₀).2.2.2 w242663).2.2
    refine ⟨𝔰, hdom ▸ ⟨τ₀, w242663⟩, ?_⟩
    rw [hdom]
    exact (w168412 _ ⟨∅, Set.empty_subset _, by ext τ; simp⟩).symm
  · rintro _ ⟨𝔥, ⟨τ₀, w242663⟩, rfl⟩
    refine ⟨?_, w799057 𝔥⟩
    obtain ⟨w643958, w223311, hdom⟩ := (w624923 g τ₀).1 𝔥 w242663
    obtain ⟨w909723, hws, -⟩ := (w624923 g τ₀).2.1 w643958 w223311
    have h := ((w673981 g M 𝒯 hl).1 w643958 τ₀ w909723).1
    rw [← hws, hdom] at h
    exact h
  · exact fun p hp => ((w155431 g M 𝒯 hl).2.2 p hp).1
  · intro σ hσ p hp
    obtain ⟨p', u, w015246, hconj⟩ := (w404670 g M hM w779677).1 σ hσ p hp
    refine ⟨p', hconj, ?_⟩
    show dim (w500648 M) (w245002 M p') = dim (w500648 M) (w245002 M p)
    rw [((w155431 g M 𝒯 hl).2.2 p' w015246.tgt).2.1, ((w155431 g M 𝒯 hl).2.2 p hp).2.1]
    exact (w850027 g σ p p' u w015246).1
  · intro N
    have hc : 0 < c := lt_of_lt_of_le hc' hcc
    have := w219502
    let T : Lie g → w467740 g ⧸ w006465 g M → Set (Set (w300491 g)) := fun 𝔩 q =>
      {S | ∃ ρ : w467740 g, (QuotientGroup.mk ρ : w467740 g ⧸ w006465 g M) = q ∧ S = v089970 ρ.1 '' w059429 (w006465 g M) (v232593 𝔩)}
    have hT : ∀ 𝔩 q, (T 𝔩 q).Finite := by
      refine fun 𝔩 q => Set.Subsingleton.finite ?_
      rintro _ ⟨ρ, hρ, rfl⟩ _ ⟨ρ', w694965, rfl⟩
      exact w810138.w231670.w659931 hL2 (hρ.trans w694965.symm) (w539860 𝔩)
    refine ((w630775 g c N hc).biUnion fun 𝔩 _ => Set.finite_iUnion fun q => hT 𝔩 q).subset ?_
    rintro _ ⟨-, 𝔥, τ, w223311, w115381, rfl⟩
    obtain ⟨γ, hγ⟩ := w418967 τ w223311.1
    have hα := (h2 γ).1
    obtain ⟨w643958, w303194⟩ := (w828501 g _ hα).1 𝔥
    obtain ⟨-, w559680, hτ⟩ := (w828501 g _ hα).2.2 𝔥 w643958 w303194
    obtain ⟨-, -, w847476, w220614, -⟩ := hτ τ w223311.1
    have w847476 := w847476 w223311
    obtain ⟨w520042, w023248, -⟩ := (w624923 g _).2.1 w643958 w847476
    have hws := ((w624923 g τ).2.1 𝔥 w223311).2.1
    have hact : v089970 γ.1 = w913766 (v886128 γ.1) := funext (h1 γ.1)
    have w684318 : v232593 w643958 = v089970 γ.1 '' v232593 𝔥 := by rw [w023248, ← w220614, hws, hact]
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨w643958, ⟨w559680 γ rfl N w115381, _, by rw [← h1]; exact hγ, w520042⟩, _, γ⁻¹, rfl, ?_⟩
    rw [w684318]
    exact w810138.w231670.w873157 hL2 hnormal γ (w539860 𝔥)
