import Mathlib
import P.M17692
import P.M80857
set_option autoImplicit false

noncomputable section
namespace w810138
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private theorem w231131 (A B : v460876 g ℤ) : v886128 (A * B) = v886128 A * v886128 B :=
  Matrix.map_mul (f := Int.castRingHom ℚ)

private theorem w545080 : v886128 (1 : v460876 g ℤ) = 1 :=
  Matrix.map_one _ Int.cast_zero Int.cast_one

private theorem w971055 (hL2 : v972529) (γ δ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (γ * δ).1 τ = v089970 γ.1 (v089970 δ.1 τ) := by
  obtain ⟨hact, w217862, -, hQ⟩ := hL2 g
  simp only [hact]
  rw [show (γ * δ).1 = γ.1 * δ.1 from rfl, w231131]
  exact ((hQ _ (w217862 δ).1).2 τ hτ).2.2 _ (w217862 γ).1

private theorem w115685 (hL2 : v972529) (τ : w300491 g) : v089970 (1 : w467740 g).1 τ = τ := by
  obtain ⟨hact, -, w313712, -⟩ := hL2 g
  rw [hact, show (1 : w467740 g).1 = 1 from rfl, w545080]
  exact (w313712 τ).1

private theorem w253176 {Γ : Subgroup (w467740 g)} {X Y : Set (w300491 g)} (h : X ⊆ Y) : w059429 Γ X ⊆ w059429 Γ Y :=
  fun _ ⟨s, hs, x, hx, e⟩ => ⟨s, hs, x, h hx, e⟩

private theorem w394837 (hL2 : v972529) {Γ : Subgroup (w467740 g)} (hΓ : Γ.Normal) (γ : w467740 g)
    {X : Set (w300491 g)} (hX : X ⊆ w499241 g) : v089970 γ.1 '' w059429 Γ X = w059429 Γ (v089970 γ.1 '' X) := by
  ext τ
  constructor
  · rintro ⟨_, ⟨s, hs, x, hx, rfl⟩, rfl⟩
    refine ⟨γ * s * γ⁻¹, hΓ.conj_mem s hs γ, v089970 γ.1 x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← w971055 hL2 γ s (hX hx), ← w971055 hL2 (γ * s * γ⁻¹) γ (hX hx),
      inv_mul_cancel_right]
  · rintro ⟨s, hs, _, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨v089970 (γ⁻¹ * s * γ).1 x, ⟨γ⁻¹ * s * γ, by simpa using hΓ.conj_mem s hs γ⁻¹, x, hx, rfl⟩, ?_⟩
    rw [← w971055 hL2 γ _ (hX hx), ← w971055 hL2 s γ (hX hx),
      show γ * (γ⁻¹ * s * γ) = s * γ by group]

private theorem w895226 (hL2 : v972529) {Γ : Subgroup (w467740 g)} {s : w467740 g} (hs : s ∈ Γ)
    {X : Set (w300491 g)} (hX : X ⊆ w499241 g) : w059429 Γ (v089970 s.1 '' X) = w059429 Γ X := by
  ext τ
  constructor
  · rintro ⟨t, ht, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨t * s, Γ.mul_mem ht hs, x, hx, (w971055 hL2 t s (hX hx)).symm⟩
  · rintro ⟨t, ht, x, hx, rfl⟩
    refine ⟨t * s⁻¹, Γ.mul_mem ht (Γ.inv_mem hs), v089970 s.1 x, ⟨x, hx, rfl⟩, ?_⟩
    rw [← w971055 hL2 _ _ (hX hx), inv_mul_cancel_right]

private theorem w189296 (𝔥 : Lie g) : v232593 𝔥 ⊆ w499241 g := fun _ hx => hx.1

private theorem w187522 {𝔥 w643958 : Lie g} (h : 𝔥 ≤ w643958) : w398963 𝔥 ≤ w398963 w643958 :=
  Submodule.span_mono (Set.image_mono fun _ hx => h hx)

private theorem w234209 {𝔥 w643958 : Lie g} (h : 𝔥 ≤ w643958) : v232593 𝔥 ⊆ v232593 w643958 :=
  fun _ ⟨hτ, J, w513829, hc⟩ => ⟨hτ, J, w187522 h w513829, hc⟩

private theorem w933208 {Γ : Subgroup (w467740 g)} {S : Set (w300491 g)} :
    w733592 Γ S ↔ ∃ 𝔥 : Lie g, (v232593 𝔥).Nonempty ∧ S = w059429 Γ (v232593 𝔥) :=
  Iff.rfl

private theorem w077722 (hL2 : v972529) (w624923 : w753698) (w828501 : w997614) (γ : w467740 g) {𝔥 : Lie g}
    {τ : w300491 g} (h : w668408 𝔥 τ) : ∃ w643958 : Lie g, w668408 w643958 (v089970 γ.1 τ) ∧ v089970 γ.1 '' v232593 𝔥 = v232593 w643958 ∧
      ∀ N, v699124 (𝔥 : Set (v460876 g ℚ)) N → v699124 (w643958 : Set (v460876 g ℚ)) N := by
  obtain ⟨hact, w217862, -, -⟩ := hL2 g
  obtain ⟨hcj, -, hT⟩ := w828501 g _ (w217862 γ).1
  obtain ⟨w643958, h'⟩ := hcj 𝔥
  obtain ⟨-, hden, hT'⟩ := hT 𝔥 w643958 h'
  obtain ⟨-, -, hadm, hws, -⟩ := hT' τ h.1
  have e : v089970 γ.1 = w913766 (v886128 γ.1) := funext (hact γ.1)
  rw [e]
  refine ⟨w643958, hadm h, ?_, hden γ rfl⟩
  rw [((w624923 g τ).2.1 𝔥 h).2.1, ((w624923 g _).2.1 w643958 (hadm h)).2.1, hws]

private theorem w080463 (hL2 : v972529) (w624923 : w753698) (w828501 : w997614) {Γ : Subgroup (w467740 g)}
    {𝔥 : Lie g} {τ₀ p : w300491 g} (h : w668408 𝔥 τ₀) (hp : p ∈ w059429 Γ (v232593 𝔥)) :
    ∃ w643958 : Lie g, w668408 w643958 p ∧ w059429 Γ (v232593 𝔥) = w059429 Γ (v232593 w643958) ∧
      ∀ N, v699124 (𝔥 : Set (v460876 g ℚ)) N → v699124 (w643958 : Set (v460876 g ℚ)) N := by
  obtain ⟨s, hs, τ, hτ, rfl⟩ := hp
  obtain ⟨w643958, h', w102701, hden⟩ :=
    w077722 hL2 w624923 w828501 s ((((w624923 g τ₀).2.1 𝔥 h).2.2.2.1 τ).1 hτ)
  refine ⟨w643958, h', ?_, hden⟩
  rw [← w102701, w895226 hL2 hs (w189296 𝔥)]

private theorem w866094 (hL2 : v972529) (w624923 : w753698) (w828501 : w997614) {Γ : Subgroup (w467740 g)}
    {S : Set (w300491 g)} (hS : w733592 Γ S) {p : w300491 g} (hp : p ∈ S) :
    ∃ 𝔥 : Lie g, w668408 𝔥 p ∧ S = w059429 Γ (v232593 𝔥) := by
  obtain ⟨𝔥, -, rfl⟩ := w933208.1 hS
  obtain ⟨s, hs, τ, hτ, rfl⟩ := hp
  obtain ⟨w206272, h₁, e⟩ := (w624923 g τ).1 𝔥 hτ
  obtain ⟨w643958, h', he, -⟩ := w080463 hL2 w624923 w828501 (Γ := Γ) h₁
    ⟨s, hs, τ, by rw [e]; exact hτ, rfl⟩
  exact ⟨w643958, h', by rw [← he, e]⟩

end w810138

open w810138 in
theorem w810138.w231670.w034870 : w810138.v972529 → w810138.w129794 → w810138.w973823 → w810138.w753698 → w810138.w997614 → w810138.v011509 → w810138.w773193 → w810138.w321718 := by
  intro hL2 w229907 w847376 w624923 w828501 hA2 w968516 g M 𝒯 hl
  have hΓ : (w006465 g M).Normal := (hA2 g M 𝒯 hl).2.1
  have w673981 : w496424 g M := (w968516 g M 𝒯 hl).1
  have hdom : ∀ {𝔥 : Lie g} {τ : w300491 g}, w668408 𝔥 τ → v232593 𝔥 = v460018 𝔥 τ :=
    fun h => ((w624923 g _).2.1 _ h).2.1
  have hmem : ∀ {𝔥 : Lie g} {τ : w300491 g}, w668408 𝔥 τ → τ ∈ v232593 𝔥 :=
    fun h => (((w624923 g _).2.1 _ h).2.2.2.1 _).2 h
  have hdim : ∀ {𝔥 : Lie g} {τ : w300491 g}, w668408 𝔥 τ →
      dim (w500648 M) (w059429 (w006465 g M) (v232593 𝔥)) = w457948 𝔥 τ := fun h => by
    rw [hdom h]
    exact (w673981 _ _ ((w624923 g _).2.1 _ h).1).2
  refine ⟨fun S => ⟨fun hS => ?_, fun ⟨𝔥, τ, h, hS⟩ => ?_⟩, fun S hS γ => ?_, fun p hp => ?_⟩
  · obtain ⟨𝔥, ⟨τ, hτ⟩, rfl⟩ := w933208.1 hS
    obtain ⟨w206272, h₁, e⟩ := (w624923 g τ).1 𝔥 hτ
    exact ⟨w206272, τ, h₁, by rw [← e, hdom h₁]⟩
  · exact w933208.2 ⟨𝔥, ⟨τ, hmem h⟩, by rw [hS, hdom h]⟩
  · obtain ⟨𝔥, ⟨τ, hτ⟩, rfl⟩ := w933208.1 hS
    obtain ⟨w206272, h₁, e⟩ := (w624923 g τ).1 𝔥 hτ
    obtain ⟨w650061, h₂, w102701, -⟩ := w077722 hL2 w624923 w828501 γ h₁
    refine w933208.2 ⟨w650061, ⟨_, hmem h₂⟩, ?_⟩
    rw [← e, w394837 hL2 hΓ γ (w189296 w206272), w102701]
  · have hmt : w668408 (v804134 p) p := ((w229907 g).2.2.2.2 p hp).1
    have w464930 : ∀ 𝔥 : Lie g, w668408 𝔥 p → v804134 p ≤ 𝔥 := fun 𝔥 h => ((w229907 g).2.2.2.2 p hp).2 𝔥 h.2.2
    have hpS : p ∈ w245002 M p := ⟨1, (w006465 g M).one_mem, p, hmem hmt, (w115685 hL2 p).symm⟩
    have w544281 : dim (w500648 M) (w245002 M p) = sd p := hdim hmt
    refine ⟨⟨⟨w933208.2 ⟨v804134 p, ⟨p, hmem hmt⟩, rfl⟩, hpS⟩, ?_⟩, w544281, fun N => ⟨?_, ?_⟩⟩
    · intro S ⟨hS, w241701⟩
      obtain ⟨𝔥, h, rfl⟩ := w866094 hL2 w624923 w828501 hS w241701
      exact w253176 (w234209 (w464930 𝔥 h))
    · rintro ⟨𝔥, τ, h, hN, hS⟩
      rw [hS] at hpS
      obtain ⟨w643958, h', he, hden⟩ := w080463 hL2 w624923 w828501 h hpS
      refine ⟨w643958, h', ?_, hden N hN⟩
      rw [← hdim h', ← he, ← hS, w544281]
    · rintro ⟨𝔥, h, w424745, hN⟩
      refine ⟨𝔥, p, h, hN, ?_⟩
      have hws : v460018 (v804134 p) p = v460018 𝔥 p :=
        (((w847376 g (v804134 p) p ((w624923 g p).2.1 _ hmt).1).2.2.2.1 𝔥 ((w624923 g p).2.1 _ h).1).2
          (fun τ hτ => ⟨hτ.1, w187522 (w464930 𝔥 h) hτ.2⟩)).2 w424745.le
      show w059429 _ (v232593 (v804134 p)) = _
      rw [hdom hmt, hws, ← hdom h]
