import Mathlib
import P.M17692
import P.M80857
set_option autoImplicit false

open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w810138.w231670

variable {g : ℕ}

private theorem w231131 (A B : v460876 g ℤ) : v886128 (A * B) = v886128 A * v886128 B := by
  simpa [v886128] using Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℚ)

private theorem w115685 (hL2 : v972529) (τ : w300491 g) : v089970 (1 : w467740 g).1 τ = τ := by
  rw [(hL2 g).1, show v886128 ((1 : w467740 g) : v460876 g ℤ) = 1 by simp [v886128]]
  exact ((hL2 g).2.2.1 τ).1

private theorem w893910 (hL2 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 γ.1 τ ∈ w499241 g := by
  obtain ⟨hq, w217862, -, hα⟩ := hL2 g
  rw [hq]
  exact ((hα _ (w217862 γ).1).2 τ hτ).1

private theorem w108821 (hL2 : v972529) (δ γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (δ * γ).1 τ = v089970 δ.1 (v089970 γ.1 τ) := by
  obtain ⟨hq, w217862, -, hα⟩ := hL2 g
  simp only [hq]
  rw [show (δ * γ).1 = δ.1 * γ.1 from rfl, w231131]
  exact ((hα _ (w217862 γ).1).2 τ hτ).2.2 _ (w217862 δ).1

private theorem w573010 (hL2 : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (-γ.1) τ = v089970 γ.1 τ := by
  obtain ⟨hq, w217862, h1, hα⟩ := hL2 g
  have hm : (-1 : v460876 g ℚ) ∈ symplecticGroup (Fin g) ℚ :=
    SymplecticGroup.neg_mem (one_mem _)
  have e : v886128 (-γ.1) = -1 * v886128 γ.1 := by
    rw [neg_one_mul]
    exact Matrix.map_neg _ Int.cast_neg _
  rw [hq, hq, e, ((hα _ (w217862 γ).1).2 τ hτ).2.2 _ hm]
  exact (h1 _).2

private theorem w999924 (hL2 : v972529) {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))} (hl : w816164 g M 𝒯)
    {Γ : Subgroup (w467740 g)} (hΓ : Over Γ M) {D : Set (w300491 g)} (hD : D ⊆ w499241 g) :
    w059429 Γ (w059429 (w006465 g M) D) = w059429 Γ D := by
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hl
  have h2 : (M : ℤ) ∣ ((2 * M : ℕ) : ℤ) := ⟨2, by push_cast; ring⟩
  ext τ
  constructor
  · rintro ⟨γ, hγ, τ₁, ⟨s, hs, τ', hτ', rfl⟩, rfl⟩
    rcases hB.w602365 s hs with h | h
    · refine ⟨γ * s, Γ.mul_mem hγ (hΓ s fun i j => h2.trans (h i j)), τ', hτ', ?_⟩
      exact (w108821 hL2 γ s (hD hτ')).symm
    · let t : w467740 g := ⟨-s.1, SymplecticGroup.neg_mem s.2⟩
      have ht : t ∈ Γ := hΓ t fun i j => by
        have e : (t.1 - 1) i j = -((s.1 - -1) i j) := by
          show (-s.1 - 1) i j = -((s.1 - -1) i j)
          simp only [Matrix.sub_apply, Matrix.neg_apply]
          ring
        rw [e]
        exact dvd_neg.2 (h2.trans (h i j))
      refine ⟨γ * t, Γ.mul_mem hγ ht, τ', hτ', ?_⟩
      rw [w108821 hL2 γ t (hD hτ')]
      exact congrArg (v089970 γ.1) (w573010 hL2 s (hD hτ')).symm
  · rintro ⟨γ, hγ, τ', hτ', rfl⟩
    exact ⟨γ, hγ, τ', ⟨1, (w006465 g M).one_mem, τ', hτ', (w115685 hL2 τ').symm⟩, rfl⟩

private theorem w454153 (hL2 : v972529) {M : ℕ} (hst : (w006465 g M).FiniteIndex)
    (hinv : ∀ W, v556251 (w500648 M) W → w059429 (w006465 g M) W = W) (Γ : Subgroup (w467740 g))
    {W : Set (w300491 g)} (hW : v556251 (w500648 M) W) :
    {Y | ∃ γ ∈ Γ, Y = (fun τ => v089970 γ.1 τ) '' W}.Finite := by
  have hWs : W ⊆ w499241 g := by
    obtain ⟨T, -, rfl⟩ := hW
    exact fun τ h => h.1
  have sub : ∀ s ∈ w006465 g M, (fun τ => v089970 s.1 τ) '' W ⊆ W := by
    rintro s hs _ ⟨τ, hτ, rfl⟩
    rw [← hinv W hW]
    exact ⟨s, hs, τ, hτ, rfl⟩
  have eq : ∀ s ∈ w006465 g M, (fun τ => v089970 s.1 τ) '' W = W := by
    intro s hs
    refine subset_antisymm (sub s hs) fun τ hτ =>
      ⟨v089970 (s⁻¹).1 τ, sub _ (inv_mem hs) ⟨τ, hτ, rfl⟩, ?_⟩
    show v089970 s.1 (v089970 (s⁻¹).1 τ) = τ
    rw [← w108821 hL2 s s⁻¹ (hWs hτ), mul_inv_cancel, w115685 hL2]
  have := hst
  refine (Set.finite_range fun q : w467740 g ⧸ w006465 g M => (fun τ => v089970 q.out.1 τ) '' W).subset ?_
  rintro _ ⟨γ, -, rfl⟩
  obtain ⟨s, hs⟩ := QuotientGroup.mk_out_eq_mul (w006465 g M) γ
  refine ⟨(γ : w467740 g ⧸ w006465 g M), ?_⟩
  simp only [hs]
  conv_rhs => rw [← eq s s.2]
  rw [Set.image_image]
  exact Set.image_congr fun τ hτ => w108821 hL2 γ s (hWs hτ)

private theorem w719877 (hL2 : v972529) {M : ℕ} {𝒯 : Finset (Finset (w529675 g M))}
    (hl : w816164 g M 𝒯) {Γ : Subgroup (w467740 g)} (hΓ : Over Γ M) (S' : Set (w300491 g)) :
    w733592 Γ S' ↔ ∃ S, w733592 (w006465 g M) S ∧ S' = F.v609327 (fun (γ : w467740 g) τ => v089970 γ.1 τ) Γ S := by
  have hdom : ∀ 𝔥 : Lie g, v232593 𝔥 ⊆ w499241 g := fun _ _ h => h.1
  constructor
  · rintro ⟨𝔥, w713276, rfl⟩
    exact ⟨w059429 (w006465 g M) (v232593 𝔥), ⟨𝔥, w713276, rfl⟩, (w999924 hL2 hl hΓ (hdom 𝔥)).symm⟩
  · rintro ⟨_, ⟨𝔥, w713276, rfl⟩, rfl⟩
    exact ⟨𝔥, w713276, w999924 hL2 hl hΓ (hdom 𝔥)⟩

end w810138.w231670

theorem w810138.w231670.w986748 : w810138.v804937 → w810138.v972529 → w810138.w753698 → w810138.v011509 → w810138.v824674 → w810138.w773193 → w810138.F.w738794 → w810138.F.w966260 → w810138.F.v461021 → w810138.F.w537396 → w810138.w321718 → w810138.w305157 → w810138.w961524 := by
  intro w831488 hL2 w624923 hA2 w409611 w673981 w205450 hN1 hN2 hQ w155431 w227377 g M 𝒯 hl Γ hΓ hS0 w714320
  obtain ⟨-, -, hfin, -, w005232, hinv, -, -⟩ := hA2 g M 𝒯 hl
  have w832062 : F.w937705 (w499241 g) (w500648 M : Set (w300491 g → ℂ)) :=
    (w205450 _ _ _ _ _ (w409611 g M 𝒯 hl)).1
  obtain ⟨w524129, hsub, w466263, w334506, w144329⟩ :=
    hQ (w300491 g) (w467740 g) (fun γ τ => v089970 γ.1 τ) Γ (w499241 g) (w500648 M) (w382262 Γ)
      (w733592 (w006465 g M)) (w733592 Γ) w832062
      (fun τ hτ => ⟨w115685 hL2 τ, fun γ _ => ⟨w893910 hL2 γ hτ, fun δ _ => w108821 hL2 δ γ hτ⟩⟩)
      (fun W hW => ⟨w454153 hL2 hfin hinv Γ hW, fun γ _ => w005232 γ W hW⟩)
      (fun W => w227377 g M 𝒯 hl Γ hΓ W)
      (fun S hS γ _ => (w155431 g M 𝒯 hl).2.1 S hS γ)
      (w719877 hL2 hl hΓ) hS0
  have w856213 := (w673981 g M 𝒯 hl).1
  refine ⟨⟨?_, w334506.1, ?_, w334506.2⟩, w144329 w714320,
    hN2 (w300491 g) (w499241 g) (w382262 Γ) (w733592 Γ) w524129 w334506 (w144329 w714320)⟩
  · intro τ hτ
    obtain ⟨w504272, hws, -⟩ := (w624923 g τ).2.2.2 hτ
    have h := hsub _ (w856213 ⊥ τ w504272).1
    rw [hws] at h
    have e : {τ' | ∃ γ ∈ Γ, τ' = v089970 γ.1 τ} = w059429 Γ (w059429 (w006465 g M) {τ}) := by
      rw [w999924 hL2 hl hΓ (Set.singleton_subset_iff.2 hτ)]
      ext x
      simp [w059429]
    rw [e]
    exact h
  · obtain ⟨τ₀, w242663⟩ := (w831488 g).2.2.2
    obtain ⟨-, -, 𝔰, hadm, hdom, w424745⟩ := (w624923 g τ₀).2.2.2 w242663
    obtain ⟨w504272, w581877, -⟩ := (w624923 g τ₀).2.1 𝔰 hadm
    obtain ⟨w401429, hdim⟩ := w856213 𝔰 τ₀ w504272
    have w264725 : w059429 (w006465 g M) (v460018 𝔰 τ₀) = w499241 g := by
      rw [← w581877, hdom]
      ext τ
      constructor
      · rintro ⟨γ, -, τ', hτ', rfl⟩
        exact w893910 hL2 γ hτ'
      · intro hτ
        exact ⟨1, (w006465 g M).one_mem, τ, hτ, (w115685 hL2 τ).symm⟩
    rw [w264725] at w401429 hdim
    have w005108 : F.dim (w499241 g) (w500648 M) (w499241 g) = g * (g + 1) / 2 := hdim.trans w424745
    have hg := ((hN1 _ _ _ w832062).2.2.2.2 _ w401429).1
    rw [w005108] at hg
    show IsGreatest (F.v043199 (w499241 g) (w382262 Γ) (w499241 g)) _
    rw [w466263]
    exact hg
