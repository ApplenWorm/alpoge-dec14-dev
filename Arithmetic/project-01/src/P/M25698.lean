import P.M09199

set_option autoImplicit false

noncomputable section
namespace w810138.w557246
open Matrix w810138.w527224
variable {g : ℕ} {F Γ : Type} [Field F] [LinearOrderedCommGroupWithZero Γ] (v : Valuation F Γ)
  {ζ : ℤ → F} {u : v574918 g → F}

lemma w976250 {R : Type} [CommRing R] {l : ℤ} {ζ : ℤ → R} {u : v574918 g → R} (S : w911996 (2 * l) ζ u) (C : v460876 g ℤ) (a : v574918 g) :
    u ((1 + (32 * l) • C) *ᵥ a) = ζ (32 * l * v657442 (C *ᵥ a) a) * u a := by
  have : (1 + (32 * l) • C) *ᵥ a = a + (4 * (2 * l)) • ((4 : ℤ) • C *ᵥ a) := by
    rw [add_mulVec, one_mulVec, smul_mulVec]; module
  rw [this, w911126 S, w404260]; congr 2; ring

lemma w091615 (L : ℕ) (hL : Odd L) (S : w911996 (2 * L) ζ u) (H : w070671 (2 * L) u) (h2 : v 2 = 1) (hl : v (L : F) = 1)
    (hP : v785893 L ζ) (G : w767388 v L u) {A : v460876 g ℤ} (hA : w508730 32 A) {κ : F} (hκ : v κ ≤ 1)
    (e : ∀ a, v (κ * u (A *ᵥ a) - u a) < 1) : v (κ - 1) < 1 ∧ ∀ a, u (A *ᵥ a) = u a := by
  have w763331 : (L : ℤ) ≠ 0 := by obtain ⟨k, hk⟩ := hL; omega
  wlog h1 : w217070 32 A 1 generalizing A
  · have c := w302595 (hA.resolve_left h1)
    simpa only [neg_mulVec, S.even] using this (.inl c) (by simpa only [neg_mulVec, S.even] using e) c
  have one : w217070 32 (1 : v460876 g ℤ) 1 := fun i j => by simp
  have c := w677931 hL one h1 (w774972 v L hL S H h2 hl hP G one h1 hκ fun a => by
    rw [one_mulVec, Valuation.map_sub_swap]; exact e a)
  obtain ⟨C, hC⟩ := w343131.1 c
  have eA : A = 1 + (32 * L : ℤ) • (-C) := by rw [smul_neg, hC]; push_cast; simp
  have k : ∀ a, v (κ * ζ (32 * L * v657442 (-C *ᵥ a) a) - 1) < 1 := fun a => by
    obtain ⟨m, hm⟩ := (w096066 v S H w763331 h2 G a).2
    have := e (a + (2 * L : ℤ) • m)
    rw [eA, w976250 S, ← mul_assoc, ← sub_one_mul, map_mul, hm, mul_one,
      w889756 S (b := 32 * L * v657442 (-C *ᵥ a) a)
        (2 * (v657442 (-C *ᵥ a) m + v657442 (-C *ᵥ m) a + 2 * L * v657442 (-C *ᵥ m) m)) (by
          simp only [mulVec_add, mulVec_smul, w549792, w142327, w404260, w732171]; ring)] at this
    exact this
  have w450000 : v (κ - 1) < 1 := by simpa [S.z0] using k 0
  refine ⟨w450000, fun a => ?_⟩
  rw [eA, w976250 S, w233758 v (ω := ζ _) hl ?_ ?_, one_mul]
  · rw [← w348825 S, ← w528485 S (v657442 (-C *ᵥ a) a)]; congr 1; ring
  · have : ∀ ω : F, ω - 1 = κ * ω - 1 - (κ - 1) * ω := fun ω => by ring
    rw [this]
    exact v.map_sub_lt (k a) (by rwa [map_mul, w522322 v S (by omega), mul_one])

end w810138.w557246
