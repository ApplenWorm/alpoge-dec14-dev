import Mathlib
import P.M17692
import P.M55129
set_option autoImplicit false

open Matrix Complex MvPolynomial

namespace w810138
variable {g : ℕ}

private lemma w126646 (hL : v972529) (γ : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 γ.1 τ ∈ w499241 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private lemma w010344 (hL : v972529) (τ : w300491 g) : v089970 (1 : w467740 g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL g
  rw [h1]
  have h : v886128 (1 : w467740 g).1 = 1 := by simp [v886128]
  rw [h]
  exact (h3 τ).1

private lemma w201717 (hL : v972529) (a b : w467740 g) {τ : w300491 g} (hτ : τ ∈ w499241 g) :
    v089970 (a * b).1 τ = v089970 a.1 (v089970 b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  rw [h1, h1, h1]
  have hm : v886128 (a * b).1 = v886128 a.1 * v886128 b.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [hm]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1

private lemma w256483 {ι : Type*} {𝓕 : Set (w300491 g → ℂ)} (T : Set ι)
    (Z : ι → Set (w300491 g)) (h : ∀ i ∈ T, v556251 𝓕 (Z i)) :
    v556251 𝓕 {τ ∈ w499241 g | ∀ i ∈ T, τ ∈ Z i} := by
  choose S hS w512847 using h
  refine ⟨⋃ i, ⋃ hi : i ∈ T, S i hi, ?_, ?_⟩
  · simp only [Set.iUnion_subset_iff]
    exact hS
  · ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hτ, w188092⟩
      refine ⟨hτ, ?_⟩
      rintro f ⟨i, hi, hf⟩
      have h' := w188092 i hi
      rw [w512847 i hi] at h'
      exact h'.2 f hf
    · rintro ⟨hτ, hf⟩
      refine ⟨hτ, fun i hi => ?_⟩
      rw [w512847 i hi]
      exact ⟨hτ, fun f hf' => hf f ⟨i, hi, hf'⟩⟩

private lemma w478506 {α β : Type*} [Nonempty α] (f : α → β)
    (h : (Set.range f).Finite) : ∃ s : Finset α, ∀ a, ∃ b ∈ s, f b = f a := by
  classical
  exact ⟨h.toFinset.image (Function.invFun f),
    fun a => ⟨Function.invFun f (f a), by simp, Function.invFun_eq ⟨a, rfl⟩⟩⟩

end w810138

theorem w810138.w231670.w853431 : w810138.v972529 → w810138.v011509 → w810138.F.w513889 → w810138.w526792 → w810138.w784697 → w810138.w814888 → w810138.w902830 → ∀ g M 𝒯, w816164 g M 𝒯 →
    ∀ Γ : Subgroup (w467740 g), w006465 g M ≤ Γ → ∀ W, v556251 (w382262 Γ) W ↔ v556251 (w500648 M) W ∧ w059429 Γ W = W := by
  intro hL2 hA2 w053404 w115471 w569163 w294418 w134418 g M 𝒯 w086161 Γ hΓ W
  obtain ⟨e, he, w741467, hfb⟩ := w328101 hL2 w115471 hA2 w569163 g M 𝒯 w086161
  obtain ⟨hstab, -, hfin, -, -, -, -, w908948⟩ := hA2 g M 𝒯 w086161
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨?_, ?_⟩
    · have w181343 : {τ ∈ w810138.w499241 g | ∀ f ∈ T, f τ = 0} =
          {τ ∈ w810138.w499241 g | ∀ f ∈ T, τ ∈ {τ ∈ w810138.w499241 g | f τ ^ e = 0}} := by
        ext τ
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hτ, h⟩
          exact ⟨hτ, fun f hf => ⟨hτ, by rw [h f hf]; exact zero_pow he.ne'⟩⟩
        · rintro ⟨hτ, h⟩
          exact ⟨hτ, fun f hf => (pow_eq_zero_iff he.ne').mp (h f hf).2⟩
      rw [w181343]
      refine w810138.w256483 T _ fun f hf => ?_
      obtain ⟨k, hk⟩ := hT hf
      exact w294418 g M 𝒯 w086161 (2 * e * k) (fun τ => f τ ^ e) (w741467 Γ k f hΓ hk)
    · ext τ
      constructor
      · rintro ⟨γ, hγ, τ', ⟨hτ', h0⟩, rfl⟩
        refine ⟨w810138.w126646 hL2 γ hτ', fun f hf => ?_⟩
        obtain ⟨k, hk⟩ := hT hf
        rw [hk.inv γ hγ τ' hτ', h0 f hf, mul_zero]
      · intro hτ
        exact ⟨1, Γ.one_mem, τ, hτ, (w810138.w010344 hL2 τ).symm⟩
  · rintro ⟨hW, w530600⟩
    have hWs : W ⊆ w810138.w499241 g := by
      obtain ⟨T, -, rfl⟩ := hW
      exact fun τ hτ => hτ.1
    have := hfin
    obtain ⟨s, hs⟩ := w810138.w478506
      (fun γ : Γ => (QuotientGroup.mk ((γ : w810138.w467740 g)⁻¹) : w810138.w467740 g ⧸ w810138.w006465 g M)) (Set.toFinite _)
    refine ⟨{f ∈ w810138.w382262 Γ | ∀ τ ∈ W, f τ = 0}, fun f hf => hf.1, ?_⟩
    ext τ₀
    refine ⟨fun h => ⟨hWs h, fun f hf => hf.2 τ₀ h⟩, ?_⟩
    rintro ⟨w242663, w264725⟩
    by_contra w727537
    obtain ⟨-, -, hav⟩ := (w053404 (w810138.w300491 g) (w810138.w529675 g M) (w810138.w499241 g) (w810138.w814753 M)).1 W hW
    obtain ⟨f, ⟨k, P, hP, -, rfl⟩, w784762, hfE⟩ :=
      hav (s.image fun γ : Γ => w810138.v089970 (γ : w810138.w467740 g).1 τ₀) (by
        intro τ hτ
        obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp hτ
        refine ⟨w810138.w126646 hL2 _ w242663, fun w204829 => w727537 ?_⟩
        rw [← w530600]
        exact ⟨(γ : w810138.w467740 g)⁻¹, Γ.inv_mem γ.2, _, w204829, by
          rw [← w810138.w201717 hL2 _ _ w242663, inv_mul_cancel, w810138.w010344 hL2]⟩)
    obtain ⟨F, hF, w164261⟩ := w134418 g Γ (w810138.w006465 g M) (e * k) _ hfin (hfb k P hP)
    have w102697 : ∀ τ ∈ W, F τ = 0 := fun τ hτ => (w164261 τ (hWs hτ)).mpr ⟨1, Γ.one_mem, by
      rw [w810138.w010344 hL2]
      exact (pow_eq_zero_iff (by omega)).mpr (w784762 τ hτ)⟩
    obtain ⟨γ, hγ, h0⟩ := (w164261 τ₀ w242663).mp (w264725 F ⟨hF, w102697⟩)
    have w918091 := (pow_eq_zero_iff (by omega)).mp h0
    obtain ⟨γ', w926106, hq⟩ := hs ⟨γ, hγ⟩
    have ht : γ * (γ' : w810138.w467740 g)⁻¹ ∈ w810138.w006465 g M := by
      have h' := QuotientGroup.eq.mp hq
      simpa using (w810138.w006465 g M).inv_mem h'
    have hx := w810138.w126646 hL2 γ' w242663
    have w458507 : w810138.v089970 γ.1 τ₀ = w810138.v089970 (γ * (γ' : w810138.w467740 g)⁻¹).1 (w810138.v089970 (γ' : w810138.w467740 g).1 τ₀) := by
      rw [← w810138.w201717 hL2 _ _ w242663, inv_mul_cancel_right]
    obtain ⟨c, hc0, hc⟩ := (hstab _).mp ht _ hx
    have hinv := (w908948 k P hP).inv _ hx _ (w810138.w126646 hL2 _ hx) c hc
    have w713276 := hfE _ (Finset.mem_image_of_mem _ w926106)
    beta_reduce at hinv w713276
    rw [w458507, hinv] at w918091
    exact w713276 ((mul_eq_zero.mp w918091).resolve_left (pow_ne_zero k hc0))

