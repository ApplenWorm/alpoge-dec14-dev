module
public import P.M13323
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

@[expose] public section

noncomputable section

namespace w439130.w611278

private theorem w484216 (w432456 : w617367) {A B : Type} [CommRing A] [IsDomain A]
    [IsIntegrallyClosed A] [CommRing B] [IsDomain B] [Algebra A B] {ι : Type} (w : ι → B)
    (u : ι → A) (k : ℕ) (hinj : Function.Injective (algebraMap A B)) (hk : IsUnit (k : A))
    (hu : ∀ i, algebraMap A B (u i) = w i ^ k)
    (w502249 : ∀ i j, ∃ (a : A) (n : ℕ), algebraMap A B (u i ^ n) * w j = algebraMap A B a * w i)
    (hgen : Algebra.adjoin A (Set.range w) = ⊤) (i : ι) (hi : u i ≠ 0)
    (w499606 w847194 : Type) [CommRing w499606] [CommRing w847194] [Algebra A w499606] [Algebra B w847194]
    [IsLocalization.Away (u i) w499606] [IsLocalization.Away (algebraMap A B (u i)) w847194]
    [Algebra w499606 w847194]
    (hcomp : ∀ a, algebraMap w499606 w847194 (algebraMap A w499606 a) = algebraMap B w847194 (algebraMap A B a)) :
    Algebra.Etale w499606 w847194 := by
  have hi' : algebraMap A B (u i) ≠ 0 := fun h ↦ hi (hinj (by rw [h, map_zero]))
  have hle := powers_le_nonZeroDivisors_of_noZeroDivisors hi
  have hle' := powers_le_nonZeroDivisors_of_noZeroDivisors hi'
  have : IsDomain w499606 :=
    IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers (u i)) w499606 hle
  have : IsDomain w847194 :=
    IsLocalization.isDomain_of_le_nonZeroDivisors
      (M := Submonoid.powers (algebraMap A B (u i))) w847194 hle'
  have : IsIntegrallyClosed w499606 := isIntegrallyClosed_of_isLocalization w499606 _ hle
  have hinv : ∀ m : ℕ, ∃ c : w499606,
      algebraMap w499606 w847194 c * algebraMap B w847194 (algebraMap A B (u i)) ^ m = 1 := by
    intro m
    obtain ⟨v, w573381⟩ := IsLocalization.Away.algebraMap_pow_isUnit (S := w499606) (u i) m
    refine ⟨↑v⁻¹, ?_⟩
    rw [← hcomp, ← map_pow, ← w573381, ← map_mul, Units.inv_mul, map_one]
  refine w432456 w499606 w847194 (algebraMap B w847194 (w i)) (algebraMap A w499606 (u i)) k ?_ ?_
    (IsLocalization.Away.algebraMap_isUnit (u i)) (by rw [hcomp, hu, map_pow]) ?_
  · rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (u i) x
    have h1 : algebraMap B w847194 (algebraMap A B a) = 0 := by
      rw [← hcomp, ← ha, map_mul, hx, zero_mul]
    have h2 : a = 0 := (map_eq_zero_iff _ hinj).mp
      ((map_eq_zero_iff _ (IsLocalization.injective (M := Submonoid.powers _) w847194 hle')).mp h1)
    rw [h2, map_zero] at ha
    exact (mul_eq_zero.mp ha).resolve_right
      (pow_ne_zero _ (IsLocalization.Away.algebraMap_isUnit (S := w499606) (u i)).ne_zero)
  · simpa using hk.map (algebraMap A w499606)
  · have hB : ∀ b : B, algebraMap B w847194 b ∈ Algebra.adjoin w499606 {algebraMap B w847194 (w i)} := by
      intro b
      have hb : b ∈ Algebra.adjoin A (Set.range w) := hgen ▸ Algebra.mem_top
      induction hb using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨j, rfl⟩ := hx
        obtain ⟨a, n, han⟩ := w502249 i j
        obtain ⟨c, hc⟩ := hinv n
        have han' := congrArg (algebraMap B w847194) han
        simp only [map_mul, map_pow] at han'
        have : algebraMap B w847194 (w j) =
            algebraMap w499606 w847194 (c * algebraMap A w499606 a) * algebraMap B w847194 (w i) := by
          rw [map_mul, hcomp]
          linear_combination algebraMap w499606 w847194 c * han' - algebraMap B w847194 (w j) * hc
        rw [this]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _)
          (Algebra.subset_adjoin (Set.mem_singleton _))
      | algebraMap a =>
        rw [← hcomp]
        exact Subalgebra.algebraMap_mem _ _
      | add x y _ _ hx hy =>
        rw [map_add]
        exact Subalgebra.add_mem _ hx hy
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact Subalgebra.mul_mem _ hx hy
    rw [eq_top_iff]
    rintro x -
    obtain ⟨n, b, hb⟩ := IsLocalization.Away.surj (algebraMap A B (u i)) x
    obtain ⟨c, hc⟩ := hinv n
    have : x = algebraMap w499606 w847194 c * algebraMap B w847194 b := by
      linear_combination algebraMap w499606 w847194 c * hb - x * hc
    rw [this]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hB b)

theorem w902974 : w278806 := by
  intro w432456 A B _ _ _ _ _ _ ι _ w u k hinj hk hu w477261 w502249 hgen
  rw [← RingHom.etale_algebraMap]
  have hs : Ideal.span (Set.range u \ {0}) = ⊤ := by
    rw [eq_top_iff, ← w477261, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : u j = 0
    · rw [hj]
      exact Submodule.zero_mem _
    · exact Ideal.subset_span ⟨⟨j, rfl⟩, hj⟩
  refine RingHom.Etale.ofLocalizationSpan.ofIsLocalization' RingHom.Etale.respectsIso _ _ hs ?_
  rintro ⟨r, ⟨j, rfl⟩, hj⟩
  refine ⟨Localization.Away (u j), Localization.Away (algebraMap A B (u j)), inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  show RingHom.Etale (IsLocalization.Away.map _ _ (algebraMap A B) (u j))
  let := (IsLocalization.Away.map (Localization.Away (u j))
    (Localization.Away (algebraMap A B (u j))) (algebraMap A B) (u j)).toAlgebra
  exact w484216 w432456 w u k hinj hk hu w502249 hgen j hj _ _
    (fun a ↦ by simp [RingHom.algebraMap_toAlgebra, IsLocalization.Away.map, IsLocalization.map_eq])

end w439130.w611278
