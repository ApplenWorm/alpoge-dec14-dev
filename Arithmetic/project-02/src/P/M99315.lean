import P.M18127
import P.M38855

noncomputable section

open CategoryTheory AlgebraicGeometry w439130.V.w052580

namespace w439130.w772194.w631018

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X : Scheme.{0}}

theorem w361665 {Y : v827334 k K} (ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.w667821 b).val.toRingHom) ≫ ι b = η)
    (w330382 : ∀ b c (q : PrimeSpectrum (Y.w667821 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.w667821 b) ∉ q.asIdeal)
    (b c : Fin (Y.M + 1)) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_left : Y.w667821 b ≤ Y.w667821 b ⊔ Y.w667821 c)).toRingHom) ≫ ι b =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_right : Y.w667821 c ≤ Y.w667821 b ⊔ Y.w667821 c)).toRingHom) ≫ ι c := by
  have := hopen c
  have hs : Y.x b / Y.x c ∈ Y.w667821 c := Algebra.subset_adjoin ⟨b, rfl⟩
  have hh : Spec.map (CommRingCat.ofHom (Y.w667821 b ⊔ Y.w667821 c).val.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
        (le_sup_left : Y.w667821 b ≤ Y.w667821 b ⊔ Y.w667821 c)).toRingHom) ≫ ι b = η := by
    rw [← Category.assoc, ← Spec.map_comp, ← hη b]
    rfl
  have hr : ∀ Q, ∃ q, (ι c).base q = (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion
      (le_sup_left : Y.w667821 b ≤ Y.w667821 b ⊔ Y.w667821 c)).toRingHom) ≫ ι b).base Q := by
    intro Q
    have hu : (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.w667821 b) ∉
        (PrimeSpectrum.comap (Subalgebra.inclusion
          (le_sup_left : Y.w667821 b ≤ Y.w667821 b ⊔ Y.w667821 c)).toRingHom Q).asIdeal := by
      intro hmem
      have w455385 : Subalgebra.inclusion (le_sup_left : Y.w667821 b ≤ Y.w667821 b ⊔ Y.w667821 c)
          ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ ∈ Q.asIdeal := hmem
      have w313712 : Subalgebra.inclusion (le_sup_left : Y.w667821 b ≤ Y.w667821 b ⊔ Y.w667821 c)
          ⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ *
          (⟨Y.x b / Y.x c, (le_sup_right : Y.w667821 c ≤ Y.w667821 b ⊔ Y.w667821 c) hs⟩ :
            ↥(Y.w667821 b ⊔ Y.w667821 c)) = 1 := by
        apply Subtype.ext
        have := Y.x_ne b
        have := Y.x_ne c
        simp only [Subalgebra.coe_inclusion, Subalgebra.coe_mul, Subalgebra.coe_one]
        field_simp
      exact Q.isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ w455385 (isUnit_iff_exists_inv.mpr ⟨_, w313712⟩))
    obtain ⟨q', hq'⟩ := (w330382 b c _).mpr hu
    exact ⟨q', hq'⟩
  obtain ⟨hAB, w214820⟩ := w794871 (A := Y.w667821 c) (B := Y.w667821 b ⊔ Y.w667821 c) (ι c) η (hη c)
    _ hh hr
  exact w214820

theorem w899835 {Y : v827334 k K} (ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X)
    (hopen : ∀ b, IsOpenImmersion (ι b)) (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.w667821 b).val.toRingHom) ≫ ι b = η)
    (w330382 : ∀ b c (q : PrimeSpectrum (Y.w667821 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.w667821 b) ∉ q.asIdeal)
    (J : X.IdealSheafData) (b c : Fin (Y.M + 1)) (a : Y.w667821 b) (ha : a ∈ w140899 J (ι b)) :
    ∃ (e : ℕ) (a' : Y.w667821 c), a' ∈ w140899 J (ι c) ∧ (a' : K) = a * (Y.x b / Y.x c) ^ e := by
  have h := congrArg (fun φ => w140899 J φ) (w361665 ι hopen η hη w330382 b c)
  simp only [w977272] at h
  have hz : Subalgebra.inclusion (le_sup_left : Y.w667821 b ≤ Y.w667821 b ⊔ Y.w667821 c) a ∈
      (w140899 J (ι c)).map (Subalgebra.inclusion
        (le_sup_right : Y.w667821 c ≤ Y.w667821 b ⊔ Y.w667821 c)).toRingHom := by
    rw [← h]
    exact Ideal.mem_map_of_mem _ ha
  have hs : Y.x b / Y.x c ∈ Y.w667821 c := Algebra.subset_adjoin ⟨b, rfl⟩
  have hB : ∀ y ∈ Y.w667821 b ⊔ Y.w667821 c, ∃ n : ℕ,
      ((⟨Y.x b / Y.x c, hs⟩ : Y.w667821 c) : K) ^ n * y ∈ Y.w667821 c := by
    intro y hy
    rw [sup_comm] at hy
    exact w761850 Y c b y hy
  obtain ⟨n, a', ha', he⟩ := w560224 le_sup_right ⟨_, hs⟩ hB
    (w140899 J (ι c)) hz
  refine ⟨n, a', ha', ?_⟩
  rw [← he]
  simp only [Subalgebra.coe_inclusion]
  ring

end w439130.w772194.w631018
