import Mathlib
import R.M88175
import R.M70167

namespace w947660
namespace w165449

private def w955848 (k : Type*) [CommRing k] (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T] (D : Derivation k T T) :
    Derivation k S T :=
  Derivation.mk' (D.toLinearMap.comp (IsScalarTower.toAlgHom k S T).toLinearMap) (by
    intro a b
    show D (algebraMap S T (a * b)) = a • D (algebraMap S T b) + b • D (algebraMap S T a)
    rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, Algebra.smul_def, Algebra.smul_def])

private theorem w642739 (k : Type*) [CommRing k] (S : Type*) [CommRing S]
    (T : Type*) [CommRing T] [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
    (D : Derivation k T T) (s : S) :
    w955848 k S T D s = D (algebraMap S T s) := rfl

private def w533951 (k : Type*) [CommRing k] (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T] (D : Derivation k S S) :
    Derivation k S T :=
  Derivation.mk' ((IsScalarTower.toAlgHom k S T).toLinearMap.comp D.toLinearMap) (by
    intro a b
    show algebraMap S T (D (a * b)) = a • algebraMap S T (D b) + b • algebraMap S T (D a)
    rw [D.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, Algebra.smul_def,
      Algebra.smul_def])

private theorem w875760 (k : Type*) [CommRing k] (S : Type*) [CommRing S]
    (T : Type*) [CommRing T] [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
    (D : Derivation k S S) (s : S) :
    w533951 k S T D s = algebraMap S T (D s) := rfl

theorem w754746 (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
    [Algebra (MvPolynomial ι k) S] [Algebra k S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    (M : Type*) [AddCommGroup M] [Module k M] [Module S M] [IsScalarTower k S M]
    (D₁ D₂ : Derivation k S M)
    (h : ∀ i : ι, D₁ (v724479 k ι S i) = D₂ (v724479 k ι S i)) : D₁ = D₂ := by
  have key : D₁.liftKaehlerDifferential = D₂.liftKaehlerDifferential := by
    refine (v928173 k ι S).ext ?_
    intro i
    rw [w554027, Derivation.liftKaehlerDifferential_comp_D,
      Derivation.liftKaehlerDifferential_comp_D]
    exact h i
  refine Derivation.ext fun x => ?_
  rw [← Derivation.liftKaehlerDifferential_comp_D D₁ x,
    ← Derivation.liftKaehlerDifferential_comp_D D₂ x, key]

theorem w805562 (k : Type*) [CommRing k] (ι : Type*) (S : Type*) [CommRing S]
    (T : Type*) [CommRing T]
    [Algebra (MvPolynomial ι k) S] [Algebra (MvPolynomial ι k) T] [Algebra S T]
    [IsScalarTower (MvPolynomial ι k) S T] (i : ι) :
    algebraMap S T (v724479 k ι S i) = v724479 k ι T i := by
  rw [w581783, w581783, ← IsScalarTower.algebraMap_apply]

theorem w972322 (k : Type*) [CommRing k] (ι : Type*) [DecidableEq ι]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial ι k) T] [IsScalarTower k (MvPolynomial ι k) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) T]
    [Algebra S T] [IsScalarTower (MvPolynomial ι k) S T] [IsScalarTower k S T]
    (i : ι) (s : S) :
    w175951 k ι T i (algebraMap S T s) = algebraMap S T (w175951 k ι S i s) := by
  have key : w955848 k S T (w175951 k ι T i) = w533951 k S T (w175951 k ι S i) := by
    refine w754746 k ι S T _ _ ?_
    intro j
    rw [w642739, w875760, w805562 k ι S T j]
    by_cases hij : i = j
    · subst hij
      rw [w486789, w486789, map_one]
    · rw [w484034 k ι T i j hij, w484034 k ι S i j hij, map_zero]
  have h2 := DFunLike.congr_fun key s
  rw [w642739, w875760] at h2
  exact h2

theorem w384845 (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial ι k) T] [IsScalarTower k (MvPolynomial ι k) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) T]
    [Algebra S T] [IsScalarTower (MvPolynomial ι k) S T] [IsScalarTower k S T]
    (J : Ideal S) :
    Ideal.map (algebraMap S T) (w516337 k J) = w516337 k (Ideal.map (algebraMap S T) J) := by
  have w593734 : ∀ (D : Derivation k S S) (y : S), y ∈ J →
      algebraMap S T (D y) ∈ w516337 k (Ideal.map (algebraMap S T) J) := by
    intro D y hy
    have w217862 : D ∈ Submodule.span S (Set.range (w175951 k ι S)) := by
      rw [w515702]
      exact Submodule.mem_top
    induction w217862 using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨i, rfl⟩ := hD
        rw [← w972322 k ι S T i y]
        exact w441353 k _ _ (Ideal.mem_map_of_mem _ hy)
    | zero =>
        have h0 : ((0 : Derivation k S S)) y = 0 := rfl
        rw [h0, map_zero]
        exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        have h0 : (a + b) y = a y + b y := rfl
        rw [h0, map_add]
        exact Ideal.add_mem _ ha hb
    | smul c a _ ha =>
        have h0 : (c • a) y = c * a y := rfl
        rw [h0, map_mul]
        exact Ideal.mul_mem_left _ _ ha
  have w362322 : ∀ (D' : Derivation k T T) (y : S), y ∈ J →
      D' (algebraMap S T y) ∈ Ideal.map (algebraMap S T) (w516337 k J) := by
    intro D' y hy
    have w217862 : D' ∈ Submodule.span T (Set.range (w175951 k ι T)) := by
      rw [w515702]
      exact Submodule.mem_top
    induction w217862 using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨i, rfl⟩ := hD
        rw [w972322 k ι S T i y]
        exact Ideal.mem_map_of_mem _
          (w441353 k J (w175951 k ι S i) hy)
    | zero =>
        have h0 : ((0 : Derivation k T T)) (algebraMap S T y) = 0 := rfl
        rw [h0]
        exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        have h0 : (a + b) (algebraMap S T y)
            = a (algebraMap S T y) + b (algebraMap S T y) := rfl
        rw [h0]
        exact Ideal.add_mem _ ha hb
    | smul c a _ ha =>
        have h0 : (c • a) (algebraMap S T y) = c * a (algebraMap S T y) := rfl
        rw [h0]
        exact Ideal.mul_mem_left _ _ ha
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, w965287]
    refine ⟨fun y hy => Ideal.mem_comap.mpr (w359464 k _ (Ideal.mem_map_of_mem _ hy)), ?_⟩
    intro D y hy
    exact Ideal.mem_comap.mpr (w593734 D y hy)
  · rw [w965287]
    refine ⟨Ideal.map_mono (w359464 k J), ?_⟩
    intro D' z hz
    have w477261 : Ideal.map (algebraMap S T) J
        = Ideal.span ((algebraMap S T) '' (J : Set S)) := by
      rw [← Ideal.map_span, Ideal.span_eq]
    rw [w477261] at hz
    refine w958088 D' ?_ ?_ hz
    · rw [← w477261]
      exact Ideal.map_mono (w359464 k J)
    · rintro g ⟨y, hy, rfl⟩
      exact w362322 D' y hy

theorem w528848 (k : Type*) [CommRing k] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial ι k) T] [IsScalarTower k (MvPolynomial ι k) T]
    [Algebra.FormallyEtale (MvPolynomial ι k) T]
    [Algebra S T] [IsScalarTower (MvPolynomial ι k) S T] [IsScalarTower k S T]
    (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S T) (w307510 k r J)
      = w307510 k r (Ideal.map (algebraMap S T) J) := by
  induction r with
  | zero => rw [w677239, w677239]
  | succ r ih =>
      rw [w280806, w280806, ← ih]
      exact w384845 k ι S T _

theorem w205575 (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (w721131 : ∀ i : ι, algebraMap S T (v724479 k ι S i) = v724479 k (ι ⊕ κ) T (Sum.inl i))
    (j : κ) (s : S) :
    w175951 k (ι ⊕ κ) T (Sum.inr j) (algebraMap S T s) = 0 := by
  have key : w955848 k S T (w175951 k (ι ⊕ κ) T (Sum.inr j)) = 0 := by
    refine w754746 k ι S T _ _ ?_
    intro i
    rw [w642739, w721131 i,
      w484034 k (ι ⊕ κ) T (Sum.inr j) (Sum.inl i) (by simp)]
    have h0 : ((0 : Derivation k S T)) (v724479 k ι S i) = 0 := rfl
    rw [h0]
  have h2 := DFunLike.congr_fun key s
  rw [w642739] at h2
  have h0 : ((0 : Derivation k S T)) s = 0 := rfl
  rw [h0] at h2
  exact h2

theorem w528504 (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    [DecidableEq ι] [DecidableEq κ]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (w721131 : ∀ i : ι, algebraMap S T (v724479 k ι S i) = v724479 k (ι ⊕ κ) T (Sum.inl i))
    (i : ι) (s : S) :
    w175951 k (ι ⊕ κ) T (Sum.inl i) (algebraMap S T s)
      = algebraMap S T (w175951 k ι S i s) := by
  have key : w955848 k S T (w175951 k (ι ⊕ κ) T (Sum.inl i))
      = w533951 k S T (w175951 k ι S i) := by
    refine w754746 k ι S T _ _ ?_
    intro j
    rw [w642739, w875760, w721131 j]
    by_cases hij : i = j
    · subst hij
      rw [w486789, w486789, map_one]
    · rw [w484034 k (ι ⊕ κ) T (Sum.inl i) (Sum.inl j) (by simpa using hij),
        w484034 k ι S i j hij, map_zero]
  have h2 := DFunLike.congr_fun key s
  rw [w642739, w875760] at h2
  exact h2

theorem w952216 (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (w721131 : ∀ i : ι, algebraMap S T (v724479 k ι S i) = v724479 k (ι ⊕ κ) T (Sum.inl i))
    (J : Ideal S) :
    Ideal.map (algebraMap S T) (w516337 k J) = w516337 k (Ideal.map (algebraMap S T) J) := by
  have w593734 : ∀ (D : Derivation k S S) (y : S), y ∈ J →
      algebraMap S T (D y) ∈ w516337 k (Ideal.map (algebraMap S T) J) := by
    intro D y hy
    have w217862 : D ∈ Submodule.span S (Set.range (w175951 k ι S)) := by
      rw [w515702]
      exact Submodule.mem_top
    induction w217862 using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨i, rfl⟩ := hD
        rw [← w528504 k ι κ S T w721131 i y]
        exact w441353 k _ _ (Ideal.mem_map_of_mem _ hy)
    | zero =>
        have h0 : ((0 : Derivation k S S)) y = 0 := rfl
        rw [h0, map_zero]
        exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        have h0 : (a + b) y = a y + b y := rfl
        rw [h0, map_add]
        exact Ideal.add_mem _ ha hb
    | smul c a _ ha =>
        have h0 : (c • a) y = c * a y := rfl
        rw [h0, map_mul]
        exact Ideal.mul_mem_left _ _ ha
  have w362322 : ∀ (D' : Derivation k T T) (y : S), y ∈ J →
      D' (algebraMap S T y) ∈ Ideal.map (algebraMap S T) (w516337 k J) := by
    intro D' y hy
    have w217862 : D' ∈ Submodule.span T (Set.range (w175951 k (ι ⊕ κ) T)) := by
      rw [w515702]
      exact Submodule.mem_top
    induction w217862 using Submodule.span_induction with
    | mem D hD =>
        obtain ⟨x, rfl⟩ := hD
        cases x with
        | inl i =>
            rw [w528504 k ι κ S T w721131 i y]
            exact Ideal.mem_map_of_mem _
              (w441353 k J (w175951 k ι S i) hy)
        | inr j =>
            rw [w205575 k ι κ S T w721131 j y]
            exact Submodule.zero_mem _
    | zero =>
        have h0 : ((0 : Derivation k T T)) (algebraMap S T y) = 0 := rfl
        rw [h0]
        exact Submodule.zero_mem _
    | add a b _ _ ha hb =>
        have h0 : (a + b) (algebraMap S T y)
            = a (algebraMap S T y) + b (algebraMap S T y) := rfl
        rw [h0]
        exact Ideal.add_mem _ ha hb
    | smul c a _ ha =>
        have h0 : (c • a) (algebraMap S T y) = c * a (algebraMap S T y) := rfl
        rw [h0]
        exact Ideal.mul_mem_left _ _ ha
  refine le_antisymm ?_ ?_
  · rw [Ideal.map_le_iff_le_comap, w965287]
    refine ⟨fun y hy => Ideal.mem_comap.mpr (w359464 k _ (Ideal.mem_map_of_mem _ hy)), ?_⟩
    intro D y hy
    exact Ideal.mem_comap.mpr (w593734 D y hy)
  · rw [w965287]
    refine ⟨Ideal.map_mono (w359464 k J), ?_⟩
    intro D' z hz
    have w477261 : Ideal.map (algebraMap S T) J
        = Ideal.span ((algebraMap S T) '' (J : Set S)) := by
      rw [← Ideal.map_span, Ideal.span_eq]
    rw [w477261] at hz
    refine w958088 D' ?_ ?_ hz
    · rw [← w477261]
      exact Ideal.map_mono (w359464 k J)
    · rintro g ⟨y, hy, rfl⟩
      exact w362322 D' y hy

theorem w017063 (k : Type*) [CommRing k] (ι : Type*) (κ : Type*)
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (S : Type*) [CommRing S] (T : Type*) [CommRing T]
    [Algebra k S] [Algebra (MvPolynomial ι k) S] [IsScalarTower k (MvPolynomial ι k) S]
    [Algebra.FormallyEtale (MvPolynomial ι k) S]
    [Algebra k T] [Algebra (MvPolynomial (ι ⊕ κ) k) T]
    [IsScalarTower k (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra.FormallyEtale (MvPolynomial (ι ⊕ κ) k) T]
    [Algebra S T] [IsScalarTower k S T]
    (w721131 : ∀ i : ι, algebraMap S T (v724479 k ι S i) = v724479 k (ι ⊕ κ) T (Sum.inl i))
    (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S T) (w307510 k r J)
      = w307510 k r (Ideal.map (algebraMap S T) J) := by
  induction r with
  | zero => rw [w677239, w677239]
  | succ r ih =>
      rw [w280806, w280806, ← ih]
      exact w952216 k ι κ S T w721131 _

end w165449
end w947660
