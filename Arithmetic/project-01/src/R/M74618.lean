import Mathlib
import R.M70167
import R.M49492

universe u v w

namespace w947660

variable {k : Type u} {S : Type v} {S' : Type w}

theorem w590033 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    (J : Ideal S) :
    Ideal.map (algebraMap S S') (w516337 k J) ≤
      w516337 k (Ideal.map (algebraMap S S') J) := by
  rw [Ideal.map_le_iff_le_comap, w965287]
  constructor
  · intro x hx
    refine Ideal.mem_comap.mpr ?_
    exact w359464 k _ (Ideal.mem_map_of_mem (algebraMap S S') hx)
  · intro D x hx
    refine Ideal.mem_comap.mpr ?_
    have h := w441353 k (Ideal.map (algebraMap S S') J)
      (D.v744728 (S' := S') M) (Ideal.mem_map_of_mem (algebraMap S S') hx)
    rwa [Derivation.w017332] at h

private theorem w866882 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S]
    [Algebra S S'] [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S)
    (D : Derivation k S' S') {a : S} (ha : a ∈ J) :
    D (algebraMap S S' a) ∈ Ideal.map (algebraMap S S') (w516337 k J) := by
  obtain ⟨m, D₀, hm⟩ := Derivation.w408626 (R := k) M D
  refine (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S' m)).mp ?_
  rw [hm a]
  exact Ideal.mem_map_of_mem _ (w441353 k J D₀ ha)

theorem w801900 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S) :
    w516337 k (Ideal.map (algebraMap S S') J) ≤
      Ideal.map (algebraMap S S') (w516337 k J) := by
  rw [w965287]
  refine ⟨Ideal.map_mono (w359464 k J), ?_⟩
  intro D x hx
  rw [IsLocalization.mem_map_algebraMap_iff M S'] at hx
  obtain ⟨⟨a, m⟩, hax⟩ := hx
  have h1 : D (x * algebraMap S S' (m : S)) = D (algebraMap S S' (a : S)) := by rw [hax]
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have hA : D (algebraMap S S' (a : S)) ∈ Ideal.map (algebraMap S S') (w516337 k J) :=
    w866882 M J D a.2
  have w632446 : algebraMap S S' (m : S) * D (algebraMap S S' (a : S)) ∈
      Ideal.map (algebraMap S S') (w516337 k J) := Ideal.mul_mem_left _ _ hA
  have w145499 : algebraMap S S' (a : S) * D (algebraMap S S' (m : S)) ∈
      Ideal.map (algebraMap S S') (w516337 k J) :=
    Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (w359464 k J a.2))
  have h3 : algebraMap S S' (m : S) * (algebraMap S S' (m : S) * D x) ∈
      Ideal.map (algebraMap S S') (w516337 k J) := by
    have h2 : algebraMap S S' (m : S) * (algebraMap S S' (m : S) * D x) =
        algebraMap S S' (m : S) * D (algebraMap S S' (a : S)) -
          algebraMap S S' (a : S) * D (algebraMap S S' (m : S)) := by
      linear_combination (algebraMap S S' (m : S)) * h1 - (D (algebraMap S S' (m : S))) * hax
    rw [h2]
    exact sub_mem w632446 w145499
  exact (Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S' m)).mp
    ((Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S' m)).mp h3)

theorem w384845 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S) :
    Ideal.map (algebraMap S S') (w516337 k J) = w516337 k (Ideal.map (algebraMap S S') J) :=
  le_antisymm (w590033 M J) (w801900 M J)

theorem w528848 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (M : Submonoid S) [IsLocalization M S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S S') (w307510 k r J) =
      w307510 k r (Ideal.map (algebraMap S S') J) := by
  induction r with
  | zero => rw [w677239, w677239]
  | succ r ih =>
      rw [w280806, w280806, ← ih, w384845 M]

theorem w429313 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S] [Algebra S S']
    [Algebra k S'] [IsScalarTower k S S'] (g : S) [IsLocalization.Away g S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (J : Ideal S) :
    Ideal.map (algebraMap S S') (w516337 k J) = w516337 k (Ideal.map (algebraMap S S') J) :=
  w384845 (Submonoid.powers g) J

theorem w016996 [CommRing k] [CommRing S] [CommRing S'] [Algebra k S]
    [Algebra S S'] [Algebra k S'] [IsScalarTower k S S'] (g : S) [IsLocalization.Away g S']
    [Module.FinitePresentation S (KaehlerDifferential k S)] (r : ℕ) (J : Ideal S) :
    Ideal.map (algebraMap S S') (w307510 k r J) =
      w307510 k r (Ideal.map (algebraMap S S') J) :=
  w528848 (Submonoid.powers g) r J

end w947660
