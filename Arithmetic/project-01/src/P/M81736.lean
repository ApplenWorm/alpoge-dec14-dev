import Mathlib

namespace w595962

open Function

theorem w348589 {ω ω' : ℂ} {B : ℕ} (h : (Set.range fun σ : RingAut ℂ => σ ω).encard ≤ B)
    (h' : (Set.range fun σ : RingAut ℂ => σ ω').encard ≤ B) : ∃ t ≤ B * B,
      (Set.range fun σ : RingAut ℂ => σ (ω + t * ω')).encard ≤ (B * B : ℕ) ∧
        ∀ σ : RingAut ℂ, σ (ω + t * ω') = ω + t * ω' → σ ω = ω ∧ σ ω' = ω' := by
  have hP : ((Set.range fun σ : RingAut ℂ => σ ω) ×ˢ Set.range fun σ : RingAut ℂ => σ ω').encard ≤ (B * B : ℕ) := by
    rw [Set.encard_prod, Nat.cast_mul]
    exact mul_le_mul' h h'
  have key : ∃ t ≤ B * B, ∀ σ : RingAut ℂ, σ (ω + t * ω') = ω + t * ω' → σ ω = ω ∧ σ ω' = ω' := by
    by_contra hn
    push Not at hn
    choose! f hf hf' using hn
    have hc : (Set.Iic (B * B)).encard ≤ (B * B : ℕ) := by
      refine (Set.encard_le_encard_of_injOn (f := fun t => (f t ω, f t ω')) (fun t _ => ?_)
        fun t ht u hu e => ?_).trans hP
      · exact ⟨⟨f t, rfl⟩, ⟨f t, rfl⟩⟩
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e
        have h1 := hf t ht
        have h2 := hf u hu
        rw [map_add, map_mul, map_natCast] at h1 h2
        have h3 : f t ω' ≠ ω' := fun w694113 => hf' t ht (by rw [w694113] at h1; exact add_right_cancel h1) w694113
        have h4 : ((t : ℂ) - u) * (f t ω' - ω') = 0 := by
          rw [← e1, ← e2] at h2
          linear_combination h1 - h2
        exact Nat.cast_injective (sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right (sub_ne_zero.2 h3)))
    rw [← Finset.coe_Iic, Set.encard_coe_eq_coe_finsetCard, Nat.card_Iic, Nat.cast_le] at hc
    omega
  obtain ⟨t, ht, key⟩ := key
  refine ⟨t, ht, (Set.encard_le_encard ?_).trans
    ((Set.encard_image_le (fun p : ℂ × ℂ => p.1 + t * p.2) _).trans hP), key⟩
  rintro _ ⟨σ, rfl⟩
  exact ⟨(σ ω, σ ω'), ⟨⟨σ, rfl⟩, ⟨σ, rfl⟩⟩, by simp⟩

theorem w578874 {Γ : Subgroup (RingAut ℂ)} {ω : ℂ} {B : ℕ} (h : (Set.range fun σ : Γ => σ.1 ω).encard ≤ B) :
    ∃ r ≤ B, ∃ s : Fin r → Γ, ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (a : Γ → W →+ W),
      (∀ σ τ w, a (σ * τ) w = a σ (a τ w)) → (∀ σ (c : ℂ) w, a σ (c • w) = σ.1 c • a σ w) →
      ∀ w, (∀ σ : Γ, σ.1 ω = ω → a σ w = w) →
        (∀ (i : ℕ) τ, a τ (∑ j, (s j).1 ω ^ i • a (s j) w) = ∑ j, (s j).1 ω ^ i • a (s j) w) ∧
          w ∈ Submodule.span ℂ (Set.range fun i : Fin r => ∑ j, (s j).1 ω ^ (i : ℕ) • a (s j) w) := by
  have hfin := Set.finite_of_encard_le_coe h
  have := hfin.fintype
  let e := Fintype.equivFin (Set.range fun σ : Γ => σ.1 ω)
  choose s hs using fun j => (e.symm j).2
  have hinj : Injective fun j => (s j).1 ω := fun j k w178071 =>
    e.symm.injective (Subtype.ext ((hs j).symm.trans (w178071.trans (hs k))))
  have hsurj : ∀ σ : Γ, ∃ j, (s j).1 ω = σ.1 ω := fun σ => ⟨e ⟨_, σ, rfl⟩, by simpa using hs (e ⟨_, σ, rfl⟩)⟩
  refine ⟨_, ?_, s, fun W _ _ a hmul w239453 w hw => ⟨fun i τ => ?_, ?_⟩⟩
  · rwa [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_le] at h
  · choose p hp using fun j => hsurj (τ * s j)
    have hb : Bijective p := Finite.injective_iff_bijective.1 fun j k w178071 =>
      hinj (τ.1.injective (show (τ * s j).1 ω = (τ * s k).1 ω by rw [← hp, ← hp, w178071]))
    rw [map_sum, ← hb.sum_comp fun j => (s j).1 ω ^ i • a (s j) w]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : a (s (p j)) w = a (τ * s j) w := by
      have h2 := hw ((τ * s j)⁻¹ * s (p j)) (show (τ * s j).1.symm ((s (p j)).1 ω) = ω by
        rw [hp, RingEquiv.symm_apply_apply])
      rw [← mul_inv_cancel_left (τ * s j) (s (p j)), hmul, h2]
    rw [w239453, map_pow, hp, h1, hmul]
    rfl
  · obtain ⟨k, hk⟩ := hsurj 1
    have hV : IsUnit (Matrix.vandermonde fun j => (s j).1 ω).det :=
      (Matrix.det_vandermonde_ne_zero_iff.2 hinj).isUnit
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2
      ⟨(Matrix.vandermonde fun j => (s j).1 ω)⁻¹.mulVec (Pi.single k 1), ?_⟩
    have h1 := Matrix.mulVec_mulVec (Pi.single k 1) (Matrix.vandermonde fun j => (s j).1 ω)
      (Matrix.vandermonde fun j => (s j).1 ω)⁻¹
    rw [Matrix.mul_nonsing_inv _ hV, Matrix.one_mulVec] at h1
    generalize (Matrix.vandermonde fun j => (s j).1 ω)⁻¹.mulVec (Pi.single k 1) = c at h1
    have h2 : ∀ j, ∑ i, c i * (s j).1 ω ^ (i : ℕ) = (Pi.single k 1 : _ → ℂ) j := fun j => by
      rw [← h1]
      simp [Matrix.mulVec, dotProduct, mul_comm]
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h2]
    rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp), Pi.single_eq_same, one_smul]
    exact hw _ hk

end w595962
