module
public import P.M07734
public import P.M24063
public import P.M81498
public import P.M84169
public import P.M93585

@[expose] public section

noncomputable section

namespace w439130.w611278.w681870.w894532

open NumberField Module KaehlerDifferential

variable {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}

theorem w611707 (O : Subring K) (t : Fin g → K) (v : Fin g → Ω[K⁄L])
    (w573381 : ∀ i, ∃ c : Fin g → K, (∀ j, c j ∈ O) ∧ v i = ∑ j, c j • D L K (t j)) :
    ∃ h ∈ O, exteriorPower.ιMulti K g v = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
  choose c w515693 hc using w573381
  set η := exteriorPower.ιMulti K g (fun i => D L K (t i))
  have hvc : v = fun i => ∑ j, c i j • D L K (t j) := funext hc
  have hs : exteriorPower.ιMulti K g (fun i => ∑ j, c i j • D L K (t j)) =
      ∑ r : Fin g → Fin g, exteriorPower.ιMulti K g (fun i => c i (r i) • D L K (t (r i))) :=
    (exteriorPower.ιMulti K g).toMultilinearMap.map_sum (fun i j => c i j • D L K (t j))
  rw [hvc, hs]
  refine Finset.sum_induction _ (fun x => ∃ h ∈ O, x = h • η) ?_ ⟨0, O.zero_mem, by simp⟩ ?_
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, O.add_mem ha hb, by rw [add_smul]⟩
  · intro σ _
    have w387345 : exteriorPower.ιMulti K g (fun i => c i (σ i) • D L K (t (σ i))) =
        (∏ i, c i (σ i)) • exteriorPower.ιMulti K g (fun i => D L K (t (σ i))) :=
      (exteriorPower.ιMulti K g).toMultilinearMap.map_smul_univ (fun i => c i (σ i)) (fun i => D L K (t (σ i)))
    rw [w387345]
    have w728137 : ∏ i, c i (σ i) ∈ O := O.prod_mem fun i _ => w515693 i (σ i)
    by_cases hσ : Function.Injective σ
    · let e : Equiv.Perm (Fin g) := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hσ)
      have w063764 := (exteriorPower.ιMulti K g).map_perm (fun i => D L K (t i)) e
      have he : (fun i => D L K (t (σ i))) = (fun i => D L K (t i)) ∘ e := rfl
      refine ⟨(∏ i, c i (σ i)) * ((Equiv.Perm.sign e : ℤ) : K), O.mul_mem w728137 (intCast_mem O _), ?_⟩
      rw [he, w063764, mul_smul, Units.smul_def, Int.cast_smul_eq_zsmul K]
    · refine ⟨0, O.zero_mem, ?_⟩
      rw [(exteriorPower.ιMulti K g).map_eq_zero_of_not_injective _ (fun h => hσ fun a b hab =>
        h (congrArg (fun k => D L K (t k)) hab)), smul_zero, zero_smul]

theorem w251342 (O : Subring K) (B : Set K) (w868228 : B ⊆ O) (hO : w614792 B O) (t : Fin g → K)
    (ht : ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧ D L K b = ∑ i, c i • D L K (t i)) (y : K) (hy : y ∈ O) :
    ∃ c : Fin g → K, (∀ j, c j ∈ O) ∧ D L K y = ∑ j, c j • D L K (t j) := by
  obtain ⟨b, hb, s, hs, hs0, w290170, rfl⟩ := hO y hy
  obtain ⟨w246440, hcb, w826361⟩ := ht b hb
  obtain ⟨cs, hcs, hDs⟩ := ht s hs
  have hinv : D L K s⁻¹ = -(s⁻¹ * s⁻¹) • D L K s := by
    have h1 : D L K (s * s⁻¹) = 0 := by rw [mul_inv_cancel₀ hs0, Derivation.map_one_eq_zero]
    rw [Derivation.leibniz] at h1
    have h2 : s • D L K s⁻¹ = -(s⁻¹ • D L K s) := eq_neg_of_add_eq_zero_left h1
    calc D L K s⁻¹ = s⁻¹ • (s • D L K s⁻¹) := by rw [smul_smul, inv_mul_cancel₀ hs0, one_smul]
      _ = _ := by rw [h2, smul_neg, smul_smul, neg_smul]
  refine ⟨fun j => s⁻¹ * w246440 j + b * (-(s⁻¹ * s⁻¹)) * cs j, fun j => ?_, ?_⟩
  · exact O.add_mem (O.mul_mem w290170 (w868228 (hcb j)))
      (O.mul_mem (O.mul_mem (w868228 hb) (O.neg_mem (O.mul_mem w290170 w290170))) (w868228 (hcs j)))
  · rw [Derivation.leibniz, hinv, w826361, hDs, smul_smul]
    simp only [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [smul_smul, ← add_smul]
    congr 1
    ring

theorem w139816 (O : Subring K) (B : Set K) (w868228 : B ⊆ O) (hO : w614792 B O) (t : Fin g → K)
    (ht : ∀ b ∈ B, ∃ c : Fin g → K, (∀ i, c i ∈ B) ∧ D L K b = ∑ i, c i • D L K (t i))
    (ω : ⋀[K]^g Ω[K⁄L]) (hω : w620455 L (O : Set K) ω) :
    ∃ h ∈ O, ω = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
  obtain ⟨n, a, f, hmem, rfl⟩ := hω
  refine Finset.sum_induction _ (fun x => ∃ h ∈ O, x = h • exteriorPower.ιMulti K g (fun i => D L K (t i))) ?_
    ⟨0, O.zero_mem, by simp⟩ ?_
  · rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    exact ⟨a + b, O.add_mem ha hb, by rw [add_smul]⟩
  · intro j _
    obtain ⟨h, hh, he⟩ := w611707 O t _ fun i =>
      w251342 O B w868228 hO t ht (f j i) ((hmem j).2 i)
    exact ⟨a j * h, O.mul_mem (hmem j).1 hh, by rw [he, mul_smul]⟩

theorem w883500 (hD : w267627) (hF : w735869) (hN : w739375)
    (hK : w264882) : w894532 := by
  intro L K _ _ _ _ g B ω hg hB hreg
  obtain ⟨t, w371273, ht⟩ := hD L K g B hg hB
  have place : ∀ O : Subalgebra (𝓞 L) K, B ≤ O → (∀ y : K, y ∈ O ∨ y⁻¹ ∈ O) → w614792 (B : Set K) O →
      ∃ h ∈ O, ω = h • exteriorPower.ιMulti K g (fun i => D L K (t i)) := by
    intro O w868228 w573381 hfr
    obtain ⟨h1, h2⟩ := hF L K B O hB w868228 hfr
    exact w139816 O.toSubring B w868228 hfr t ht ω (hreg O ⟨w573381, h1, h2⟩ w868228)
  have w762077 := hB.2.1
  have htop : w614792 (B : Set K) (⊤ : Subalgebra (𝓞 L) K) := by
    intro y _
    obtain ⟨a, s, hs, rfl⟩ := IsFractionRing.div_surjective (A := B) y
    refine ⟨a, a.2, s, s.2, ?_, Algebra.mem_top, div_eq_mul_inv _ _⟩
    exact fun h0 => nonZeroDivisors.ne_zero hs (Subtype.ext h0)
  obtain ⟨h₀, -, w829183⟩ := place ⊤ le_top (fun _ => Or.inl (Algebra.mem_top)) htop
  by_cases hη : exteriorPower.ιMulti K g (fun i => D L K (t i)) = 0
  · refine ⟨0, Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
    rw [w829183, hη, smul_zero]
    simp
  · have hB₀ : h₀ ∈ B := by
      by_contra hx
      obtain ⟨w832062, hInt⟩ := hN L K B hB
      obtain ⟨O, w868228, w573381, hfr, w538510⟩ := hK K B.toSubring w832062 hInt w762077 h₀ hx
      let O' : Subalgebra (𝓞 L) K := { O with algebraMap_mem' := fun r => w868228 (B.algebraMap_mem r) }
      obtain ⟨h, hh, hω⟩ := place O' (fun x hx => w868228 hx) w573381 hfr
      have : h₀ = h := smul_left_injective K hη (w829183.symm.trans hω)
      exact w538510 (by rw [this]; exact hh)
    refine ⟨1, fun _ => h₀, fun _ => t, fun _ => ⟨hB₀, w371273⟩, ?_⟩
    rw [Fin.sum_univ_one]
    exact w829183

end w439130.w611278.w681870.w894532

namespace w439130.w611278.w681870

public theorem w044064 : w894532 :=
  w894532.w883500 w894532.w894641 w894532.w235690
    w894532.w147758 w894532.w001090

end w439130.w611278.w681870
