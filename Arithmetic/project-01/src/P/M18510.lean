module
public import P.M23857
public import P.M63543

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494
open Dual IntermediateField KaehlerDifferential
open scoped NNReal

namespace w157590

variable {Ω : Type} [Field Ω] [Algebra w687479 Ω] {n : ℕ} (w : Valuation Ω ℝ≥0) (U : Fin n → Ω)

def w130144 (ω : Ω[Ω⁄w687479]) : Prop :=
  ∃ c : Fin n → Ω, (∀ i, w (c i) ≤ 1) ∧ ω = ∑ i, c i • D w687479 Ω (U i)

variable {w U}

theorem w390933 : w130144 w U 0 := ⟨0, fun i => by simp, by simp⟩

theorem w130144.add {ω ω' : Ω[Ω⁄w687479]} (h : w130144 w U ω) (h' : w130144 w U ω') : w130144 w U (ω + ω') := by
  obtain ⟨c, hc, rfl⟩ := h
  obtain ⟨c', hc', rfl⟩ := h'
  exact ⟨c + c', fun i => (w.map_add_le (hc i) (hc' i)), by simp [add_smul, Finset.sum_add_distrib]⟩

theorem w130144.smul {ω : Ω[Ω⁄w687479]} (h : w130144 w U ω) {c : Ω} (hc : w c ≤ 1) : w130144 w U (c • ω) := by
  obtain ⟨c', hc', rfl⟩ := h
  refine ⟨fun i => c * c' i, fun i => ?_, ?_⟩
  · rw [map_mul]
    exact mul_le_one' hc (hc' i)
  · simp [Finset.smul_sum, smul_smul]

theorem w130144.v480196 {ω : Ω[Ω⁄w687479]} (h : w130144 w U ω) : w130144 w U (-ω) := by
  obtain ⟨c, hc, rfl⟩ := h
  exact ⟨-c, fun i => by simpa using hc i, by simp [neg_smul, Finset.sum_neg_distrib]⟩

theorem w475776 {ι : Type} (s : Finset ι) {ω : ι → Ω[Ω⁄w687479]} (h : ∀ i ∈ s, w130144 w U (ω i)) :
    w130144 w U (∑ i ∈ s, ω i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w390933
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self j s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w893340 (i : Fin n) : w130144 w U (D w687479 Ω (U i)) := by
  refine ⟨Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases hj : j = i
    · subst hj
      simp
    · simp [Pi.single_apply, hj]
  · simp [Pi.single_apply]

variable (w U) in
def w225563 : Subring Ω where
  carrier := {f | w f ≤ 1 ∧ w130144 w U (D w687479 Ω f)}
  zero_mem' := ⟨by simp, by simpa using w390933⟩
  one_mem' := ⟨by simp, by simpa using w390933⟩
  add_mem' := fun ha hb => ⟨w.map_add_le ha.1 hb.1, by rw [map_add]; exact ha.2.add hb.2⟩
  mul_mem' := fun ha hb => ⟨by rw [map_mul]; exact mul_le_one' ha.1 hb.1, by
    rw [Derivation.leibniz]; exact (hb.2.smul ha.1).add (ha.2.smul hb.1)⟩
  neg_mem' := fun ha => ⟨by rw [Valuation.map_neg]; exact ha.1, by rw [map_neg]; exact ha.2.v480196⟩

theorem w073161 {f b : Ω} (hf : w f ≤ 1) (hb : b ∈ w225563 w U) (hb1 : w b = 1)
    (hfb : f * b ∈ w225563 w U) : f ∈ w225563 w U := by
  refine ⟨hf, ?_⟩
  have w055743 : b ≠ 0 := by
    rintro rfl
    simp at hb1
  have hD : D w687479 Ω f = b⁻¹ • (D w687479 Ω (f * b) - f • D w687479 Ω b) := by
    rw [Derivation.leibniz, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ w055743, one_smul]
  rw [hD, sub_eq_add_neg]
  exact (hfb.2.add (hb.2.smul hf).v480196).smul (by rw [map_inv₀, hb1, inv_one])

theorem v797687 {F : Type} [Field F] [Algebra w687479 F] {g : ℕ} (a : F →ₐ[w687479] Ω) {T : Fin g → F}
    (hT : w012146 (w578634 w a) T) (e : Fin g → Fin n) (he : ∀ i, U (e i) = a (T i)) {x : F}
    (hx : w (a x) ≤ 1) : a x ∈ w225563 w U := by
  refine ⟨hx, ?_⟩
  obtain ⟨c, hc, hD⟩ := hT.span x hx
  letI : Algebra F Ω := (a : F →+* Ω).toAlgebra
  haveI : IsScalarTower w687479 F Ω := IsScalarTower.of_algebraMap_eq fun r => (a.commutes r).symm
  have w428092 := congrArg (KaehlerDifferential.map w687479 w687479 F Ω) hD
  rw [KaehlerDifferential.map_D, map_sum] at w428092
  have hx' : algebraMap F Ω x = a x := rfl
  rw [hx'] at w428092
  rw [w428092]
  refine w475776 _ fun i _ => ?_
  rw [LinearMap.map_smul, KaehlerDifferential.map_D, ← algebraMap_smul Ω (c i)]
  have hTi : algebraMap F Ω (T i) = U (e i) := (he i).symm
  rw [hTi]
  exact (w893340 (e i)).smul (hc i)

theorem w221606 (hA : w440297) (hB : w244342) : w832853 := by
  intro facts _ w214339 _ w375851
  intro F E Ω _ _ _ _ _ _ a b s w hw g g' T T' w728137 w225198 hT hT'
  constructor
  · intro w559697
    have w762077 := (w375851 F E Ω a b s w hw g w728137 ⟨T, hT⟩ w559697).1
    set U := Fin.append (a ∘ T) (b ∘ T')
    have hsub : Subring.closure (a '' {x | w (a x) ≤ 1} ∪ b '' {x | w (b x) ≤ 1}) ≤ w225563 w U := by
      rw [Subring.closure_le]
      rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · exact v797687 a hT.frame (Fin.castAdd g') (fun i => by simp [U, Fin.append_left]) hx
      · exact v797687 b hT'.frame (Fin.natAdd g) (fun i => by simp [U, Fin.append_right]) hy
    refine ⟨hA F E Ω a b g g' T T' w728137 hT.frame.basis hT'.frame.basis, fun i => ?_, fun f hf => ?_⟩
    · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa [U, Fin.append_left] using hT.frame.mem i
      · simpa [U, Fin.append_right] using hT'.frame.mem i
    · obtain ⟨α, hα, β, hβ, w195375, hfb⟩ := w762077 f (Set.mem_univ f) hf
      exact (w073161 hf (hsub hβ) w195375 (hfb ▸ hsub hα)).2
  · intro hframe
    have hG := facts.w331257 Ω s w (g + g') _ w225198 hframe
    exact w214339 F E Ω a b s w hw g T ⟨T, hT⟩ (hB F E Ω a b s w hw g g' T T' hT' hG)

end w157590

public theorem w585648 : w832853 := w157590.w221606 w157590.w507948 w536835

end w439130.w611278.w561494
