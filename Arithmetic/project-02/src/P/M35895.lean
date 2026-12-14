import P.M86133

noncomputable section

namespace w439130.w893729.v234420

open w902588 IntermediateField Filter

namespace w901918

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def w599111 (D : Derivation k K K) : IntermediateField k K where
  carrier := {a | D a = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, ha, hb, add_zero]
  algebraMap_mem' c := D.map_algebraMap c
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at *
    rw [Derivation.leibniz_inv, ha, smul_zero]

def w930586 (hL : w325526) [w030724 k K] (x : K) (hx : ∀ c : k, x ≠ algebraMap k K c) : Frame k K :=
  ⟨x, Classical.choose (hL.w348956 k K x hx), Classical.choose_spec (hL.w348956 k K x hx)⟩

theorem w886585 (hL : w325526) [w030724 k K] : Nonempty (Frame k K) := by
  obtain ⟨x, hx, -⟩ := (inferInstance : w030724 k K).w059386
  refine ⟨w930586 hL x fun c hc => hx ?_⟩
  rw [hc]
  exact isAlgebraic_algebraMap c

end w901918

open w901918 in
theorem w259263 : w295280 := by
  intro hL hD I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ w941772 X₀
  have hfr : ∀ i, Nonempty (Frame k (F i)) := fun i => w886585 hL
  have key : ∀ᶠ i in U, ∀ c : k, Φ i X₀.x ≠ algebraMap k (F i) c := by
    by_contra w713276
    rw [← Ultrafilter.eventually_not] at w713276
    let Y : ∀ i, Frame k (F i) := fun i => (hfr i).some
    obtain ⟨z, hz⟩ := w941772.gen
    have w264725 : ∀ᶠ i in U, ∀ f ∈ z, (Y i).D (Φ i f) = Φ i (X₀.D f) * (Y i).D (Φ i X₀.x) :=
      (eventually_all_finset z).2 fun f _ => hD I U k₀ F₀ k F φ Φ w941772 X₀ (fun i => (Y i).D) f
    obtain ⟨i, hi1, w264240, w869122⟩ := (w713276.and (hz.and w264725)).exists
    push Not at hi1
    obtain ⟨c, hc⟩ := hi1
    have w441061 : adjoin k (Φ i '' (z : Set F₀)) ≤ w599111 (Y i).D := by
      rw [adjoin_le_iff]
      rintro _ ⟨f, hf, rfl⟩
      show (Y i).D (Φ i f) = 0
      rw [w869122 f hf, hc, Derivation.map_algebraMap, mul_zero]
    rw [w264240] at w441061
    have h0 : (Y i).D (Y i).x = 0 := w441061 (mem_top (x := (Y i).x))
    rw [(Y i).hD] at h0
    exact one_ne_zero h0
  classical
  refine ⟨fun i => if h : ∀ c : k, Φ i X₀.x ≠ algebraMap k (F i) c then w930586 hL (Φ i X₀.x) h
    else (hfr i).some, ?_⟩
  filter_upwards [key] with i hi
  simp only [hi, ne_eq, not_false_eq_true, implies_true, ↓reduceDIte, w930586]

end w439130.w893729.v234420
