module

public import P.M13559
public import P.M36053
public import P.M60428

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w928397.w721761
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {E : w541013 L}

def w653413 (F : E.w168529) {m : ℕ} (C : w131897 → Fin m) (j : ℕ) :=
  fun ω => ((fun i : Fin (j + 1) => F.X.δ i ω), ((fun i : Fin F.S.r => F.X.H i ω), C ω))

def w357137 (F : E.w168529) (j : ℕ) := fun ω => (F.X.v163401 (j + 1) ω, F.X.V ω, F.X.A ω)

theorem w715548 (F : E.w168529) {m : ℕ} (C : w131897 → Fin m)
    (hC : w704569 C (fun ω => (F.X.V ω, F.X.A ω)))
    (w320070 : w704569 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    {j : ℕ} (hj : j < F.S.r) : w851296 E.w.W (w653413 F C j) = w851296 E.w.W (w357137 F j) := by
  have h1 := v349236.w785909.w673210.w305066 F.X j hj
  have h2 := v349236.w785909.w673210.w169304 F.X j hj
  have hH := v349236.w785909.w673210.w943960 F.X
  apply w715882
  · intro ω ω' h
    simp only [w357137, Prod.mk.injEq] at h
    have e2 := h2 ω ω' (by simp only [Prod.mk.injEq]; exact h)
    simp only [Prod.mk.injEq] at e2
    have w239445 := hH ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)
    have w164545 := hC ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.2.1, h.2.2⟩)
    simp only [w653413, Prod.mk.injEq]
    exact ⟨e2.1, w239445, w164545⟩
  · intro ω ω' h
    simp only [w653413, Prod.mk.injEq] at h
    have w043305 := w320070 ω ω' (by simp only [Prod.mk.injEq]; exact h.2)
    simp only [Prod.mk.injEq] at w043305
    have e1 := h1 ω ω' (by simp only [Prod.mk.injEq]; exact ⟨h.1, w043305⟩)
    simp only [Prod.mk.injEq] at e1
    simp only [w357137, Prod.mk.injEq]
    exact e1

theorem w812831 (F : E.w168529) {m : ℕ} (C : w131897 → Fin m)
    (hU : w369767 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : w704569 C (fun ω => (F.X.V ω, F.X.A ω)))
    (w320070 : w704569 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    ∃ 𝒦 : Set E.w.W.M.F, w062227 𝒦 ∧ (∀ i < F.S.r, w851296 E.w.W (F.X.δ i) ∈ 𝒦) ∧
      (∀ i < F.S.r, w851296 E.w.W (F.X.H i) ∈ 𝒦) ∧ w851296 E.w.W C ∈ 𝒦 ∧
      (∀ j < F.S.r, w851296 E.w.W (fun ω => (F.X.δ j ω, F.X.H j ω)) = w851296 E.w.W (F.X.δ j) ⊞₂ w851296 E.w.W (F.X.H j)) ∧
      ∀ j < F.S.r, w851296 E.w.W (w653413 F C j) = w381257 (Finset.range (j + 1)) (fun i => w851296 E.w.W (F.X.δ i)) ⊞₂
        (w381257 (Finset.range F.S.r) (fun i => w851296 E.w.W (F.X.H i)) ⊞₂ w851296 E.w.W C) :=
  w944486.w718441 F C hU hC w320070

theorem w227621 (F : E.w168529) {m : ℕ} (C : w131897 → Fin m)
    (hU : w369767 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : w704569 C (fun ω => (F.X.V ω, F.X.A ω)))
    (w320070 : w704569 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    w321216 F ⊞₂ w883766 F C =
      w381257 (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • w851296 E.w.W (w653413 F C j) := by
  classical
  obtain ⟨𝒦, h, hδ, hH, w906346, w286148, w512932⟩ := w812831 F C hU hC w320070
  have h0 : ∀ j, F.S.r ≤ j → F.σ j = 0 := fun j hj => F.w871329 j (F.r_eq ▸ hj)
  let d : ℕ → E.w.W.M.F := fun i => if i < F.S.r then w851296 E.w.W (F.X.δ i) else 0
  let e : ℕ → E.w.W.M.F := fun i => if i < F.S.r then w851296 E.w.W (F.X.H i) else 0
  have hd : ∀ i, d i ∈ 𝒦 := fun i => by
    by_cases hi : i < F.S.r
    · simp only [d, hi, ↓reduceIte]; exact hδ i hi
    · simp only [d, hi, ↓reduceIte]; exact h.zero
  have he : ∀ i, e i ∈ 𝒦 := fun i => by
    by_cases hi : i < F.S.r
    · simp only [e, hi, ↓reduceIte]; exact hH i hi
    · simp only [e, hi, ↓reduceIte]; exact h.zero
  have key := w032843.w152671 h hd he w906346 F.σ F.w208730 h0
  have eT : w321216 F = w381257 (Finset.range F.S.r) fun j => (F.σ j).toNNReal • (d j ⊞₂ e j) := by
    rw [w368836.w593050 h fun i _ => h.smul _ _ (h.box _ (hd i) _ (he i))]
    unfold w321216
    refine w368836.w660159 fun j _ => ?_
    simp only [d, e, j.isLt, ↓reduceIte]
    rw [w286148 j j.isLt]
  have eA : w883766 F C = (w381257 (Finset.range F.S.r) fun j => (F.σ 0 - F.σ j).toNNReal • e j) ⊞₂
      (F.σ 0).toNNReal • w851296 E.w.W C := by
    rw [w368836.w593050 h fun i _ => h.smul _ _ (he i)]
    unfold w883766
    congr 1
    refine w368836.w660159 fun j _ => ?_
    simp only [e, j.isLt, ↓reduceIte]
  rw [eT, eA, key]
  refine w368836.w660159 fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  rw [w512932 j hj']
  congr 2
  · exact w368836.w660159 fun i hi => by
      simp only [d, lt_of_le_of_lt (Nat.le_of_lt_succ (Finset.mem_range.1 hi)) hj', ↓reduceIte]
  · congr 1
    exact w368836.w660159 fun i hi => by simp only [e, Finset.mem_range.1 hi, ↓reduceIte]

theorem w790004 (F : E.w168529) :
    ∃ 𝒦 : Set E.w.W.M.F, w062227 𝒦 ∧ (∀ j < F.S.r, w851296 E.w.W (E.v163401 (j + 1) F.X.w110366) ∈ 𝒦) ∧
      w851296 E.w.W F.X.V ∈ 𝒦 ∧ w851296 E.w.W F.X.A ∈ 𝒦 ∧
      ∀ j < F.S.r, w851296 E.w.W (w357137 F j) = w851296 E.w.W (E.v163401 (j + 1) F.X.w110366) ⊞₂ (w851296 E.w.W F.X.V ⊞₂ w851296 E.w.W F.X.A) := by
  obtain ⟨𝒦, h, hr, w573381, ha⟩ := w046107.w598176 F
  refine ⟨𝒦, h, fun j hj => ?_, w573381, ha, fun j _ => w545372.w082406 F j⟩
  rw [w545372.w157640]
  exact hr j hj

theorem w781180 (F : E.w168529) :
    w125063 F = w381257 (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • w851296 E.w.W (w357137 F j) := by
  obtain ⟨𝒦, h, hg, w573381, ha, hsplit⟩ := w790004 F
  have h0 : ∀ j, F.S.r ≤ j → F.σ j = 0 := fun j hj => F.w871329 j (F.r_eq ▸ hj)
  have hva : w851296 E.w.W F.X.V ⊞₂ w851296 E.w.W F.X.A ∈ 𝒦 := h.box _ w573381 _ ha
  have hG : (w381257 (Finset.range F.S.r) fun j => (F.σ j - F.σ (j + 1)).toNNReal • w851296 E.w.W (E.v163401 (j + 1) F.X.w110366))
      ∈ 𝒦 := w032843.w298875 h fun j hj => h.smul _ _ (hg j (Finset.mem_range.1 hj))
  rw [w368836.w660159 (v := fun j => (F.σ j - F.σ (j + 1)).toNNReal • w851296 E.w.W (E.v163401 (j + 1) F.X.w110366) ⊞₂
      (F.σ j - F.σ (j + 1)).toNNReal • (w851296 E.w.W F.X.V ⊞₂ w851296 E.w.W F.X.A)) fun j hj => by
        rw [hsplit j (Finset.mem_range.1 hj), w658576],
    w368836.w761187 h (fun j hj => h.smul _ _ (hg j (Finset.mem_range.1 hj))) (fun j _ => h.smul _ _ hva),
    w032843.w668390 h hva, Finset.range_eq_Ico, w032843.w953085 F.σ F.w208730 h0 (Nat.zero_le _),
    ← Finset.range_eq_Ico]
  unfold w125063 w168529.w391006 w541013.v911147
  rw [← F.r_eq, w658576]
  exact h.v084743 hG (h.smul _ _ w573381) (h.smul _ _ ha)

end w920300.w541013.w928397.w721761

end
