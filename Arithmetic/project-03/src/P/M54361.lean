module
public import P.M41523

@[expose] public section

noncomputable section

open w563048.V IntermediateField
open scoped WithZero

namespace w655421

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [w523590 k F]

omit [IsAlgClosed k] [w523590 k F] in
private theorem v060362 (x : F) : k⟮AdjoinSimple.gen k x⟯ = ⊤ :=
  lift_injective _ (by rw [lift_adjoin_simple, lift_top]; rfl)

open Classical in
private theorem w663826 {x : F} (hx : w903725 k x) :
    have := w610369 (k := k) hx
    ∃ e : Option k ≃ v921748 k k⟮x⟯, ∀ (c : k) (b : v921748 k k⟮x⟯),
      b.v121985 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
        (if e (some c) = b then 1 else 0) - (if e none = b then 1 else 0) := by
  have := w610369 (k := k) hx
  obtain ⟨e, -, he⟩ := w522970 (v060362 (k := k) x)
  refine ⟨e, fun c b => ?_⟩
  rw [← w042603, he c, Finsupp.sub_apply, Finsupp.single_apply, Finsupp.single_apply]

private theorem w298615 {x : F} (hx : w903725 k x) :
    have := w610369 (k := k) hx
    ∃ e : Option k ≃ v921748 k k⟮x⟯, ∀ (c : k) (b : v921748 k k⟮x⟯),
      (b.v121985 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) < 0 ↔ b = e none) ∧
      (0 < b.v121985 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ↔ b = e (some c)) ∧
      (b = e none → b.v121985 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = -1) ∧
      (b = e (some c) → b.v121985 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1) := by
  have := w610369 (k := k) hx
  obtain ⟨e, he⟩ := w663826 hx
  refine ⟨e, fun c b => ?_⟩
  have ne : e (some c) ≠ e none := fun h => by simpa using e.injective h
  rw [he c b]
  by_cases h1 : e none = b
  · subst h1
    simp [ne]
  · by_cases h2 : e (some c) = b
    · subst h2
      simp [ne.symm]
    · simp [h1, h2, Ne.symm h1, Ne.symm h2]

variable {x : F} (hx : w903725 k x)
include hx

theorem w153759 :
    have := w610369 (k := k) hx
    ∃! b : v921748 k k⟮x⟯, b.v121985 (AdjoinSimple.gen k x) < 0 ∧ b.v121985 (AdjoinSimple.gen k x) = -1 := by
  have := w610369 (k := k) hx
  obtain ⟨e, he⟩ := w298615 hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  refine ⟨e none, ⟨(h _).1.2 rfl, (h _).2.2.1 rfl⟩, fun b hb => (h b).1.1 hb.1⟩

theorem w814036 (Q : v921748 k F) :
    have := w610369 (k := k) hx
    haveI : Nonempty (v921748 k k⟮x⟯) := inferInstance
    ∀ b : v921748 k k⟮x⟯, b.v121985 (AdjoinSimple.gen k x) < 0 →
      ((w334683 x).v163401 Q = b ↔ Q.v121985 x < 0) := by
  intro _ b hb
  obtain ⟨e, he⟩ := w298615 hx
  have h := he 0
  simp only [map_zero, sub_zero] at h
  have hm := (w334683 x).w732177 Q (AdjoinSimple.gen k x)
  have hp := (w334683 x).w126749 Q
  change Q.v121985 x = _ at hm
  rw [(h b).1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.1 rfl]
    omega
  · intro hQ
    refine (h _).1.1 ?_
    rw [hm] at hQ
    nlinarith

theorem w254464 (c : k) :
    have := w610369 (k := k) hx
    ∃! b : v921748 k k⟮x⟯, 0 < b.v121985 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) ∧
      b.v121985 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) = 1 := by
  have := w610369 (k := k) hx
  obtain ⟨e, he⟩ := w298615 hx
  have h := he c
  refine ⟨e (some c), ⟨(h _).2.1.2 rfl, (h _).2.2.2 rfl⟩, fun b hb => (h b).2.1.1 hb.1⟩

theorem w412602 (c : k) (Q : v921748 k F) :
    have := w610369 (k := k) hx
    haveI : Nonempty (v921748 k k⟮x⟯) := inferInstance
    ∀ b : v921748 k k⟮x⟯, 0 < b.v121985 (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) →
      ((w334683 x).v163401 Q = b ↔ 0 < Q.v121985 (x - algebraMap k F c)) := by
  intro _ b hb
  obtain ⟨e, he⟩ := w298615 hx
  have h := he c
  have hm := (w334683 x).w732177 Q (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c)
  have hp := (w334683 x).w126749 Q
  have hφ : (w334683 x).φ (AdjoinSimple.gen k x - algebraMap k k⟮x⟯ c) =
      x - algebraMap k F c := by
    rw [map_sub]
    rfl
  rw [hφ] at hm
  rw [(h b).2.1.1 hb]
  constructor
  · intro hQ
    rw [hm, hQ, (h _).2.2.2 rfl]
    omega
  · intro hQ
    refine (h _).2.1.1 ?_
    rw [hm] at hQ
    nlinarith

end w655421
