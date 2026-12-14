import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w328135

theorem v254817 {k K : Type} [Field k] [Field K] [Algebra k K] (h : v510282 k K)
    (P : ValuationSubring K) (hP : P ∈ w683356 k K) : P ≠ ⊤ := by
  obtain ⟨t, ht, -⟩ := h
  rintro rfl
  obtain ⟨c, hc⟩ := hP.2 t (ValuationSubring.mem_top t)
  have h0 : t - algebraMap k K c = 0 := by
    by_contra w713276
    have hu : IsUnit
        (⟨t - algebraMap k K c, ValuationSubring.mem_top _⟩ : (⊤ : ValuationSubring K)) :=
      isUnit_iff_exists_inv.2 ⟨⟨(t - algebraMap k K c)⁻¹, ValuationSubring.mem_top _⟩,
        Subtype.ext (mul_inv_cancel₀ w713276)⟩
    have h1 := ((⊤ : ValuationSubring K).valuation_eq_one_iff _).1 hu
    exact (ne_of_lt hc) h1
  rw [sub_eq_zero] at h0
  exact ht (h0 ▸ isAlgebraic_algebraMap c)

theorem v561332 {K : Type} [Field K] (P Q : ValuationSubring K) (hQ : Q ≠ ⊤)
    (hP : P ≠ ⊤ → IsCoatom P) (hle : P ≤ Q) : P = Q := by
  by_cases htop : P = ⊤
  · rw [htop] at hle
    exact absurd (top_le_iff.1 hle) hQ
  · by_contra w713276
    exact hQ ((hP htop).2 Q (lt_of_le_of_ne hle w713276))

end w328135

theorem w492989 : w502891 := by
  intro hPl w572634 w123472 w646408 w890316 F _ _ C
  obtain ⟨e, he⟩ := w890316 F C
  obtain ⟨w498694, e', w681963⟩ := w646408 F C
  obtain ⟨-, -, -, hW⟩ := hPl F C.field w498694
  have w713276 : ∀ x : C.v294081, (e x).1 ≠ ⊤ := fun x => w328135.v254817 w498694 _ (e x).2
  have w225198 : ∀ (x : C.v294081) (f : C.field), f ∈ (e x).1 ↔ f ∈ w461946 x.v903378 := by
    intro x f
    rw [← he x, ValuationSubring.mem_toSubring]
  refine ⟨fun x => ?_, fun j hj => ?_, fun x => ?_⟩
  · obtain ⟨j, hj1, hj2⟩ := (w572634 F C.field).1 (e x).1 (e x).2 ((hW _ (e x).2.1).1 (w713276 x)).1
    exact ⟨j, hj1, fun f => (hj2 f).trans (w225198 x f)⟩
  · obtain ⟨P, hP, hj2⟩ := (w572634 F C.field).2 j
    refine ⟨e.symm ⟨P, hP⟩, hj, fun f => (hj2 f).trans ?_⟩
    have := w225198 (e.symm ⟨P, hP⟩) f
    rwa [Equiv.apply_symm_apply] at this
  · set y := x.v903378 with w198322
    have hy : (e' y).1 = (e x).1 :=
      ValuationSubring.toSubring_injective ((w681963 y).1.trans (he x).symm)
    obtain ⟨hclosed, hgen⟩ := (w681963 y).2 (hy ▸ w713276 x)
    let U : C.X.Opens := ⟨{y}ᶜ, hclosed.isOpen_compl⟩
    refine ⟨U, rfl, fun j hj => ?_⟩
    have hgU : genericPoint C.X ∈ U := by
      show genericPoint C.X ∈ ({y}ᶜ : Set C.X)
      exact fun h => hgen (Set.mem_singleton_iff.1 h).symm
    obtain ⟨hconst, w114966, -⟩ := w123472 F C.X C.hom U hgU
    have w937357 : ∀ P : ValuationSubring C.field, (∀ a, algebraMap F C.field a ∈ P) →
        ((∃ w ∈ P, (j w).order < 0) ↔ P ≠ (e x).1) := by
      intro P hP
      constructor
      · rintro ⟨w, hw, hlt⟩ rfl
        exact absurd ((hj.2 w).2 ((w225198 x w).1 hw)) (not_le.2 hlt)
      · intro hPx
        by_contra hno
        simp only [not_exists, not_and, not_lt] at hno
        refine hPx (w328135.v561332 P _ (w713276 x) (fun h => ((hW P hP).1 h).2) ?_)
        intro w hw
        exact (w225198 x w).2 ((hj.2 w).1 (hno w hw))
    have hcoe : ∀ f, f ∈ v124024 U ↔ ∀ P : ValuationSubring C.field,
        (∀ a, algebraMap F C.field a ∈ P) → (∃ w ∈ P, (j w).order < 0) → f ∈ P := by
      intro f
      rw [w114966]
      constructor
      · intro hf P hP w683248
        have hz : e'.symm ⟨P, hP⟩ ∈ U := by
          show e'.symm ⟨P, hP⟩ ∈ ({y}ᶜ : Set C.X)
          intro h
          rw [Set.mem_singleton_iff] at h
          apply (w937357 P hP).1 w683248
          have := congrArg (fun z => (e' z).1) h
          simpa [hy] using this
        have := hf _ hz
        rw [← (w681963 (e'.symm ⟨P, hP⟩)).1, Equiv.apply_symm_apply] at this
        exact (ValuationSubring.mem_toSubring _ _).1 this
      · intro hf z hz
        rw [← (w681963 z).1, ValuationSubring.mem_toSubring]
        refine hf _ (e' z).2 ((w937357 _ (e' z).2).2 ?_)
        intro h
        apply hz
        show z ∈ ({y} : Set C.X)
        rw [Set.mem_singleton_iff]
        exact e'.injective (Subtype.ext (h.trans hy.symm))
    let T : Subalgebra F C.field :=
      { carrier := v124024 U
        mul_mem' := fun {a b} ha hb =>
          (w114966 _).2 fun z hz => mul_mem ((w114966 a).1 ha z hz) ((w114966 b).1 hb z hz)
        one_mem' := (w114966 _).2 fun z _ => one_mem _
        add_mem' := fun {a b} ha hb =>
          (w114966 _).2 fun z hz => add_mem ((w114966 a).1 ha z hz) ((w114966 b).1 hb z hz)
        zero_mem' := (w114966 _).2 fun z _ => zero_mem _
        algebraMap_mem' := fun r => hconst r }
    have w181343 : {f | ∀ P : ValuationSubring C.field, (∀ a, algebraMap F C.field a ∈ P) →
        (∃ y ∈ P, (j y).order < 0) → f ∈ P} = (T : Set C.field) :=
      Set.ext fun f => (hcoe f).symm
    unfold w801563
    rw [w181343, Algebra.adjoin_image, Algebra.adjoin_eq, Subalgebra.coe_map]
    rfl

end w439130.w285463
