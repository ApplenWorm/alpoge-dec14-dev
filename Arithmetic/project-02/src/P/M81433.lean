import P.M74670

noncomputable section
namespace w439130.v240138.w327514
open w563048.V w563048.V.w094055 IntermediateField Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed k] [CharZero k] [w523590 k F]

theorem w826848 (hH : v240138.w970130) {x : F} (hx : Transcendental k x) : ∃ T : Finset k, ∀ a, a ∉ T →
    ∀ P : v921748 k F, P.1 (x - algebraMap k F a) < 1 → P.v121985 (x - algebraMap k F a) = 1 := by
  classical
  obtain ⟨T₀, hT⟩ := hH k F x hx
  refine ⟨insert 0 T₀, fun a ha => ?_⟩
  rw [Finset.mem_insert, not_or] at ha
  have x0 : x ≠ 0 := fun e => hx (e ▸ isAlgebraic_zero)
  have w550433 : Transcendental k (x - algebraMap k F a) := (w322848 (w628217.mk hx) a).tr
  have w253539 : x - algebraMap k F a ≠ 0 := fun e => w550433 (e ▸ isAlgebraic_zero)
  have fin : ∀ T : Finset k, {P : v921748 k F | 1 < P.1 x ∨ P.ev x ∈ T}.Finite := fun T =>
    ((v926655 x0).subset fun P h => ne_of_gt h).union (w178913 hx T.finite_toSet)
  have hZ' : ∀ P : v921748 k F, P.1 (x - algebraMap k F a) < 1 ↔ P.ev x = a := fun P => by
    refine ⟨P.w362701, fun e => ?_⟩
    have : P.1 x ≤ 1 := not_lt.1 fun c => ha.1 (e ▸ P.w694623 c)
    simpa [e] using P.w350113 this
  set Z := (w269440 k (x - algebraMap k F a))⁺.support
  have w512847 : ∀ P, P ∈ Z ↔ P.1 (x - algebraMap k F a) < 1 := fun P => by
    rw [Finsupp.mem_support_iff, posPart_def, Finsupp.sup_apply, w042603, Finsupp.zero_apply,
      ← P.v456744 w253539]
    omega
  set A₀ := (fin T₀).toFinset
  set A₁ := (fin (insert a T₀)).toFinset
  have hA : A₁ = A₀ ∪ Z := by
    ext P
    simp only [A₀, A₁, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union, w512847, hZ',
      Finset.mem_insert]
    tauto
  have hd : Disjoint A₀ Z := Finset.disjoint_left.2 fun P h h' => by
    simp only [A₀, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h
    rw [w512847, hZ'] at h'
    rcases h with h | h
    · exact ha.1 (h' ▸ P.w694623 h)
    · exact ha.2 (h' ▸ h)
  have e0 := (hT T₀ A₀ fun P => by simp [A₀]).2 le_rfl
  have e1 := (hT (insert a T₀) A₁ fun P => by simp [A₁]).2 (Finset.subset_insert _ _)
  have w519884 : (Z.card : ℤ) = finrank k⟮x⟯ F := by
    rw [hA, Finset.card_union_of_disjoint hd, Finset.card_insert_of_notMem ha.2] at e1
    push_cast at e1
    linarith
  have sZ : ∑ P ∈ Z, P.v121985 (x - algebraMap k F a) = finrank k⟮x⟯ F := by
    have m1 : x ∈ k⟮x - algebraMap k F a⟯ := by
      simpa using add_mem (mem_adjoin_simple_self k (x - algebraMap k F a)) (IntermediateField.algebraMap_mem _ a)
    have w066881 : x - algebraMap k F a ∈ k⟮x⟯ :=
      sub_mem (mem_adjoin_simple_self k x) (IntermediateField.algebraMap_mem _ a)
    rw [v179057 m1 w066881, ← w978816 w550433]
    change _ = ∑ P ∈ Z, _
    refine Finset.sum_congr rfl fun P hP => ?_
    rw [posPart_def, Finsupp.sup_apply, w042603, Finsupp.zero_apply]
    have := (P.v456744 w253539).2 ((w512847 P).1 hP)
    omega
  have h1 : ∑ P ∈ Z, (P.v121985 (x - algebraMap k F a) - 1) = 0 := by
    rw [Finset.sum_sub_distrib, sZ, Finset.sum_const, nsmul_eq_mul, mul_one, w519884, sub_self]
  intro P hP
  have := (Finset.sum_eq_zero_iff_of_nonneg fun Q hQ => by
    have := (Q.v456744 w253539).2 ((w512847 Q).1 hQ); omega).1 h1 P ((w512847 P).2 hP)
  omega

end w439130.v240138.w327514
