module

public import P.M26108

import P.M97326

@[expose] public section

noncomputable section

namespace w357961.w080701.w046331

open v767560

variable {X : Type} [MulAction w328301 X]

def w673174 (X : Type) [MulAction w328301 X] (Q : w328301 → Finset v642603 → Prop) (J : Finset v642603) : Set X :=
  {y | ∀ (g : w328301) (I' : Finset v642603), Q g I' → Renaming g.1 I' → Disjoint I' J → g • y = y}

theorem w537927 (Q : w328301 → Finset v642603 → Prop) : Monotone (w673174 X Q) :=
  fun _ _ hle _ hy g I' hq hg hoff => hy g I' hq hg (Finset.disjoint_of_subset_right hle hoff)

def w444861 (Q : w328301 → Finset v642603 → Prop) (A : Finset v642603) : Prop :=
  ∀ (σ g : w328301) (S I' I'' : Finset v642603), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem w805928 {σ g : w328301} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  rw [smul_smul, show g * σ = σ * (σ⁻¹ * g * σ) by group, mul_smul, h]

theorem w819852 {Q : w328301 → Finset v642603 → Prop} {A J J' : Finset v642603} (hQ : w444861 Q A)
    {σ : w328301} (hσ : w617952 σ J J') (hA : Disjoint A (J ∪ J')) {y : X} (hy : y ∈ w673174 X Q J) :
    σ • y ∈ w673174 X Q J' := by
  intro g I' hq hg hoff
  obtain ⟨I'', w948653, w513829, hAI⟩ := w497811 hσ hg
  exact w805928 (hy _ I''
    (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hB => hAI B (hA.mono_left hB)) hq) w948653 (w513829 hoff))

variable [MetricSpace X] [v767560 X] [IsIsometricSMul w328301 X]

theorem w812054 {o : X} (ho : ∀ g : w328301, g • o = o) (Q : w328301 → Finset v642603 → Prop)
    (J : Finset v642603) : w248633 (w673174 X Q J) := by
  have w181343 : w673174 X Q J = ⋂ (g) (I') (_ : Q g I' ∧ Renaming g.1 I' ∧ Disjoint I' J),
      {y : X | g • y = y} := by
    ext; simp [w673174]
  rw [w181343]
  exact ⟨isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_eq (isometry_smul X g).continuous continuous_id,
    w258758.v189769 fun g => w258758.v189769 fun _ => w258758.v189769 fun _ =>
      w894486 (isometry_smul X g) isometry_id, ⟨o, by simp [ho]⟩⟩

theorem w458144 {o : X} (ho : ∀ g : w328301, g • o = o) {Q : w328301 → Finset v642603 → Prop}
    {A : Finset v642603} (hQ : w444861 Q A) {u : X}
    (hu : ∀ (g : w328301) (I' : Finset v642603), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset v642603} (w513829 : Disjoint J A) : proj (w673174 X Q J) u = proj (w673174 X Q ∅) u := by
  have cc := w812054 ho Q
  set D : Set X := ⋃ K : Finset v642603, w673174 X Q (K \ A)
  have hD := (w240175 (fun K => cc (K \ A))
    (fun _ _ h => w537927 Q (Finset.sdiff_subset_sdiff h le_rfl)) u).1
  have hsub : ∀ K, Disjoint K A → w673174 X Q K ⊆ D := fun K hK y hy =>
    Set.mem_iUnion.2 ⟨K, by rwa [Finset.sdiff_eq_self_of_disjoint hK]⟩
  have w660186 : proj (closure D) u ∈ w673174 X Q ∅ := by
    intro g I' hq hg _
    refine w460071 hD (isClosed_eq (isometry_smul X g).continuous continuous_id) u ?_
    rintro y ⟨_, ⟨K, rfl⟩, hy⟩
    obtain ⟨σ, K', hK', hσ⟩ := w070184 (K \ A) (A ∪ I')
    simp only [Finset.disjoint_union_right] at hK'
    have hA : Disjoint A (K \ A ∪ K') :=
      Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, hK'.2.1.symm⟩
    have hmem := w819852 hQ hσ hA hy
    refine ⟨σ • y, hsub K' hK'.2.1 hmem, hmem g I' hq hg hK'.2.2.symm, ?_⟩
    conv_lhs => rw [← hu σ _ hσ.renaming.1 hA, dist_smul]
  have key : ∀ K, Disjoint K A → proj (w673174 X Q K) u = proj (closure D) u := fun K hK =>
    w260704 (cc K) hD ((hsub K hK).trans subset_closure)
      (w537927 Q (Finset.empty_subset K) w660186)
  rw [key J w513829, key ∅ (Finset.disjoint_empty_left A)]

end w357961.w080701.w046331
