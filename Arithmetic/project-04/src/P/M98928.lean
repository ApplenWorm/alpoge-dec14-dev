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
  fun _ _ w513829 _ hy g I' hQ hg hd => hy g I' hQ hg (hd.mono_right w513829)

def w444861 (Q : w328301 → Finset v642603 → Prop) (A : Finset v642603) : Prop :=
  ∀ (σ g : w328301) (S I' I'' : Finset v642603), Renaming σ.1 S → Disjoint A S →
    (∀ B ⊆ A, Disjoint B I' → Disjoint B I'') → Q g I' → Q (σ⁻¹ * g * σ) I''

theorem w805928 {σ g : w328301} {y : X} (h : (σ⁻¹ * g * σ) • y = y) : g • σ • y = σ • y := by
  rw [← mul_smul, ← mul_inv_cancel_left σ (g * σ), mul_smul, ← mul_assoc, h]

theorem w819852 {Q : w328301 → Finset v642603 → Prop} {A J J' : Finset v642603} (hQ : w444861 Q A) {σ : w328301}
    (hσ : w617952 σ J J') (hA : Disjoint A (J ∪ J')) {y : X} (hy : y ∈ w673174 X Q J) : σ • y ∈ w673174 X Q J' := by
  intro g I' q hg hd
  obtain ⟨I'', hg', w513829, hB⟩ := w497811 hσ hg
  exact w805928 (hy _ I'' (hQ σ g _ I' I'' hσ.renaming.1 hA (fun B hBA => hB B (hA.mono_left hBA)) q)
    hg' (w513829 hd))

variable [MetricSpace X] [v767560 X] [IsIsometricSMul w328301 X]

theorem w812054 {o : X} (ho : ∀ g : w328301, g • o = o) (Q : w328301 → Finset v642603 → Prop) (J : Finset v642603) :
    w248633 (w673174 X Q J) := by
  refine ⟨?_, fun x hx y hy t ht g I' q hg hd => ?_, o, fun g _ _ _ _ => ho g⟩
  · simp only [w673174, Set.ofPred_forall]
    refine isClosed_iInter fun g => isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_eq (isometry_smul X g).continuous continuous_id
  · rw [w773943 g x y ht, hx g I' q hg hd, hy g I' q hg hd]

theorem w458144 {o : X} (ho : ∀ g : w328301, g • o = o) {Q : w328301 → Finset v642603 → Prop} {A : Finset v642603}
    (hQ : w444861 Q A) {u : X}
    (hu : ∀ (g : w328301) (I' : Finset v642603), Renaming g.1 I' → Disjoint A I' → g • u = u)
    {J : Finset v642603} (w513829 : Disjoint J A) : proj (w673174 X Q J) u = proj (w673174 X Q ∅) u := by
  have cc := w812054 ho Q
  let D : Set X := ⋃ J : Finset v642603, w673174 X Q (J \ A)
  have hD : w248633 (closure D) :=
    (w240175 (fun J => cc (J \ A))
      (fun _ _ h => w537927 Q (Finset.sdiff_subset_sdiff h le_rfl)) u).1
  have sub : ∀ J, Disjoint J A → w673174 X Q J ⊆ D := fun J w513829 =>
    Set.subset_iUnion_of_subset J (by rw [Finset.sdiff_eq_self_of_disjoint w513829])
  have fixed : proj (closure D) u ∈ w673174 X Q ∅ := fun g I' q hg _ => by
    refine w460071 (L := {y | g • y = y}) hD
      (isClosed_eq (isometry_smul X g).continuous continuous_id) u fun y hy => ?_
    obtain ⟨J, hy⟩ := Set.mem_iUnion.1 hy
    obtain ⟨σ, J', w215328, hσ⟩ := w070184 (J \ A) (A ∪ I')
    simp only [Finset.disjoint_union_right] at w215328
    have hA : Disjoint A (J \ A ∪ J') := Finset.disjoint_union_right.2 ⟨Finset.disjoint_sdiff, w215328.2.1.symm⟩
    have mem := w819852 hQ hσ hA hy
    refine ⟨σ • y, sub J' w215328.2.1 mem, mem g I' q hg w215328.2.2.symm, le_of_eq ?_⟩
    rw [← dist_smul σ u y, hu σ _ hσ.renaming.1 hA]
  have w118672 : ∀ J, Disjoint J A → proj (w673174 X Q J) u = proj (closure D) u := fun J w513829 =>
    w260704 (cc J) hD ((sub J w513829).trans subset_closure) (w537927 Q (Finset.empty_subset J) fixed)
  rw [w118672 J w513829, w118672 ∅ (Finset.disjoint_empty_left A)]

end w357961.w080701.w046331
