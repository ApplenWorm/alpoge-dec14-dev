import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.B.w226393
open Set

theorem v454483 {α : Type} {w873598 : ℕ → α → Prop} {C : ℕ → ℕ} {O T : α → Set α} {P : α → Prop} {r : α → ℕ} {a : ℕ} (le : ∀ x, x ≤ C x)
    (w097175 : ∀ {b b' Y}, b ≤ b' → w873598 b Y → w873598 b' Y) (w312980 : ∀ b Z, w873598 b Z → (O Z).Finite ∧ (O Z).ncard ≤ C b ∧ ∀ W ∈ O Z, w873598 (C b) W)
    (st : ∀ b Y, a ≤ b → P Y → w873598 b Y → T Y ⊆ O Y ∨ ∃ Z, w873598 b Z ∧ (∀ W ∈ O Z, P W ∧ r W < r Y) ∧ T Y ⊆ ⋃ W ∈ O Z, T W) (d : ℕ) :
    ∀ b Y, a ≤ b → P Y → w873598 b Y → r Y < d → (T Y).Finite ∧ (T Y).ncard ≤ C^[d] b ^ d ∧ ∀ W ∈ T Y, w873598 (C^[d] b) W := by
  induction d with
  | zero => exact fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
  | succ d ih =>
    intro b Y l p c h
    have k : C b ≤ C^[d + 1] b := Function.id_le_iterate_of_id_le le d (C b)
    rcases st b Y l p c with s | ⟨Z, z, u, s⟩
    · obtain ⟨f1, f2, w207706⟩ := w312980 b Y c
      exact ⟨f1.subset s, (ncard_le_ncard s f1).trans (f2.trans (k.trans (Nat.le_self_pow d.succ_ne_zero _))), fun W m => w097175 k (w207706 W (s m))⟩
    obtain ⟨f1, f2, w207706⟩ := w312980 b Z z
    have i := fun W m => ih _ W (l.trans (le b)) (u W m).1 (w207706 W m) ((u W m).2.trans_le (Nat.le_of_lt_succ h))
    have f := f1.biUnion fun W m => (i W m).1
    refine ⟨f.subset s, (ncard_le_ncard s f).trans ?_, fun W m => let ⟨V, v, n⟩ := mem_iUnion₂.1 (s m); (i V v).2.2 W n⟩
    lift O Z to Finset α using f1 with t
    rw [ncard_coe_finset] at f2
    rw [pow_succ']
    exact (Finset.set_ncard_biUnion_le t T).trans ((Finset.sum_le_card_nsmul _ _ _ fun W m => (i W m).2.1).trans
      (Nat.mul_le_mul_right _ (f2.trans k)))

section
variable {A : Type} (w056596 w467740 : Set A → Prop)
def w734571 (W : Set A) : Prop := w056596 W ∧ W.Nonempty ∧ ∀ Y Z, w056596 Y → w056596 Z → W ⊆ Y ∪ Z → W ⊆ Y ∨ W ⊆ Z
def w614456 (W : Set A) : ℕ := sSup {n | ∃ c : Fin (n + 1) → Set A, StrictMono c ∧ ∀ i, w734571 w056596 (c i) ∧ c i ⊆ W}
def w685942 (W : Set A) : ℤ := (sInf {n | ∃ S, w467740 S ∧ W ⊆ S ∧ w614456 w056596 S = n} : ℕ) - (w614456 w056596 W : ℤ)
def v522024 (V W : Set A) : Prop := w734571 w056596 W ∧ W ⊆ V ∧ ∀ W', w734571 w056596 W' → W ⊂ W' → W' ⊆ V → w685942 w056596 w467740 W < w685942 w056596 w467740 W'
end
def v024928 {A B : Type} (X : Set A) (τ : A → B) (Z : Set B) : Set A := {x ∈ X | τ x ∈ Z}

theorem v939934 {A B : Type} {X : Set A} {τ : A → B} {w056596 w467740 : Set A → Prop} {w389703 w009807 : Set B → Prop} {S : Set B}
    (w807418 : ∀ Z, w389703 Z → w056596 (v024928 X τ Z)) (up : ∀ Y, w056596 Y → ∃ Z, w389703 Z ∧ Z ⊆ S ∧ v024928 X τ Z = Y)
    (h : ∀ Z Z', w389703 Z → w389703 Z' → Z ⊆ S → v024928 X τ Z ⊆ v024928 X τ Z' → Z ⊆ Z') (e0 : w389703 ∅) (un : ∀ Y Z, w389703 Y → w389703 Z → w389703 (Y ∪ Z))
    (sp : ∀ Y, w467740 Y ↔ ∃ T, w009807 T ∧ T ⊆ S ∧ Y = v024928 X τ T) (hS : w009807 S) (c0 : ∀ T, w009807 T → w389703 T)
    (s0 : ∀ W, w734571 w389703 W → ∃ T, IsLeast {T | w009807 T ∧ W ⊆ T} T) (w532452 : ∀ W W', W ⊆ W' → w614456 w389703 W ≤ w614456 w389703 W')
    {V : Set B} (v1 : w389703 V) (v2 : V ⊆ S) : {Y | v522024 w056596 w467740 (v024928 X τ V) Y} ⊆ v024928 X τ '' {W | v522024 w389703 w009807 V W} := by
  have w097175 : ∀ {Z Z'}, Z ⊆ Z' → v024928 X τ Z ⊆ v024928 X τ Z' := fun u x m => ⟨m.1, u m.2⟩
  have lt : ∀ {Z Z'}, w389703 Z → w389703 Z' → Z ⊆ S → Z' ⊆ S → (v024928 X τ Z ⊂ v024928 X τ Z' ↔ Z ⊂ Z') := fun a b c d =>
    and_congr ⟨h _ _ a b c, w097175⟩ (not_congr ⟨h _ _ b a d, w097175⟩)
  have s1 : ∀ W, w734571 w389703 W → W ⊆ S → w734571 w056596 (v024928 X τ W) := fun W w c =>
    ⟨w807418 W w.1, by_contra fun u => w.2.1.elim fun x hx => h W ∅ w.1 e0 c (fun y m => (u ⟨y, m⟩).elim) hx, fun Y Z y z u => by
      obtain ⟨Y, w223984, -, rfl⟩ := up Y y
      obtain ⟨Z, w617143, -, rfl⟩ := up Z z
      exact (w.2.2 Y Z w223984 w617143 (h W _ w.1 (un _ _ w223984 w617143) c fun x m => ⟨m.1, (u m).imp (·.2) (·.2)⟩)).imp w097175 w097175⟩
  have s2 : ∀ Y, w734571 w056596 Y → ∃ W, w734571 w389703 W ∧ W ⊆ S ∧ v024928 X τ W = Y := fun Y y => by
    obtain ⟨W, w, c, rfl⟩ := up Y y.1
    exact ⟨W, ⟨w, y.2.1.elim fun x m => ⟨_, m.2⟩, fun Y Z a b u => (y.2.2 _ _ (w807418 Y a) (w807418 Z b) fun x m =>
      (u m.2).imp (⟨m.1, ·⟩) (⟨m.1, ·⟩)).imp (h _ _ w a c) (h _ _ w b c)⟩, c, rfl⟩
  have w293545 : ∀ Z, w389703 Z → Z ⊆ S → w614456 w056596 (v024928 X τ Z) = w614456 w389703 Z := fun Z z c => congrArg sSup (Set.ext fun n =>
    ⟨fun ⟨k, w456038, w475049⟩ => by
      choose W w247127 w187560 w850106 using fun i => s2 _ (w475049 i).1
      exact ⟨W, fun i i' u => (lt (w247127 i).1 (w247127 i').1 (w187560 i) (w187560 i')).1 (by rw [w850106, w850106]; exact w456038 u),
        fun i => ⟨w247127 i, h _ _ (w247127 i).1 z (w187560 i) (by rw [w850106]; exact (w475049 i).2)⟩⟩,
    fun ⟨k, w456038, w475049⟩ => ⟨fun i => v024928 X τ (k i), fun i i' u => (lt (w475049 i).1.1 (w475049 i').1.1 ((w475049 i).2.trans c)
      ((w475049 i').2.trans c)).2 (w456038 u), fun i => ⟨s1 _ (w475049 i).1 ((w475049 i).2.trans c), w097175 (w475049 i).2⟩⟩⟩)
  have w309973 : ∀ W, w734571 w389703 W → W ⊆ S → w685942 w056596 w467740 (v024928 X τ W) = w685942 w389703 w009807 W := fun W w c => by
    obtain ⟨T, ⟨t1, t2⟩, w823203⟩ := s0 W w
    have w014643 : T ⊆ S := w823203 ⟨hS, c⟩
    have a : IsLeast {n | ∃ Y, w467740 Y ∧ v024928 X τ W ⊆ Y ∧ w614456 w056596 Y = n} (w614456 w389703 T) :=
      ⟨⟨_, (sp _).2 ⟨T, t1, w014643, rfl⟩, w097175 t2, w293545 T (c0 T t1) w014643⟩, by
        rintro _ ⟨Y, y, w991243, rfl⟩
        obtain ⟨T', u1, w780697, rfl⟩ := (sp Y).1 y
        rw [w293545 T' (c0 T' u1) w780697]
        exact w532452 _ _ (w823203 ⟨u1, h _ _ w.1 (c0 T' u1) c w991243⟩)⟩
    have b : IsLeast {n | ∃ T, w009807 T ∧ W ⊆ T ∧ w614456 w389703 T = n} (w614456 w389703 T) :=
      ⟨⟨T, t1, t2, rfl⟩, by rintro _ ⟨T', u1, w780697, rfl⟩; exact w532452 _ _ (w823203 ⟨u1, w780697⟩)⟩
    rw [w685942, w685942, a.csInf_eq, b.csInf_eq, w293545 W w.1 c]
  intro Y y
  obtain ⟨W, w, c, rfl⟩ := s2 Y y.1
  refine ⟨W, ⟨w, h _ _ w.1 v1 c y.2.1, fun W' w' u u' => ?_⟩, rfl⟩
  rw [← w309973 W w c, ← w309973 W' w' (u'.trans v2)]
  exact y.2.2 _ (s1 W' w' (u'.trans v2)) ((lt w.1 w'.1 c (u'.trans v2)).2 u) (w097175 u')

end w399838.B.w226393
