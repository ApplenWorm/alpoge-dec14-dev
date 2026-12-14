module

public import P.M91504

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w338991
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w372682 {D μ : Type} (q : Option μ → ℕ) (v : ∀ i, w778835 D (q i)) : ∀ i, w778835 D (q i)
  | none => v none
  | some k => v (some k) + fun j => (((v none j).val : ℕ) : ZMod (q (some k)))

def w405497 {D μ : Type} (q : Option μ → ℕ) (v : ∀ i, w778835 D (q i)) : ∀ i, w778835 D (q i)
  | none => v none
  | some k => v (some k) - fun j => (((v none j).val : ℕ) : ZMod (q (some k)))

def w005858 (D : Type) {μ : Type} (q : Option μ → ℕ) : (∀ i, w778835 D (q i)) ≃ (∀ i, w778835 D (q i)) where
  toFun := w372682 q
  invFun := w405497 q
  left_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => simp [w372682, w405497]
  right_inv v := by
    funext i
    cases i with
    | none => rfl
    | some k => simp [w372682, w405497]

def w547977 (E : w541013 L) {μ : Type} {q : Option μ → ℕ} (V : ∀ i, w131897 → w778835 E.w.D (q i)) :
    ∀ i, w131897 → w778835 E.w.D (q i)
  | none => V none
  | some k => E.w947723 (V (some k)) (V none)

theorem w163685 (E : w541013 L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    [∀ i, NeZero (q i)] {V : ∀ i, w131897 → w778835 E.w.D (q i)} (hV : E.w295295 V) : E.w295295 (w547977 E V) := by
  have h := w063112.w523873 hV (w005858 E.w.D q)
  have he : (fun o i => w547977 E V i o) = fun o => w005858 E.w.D q (fun i => V i o) := by
    funext o i
    cases i with
    | none => rfl
    | some k => rfl
  unfold w541013.w295295
  rw [he]
  exact h

theorem w662881 (E : w541013 L) (r : ℕ) {q : ℕ} (X : w131897 → w778835 E.w.D q) (o : w131897) (j : E.w.D) :
    E.v163401 r X o j = (((X o j).val : ℕ) : ZMod (E.P ^ r)) := by
  simp only [w541013.v163401, w909024, v690086.w178017.w623945]
  rw [w883580.Field.w136914, Module.Basis.repr_sum_self, Int.cast_natCast]

theorem w477734 (E : w541013 L) {μ : Type} {q : Option μ → ℕ} [∀ i, NeZero (q i)]
    (V : ∀ i, w131897 → w778835 E.w.D (q i)) (r : ℕ) (k : μ) (hq : E.P ^ r ∣ q (some k)) (o : w131897) :
    E.v163401 r (w547977 E V (some k)) o = E.v163401 r (V (some k)) o + E.v163401 r (V none) o := by
  funext j
  simp only [w662881, Pi.add_apply]
  have hc : ∀ a : ZMod (q (some k)), ((a.val : ℕ) : ZMod (E.P ^ r)) = ZMod.castHom hq (ZMod (E.P ^ r)) a := by
    intro a
    rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  rw [hc, hc, show w547977 E V (some k) o j = V (some k) o j + (((V none o j).val : ℕ) : ZMod (q (some k)))
    from rfl, map_add, map_natCast]

theorem w036032 (E : w541013 L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    (X : ∀ i, w131897 → w778835 E.w.D (q i)) (r : ℕ) (o : w131897) :
    E.w943211 (w818103 μ) r X none o = E.v163401 r (X none) o := by
  simp only [w541013.w943211, w541013.w818103]
  rw [Finset.sum_eq_single none]
  · simp
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem w089831 (E : w541013 L) {μ : Type} [Fintype μ] [DecidableEq μ] {q : Option μ → ℕ}
    (X : ∀ i, w131897 → w778835 E.w.D (q i)) (r : ℕ) (k : μ) (o : w131897) :
    E.w943211 (w818103 μ) r X (some k) o = E.v163401 r (X (some k)) o + E.v163401 r (X none) o := by
  simp only [w541013.w943211, w541013.w818103]
  rw [Fintype.sum_option]
  simp only [reduceCtorEq, false_or, ne_eq, not_false_eq_true, true_and, ite_true, one_smul, Option.some.injEq]
  rw [Finset.sum_eq_single k]
  · simp [add_comm]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

theorem w068157 {A B : w131897 → Prop} (h : ∀ o, A o → B o) : v780494 A ≤ v780494 B :=
  measureReal_mono (fun o ho => h o ho)

theorem w278166 (A B : w131897 → Prop) : v780494 (fun o => A o ∨ B o) ≤ v780494 A + v780494 B :=
  measureReal_union_le _ _

end w920300.w541013.w338991

end
