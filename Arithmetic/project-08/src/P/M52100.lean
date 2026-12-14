module

public import P.M91773
public import P.M64478

@[expose] public section

open Filter Topology
open scoped ENNReal w357961.w286801
noncomputable section
namespace w357961.w774696
open v556251 w801853

variable {T : v556251} {A : Type} {ι κ : Type} [Fintype ι] [Fintype κ] {U V : A → T.Sub Unit}
  {S S' X X' : T.Sub ι} {B B' : T.Sub κ}

theorem w919793 (φ : ℝ) (hS : S ∈ T.C ι) : T.w247121 φ S ∈ T.L ι := T.w830435 φ S hS

theorem w308557 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.w247121 φ (T.w247121 φ' S) = T.w247121 φ S := by
  rw [w247121, w247121, w247121, sup_assoc, sup_eq_right.2 (w884251 h w909028)]

theorem w273007 (φ : ℝ) (S X : T.Sub ι) : T.w247121 φ (S ⊔ X) = T.w247121 φ S ⊔ T.w247121 φ X := sup_sup_distrib_right _ _ _

theorem w351920 (φ : ℝ) (t : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.w247121 φ (S.map t) = (T.w247121 φ S).map t ⊔ T.w857491 φ (T.o.pow κ) := by
  have le : (T.w857491 φ (T.o.pow ι)).map t ≤ T.w857491 φ (T.o.pow κ) := by
    rw [← w956639 φ t w909028]
    exact (w369498 φ (T.w944867 t _ w909028) w909028).2 (v747052.Sub.w458927 t _)
  rw [w247121, w247121, v747052.Sub.v732127, sup_assoc, sup_eq_right.2 le]

theorem w323868 (φ : ℝ) (S : T.Sub ι) (B : T.Sub κ) : T.w247121 φ (S.w530411 B) = (T.w247121 φ S).w530411 (T.w247121 φ B) := by
  rw [w247121, w247121, w247121, v747052.Sub.w264073, v747052.Sub.w016701, w309448 φ w909028 w909028]

theorem w190981 (φ t : ℝ) (hS : S ∈ T.C ι) : T.w247121 φ (T.w857491 t S) = T.w857491 t (T.w247121 (φ - t) S) := T.w774946 t φ S hS

theorem w067413 (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → w801853 ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
  T.closed _ S (fun n => T.tow738040.v132512 hU (e n)) (w286801.w373976.1 h)

theorem w202901 (gen : T.tow738040.v893965 U) (hS : S ∈ T.L ι) : S ∈ v510590 (M := T.tow961244) U ι := by
  choose e he using fun n : ℕ => gen.2 ι S hS (n : ℝ≥0∞)⁻¹ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  refine w968363.2 ⟨e, w286801.w373976.2 ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => (add_comm _ _).trans_le (he n).le

theorem w676556 (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) (e : w801853 ℤ A ι) :
    (e.eval fun a => T.w857491 t (U a)) = T.w857491 t (e.eval U) := by
  have mem : ∀ {ι : Type} [Fintype ι] (e : w801853 ℤ A ι), e.eval U ∈ T.C ι := fun e =>
    T.w455080 _ (T.tow738040.v132512 hU e)
  induction e with
  | gen a => rfl
  | w530411 e e' ih ih' => rw [eval, eval, ih, ih', w309448 t (mem e) (mem e')]
  | map p _ e ih => rw [eval, eval, ih, w956639 t p (mem e)]
  | w636857 p e e' ih ih' => rw [eval, eval, ih, ih', w333525 t p (mem e) (mem e')]

theorem w538330 (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → w801853 ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.w857491 t (U a)) atTop (𝓝 (T.w857491 t S)) := by
  have hS := T.w455080 _ (w067413 hU h)
  refine w286801.w373976.2 ((w286801.w373976.1 h).congr fun n => ?_)
  have he := T.w455080 _ (T.tow738040.v132512 hU (e n))
  rw [w676556 hU, w530617 t he hS, w530617 t hS he]

variable (U V) in
structure v818345 : Prop where
  gen : T.tow738040.v893965 U
  mem : ∀ a, V a ∈ T.L Unit
  isom : w290682 (M := T.tow961244) U V
  base : ∃ a, U a = T.o ∧ V a = T.o
  shift : ∀ t a, ∃ a', U a' = T.w857491 t (U a) ∧ V a' = T.w857491 t (V a)

namespace v818345
variable (c : v818345 U V)
include c

theorem w751790 (hS : S ∈ T.L ι) : ∃ S' ∈ T.L ι, (S, S') ∈ v076777 (M := T.tow961244) U V ι := by
  obtain ⟨S', h⟩ := c.isom.w751790 (w202901 c.gen hS)
  obtain ⟨e, -, he⟩ := v779880.1 h
  exact ⟨S', w067413 c.mem he, h⟩

theorem w051844 : (T.o.pow ι, T.o.pow ι) ∈ v076777 (M := T.tow961244) U V ι := by
  obtain ⟨a, h, h'⟩ := c.base
  simpa only [h, h'] using w862505 (M := T.tow961244) (ι := ι) (U := U) (V := V) a

theorem w379408 (t : ℝ) (h : (S, S') ∈ v076777 (M := T.tow961244) U V ι) :
    (T.w857491 t S, T.w857491 t S') ∈ v076777 (M := T.tow961244) U V ι := by
  choose σ hU hV using c.shift t
  obtain ⟨e, h₁, h₂⟩ := v779880.1 h
  refine v779880.2 ⟨fun n => (e n).w191653 σ, ?_, ?_⟩
  · simpa only [w603351, Function.comp_def, hU] using w538330 c.gen.1 t h₁
  · simpa only [w603351, Function.comp_def, hV] using w538330 c.mem t h₂

theorem w833134 (φ : ℝ) (h : (S, S') ∈ v076777 (M := T.tow961244) U V ι) :
    (T.w247121 φ S, T.w247121 φ S') ∈ v076777 (M := T.tow961244) U V ι := w696844 h (c.w379408 φ c.w051844)
end v818345

variable (U V) in
structure w003027 (S S' : T.Sub ι) : Prop where
  left : S ∈ T.C ι
  right : S' ∈ T.C ι
  w247121 : ∀ φ, (T.w247121 φ S, T.w247121 φ S') ∈ v076777 (M := T.tow961244) U V ι

namespace w003027

theorem v419109 (gen : T.tow738040.v893965 U) (hS : S ∈ T.C ι) : w003027 U U S S :=
  ⟨hS, hS, fun φ => w202901 gen (w919793 φ hS)⟩

theorem v479243 (h : w003027 U V S S') (h' : w003027 U V X X') : w003027 U V (S ⊔ X) (S' ⊔ X') :=
  ⟨(T.C ι).sup_mem h.left h'.left, (T.C ι).sup_mem h.right h'.right, fun φ => by
    rw [w273007, w273007]
    exact w696844 (h.w247121 φ) (h'.w247121 φ)⟩

theorem w530411 (h : w003027 U V S S') (h' : w003027 U V B B') : w003027 U V (S.w530411 B) (S'.w530411 B') :=
  ⟨T.w576429 _ h.left _ h'.left, T.w576429 _ h.right _ h'.right, fun φ => by
    rw [w323868, w323868]
    exact w548698 (h.w247121 φ) (h'.w247121 φ)⟩
end w003027

namespace v818345
variable (c : v818345 U V)
include c

theorem w640472 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι) (h : (S, S') ∈ v076777 (M := T.tow961244) U V ι) :
    w003027 U V S S' := ⟨hS, hS', fun φ => c.w833134 φ h⟩

theorem w597345 (a : A) : w003027 U V (U a) (V a) :=
  c.w640472 (T.w455080 _ (c.gen.1 a)) (T.w455080 _ (c.mem a)) (w209517 (.gen a))

theorem w239380 : w003027 U V (T.o.pow ι) (T.o.pow ι) := c.w640472 w909028 w909028 c.w051844

theorem w867076 (hS : S ∈ T.C ι) : ∃ S', w003027 U V S S' := by
  choose W mem hW using fun n : ℕ => c.w751790 (w919793 n hS)
  obtain ⟨S', hS', e⟩ := T.limit W mem fun n => by
    have h := c.w833134 n (hW (n + 1))
    rw [w308557 (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.v633342 (hW n) h
  refine ⟨S', hS, hS', fun φ => ?_⟩
  have h := c.w833134 φ (hW ⌈φ⌉₊)
  rwa [← e, ← w247121, w308557 (Nat.le_ceil φ), w308557 (Nat.le_ceil φ)] at h

theorem v557380 (h : w003027 U V S S') (h' : w003027 U V X X') : T.rel S' X' = T.rel S X :=
  tendsto_nhds_unique (w886828 h.right h'.right)
    ((w886828 h.left h'.left).congr fun φ => (c.isom.v557380 (h.w247121 φ) (h'.w247121 φ)).symm)

theorem v171196 (h : w003027 U V S S') (h' : w003027 U V X X') : S' ≤ X' ↔ S ≤ X :=
  ⟨fun le => T.strict (c.v557380 h h' ▸ T.w644840 le), fun le => T.strict (c.v557380 h h' ▸ T.w644840 le)⟩

theorem v633342 (h : w003027 U V S S') (h' : w003027 U V S X') : S' = X' :=
  le_antisymm ((c.v171196 h h').2 le_rfl) ((c.v171196 h' h).2 le_rfl)

theorem w994763 (t : Matrix κ ι ℤ) (h : w003027 U V S S') : w003027 U V (S.map t) (S'.map t) :=
  ⟨T.w944867 t _ h.left, T.w944867 t _ h.right, fun φ => by
    rw [w351920, w351920]
    exact w220944 t (h.w247121 φ) (c.w379408 φ c.w051844)⟩

theorem w982153 (t : ℝ) (h : w003027 U V S S') : w003027 U V (T.w857491 t S) (T.w857491 t S') :=
  ⟨T.w647272 t _ h.left, T.w647272 t _ h.right, fun φ => by
    rw [w190981 φ t h.left, w190981 φ t h.right]
    exact c.w379408 t (h.w247121 _)⟩

theorem w028059 {f : A → A} {S'' : T.Sub ι} (h : w003027 U (U ∘ f) S S') (h' : w003027 U V S' S'') :
    w003027 U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.w167362 (h.w247121 φ) (h'.w247121 φ)⟩

theorem w747291 (w069986 : ∀ Y' ∈ T.C ι, ∃ Y, w003027 U V Y Y') (t : Matrix κ ι ℤ) (h : w003027 U V S S')
    (h' : w003027 U V B B') : w003027 U V (S ⊓ B.v663963 t) (S' ⊓ B'.v663963 t) := by
  have key : ∀ {Y Y' : T.Sub ι}, w003027 U V Y Y' → (Y' ≤ S' ⊓ B'.v663963 t ↔ Y ≤ S ⊓ B.v663963 t) := fun hY => by
    rw [le_inf_iff, le_inf_iff, ← v747052.Sub.w122697, ← v747052.Sub.w122697, c.v171196 hY h,
      c.v171196 (c.w994763 t hY) h']
  obtain ⟨Y, hY⟩ := w069986 _ (T.w088030 t _ h.right _ h'.right)
  obtain ⟨Z', w512847⟩ := c.w867076 (T.w088030 t _ h.left _ h'.left)
  rwa [← le_antisymm ((key hY).1 le_rfl) ((c.v171196 w512847 hY).1 ((key w512847).2 le_rfl))]

open Classical in
def v987712 (S : T.Sub ι) : T.Sub ι := if h : S ∈ T.C ι then (c.w867076 h).choose else S

theorem w076207 (hS : S ∈ T.C ι) : w003027 U V S (c.v987712 S) := by
  rw [v987712, dite_eq_left hS]
  exact (c.w867076 hS).choose_spec

theorem v866769 (h : w003027 U V S S') : c.v987712 S = S' := c.v633342 (c.w076207 h.left) h
end v818345

end w357961.w774696
