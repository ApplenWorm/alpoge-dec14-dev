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

private theorem w037711 : T.o ∈ T.C Unit := by
  simpa only [v556251.w972527] using (w909028 : T.o.pow Unit ∈ T.C Unit)

private theorem w160432 (hU : ∀ a, U a ∈ T.L Unit) (e : w801853 ℤ A ι) : e.eval U ∈ T.C ι :=
  T.w455080 ι (T.tow738040.v132512 hU e)

theorem w919793 (φ : ℝ) (hS : S ∈ T.C ι) : T.w247121 φ S ∈ T.L ι := T.w830435 φ S hS

theorem w308557 {φ φ' : ℝ} (h : φ ≤ φ') (S : T.Sub ι) : T.w247121 φ (T.w247121 φ' S) = T.w247121 φ S := by
  unfold v556251.w247121; rw [sup_assoc, sup_eq_right.2 (w884251 h w909028)]

theorem w273007 (φ : ℝ) (S X : T.Sub ι) : T.w247121 φ (S ⊔ X) = T.w247121 φ S ⊔ T.w247121 φ X := by
  unfold v556251.w247121; exact sup_sup_distrib_right _ _ _

theorem w351920 (φ : ℝ) (t : Matrix κ ι ℤ) (S : T.Sub ι) :
    T.w247121 φ (S.map t) = (T.w247121 φ S).map t ⊔ T.w857491 φ (T.o.pow κ) := by
  have hle : (T.w857491 φ (T.o.pow ι)).map t ≤ T.w857491 φ (T.o.pow κ) := by
    rw [w943659 φ w037711, w943659 φ w037711]; exact v747052.Sub.w458927 t _
  unfold v556251.w247121; rw [v747052.Sub.v732127, sup_assoc, sup_eq_right.2 hle]

theorem w323868 (φ : ℝ) (S : T.Sub ι) (B : T.Sub κ) : T.w247121 φ (S.w530411 B) =
    (T.w247121 φ S).w530411 (T.w247121 φ B) := by
  unfold v556251.w247121; rw [v747052.Sub.w264073, v747052.Sub.w016701, w309448 φ w909028 w909028]

theorem w190981 (φ t : ℝ) (hS : S ∈ T.C ι) : T.w247121 φ (T.w857491 t S) = T.w857491 t (T.w247121 (φ - t) S) :=
    T.w774946 t φ S hS

theorem w067413 (hU : ∀ a, U a ∈ T.L Unit) {e : ℕ → w801853 ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) : S ∈ T.L ι :=
        T.closed _ S (fun n => T.tow738040.v132512 hU (e n)) (w286801.w373976.1 h)

theorem w202901 (gen : T.tow738040.v893965 U) (hS : S ∈ T.L ι) : S ∈ v510590 (M := T.tow961244) U ι := by
  have h : ∀ n : ℕ, ∃ e : w801853 ℤ A ι, T.rel S (e.eval U) + T.rel (e.eval U) S < (n : ℝ≥0∞)⁻¹ :=
    fun n => gen.2 ι S hS _ (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n))
  choose e he using h
  refine w801853.w968363.2 ⟨e, w286801.w373976.2 ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ENNReal.tendsto_inv_nat_nhds_zero
    (fun _ => zero_le) fun n => ?_
  rw [add_comm]; exact (he n).le

theorem w676556 (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) (e : w801853 ℤ A ι) :
    (e.eval fun a => T.w857491 t (U a)) = T.w857491 t (e.eval U) := by
  induction e with
  | gen a => rfl
  | w530411 e e' ih ih' =>
    simp only [w801853.eval]; rw [ih, ih', w309448 t (w160432 hU e) (w160432 hU e')]
  | map g _ e ih => simp only [w801853.eval]; rw [ih, w956639 t g (w160432 hU e)]
  | w636857 g e e' ih ih' =>
    simp only [w801853.eval]; rw [ih, ih', w333525 t g (w160432 hU e) (w160432 hU e')]

theorem w538330 (hU : ∀ a, U a ∈ T.L Unit) (t : ℝ) {e : ℕ → w801853 ℤ A ι}
    (h : Tendsto (fun n => (e n).eval U) atTop (𝓝 S)) :
    Tendsto (fun n => (e n).eval fun a => T.w857491 t (U a)) atTop (𝓝 (T.w857491 t S)) := by
  have hS := T.w455080 ι (w067413 hU h)
  refine (?_ : Tendsto (fun n => T.w857491 t ((e n).eval U)) atTop _).congr
      fun n => (w676556 hU t (e n)).symm
  rw [w286801.w373976] at h ⊢
  refine h.congr fun n => ?_
  rw [w530617 t (w160432 hU _) hS, w530617 t hS (w160432 hU _)]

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
  obtain ⟨a, hU, hV⟩ := c.base
  have h := w862505 (M := T.tow961244) (U := U) (V := V) (ι := ι) a
  rwa [hU, hV] at h

theorem w379408 (t : ℝ) (h : (S, S') ∈ v076777 (M := T.tow961244) U V ι) :
    (T.w857491 t S, T.w857491 t S') ∈ v076777 (M := T.tow961244) U V ι := by
  obtain ⟨e, hU, hV⟩ := v779880.1 h
  choose f hfU w118556 using fun a => c.shift t a
  have w094317 : U ∘ f = fun a => T.w857491 t (U a) := funext hfU
  have w951878 : V ∘ f = fun a => T.w857491 t (V a) := funext w118556
  refine v779880.2 ⟨fun n => (e n).w191653 f, ?_, ?_⟩
  · simp only [w801853.w603351, w094317]; exact w538330 c.gen.1 t hU
  · simp only [w801853.w603351, w951878]; exact w538330 c.mem t hV

theorem w833134 (φ : ℝ) (h : (S, S') ∈ v076777 (M := T.tow961244) U V ι) :
    (T.w247121 φ S, T.w247121 φ S') ∈ v076777 (M := T.tow961244) U V ι :=
        w696844 h (c.w379408 φ c.w051844)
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
  rw [w273007, w273007]; exact w696844 (h.w247121 φ) (h'.w247121 φ)⟩

theorem w530411 (h : w003027 U V S S') (h' : w003027 U V B B') : w003027 U V (S.w530411 B) (S'.w530411 B') :=
    ⟨T.w576429 _ h.left _ h'.left, T.w576429 _ h.right _ h'.right, fun φ => by
  rw [w323868, w323868]; exact w548698 (h.w247121 φ) (h'.w247121 φ)⟩
end w003027

namespace v818345
variable (c : v818345 U V)
include c

theorem w640472 (hS : S ∈ T.C ι) (hS' : S' ∈ T.C ι)
    (h : (S, S') ∈ v076777 (M := T.tow961244) U V ι) :
    w003027 U V S S' := ⟨hS, hS', fun φ => c.w833134 φ h⟩

theorem w597345 (a : A) : w003027 U V (U a) (V a) :=
    c.w640472 (T.w455080 Unit (c.gen.1 a)) (T.w455080 Unit (c.mem a))
    (w209517 (M := T.tow961244) (w801853.gen a : w801853 ℤ A Unit))

theorem w239380 : w003027 U V (T.o.pow ι) (T.o.pow ι) :=
    c.w640472 w909028 w909028 c.w051844

theorem w867076 (hS : S ∈ T.C ι) : ∃ S', w003027 U V S S' := by
  choose W w144036 w948687 using fun n : ℕ => c.w751790 (w919793 n hS)
  have step : ∀ n : ℕ, W n = W (n + 1) ⊔ T.w857491 n (T.o.pow ι) := fun n => by
    have h := c.w833134 (n : ℝ) (w948687 (n + 1))
    rw [w308557 (Nat.cast_le.2 n.le_succ)] at h
    exact c.isom.v633342 (w948687 n) h
  obtain ⟨S', hS', hlim⟩ := T.limit W w144036 step
  refine ⟨S', hS, hS', fun φ => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge φ
  have h := c.w833134 φ (w948687 n)
  rwa [← hlim n, show S' ⊔ T.w857491 n (T.o.pow ι) = T.w247121 n S' from rfl, w308557 hn, w308557 hn] at h

theorem v557380 (h : w003027 U V S S') (h' : w003027 U V X X') : T.rel S' X' = T.rel S X := by
  rw [T.w317171 S h.left X h'.left, T.w317171 S' h.right X' h'.right]
  refine iSup_congr fun n => ?_
  have e := c.isom.v557380 (w696844 (h.w247121 n) (h'.w247121 n)) (h'.w247121 n)
  rw [← w273007, ← w273007] at e
  exact e

theorem v171196 (h : w003027 U V S S') (h' : w003027 U V X X') : S' ≤ X' ↔ S ≤ X := by
  have e := c.v557380 h h'
  exact ⟨fun hle => T.strict (by rw [← e]; exact T.w644840 hle),
    fun hle => T.strict (by rw [e]; exact T.w644840 hle)⟩

theorem v633342 (h : w003027 U V S S') (h' : w003027 U V S X') : S' = X' :=
    le_antisymm ((c.v171196 h h').2 le_rfl) ((c.v171196 h' h).2 le_rfl)

theorem w994763 (t : Matrix κ ι ℤ) (h : w003027 U V S S') : w003027 U V (S.map t) (S'.map t) :=
    ⟨T.w944867 t S h.left, T.w944867 t S' h.right, fun φ => by
  rw [w351920, w351920]; exact w220944 t (h.w247121 φ) (c.w379408 φ c.w051844)⟩

theorem w982153 (t : ℝ) (h : w003027 U V S S') : w003027 U V (T.w857491 t S) (T.w857491 t S') :=
    ⟨T.w647272 t S h.left, T.w647272 t S' h.right, fun φ => by
  rw [w190981 φ t h.left, w190981 φ t h.right]; exact c.w379408 t (h.w247121 (φ - t))⟩

theorem w028059 {f : A → A} {S'' : T.Sub ι} (h : w003027 U (U ∘ f) S S') (h' : w003027 U V S' S'') :
    w003027 U (V ∘ f) S S'' := ⟨h.left, h'.right, fun φ => c.isom.w167362 (h.w247121 φ) (h'.w247121 φ)⟩

theorem w747291 (w069986 : ∀ Y' ∈ T.C ι, ∃ Y, w003027 U V Y Y') (t : Matrix κ ι ℤ)
    (h : w003027 U V S S')
    (h' : w003027 U V B B') : w003027 U V (S ⊓ B.v663963 t) (S' ⊓ B'.v663963 t) := by
  obtain ⟨Y', hY⟩ := c.w867076 (T.w088030 t S h.left B h'.left)
  obtain ⟨Z, w512847⟩ := w069986 _ (T.w088030 t S' h.right B' h'.right)
  suffices e : Y' = S' ⊓ B'.v663963 t by rwa [← e]
  refine le_antisymm (le_inf ((c.v171196 hY h).2 inf_le_left) (v747052.Sub.w122697.1
    ((c.v171196 (c.w994763 t hY) h').2 (v747052.Sub.w122697.2 inf_le_right)))) ?_
  refine (c.v171196 w512847 hY).2 (le_inf ((c.v171196 w512847 h).1 inf_le_left) (v747052.Sub.w122697.1 ?_))
  exact (c.v171196 (c.w994763 t w512847) h').1 (v747052.Sub.w122697.2 inf_le_right)

open Classical in
def v987712 (S : T.Sub ι) : T.Sub ι := if h : S ∈ T.C ι then (c.w867076 h).choose else S

theorem w076207 (hS : S ∈ T.C ι) : w003027 U V S (c.v987712 S) := by
  unfold v818345.v987712; simp only [hS, ↓reduceDIte]; exact (c.w867076 hS).choose_spec

theorem v866769 (h : w003027 U V S S') : c.v987712 S = S' := c.v633342 (c.w076207 h.left) h
end v818345

end w357961.w774696
