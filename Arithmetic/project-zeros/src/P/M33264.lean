module
public import P.M58991
import P.M38715
import P.M76425
import P.M51352
import P.M19577

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace w920300.w196431

open w357961

variable (T : v556251)

def v696127 (Λ : T.Sub Unit) : Prop := Λ ∈ T.L Unit ∧ ∃ φ, T.v992012 Λ φ

namespace v556251

variable {T} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

theorem w031944 : T.o ∈ T.C Unit := by
  have h := T.w455080 Unit (T.w217317 Unit)
  rwa [w357961.v556251.w972527] at h

theorem w179435 (h : v696127 T Λ) : ∃ ψ, 0 ≤ ψ ∧ T.v992012 Λ ψ := by
  obtain ⟨φ, h1, h2⟩ := h.2
  refine ⟨max φ 0, le_max_right _ _, ?_, ?_⟩
  · exact (w357961.v556251.w884251 (le_max_left φ 0) w031944).trans h1
  · exact h2.trans (w357961.v556251.w884251 (neg_le_neg (le_max_left φ 0)) w031944)

theorem w475292 (hΛ : Λ ∈ T.L Unit) {ψ : ℝ} (hb : T.v992012 Λ ψ) (a : ℝ) :
    T.w857491 (a + ψ) (T.o.pow ι) ≤ T.w857491 a (Λ.pow ι) := by
  have w670529 : T.o.pow ι ∈ T.C ι := T.w455080 ι (T.w217317 ι)
  have w748830 : Λ.pow ι ∈ T.C ι := T.w455080 ι (w738040.v027533 hΛ)
  rw [w357961.v556251.w571527 a ψ w670529]
  refine (w357961.v556251.w369498 a (T.w647272 ψ _ w670529) w748830).mpr ?_
  rw [w357961.v556251.w943659 ψ w031944]
  exact w357961.v747052.Sub.w671133 hb.1

theorem w471892 (hΛ : Λ ∈ T.L Unit) {ψ : ℝ} (hb : T.v992012 Λ ψ) (a : ℝ) :
    T.w857491 a (Λ.pow ι) ≤ T.w857491 (a - ψ) (T.o.pow ι) := by
  have w670529 : T.o.pow ι ∈ T.C ι := T.w455080 ι (T.w217317 ι)
  have w748830 : Λ.pow ι ∈ T.C ι := T.w455080 ι (w738040.v027533 hΛ)
  rw [sub_eq_add_neg, w357961.v556251.w571527 a (-ψ) w670529]
  refine (w357961.v556251.w369498 a w748830 (T.w647272 (-ψ) _ w670529)).mpr ?_
  rw [w357961.v556251.w943659 (-ψ) w031944]
  exact w357961.v747052.Sub.w671133 hb.2

theorem w112326 (h : v696127 T Λ) (ι : Type) [Fintype ι] : Λ.pow ι ∈ T.L ι :=
  w738040.v027533 h.1

theorem w008072 (h : v696127 T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    T.rel A (Λ.pow ι) ≠ ∞ ∧ T.rel (Λ.pow ι) A ≠ ∞ :=
  ⟨w738040.w306537 ⟨A, hA⟩ ⟨_, w112326 h ι⟩, w738040.w306537 ⟨_, w112326 h ι⟩ ⟨A, hA⟩⟩

theorem w958176 (s : ℝ) {A : T.Sub ι} (hA : A ∈ T.L ι) : (T.shift s ι ⟨A, hA⟩).1 = T.w857491 (-s) A := by
  rw [T.w056433 (-s) ⟨A, hA⟩, neg_neg]

theorem w238670 (h : v696127 T Λ) (s : ℝ) (ι : Type) [Fintype ι] (hs : 0 ≤ s) :
    Λ.pow ι ≤ (T.shift s ι ⟨_, w112326 h ι⟩).1 ∧
      T.rel (T.shift s ι ⟨_, w112326 h ι⟩).1 (Λ.pow ι) = ENNReal.ofReal (s * Fintype.card ι) := by
  have hP := w112326 h ι
  have w528673 : Λ.pow ι ∈ T.C ι := T.w455080 ι hP
  have hle : Λ.pow ι ≤ (T.shift s ι ⟨_, hP⟩).1 := by
    rw [w958176 s hP]
    have e : T.w857491 s (T.w857491 (-s) (Λ.pow ι)) = Λ.pow ι := by
      rw [← w357961.v556251.w571527 s (-s) w528673, add_neg_cancel, w357961.v556251.w033000 w528673]
    calc Λ.pow ι = T.w857491 s (T.w857491 (-s) (Λ.pow ι)) := e.symm
      _ ≤ T.w857491 (-s) (Λ.pow ι) := T.w181628 s hs _ (T.w647272 (-s) _ w528673)
  refine ⟨hle, ?_⟩
  have h1 := w738040.w585891 (T.shift s ι ⟨_, hP⟩) ⟨_, hP⟩
  have h2 := w738040.w645241 (N := T.tow738040) (ι := ι) s ⟨_, hP⟩
  have h3 : T.rel (Λ.pow ι) (T.shift s ι ⟨_, hP⟩).1 = 0 := T.w644840 hle
  have w713276 := w738040.w306537 (T.shift s ι ⟨_, hP⟩) ⟨_, hP⟩
  have h4 : (T.rel (T.shift s ι ⟨_, hP⟩).1 (Λ.pow ι)).toReal = s * Fintype.card ι := by
    have w860464 : T.tow738040.w907786 (T.shift s ι ⟨_, hP⟩).1 - T.tow738040.w907786 (Λ.pow ι) =
        (T.rel (T.shift s ι ⟨_, hP⟩).1 (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) (T.shift s ι ⟨_, hP⟩).1).toReal :=
      h1
    rw [h2, h3, ENNReal.toReal_zero] at w860464
    linarith
  rw [← h4, ENNReal.ofReal_toReal w713276]

theorem w913440 (h : v696127 T Λ) (t φ : ℝ) {S : T.Sub ι} (hS : S ∈ T.C ι) :
    T.w857491 t S ⊔ T.w857491 φ (Λ.pow ι) = T.w857491 t (S ⊔ T.w857491 (φ - t) (Λ.pow ι)) := by
  have w528673 : Λ.pow ι ∈ T.C ι := T.w455080 ι (w112326 h ι)
  rw [w357961.v556251.w268126 t hS (T.w647272 _ _ w528673), ← w357961.v556251.w571527 t (φ - t) w528673,
    show t + (φ - t) = φ by ring]

theorem w555981 (h : v696127 T Λ) (φ : ℝ) {S : T.Sub ι} (hS : S ∈ T.C ι) :
    S ⊔ T.w857491 φ (Λ.pow ι) ∈ T.L ι := by
  obtain ⟨ψ, -, hb⟩ := w179435 h
  have hW := T.w830435 (φ + ψ) S hS
  have w610328 : T.w857491 φ (Λ.pow ι) ∈ T.L ι := w357961.v556251.w366062 φ (w112326 h ι)
  have heq : S ⊔ T.w857491 φ (Λ.pow ι) = (S ⊔ T.w857491 (φ + ψ) (T.o.pow ι)) ⊔ T.w857491 φ (Λ.pow ι) := by
    rw [sup_assoc, sup_eq_right.mpr (w475292 h.1 hb φ)]
  rw [heq]
  exact Sublattice.sup_mem hW w610328

theorem w462120 (S S' : T.Sub ι) {A A' : T.Sub ι} (hA : A ≤ A') :
    T.rel (S ⊔ S' ⊔ A') (S' ⊔ A') ≤ T.rel (S ⊔ S' ⊔ A) (S' ⊔ A) := by
  have h := w924590.w650781 _ (S ⊔ S' ⊔ A) (S' ⊔ A) A'
  rwa [sup_assoc (S ⊔ S') A A', sup_assoc S' A A', sup_eq_right.mpr hA] at h

theorem w426869 (h : v696127 T Λ) {S : T.Sub ι} (hS : S ∈ T.C ι) {S' : T.Sub ι}
    (hS' : S' ∈ T.C ι) :
    T.rel S S' = ⨆ φ : ℕ, T.rel (S ⊔ S' ⊔ T.w857491 φ (Λ.pow ι)) (S' ⊔ T.w857491 φ (Λ.pow ι)) := by
  obtain ⟨ψ, -, hb⟩ := w179435 h
  have w670529 : T.o.pow ι ∈ T.C ι := T.w455080 ι (T.w217317 ι)
  rw [T.w317171 S hS S' hS']
  refine le_antisymm (iSup_le fun m => ?_) (iSup_le fun n => ?_)
  · refine le_iSup_of_le (m + ⌈ψ⌉₊) (w462120 S S' ?_)
    refine (w471892 h.1 hb _).trans (w357961.v556251.w884251 ?_ w670529)
    have := Nat.le_ceil ψ
    push_cast
    linarith
  · refine le_iSup_of_le ⌈(n : ℝ) + ψ⌉₊ (w462120 S S' ?_)
    exact (w357961.v556251.w884251 (Nat.le_ceil _) w670529).trans (w475292 h.1 hb _)

theorem w113364 (h : v696127 T Λ) (S : ℕ → T.Sub ι) (hL : ∀ n, S n ∈ T.L ι)
    (hS : ∀ n, S n = S (n + 1) ⊔ T.w857491 n (Λ.pow ι)) :
    ∃ A ∈ T.C ι, ∀ n : ℕ, A ⊔ T.w857491 n (Λ.pow ι) = S n := by
  obtain ⟨ψ, -, hb⟩ := w179435 h
  have w670529 : T.o.pow ι ∈ T.C ι := T.w455080 ι (T.w217317 ι)
  have w528673 : Λ.pow ι ∈ T.C ι := T.w455080 ι (w112326 h ι)
  set k := ⌈ψ⌉₊ with hk
  have w362415 : ψ ≤ k := Nat.le_ceil ψ
  have key : ∀ m : ℕ, T.w857491 ((m + k : ℕ) : ℝ) (Λ.pow ι) ≤ T.w857491 (m : ℝ) (T.o.pow ι) := fun m =>
    (w471892 h.1 hb _).trans (w357961.v556251.w884251 (by push_cast; linarith) w670529)
  have low : ∀ n : ℕ, T.w857491 ((n + k : ℕ) : ℝ) (T.o.pow ι) ≤ T.w857491 (n : ℝ) (Λ.pow ι) := fun n =>
    (w357961.v556251.w884251 (by push_cast; linarith) w670529).trans (w475292 h.1 hb _)
  have hmem : ∀ m : ℕ, S (m + k) ⊔ T.w857491 (m : ℝ) (T.o.pow ι) ∈ T.L ι := fun m =>
    Sublattice.sup_mem (hL _) (w357961.v556251.w366062 _ (T.w217317 ι))
  have w424931 : ∀ m : ℕ, S (m + k) ⊔ T.w857491 (m : ℝ) (T.o.pow ι) =
      S (m + 1 + k) ⊔ T.w857491 ((m + 1 : ℕ) : ℝ) (T.o.pow ι) ⊔ T.w857491 (m : ℝ) (T.o.pow ι) := by
    intro m
    have hm1 : T.w857491 ((m + 1 : ℕ) : ℝ) (T.o.pow ι) ≤ T.w857491 (m : ℝ) (T.o.pow ι) :=
      w357961.v556251.w884251 (by push_cast; linarith) w670529
    rw [show m + 1 + k = m + k + 1 by omega, hS (m + k),
      sup_assoc (S (m + k + 1)) (T.w857491 ((m + k : ℕ) : ℝ) (Λ.pow ι)), sup_eq_right.mpr (key m),
      sup_assoc (S (m + k + 1)) (T.w857491 ((m + 1 : ℕ) : ℝ) (T.o.pow ι)), sup_eq_right.mpr hm1]
  obtain ⟨A, hA, w459112⟩ := T.limit (fun m => S (m + k) ⊔ T.w857491 (m : ℝ) (T.o.pow ι)) hmem w424931
  have w619914 : ∀ n j : ℕ, S n = S (n + j) ⊔ T.w857491 (n : ℝ) (Λ.pow ι) := by
    intro n j
    induction j with
    | zero =>
      rw [Nat.add_zero, eq_comm, sup_eq_left]
      rw [hS n]
      exact le_sup_right
    | succ j ih =>
      have hj : T.w857491 ((n + j : ℕ) : ℝ) (Λ.pow ι) ≤ T.w857491 (n : ℝ) (Λ.pow ι) :=
        w357961.v556251.w884251 (by push_cast; linarith) w528673
      rw [ih, hS (n + j), sup_assoc, sup_eq_right.mpr hj, Nat.add_assoc]
  refine ⟨A, hA, fun n => ?_⟩
  have hlo := low n
  calc A ⊔ T.w857491 (n : ℝ) (Λ.pow ι)
      = A ⊔ (T.w857491 ((n + k : ℕ) : ℝ) (T.o.pow ι) ⊔ T.w857491 (n : ℝ) (Λ.pow ι)) := by
        rw [sup_eq_right.mpr hlo]
    _ = (A ⊔ T.w857491 ((n + k : ℕ) : ℝ) (T.o.pow ι)) ⊔ T.w857491 (n : ℝ) (Λ.pow ι) := (sup_assoc _ _ _).symm
    _ = (S (n + k + k) ⊔ T.w857491 ((n + k : ℕ) : ℝ) (T.o.pow ι)) ⊔ T.w857491 (n : ℝ) (Λ.pow ι) := by
        rw [w459112 (n + k)]
    _ = S (n + k + k) ⊔ T.w857491 (n : ℝ) (Λ.pow ι) := by
        rw [sup_assoc, sup_eq_right.mpr hlo]
    _ = S n := by
        rw [show n + k + k = n + (k + k) by omega]
        exact (w619914 n (k + k)).symm

theorem w560545 (h : v696127 T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    Tendsto (fun φ : ℝ => T.rel A (T.w857491 (-φ) (Λ.pow ι)) + T.rel (T.w857491 φ (Λ.pow ι)) A) atTop (𝓝 0) := by
  obtain ⟨ψ, -, hb⟩ := w179435 h
  have hg := (T.tails A hA).comp (tendsto_atTop_add_const_right atTop (-ψ) tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => zero_le) ?_
  intro φ
  simp only [Function.comp, id]
  refine add_le_add (w289466.w895721 _ A ?_) (w289466.w473026 _ ?_ A)
  · have e := w475292 (ι := ι) h.1 hb (-φ)
    rwa [show -φ + ψ = -(φ + -ψ) by ring] at e
  · have e := w471892 (ι := ι) h.1 hb φ
    rwa [sub_eq_add_neg] at e

end v556251

def _root_.w357961.v556251.w340776 (T : v556251) (Λ : T.Sub Unit) (h : v696127 T Λ) : v556251 :=
  { T with
    o := Λ
    w217317 := fun ι _ => v556251.w112326 h ι
    fin := fun _ hA => v556251.w008072 h hA
    w415033 := fun s ι _ hs => v556251.w238670 h s ι hs
    w774946 := fun t φ _ _ _ hS => v556251.w913440 h t φ hS
    w830435 := fun φ _ _ _ hS => v556251.w555981 h φ hS
    w317171 := fun _ hS _ hS' => v556251.w426869 h hS hS'
    limit := fun S hL hS => v556251.w113364 h S hL hS
    tails := fun _ hA => v556251.w560545 h hA }

namespace v556251

variable {T} {Λ : T.Sub Unit} {ι : Type} [Fintype ι]

@[simp] theorem w394221 (h : v696127 T Λ) : (T.w340776 Λ h).o = Λ := rfl

@[simp] theorem w363796 (h : v696127 T Λ) : (T.w340776 Λ h).L ι = T.L ι := rfl

@[simp] theorem w337052 (h : v696127 T Λ) : (T.w340776 Λ h).C ι = T.C ι := rfl

@[simp] theorem w967610 (h : v696127 T Λ) (t : ℝ) (S : T.Sub ι) : (T.w340776 Λ h).w857491 t S = T.w857491 t S := rfl

@[simp] theorem w631156 (h : v696127 T Λ) (S S' : T.Sub ι) : (T.w340776 Λ h).rel S S' = T.rel S S' := rfl

theorem w303853 (U : T.Sub Unit) :
    T.tow738040.w907786 (U.pow ι) = Fintype.card ι * T.tow738040.w907786 U := by
  simp only [w738040.w907786, w357961.v556251.w972527]
  rw [w924590.w961527, w924590.w961527, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_natCast]
  ring

theorem w001135 (h : v696127 T Λ) {A : T.Sub ι} (hA : A ∈ T.L ι) :
    (T.w340776 Λ h).tow738040.w907786 A = T.tow738040.w907786 A - Fintype.card ι * T.tow738040.w907786 Λ := by
  have h1 := w738040.w585891 (N := T.tow738040) ⟨A, hA⟩ ⟨_, w112326 h ι⟩
  have h2 := w303853 (T := T) (ι := ι) Λ
  show (T.rel A (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) A).toReal = _
  have w860464 : T.tow738040.w907786 A - T.tow738040.w907786 (Λ.pow ι) =
      (T.rel A (Λ.pow ι)).toReal - (T.rel (Λ.pow ι) A).toReal := h1
  linarith

end v556251

end w920300.w196431
