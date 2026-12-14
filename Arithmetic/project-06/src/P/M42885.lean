import P.M63186

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w439130.w906888
open w357961 v747052

section Closed
variable (T : v556251) (n : Type) [Fintype n] [DecidableEq n] [Nonempty n]

theorem v556251.w417227 {ι κ : Type} [Fintype ι] [Fintype κ] (e : κ ≃ ι) {X : T.Sub κ}
    (hX : X ∈ T.C κ) : X.v663963 (w996693 ℤ e) ∈ T.C ι := by
  classical
  rw [← Sub.w922803 (w057119 e) (by simpa using w057119 e.symm)]
  exact T.w944867 _ X hX

def w829677 (ι : Type) [Fintype ι] : Sublattice ((T.tov747052.v440608 n).Sub ι) where
  carrier := {A | flat A ∈ T.C (ι × n)}
  supClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_sup]
    exact (T.C _).supClosed hA hB
  infClosed' A hA B hB := by
    simp only [Set.mem_ofPred_eq, OrderIso.map_inf]
    exact (T.C _).infClosed hA hB

def w839746 (t : ℝ) {ι : Type} [Fintype ι] (A : (T.tov747052.v440608 n).Sub ι) : (T.tov747052.v440608 n).Sub ι :=
  flat.symm (T.w857491 t (flat A))

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [DecidableEq n] [Nonempty n] in
theorem w157052 {A : (T.tov747052.v440608 n).Sub ι} : A ∈ w829677 T n ι ↔ flat A ∈ T.C (ι × n) := Iff.rfl

omit [DecidableEq n] [Nonempty n] in
theorem w246638 (t : ℝ) (A : (T.tov747052.v440608 n).Sub ι) : flat (w839746 T n t A) = T.w857491 t (flat A) :=
  flat.apply_symm_apply _

omit [DecidableEq n] [Nonempty n] in
theorem w682123 (t : ℝ) (ι : Type) [Fintype ι] :
    flat (w839746 T n t ((w917783 n T.o).pow ι)) = T.w857491 t (T.o.pow (ι × n)) := by
  rw [w246638, w913261]

omit [DecidableEq n] [Nonempty n] in
theorem w774041 (ι : Type) [Fintype ι] : w009464 T.tow738040 n ι ≤ w829677 T n ι :=
  fun _ hA => T.w455080 _ hA

omit [DecidableEq n] [Nonempty n] in
theorem w237214 (ι : Type) [Fintype ι] : ⊥ ∈ w829677 T n ι := by
  rw [w157052, OrderIso.map_bot]
  exact T.bot_mem' _

omit [DecidableEq n] [Nonempty n] in
theorem w059767 (t : Matrix κ ι ℤ) (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w829677 T n ι) :
    A.map t ∈ w829677 T n κ := by
  rw [w157052, w933898]
  exact T.w944867 _ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem w915605 (t : Matrix κ ι ℤ) (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w829677 T n ι)
    (B : (T.tov747052.v440608 n).Sub κ) (hB : B ∈ w829677 T n κ) : A ⊓ B.v663963 t ∈ w829677 T n ι := by
  rw [w157052, OrderIso.map_inf, w624433]
  exact T.w088030 _ _ hA _ hB

omit [DecidableEq n] [Nonempty n] in
theorem w133806 (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w829677 T n ι) (B : (T.tov747052.v440608 n).Sub κ)
    (hB : B ∈ w829677 T n κ) : A.w530411 B ∈ w829677 T n (ι ⊕ κ) := by
  rw [w157052, w046031]
  exact v556251.w417227 T _ (T.w576429 _ hA _ hB)

omit [DecidableEq n] [Nonempty n] in
theorem w523816 (t : ℝ) (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w829677 T n ι) :
    w839746 T n t A ∈ w829677 T n ι := by
  rw [w157052, w246638]
  exact T.w647272 t _ hA

omit [DecidableEq n] [Nonempty n] in
theorem w639565 (t : ℝ) (A : w009464 T.tow738040 n ι) :
    w839746 T n t A.1 = (w744357 T.tow738040 n (-t) ι A).1 := flat.injective <| by
  rw [w246638, w474662]
  exact T.w056433 t ⟨flat A.1, A.2⟩

omit [DecidableEq n] [Nonempty n] in
theorem w469718 (t : ℝ) (ht : 0 ≤ t) (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w829677 T n ι) :
    w839746 T n t A ≤ A := by
  rw [← flat.le_iff_le, w246638]
  exact T.w181628 t ht _ hA

omit [DecidableEq n] [Nonempty n] in
theorem w406810 (t φ : ℝ) (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w829677 T n ι) :
    w839746 T n t A ⊔ w839746 T n φ ((w917783 n T.o).pow ι) =
      w839746 T n t (A ⊔ w839746 T n (φ - t) ((w917783 n T.o).pow ι)) := flat.injective <| by
  rw [OrderIso.map_sup, w246638, w682123, w246638, OrderIso.map_sup, w682123]
  exact T.w774946 t φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem w873374 (φ : ℝ) (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w829677 T n ι) :
    A ⊔ w839746 T n φ ((w917783 n T.o).pow ι) ∈ w009464 T.tow738040 n ι := by
  rw [w423951, OrderIso.map_sup, w682123]
  exact T.w830435 φ _ hA

omit [DecidableEq n] [Nonempty n] in
theorem w413244 (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w829677 T n ι) (B : (T.tov747052.v440608 n).Sub ι)
    (hB : B ∈ w829677 T n ι) : w120074 T.tow961244 n A B = ⨆ φ : ℕ, w120074 T.tow961244 n
      (A ⊔ B ⊔ w839746 T n φ ((w917783 n T.o).pow ι)) (B ⊔ w839746 T n φ ((w917783 n T.o).pow ι)) := by
  simp only [w120074, OrderIso.map_sup, w682123]
  rw [← ENNReal.iSup_div, T.w317171 _ hA _ hB]

omit [DecidableEq n] [Nonempty n] in
theorem w007482 (A : ℕ → (T.tov747052.v440608 n).Sub ι) (hA : ∀ k, A k ∈ w009464 T.tow738040 n ι)
    (h : ∀ k, A k = A (k + 1) ⊔ w839746 T n k ((w917783 n T.o).pow ι)) :
    ∃ B ∈ w829677 T n ι, ∀ k : ℕ, B ⊔ w839746 T n k ((w917783 n T.o).pow ι) = A k := by
  obtain ⟨B, hB, hk⟩ := T.limit (fun k => flat (A k)) hA fun k => by
    rw [h k, OrderIso.map_sup, w682123]
  refine ⟨flat.symm B, by rw [w157052, OrderIso.apply_symm_apply]; exact hB, fun k => flat.injective ?_⟩
  rw [OrderIso.map_sup, OrderIso.apply_symm_apply, w682123]
  exact hk k

omit [DecidableEq n] in
theorem w640256 (A : (T.tov747052.v440608 n).Sub ι) (hA : A ∈ w009464 T.tow738040 n ι) :
    Tendsto (fun φ : ℝ => w120074 T.tow961244 n A (w839746 T n (-φ) ((w917783 n T.o).pow ι)) +
      w120074 T.tow961244 n (w839746 T n φ ((w917783 n T.o).pow ι)) A) atTop (𝓝 0) := by
  simp only [w120074, w682123, ← ENNReal.add_div]
  exact (w481825 (n := n)).2 (T.tails _ hA)

def v556251.v440608 : v556251 where
  tow738040 := w738040.v440608 T.tow738040 n
  C := w829677 T n
  w455080 := w774041 T n
  bot_mem' := w237214 T n
  w944867 := fun {_ _} [_] [_] t A hA => w059767 T n t A hA
  w088030 := fun {_ _} [_] [_] t A hA B hB => w915605 T n t A hA B hB
  w576429 := fun {_ _} [_] [_] A hA B hB => w133806 T n A hA B hB
  w857491 := w839746 T n
  w647272 := fun t {_} [_] A hA => w523816 T n t A hA
  w056433 := fun t {_} [_] A => w639565 T n t A
  w181628 := fun t ht {_} [_] A hA => w469718 T n t ht A hA
  w774946 := fun t φ {_} [_] A hA => w406810 T n t φ A hA
  w830435 := fun φ {_} [_] A hA => w873374 T n φ A hA
  w317171 := fun {_} [_] A hA B hB => w413244 T n A hA B hB
  limit := fun {_} [_] A hA h => w007482 T n A hA h
  tails := fun {_} [_] A hA => w640256 T n A hA

def v556251.w431863 : w073616 T (v556251.v440608 T n) n where
  e _ _ := flat
  map t S := by rw [w123822]; exact w933898 t S
  comap t S := by rw [w123822]; exact w624433 t S
  rel S S' := w398662 _
  o ι _ := w913261 ι
  mem _ := Iff.rfl
  w857491 t _ _ S := w246638 T n t S
end Closed

theorem w478982 : w644126 := fun T n _ _ _ => ⟨v556251.v440608 T n, ⟨v556251.w431863 T n⟩⟩

end w439130.w906888
