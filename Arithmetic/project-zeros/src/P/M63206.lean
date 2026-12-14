module
public import P.M10891
public import P.M88680

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

noncomputable section

namespace w920300.w196431

open w357961 w883580.Field

variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O}

structure w514072 (B : v640539 𝔽 O M P 𝔓) where
  N : w322504.{0} O
  above : ∀ {κ : Type} [Fintype κ], N.Sub κ ↪o B.T.Sub κ
  range : ∀ {κ : Type} [Fintype κ] (S : B.T.Sub κ),
    (∃ X, above X = S) ↔ S ∈ B.T.C κ ∧ w431610.low B.T κ ≤ S ∧ S ≤ B.T.o.pow κ
  w553964 : ∀ {κ : Type} [Fintype κ] (X : N.Sub κ), w322504.w553964 X = B.T.v857391 (above X)
  map : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (X : N.Sub κ),
    above (X.map t) = B.v847465 t (above X) ⊔ w431610.low B.T κ'
  comap : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (X : N.Sub κ'),
    above (X.v663963 t) = B.w073250 t (above X) ⊓ B.T.o.pow κ

namespace w233260

variable (B : v640539 𝔽 O M P 𝔓) {ι ι' : Type} [Fintype ι] [Fintype ι']

theorem w049485 {κ ι : Type} (f : κ → ι) : w996693 O f = tov129527 (w996693 ℤ f) := by
  ext k i
  simp [w996693, tov129527, Matrix.map_apply, apply_ite]

theorem w349090 (U : B.w874907.tov747052.Sub Unit) : B.iso ι (U.pow ι) = (B.iso Unit U).pow ι := by
  rw [v747052.Sub.v795506, v747052.Sub.v795506, map_finset_inf]
  refine Finset.inf_congr rfl fun i _ => ?_
  rw [Function.comp_apply, w049485, B.w798789]

@[reducible] def w044992 : w961244.{0} O where
  tow924590 := B.w874907
  strict := by
    intro κ _ A A' h
    rw [← B.w041358] at h
    exact (B.iso κ).le_iff_le.1 (B.T.strict h)
  complete :=
    { up := by
        intro κ _ A hA hfin
        obtain ⟨C, h0, h1⟩ := B.T.complete.up (fun n => B.iso κ (A n))
          (fun m n hmn => (B.iso κ).monotone (hA hmn)) (by simpa only [B.w041358] using hfin)
        refine ⟨(B.iso κ).symm C, fun n => ?_, ?_⟩
        · rw [← B.w041358, OrderIso.apply_symm_apply]
          exact h0 n
        · simpa only [← B.w041358, OrderIso.apply_symm_apply] using h1
      down := by
        intro κ _ A hA hfin
        obtain ⟨C, h0, h1⟩ := B.T.complete.down (fun n => B.iso κ (A n))
          (fun m n hmn => (B.iso κ).monotone (hA hmn)) (by simpa only [B.w041358] using hfin)
        refine ⟨(B.iso κ).symm C, fun n => ?_, ?_⟩
        · rw [← B.w041358, OrderIso.apply_symm_apply]
          exact h0 n
        · simpa only [← B.w041358, OrderIso.apply_symm_apply] using h1 }

abbrev w654381 : B.w874907.tov747052.Sub Unit := (B.iso Unit).symm B.T.o

abbrev w635820 : B.w874907.tov747052.Sub Unit := (B.iso Unit).symm (B.T.w857491 1 B.T.o)

theorem w469358 : w635820 B ≤ w654381 B := (B.iso Unit).symm.monotone w431610.w428227

theorem w153810 : (w044992 B).rel (w654381 B) (w635820 B) ≠ ∞ := by
  show B.w874907.rel _ _ ≠ ∞
  rw [← B.w041358, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
  exact w431610.w731342

abbrev w551418 : w322504.{0} O := (w044992 B).v728589 (w654381 B) (w635820 B) (w469358 B) (w153810 B)

def v738330 : (w551418 B).Sub ι ↪o B.T.Sub ι :=
  OrderEmbedding.ofMapLEIff (fun X => B.iso ι ((w179441.up ι).symm (w961244.lift X)))
    fun _ _ => (B.iso ι).le_iff_le.trans ((w179441.up ι).symm.le_iff_le.trans w961244.v391976)

theorem w198728 (X : (w551418 B).Sub ι) :
    v738330 B X = B.iso ι ((w179441.up ι).symm (w961244.lift X)) := rfl

theorem w762954 : v738330 B (⊥ : (w551418 B).Sub ι) = w431610.low B.T ι := by
  rw [w198728, w961244.v693254, ← w179441.w699019, OrderIso.symm_apply_apply, w349090,
    OrderIso.apply_symm_apply]
  exact w431610.w239337.symm

theorem w560611 : v738330 B (⊤ : (w551418 B).Sub ι) = B.T.o.pow ι := by
  rw [w198728, w961244.v377980, ← w179441.w699019, OrderIso.symm_apply_apply, w349090,
    OrderIso.apply_symm_apply]

theorem w211015 (X Y : (w551418 B).Sub ι) : v738330 B (X ⊓ Y) = v738330 B X ⊓ v738330 B Y := by
  rw [w198728, w198728, w198728, w961244.v451103, OrderIso.map_inf, OrderIso.map_inf]

theorem w458665 (X Y : (w551418 B).Sub ι) : v738330 B (X ⊔ Y) = v738330 B X ⊔ v738330 B Y := by
  rw [w198728, w198728, w198728, w961244.v496914, OrderIso.map_sup, OrderIso.map_sup]

theorem w131313 (t : Matrix ι' ι O) (X : (w551418 B).Sub ι) :
    v738330 B (X.map t) = B.v847465 t (v738330 B X) ⊔ w431610.low B.T ι' := by
  obtain ⟨Y, hY⟩ := (w179441.up ι).surjective (w961244.lift X)
  rw [w198728, w198728, w961244.v205547, ← hY, ← w179441.w383175, ← w179441.w699019,
    ← OrderIso.map_sup, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply, OrderIso.map_sup, w349090,
    OrderIso.apply_symm_apply, ← w431610.w239337]
  simp only [v640539.v847465, OrderIso.symm_apply_apply]

theorem w819100 (t : Matrix ι' ι O) (X : (w551418 B).Sub ι') :
    v738330 B (X.v663963 t) = B.w073250 t (v738330 B X) ⊓ B.T.o.pow ι := by
  obtain ⟨Y, hY⟩ := (w179441.up ι').surjective (w961244.lift X)
  rw [w198728, w198728, w961244.w659900, ← hY, ← w179441.w642228, ← w179441.w699019,
    ← OrderIso.map_inf, OrderIso.symm_apply_apply, OrderIso.symm_apply_apply, OrderIso.map_inf, w349090,
    OrderIso.apply_symm_apply]
  simp only [v640539.w073250, OrderIso.symm_apply_apply]

theorem w950082 (X Y : (w551418 B).Sub ι) : B.T.rel (v738330 B X) (v738330 B Y) = (w551418 B).rel X Y := by
  rw [w198728, w198728, B.w041358, w961244.w425326, ← w179441.w222933 B.w874907, OrderIso.apply_symm_apply,
    OrderIso.apply_symm_apply]

theorem w575774 {S : B.T.Sub ι} (w800715 : w431610.low B.T ι ≤ S) (ho : S ≤ B.T.o.pow ι) :
    ∃ X : (w551418 B).Sub ι, v738330 B X = S := by
  have h1 : (w635820 B).pow ι ≤ (B.iso ι).symm S := by
    rw [← (B.iso ι).le_iff_le, w349090, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply,
      ← w431610.w239337]
    exact w800715
  have h2 : (B.iso ι).symm S ≤ (w654381 B).pow ι := by
    rw [← (B.iso ι).le_iff_le, w349090, OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]
    exact ho
  refine ⟨w961244.v163401 (w469358 B) (w153810 B) (w179441.up ι ((B.iso ι).symm S)), ?_⟩
  rw [w198728, w961244.w245937, ← w179441.w699019, ← w179441.w699019,
    inf_eq_left.2 ((w179441.up ι).monotone h2), sup_eq_left.2 ((w179441.up ι).monotone h1),
    OrderIso.symm_apply_apply, OrderIso.apply_symm_apply]

theorem w358003 : B.T.o.pow ι ∈ B.T.C ι := B.T.w455080 ι (B.T.w217317 ι)

def v500975 (ι : Type) [Fintype ι] : Set ((w551418 B).Sub ι) := {X | v738330 B X ∈ B.T.C ι}

theorem w078501 : v747052.w088924 (M := (w551418 B).tov747052) (v500975 B) where
  bot := by
    intro κ _
    show v738330 B (⊥ : (w551418 B).Sub κ) ∈ B.T.C κ
    rw [w762954]
    exact w431610.w619282
  inf := by
    intro κ _ X Y hX hY
    show v738330 B (X ⊓ Y) ∈ B.T.C κ
    rw [w211015]
    exact (B.T.C κ).inf_mem hX hY
  sup := by
    intro κ _ X Y hX hY
    show v738330 B (X ⊔ Y) ∈ B.T.C κ
    rw [w458665]
    exact (B.T.C κ).sup_mem hX hY
  map := by
    intro κ κ' _ _ t X hX
    show v738330 B (X.map t) ∈ B.T.C κ'
    rw [w131313]
    exact (B.T.C κ').sup_mem (B.w859572 t _ hX) w431610.w619282
  comap := by
    intro κ κ' _ _ t X hX
    show v738330 B (X.v663963 t) ∈ B.T.C κ
    rw [w819100, inf_comm]
    exact B.w875086 t _ (w358003 B) _ hX

theorem w557706 (ι : Type) [Fintype ι] : w919496.v510590 (L := (w551418 B).Sub ι) (v500975 B ι) ⊆ v500975 B ι := by
  intro X hX
  have hε : ∀ n : ℕ, ∃ Y ∈ v500975 B ι, w919496.v560712 X Y < 1 / ((n : ℝ) + 1) := fun n =>
    hX _ Nat.one_div_pos_of_nat
  choose Y hY hd using hε
  have hL : ∀ n, v738330 B (Y n) ∈ B.T.L ι := by
    intro n
    have h1 : w431610.low B.T ι ≤ v738330 B (Y n) :=
      (w762954 B).symm.trans_le ((v738330 B).monotone bot_le)
    have h2 := B.T.w830435 1 (v738330 B (Y n)) (hY n)
    rwa [sup_eq_left.2 h1] at h2
  refine B.T.w455080 ι (B.T.closed (fun n => v738330 B (Y n)) (v738330 B X) hL ?_)
  simp only [w950082]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) ?_ (fun _ => zero_le) (fun n => ?_)
  · simpa using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  · rw [w322504.w903916, w322504.w903916,
      ← ENNReal.ofReal_add (w919496.w858848 _ _) (w919496.w858848 _ _), ← w919496.w189959, w919496.w640794]
    exact ENNReal.ofReal_le_ofReal (hd n).le

def w816548 : w322504.{0} O :=
  w322504.v376620 (w924590.v376620 _ _ (w322504.w607099 (w078501 B))) (w322504.w127237 (w078501 B) (w557706 B))

def w370418 {κ : Type} [Fintype κ] : (w816548 B).Sub κ ↪o B.T.Sub κ :=
  OrderEmbedding.ofMapLEIff (fun X => v738330 B ((w078501 B).v926054.app κ X)) fun _ _ =>
    (v738330 B).le_iff_le.trans Iff.rfl

theorem w223972 {κ : Type} [Fintype κ] (X : (w816548 B).Sub κ) :
    w370418 B X = v738330 B ((w078501 B).v926054.app κ X) := rfl

end w233260

open w233260 in
theorem w528805 (B : v640539 𝔽 O M P 𝔓) : Nonempty (w514072 B) := by
  refine ⟨{ N := w816548 B, above := w370418 B, range := ?_, w553964 := ?_, map := ?_, comap := ?_ }⟩
  · intro κ _ S
    constructor
    · rintro ⟨X, rfl⟩
      have hX : (w078501 B).v926054.app κ X ∈ v500975 B κ := by
        rw [← (w078501 B).v789748]
        exact ⟨X, rfl⟩
      refine ⟨hX, ?_, ?_⟩
      · exact (w762954 B).symm.trans_le ((v738330 B).monotone bot_le)
      · exact ((v738330 B).monotone le_top).trans_eq (w560611 B)
    · rintro ⟨hS, w800715, ho⟩
      obtain ⟨X', hX'⟩ := w575774 B w800715 ho
      have hmem : X' ∈ v500975 B κ := by
        show v738330 B X' ∈ B.T.C κ
        rw [hX']
        exact hS
      rw [← (w078501 B).v789748] at hmem
      obtain ⟨X, rfl⟩ := hmem
      exact ⟨X, hX'⟩
  · intro κ _ X
    show ((w551418 B).rel ((w078501 B).v926054.app κ X) ⊥).toReal =
      B.T.v857391 (v738330 B ((w078501 B).v926054.app κ X))
    rw [← w950082, w762954]
    rfl
  · intro κ κ' _ _ t X
    rw [w223972, w223972, ← w131313]
    rfl
  · intro κ κ' _ _ t X
    rw [w223972, w223972, ← w819100]
    rfl

theorem w514072.v296260 {B : v640539 𝔽 O M P 𝔓} (l : w514072 B) : l.N.v296260 = 1 := by
  have htop : l.above (⊤ : l.N.Sub Unit) = B.T.o.pow Unit := by
    refine le_antisymm ((l.range _).1 ⟨⊤, rfl⟩).2.2 ?_
    obtain ⟨X, hX⟩ := (l.range (B.T.o.pow Unit)).2
      ⟨w233260.w358003 B, w431610.w671802, le_rfl⟩
    rw [← hX]
    exact l.above.monotone le_top
  rw [w322504.v296260, l.w553964, htop, (v556251.w891229 (T := B.T) (ι := Unit)).2]
  simp

end w920300.w196431
