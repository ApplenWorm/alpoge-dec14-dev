module

public import P.M58342

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w082983
open w903466 v767560
variable {K : Type} [Field K] {G : Type} [Group G]

theorem w007363 (n : ℕ) : Set.Ici n ∈ hyperfilter ℕ := Nat.hyperfilter_le_atTop (mem_atTop n)

section w976979
variable {O : ℕ → v011500 K G} (d : ∀ n, w202324 (O n).a (O (n + 1)).a)
def v480059 {n m : ℕ} (h : n ≤ m) : w202324 (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ => w202324 (O n).a (O m).a) (w024512.v419109 _).w954380 (fun k _ D => D.trans (d k)) h
theorem w812095 (n : ℕ) (x) : (v480059 d (le_refl n)).w392085 x = x := by
  rw [v480059, Nat.leRec_self]; rfl
theorem w388903 {n m : ℕ} (h : n ≤ m) (x) :
    (v480059 d (h.trans m.le_succ)).w392085 x = (d m).w392085 ((v480059 d h).w392085 x) := by
  rw [v480059, Nat.leRec_succ (h1 := h)]; rfl
theorem w431215 {n : ℕ} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) = (d m).w392085 (x m)) {m : ℕ} (h : n ≤ m) :
    x m = (v480059 d h).w392085 (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [w812095]
  | succ m h ih => rw [w388903 d h, ← ih, hx m h]
theorem w370842 {n m : ℕ} (h : n + 1 ≤ m) (x) :
    (v480059 d (n.le_succ.trans h)).w392085 x = (v480059 d h).w392085 ((d n).w392085 x) := by
  induction m, h using Nat.le_induction with
  | base => rw [w812095, w388903 d (le_refl n), w812095]
  | succ m h ih => rw [w388903 d h, ← ih, w388903 d (n.le_succ.trans h)]
end w976979

theorem v480167 (O : ℕ → v011500 K G) (d : ∀ n, w202324 (O n).a (O (n + 1)).a) :
    ∃ (Ω : v011500 K G) (l : ∀ n, w202324 (O n).a Ω.a), (∀ n x, (l (n + 1)).w392085 ((d n).w392085 x) = (l n).w392085 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).w392085 (x m) ∧ y (m + 1) = (d m).w392085 (y m) ∧ w530770 (x m) (y m) = t) →
        w530770 ((l n).w392085 (x n)) ((l n).w392085 (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := w940063 (hyperfilter ℕ) O
  choose l hl using fun n => U.w211691 (w007363 n) fun m (h : n ≤ m) => v480059 d h
  refine ⟨Ω, l, fun n x => ?_, fun n x y t h => ?_⟩
  · obtain ⟨y, hy⟩ := v230108 (α := fun m => (O m).M.F) (Set.Ici n) fun m h => (v480059 d h).w392085 x
    rw [(hl n x y hy).2]
    exact (hl (n + 1) _ y fun m h => (hy m (n.le_succ.trans h)).trans (w370842 d h x)).2
  · obtain ⟨w370229, ex⟩ := hl n (x n) x fun m => w431215 d fun k hk => (h k hk).1
    obtain ⟨ty, w445233⟩ := hl n (y n) y fun m => w431215 d fun k hk => (h k hk).2.1
    rw [ex, w445233]
    refine tendsto_nhds_unique (U.tow335341.w826453 (fun m => (O m).one) w370229 ty) (tendsto_const_nhds.congr' ?_)
    filter_upwards [w007363 n] with m hm using (h m hm).2.2.symm

section Ext
variable {S : ℕ → w456370 K G} (E : ∀ n, Ext (S n) (S (n + 1)))
def w841865 {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ => Ext (S n) (S m)) (Ext.v419109 _) (fun k _ D => D.trans (E k)) h
theorem w455352 (n : ℕ) : w841865 E (le_refl n) = Ext.v419109 _ := Nat.leRec_self _ _
theorem w634795 {n m : ℕ} (h : n ≤ m) : w841865 E (h.trans m.le_succ) = (w841865 E h).trans (E m) :=
  Nat.leRec_succ _ _ h
theorem w383922 {n m : ℕ} (h : n + 1 ≤ m) : w841865 E (n.le_succ.trans h) = (E n).trans (w841865 E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [w455352, w634795 E (le_refl n), w455352]; rfl
  | succ m h ih => rw [w634795 E h, w634795 E (n.le_succ.trans h), ih]; rfl
end Ext

theorem w811712 (S : ℕ → w456370 K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : w456370 K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A, (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := w940063 (hyperfilter ℕ) fun m => (S m).src
  obtain ⟨P', ⟨U'⟩⟩ := w940063 (hyperfilter ℕ) fun m => (S m).tgt
  obtain ⟨D, w779923, w392085⟩ := U.tow335341.w895827 (fun m => (S m).src.one) U'.tow335341 fun m => (S m).d.tow976979
  have w163620 : ∀ g ι [Fintype ι] A, D.w779923 ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.w779923 ι A) := fun g ι _ A => by
    obtain ⟨A, rfl⟩ := U.surj ι A
    simp only [U.act, U'.act, w779923, w202324.w163620]
  choose j app lim using fun n => U.w094383 (w007363 n) fun m (h : n ≤ m) => (w841865 E h).i
  choose j' app' lim' using fun n => U'.w094383 (w007363 n) fun m (h : n ≤ m) => (w841865 E h).i'
  have comm : ∀ n x, D.w392085 ((j n).w392085 x) = (j' n).w392085 ((S n).d.w392085 x) := fun n x => by
    obtain ⟨y, hy⟩ := v230108 (α := fun m => (S m).src.M.F) (Set.Ici n) fun m h => (w841865 E h).i.w392085 x
    obtain ⟨w983705, e⟩ := lim n x y hy
    rw [e, w392085 y w983705]
    exact (lim' n _ _ fun m h => by rw [hy m h]; exact (w841865 E h).comm x).2.symm
  refine ⟨⟨P, P', ⟨D, w163620⟩⟩, fun n => ⟨j n, j' n, comm n⟩, fun n => ⟨fun ι _ A => ?_, fun ι _ A => ?_⟩⟩
  · obtain ⟨T, hT⟩ := v230108 (α := fun m => (S m).src.M.Sub ι) (Set.Ici n)
      fun m h => (w841865 E h).i.hom.app ι A
    exact (app (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), w383922 E h]; rfl).trans
      (app n ι A T hT).symm
  · obtain ⟨T, hT⟩ := v230108 (α := fun m => (S m).tgt.M.Sub ι) (Set.Ici n)
      fun m h => (w841865 E h).i'.hom.app ι A
    exact (app' (n + 1) ι _ T fun m h => by rw [hT m (n.le_succ.trans h), w383922 E h]; rfl).trans
      (app' n ι A T hT).symm

end w357961.w080701.w082983
