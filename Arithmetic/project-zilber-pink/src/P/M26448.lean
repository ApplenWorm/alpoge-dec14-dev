module

public import P.M58342

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701.w082983
open w903466 v767560
variable {K : Type} [Field K] {G : Type} [Group G]
theorem w007363 (n : ℕ) : Set.Ici n ∈ hyperfilter ℕ :=
  mem_hyperfilter_of_finite_compl (by simp [Set.finite_Iio n])

section w976979
variable {O : ℕ → v011500 K G} (d : ∀ n, w202324 (O n).a (O (n + 1)).a)
def v480059 {n m : ℕ} (h : n ≤ m) : w202324 (O n).a (O m).a :=
  Nat.leRec (motive := fun m _ => w202324 (O n).a (O m).a) (w024512.v419109 _).w954380
    (fun k _ D => D.trans (d k)) h
theorem w812095 (n : ℕ) (x) : (v480059 d (le_refl n)).w392085 x = x := by
  simp [v480059, Nat.leRec_self]
theorem w388903 {n m : ℕ} (h : n ≤ m) (x) :
    (v480059 d (h.trans m.le_succ)).w392085 x = (d m).w392085 ((v480059 d h).w392085 x) := by
  simp only [v480059, Nat.leRec_succ _ _ h]; rfl
theorem w431215 {n : ℕ} {x : ∀ m, (O m).M.F} (hx : ∀ m ≥ n, x (m + 1) = (d m).w392085 (x m)) {m : ℕ}
    (h : n ≤ m) : x m = (v480059 d h).w392085 (x n) := by
  induction m, h using Nat.le_induction with
  | base => rw [w812095]
  | succ m h ih => rw [w388903, hx m h, ih]
theorem w370842 {n m : ℕ} (h : n + 1 ≤ m) (x) :
    (v480059 d (n.le_succ.trans h)).w392085 x = (v480059 d h).w392085 ((d n).w392085 x) := by
  induction m, h using Nat.le_induction with
  | base => rw [w388903 d le_rfl, w812095, w812095]
  | succ m h ih => rw [w388903 d (n.le_succ.trans h), w388903 d h, ih]

end w976979

theorem v480167 (O : ℕ → v011500 K G) (d : ∀ n, w202324 (O n).a (O (n + 1)).a) :
    ∃ (Ω : v011500 K G) (l : ∀ n, w202324 (O n).a Ω.a),
      (∀ n x, (l (n + 1)).w392085 ((d n).w392085 x) = (l n).w392085 x) ∧
      ∀ (n : ℕ) (x y : ∀ m, (O m).M.F) (t : ℝ),
        (∀ m ≥ n, x (m + 1) = (d m).w392085 (x m) ∧ y (m + 1) = (d m).w392085 (y m) ∧ w530770 (x m) (y m) = t) →
        w530770 ((l n).w392085 (x n)) ((l n).w392085 (y n)) = t := by
  obtain ⟨Ω, ⟨U⟩⟩ := w940063 (hyperfilter ℕ) O
  choose l hl using fun n => U.w211691 (w007363 n) fun m hm => v480059 d (Set.mem_Ici.1 hm)
  refine ⟨Ω, l, fun n x => ?_, fun n x y t h => ?_⟩
  · let z : ∀ m, (O m).M.F := fun m => if hm : n ≤ m then (v480059 d hm).w392085 x else 0
    rw [(hl n x z fun m hm => dite_eq_left hm).2, (hl (n + 1) _ z fun m hm => ?_).2]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (w370842 d hm x)
  · obtain ⟨w370229, hx⟩ := hl n (x n) x fun m hm => w431215 d (fun k hk => (h k hk).1) hm
    obtain ⟨ty, hy⟩ := hl n (y n) y fun m hm => w431215 d (fun k hk => (h k hk).2.1) hm
    rw [hx, hy]
    refine tendsto_nhds_unique (U.tow335341.w826453 (fun m => (O m).one) w370229 ty)
      (tendsto_const_nhds.congr' ?_)
    filter_upwards [w007363 n] with m hm using ((h m hm).2.2).symm

section Ext
variable {S : ℕ → w456370 K G} (E : ∀ n, Ext (S n) (S (n + 1)))
def w841865 {n m : ℕ} (h : n ≤ m) : Ext (S n) (S m) :=
  Nat.leRec (motive := fun m _ => Ext (S n) (S m)) (Ext.v419109 _) (fun k _ D => D.trans (E k)) h
theorem w455352 (n : ℕ) : w841865 E (le_refl n) = Ext.v419109 _ := by
  simp [w841865, Nat.leRec_self]
theorem w634795 {n m : ℕ} (h : n ≤ m) :
    w841865 E (h.trans m.le_succ) = (w841865 E h).trans (E m) := by
  simp only [w841865, Nat.leRec_succ _ _ h]
theorem w383922 {n m : ℕ} (h : n + 1 ≤ m) :
    w841865 E (n.le_succ.trans h) = (E n).trans (w841865 E h) := by
  induction m, h using Nat.le_induction with
  | base => rw [w634795 E le_rfl, w455352, w455352]; rfl
  | succ m h ih => rw [w634795 E (n.le_succ.trans h), w634795 E h, ih]; rfl

end Ext

theorem w811712 (S : ℕ → w456370 K G) (E : ∀ n, Ext (S n) (S (n + 1))) :
    ∃ (T : w456370 K G) (l : ∀ n, Ext (S n) T), ∀ n,
      (∀ ι [Fintype ι] A, (l (n + 1)).i.hom.app ι ((E n).i.hom.app ι A) = (l n).i.hom.app ι A) ∧
      ∀ ι [Fintype ι] A,
        (l (n + 1)).i'.hom.app ι ((E n).i'.hom.app ι A) = (l n).i'.hom.app ι A := by
  obtain ⟨P, ⟨U⟩⟩ := w940063 (hyperfilter ℕ) fun n => (S n).src
  obtain ⟨P', ⟨U'⟩⟩ := w940063 (hyperfilter ℕ) fun n => (S n).tgt
  obtain ⟨D, hgr, w107372⟩ :=
    U.tow335341.w895827 (fun n => (S n).src.one) U'.tow335341 fun n => (S n).d.tow976979
  have w163620 : ∀ g ι [Fintype ι] A,
      D.w779923 ι ((P.a.hom g).app ι A) = (P'.a.hom g).app ι (D.w779923 ι A) := by
    intro g ι _ A
    obtain ⟨B, rfl⟩ := U.surj ι A
    rw [U.act, hgr, hgr, U'.act]
    exact congrArg _ (funext fun n => (S n).d.w163620 g ι (B n))
  let T : w456370 K G := ⟨P, P', { D with w163620 }⟩
  choose J w513829 using fun n => U.w094383 (w007363 n) fun m hm => (w841865 E hm).i
  choose J' hJ' using fun n => U'.w094383 (w007363 n) fun m hm => (w841865 E hm).i'
  refine ⟨T, fun n => ⟨J n, J' n, fun x => ?_⟩, fun n => ⟨fun ι _ A => ?_, fun ι _ A => ?_⟩⟩
  · let y : ∀ m, (S m).src.M.F := fun m => if hm : n ≤ m then (w841865 E hm).i.w392085 x else 0
    obtain ⟨ty, hy⟩ := (w513829 n).2 x y fun m hm => dite_eq_left hm
    refine (congrArg D.w392085 hy).trans ((w107372 y ty).trans ((hJ' n).2 _ _ fun m hm => ?_).2.symm)
    exact (congrArg _ (dite_eq_left hm)).trans ((w841865 E hm).comm x)
  · rw [(w513829 n).1 ι A _ fun m hm => dite_eq_left (c := n ≤ m) (e := fun _ => ⊤) hm,
      (w513829 (n + 1)).1 ι _ _ fun m hm => ?_]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (by rw [w383922]; rfl)
  · rw [(hJ' n).1 ι A _ fun m hm => dite_eq_left (c := n ≤ m) (e := fun _ => ⊤) hm,
      (hJ' (n + 1)).1 ι _ _ fun m hm => ?_]
    exact (dite_eq_left (n.le_succ.trans hm)).trans (by rw [w383922]; rfl)

end w357961.w080701.w082983
