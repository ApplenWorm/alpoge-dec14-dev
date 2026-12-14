module
public import P.M77363

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961.w145762
open v747052 v747052.Sub
variable {N : w738040.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]

private theorem w568653 {M : w924590.{0} ℤ} (X Y Z : M.tov747052.Sub ι) : M.rel X (Y ⊔ Z) ≤ M.rel X Y := by
  simpa [M.w644840 (le_sup_left : Y ≤ Y ⊔ Z)] using M.w668624 X Y (Y ⊔ Z)

variable (N ι) in
structure w502273 where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, w621802 N q ι ≤ a q

namespace w502273
variable (A B : w502273 N ι) (C : w502273 N κ)

theorem w871493 : w505237 (v929462 N) fun q => (A.a q).1 :=
  ⟨fun _ _ h => A.anti h, fun q => (w936400 q).le.trans (A.ge q)⟩

def w789016 (a : ℕ → N.L ι) (h : Antitone a) : w502273 N ι where
  a q := a q ⊔ w621802 N q ι
  anti _ _ hq := sup_le_sup (h hq) (w135178 (Nat.cast_le.2 hq))
  ge _ := le_sup_right

def v906890 : w502273 N ι := ⟨fun q => w621802 N q ι, fun _ _ hq => w135178 (Nat.cast_le.2 hq), fun _ => le_rfl⟩

def w516966 (D : N.L ι) : w502273 N ι :=
  ⟨fun q => A.a q ⊔ D, fun _ _ hq => sup_le_sup_right (A.anti hq) D, fun q => (A.ge q).trans le_sup_left⟩

def w282558 {s : ℕ → N.tov747052.Sub ι} (hs : w505237 (v929462 N) s) (mem : ∀ q, s q ∈ N.L ι) : w502273 N ι :=
  ⟨fun q => ⟨s q, mem q⟩, hs.anti, fun q => Subtype.coe_le_coe.1 ((w936400 q).ge.trans (hs.ge q))⟩

theorem w057138 (t : Matrix κ ι ℤ) : w505237 (v929462 N) fun q => (A.a q).1.map t ⊔ (C.a q).1 :=
  ⟨fun _ _ h => sup_le_sup (v146988 t (A.w871493.anti h)) (C.w871493.anti h), fun q => le_sup_of_le_right (C.w871493.ge q)⟩

def w122767 (t : Matrix κ ι ℤ) : w502273 N κ :=
  w282558 (A.w057138 C t) fun q => N.w429455 t _ (A.a q).2 _ (C.a q).2

def w636857 (t : Matrix κ ι ℤ) : w502273 N ι :=
  w282558 (A.w871493.v467638 (C.w871493.v663963 t)) fun q => N.w911396 t _ (A.a q).2 _ (C.a q).2

variable (r : v208099 N.tow924590 (v929462 N))

def v054060 : r.N.tov747052.Sub ι := r.lim fun q => (A.a q).1

theorem w251994 (a : ℕ → N.L ι) (h : Antitone a) : (w789016 a h).v054060 r = r.lim fun q => (a q).1 := by
  have e := v208099.w914642 w019171 r (A := fun q => (a q).1) fun _ _ hq => h hq
  simp only [w936400] at e
  exact e

theorem w721363 : (v906890 : w502273 N ι).v054060 r = ⊥ := by
  have e := v208099.w914642 w019171 r (A := fun _ => (⊥ : N.tov747052.Sub ι)) antitone_const
  simp only [bot_sup_eq, w936400, r.bot] at e
  exact e

theorem w338507 (D : N.L ι) : (A.w516966 D).v054060 r = A.v054060 r ⊔ v602423 r D.1 :=
  r.sup A.w871493.anti antitone_const

theorem w177408 (t : Matrix κ ι ℤ) : (A.w122767 C t).v054060 r = (A.v054060 r).map t ⊔ C.v054060 r :=
  (r.sup (fun _ _ h => v146988 t (A.w871493.anti h)) C.w871493.anti).trans
    (congrArg (· ⊔ C.v054060 r) (r.map t A.w871493.anti))

theorem w742896 (t : Matrix κ ι ℤ) : (A.w636857 C t).v054060 r = A.v054060 r ⊓ (C.v054060 r).v663963 t :=
  (r.inf A.w871493 (C.w871493.v663963 t)).trans (congrArg (A.v054060 r ⊓ ·) (r.comap t C.w871493))

theorem w645380 (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := (N.shift s ι).monotone.comp_antitone A.anti

def w866501 (s : ℝ) : r.N.tov747052.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem w563698 (s : ℝ) (h : A.v054060 r ≤ B.v054060 r) : A.w866501 r s ≤ B.w866501 r s := by
  refine r.v414092 (A.w645380 s) (B.w645380 s) fun q => ?_
  have t := r.w232893 A.w871493.anti B.w871493.anti h q
  rw [B.w871493.w914642 q] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => bot_le) fun _ => ?_
  exact (w568653 _ _ _).trans (N.w067730 s ι _ _).le

theorem w180387 (D : N.L ι) : ∃ b ∈ N.L ι, v602423 r b = A.v054060 r ⊔ v602423 r D.1 := by
  have anti := (A.w516966 D).w871493.anti
  obtain ⟨b, hb, le, lim⟩ :=
    w078645 (fun n => ((A.w516966 D).a n).2) anti D fun _ => Subtype.coe_le_coe.2 le_sup_right
  refine ⟨b, hb, (le_antisymm (r.mono antitone_const anti le)
    (r.v414092 anti antitone_const fun q => ?_)).trans (A.w338507 r D)⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => bot_le)
    fun _ => w568653 _ _ _

theorem w482173 : r.N.rel (A.v054060 r) (B.v054060 r) = ⨆ φ : ℕ, r.N.rel (A.v054060 r) (B.v054060 r ⊔ v602423 r (N.w206993 φ ι)) := by
  refine le_antisymm ((r.rel A.w871493.anti B.w871493.anti).trans_le (iSup_le fun q => le_iSup_of_le q ?_))
    (iSup_le fun _ => w568653 _ _ _)
  have hB : Antitone fun q' => (B.a q').1 ⊔ N.w206993 q ι := fun _ _ h => sup_le_sup_right (B.w871493.anti h) _
  have e : B.v054060 r ⊔ v602423 r (N.w206993 q ι) = r.lim fun q' => (B.a q').1 ⊔ N.w206993 q ι :=
    (r.sup B.w871493.anti antitone_const).symm
  rw [e]
  refine le_of_le_of_eq (le_iSup_of_le q (le_of_eq ?_)) (r.rel A.w871493.anti hB).symm
  beta_reduce
  rw [w936400, sup_assoc, sup_idem]
end w502273

variable (r : v208099 N.tow924590 (v929462 N))

theorem v088550 : SupClosed (Set.range fun A : w502273 N ι => A.v054060 r) := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨w502273.w789016 (fun q => A.a q ⊔ B.a q) fun _ _ h => sup_le_sup (A.anti h) (B.anti h),
    (w502273.w251994 r _ _).trans (r.sup A.w871493.anti B.w871493.anti)⟩

theorem v163538 : InfClosed (Set.range fun A : w502273 N ι => A.v054060 r) := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨⟨fun q => A.a q ⊓ B.a q, fun _ _ h => inf_le_inf (A.anti h) (B.anti h), fun q => le_inf (A.ge q) (B.ge q)⟩,
    r.inf A.w871493 B.w871493⟩

def imC (ι : Type) [Fintype ι] : Sublattice (r.N.tov747052.Sub ι) :=
  ⟨Set.range fun A : w502273 N ι => A.v054060 r, v088550 r, v163538 r⟩

private theorem w134328 (D : N.L ι) : v602423 r D.1 ∈ imC r ι :=
  ⟨_, w502273.w251994 r (fun _ => D) antitone_const⟩

theorem w479143 (t : Matrix κ ι ℤ) {S : r.N.tov747052.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.w122767 w502273.v906890 t, (A.w177408 _ r t).trans (by rw [w502273.w721363, sup_bot_eq])⟩

open Classical in
def w857491 (t : ℝ) (S : r.N.tov747052.Sub ι) : r.N.tov747052.Sub ι :=
  if h : ∃ A : w502273 N ι, A.v054060 r = S then h.choose.w866501 r (-t) else S

theorem w107863 (t : ℝ) (A : w502273 N ι) : w857491 r t (A.v054060 r) = A.w866501 r (-t) := by
  have h : ∃ B : w502273 N ι, B.v054060 r = A.v054060 r := ⟨A, rfl⟩
  simp only [w857491, h, ↓reduceDIte]
  exact le_antisymm (w502273.w563698 r _ h.choose_spec.le) (w502273.w563698 r _ h.choose_spec.ge)

private theorem w085633 (c : ℝ) : r.lim (fun q : ℕ => N.w206993 (q - c) ι) = ⊥ := by
  refine le_bot_iff.1 ((r.v240377 (fun _ _ h => w135178 (sub_le_sub_right (Nat.cast_le.2 h) c))
    antitone_const fun q => ⟨q + ⌈c⌉₊, ?_⟩).trans_eq (r.bot ι))
  rw [bot_sup_eq, w936400]
  exact w135178 (show (q : ℝ) ≤ ((q + ⌈c⌉₊ : ℕ) : ℝ) - c by push_cast; linarith [Nat.le_ceil c])

theorem w544738 (t : ℝ) (A : N.L ι) : w857491 r t (v602423 r A.1) = v602423 r (N.shift (-t) ι A).1 := by
  have e : v602423 r A.1 = (w502273.w789016 (fun _ => A) antitone_const).v054060 r := (w502273.w251994 r _ _).symm
  rw [e, w107863]
  refine (congrArg r.lim (funext fun q => w263490 (-t) q A)).trans
    ((r.sup antitone_const fun _ _ h => w135178 (sub_le_sub_right (Nat.cast_le.2 h) _)).trans ?_)
  rw [w085633, sup_bot_eq]
  rfl

theorem w103770 (φ : ℝ) : w857491 r φ ((v602423 r N.o).pow ι) = v602423 r (N.w206993 φ ι) := by
  rw [← w170868]
  exact w544738 r φ ⟨_, N.w217317 ι⟩

theorem w774946 (t φ : ℝ) (A : w502273 N ι) :
    w857491 r t (A.v054060 r) ⊔ v602423 r (N.w206993 φ ι) = w857491 r t (A.v054060 r ⊔ v602423 r (N.w206993 (φ - t) ι)) := by
  have e := A.w338507 r (w621802 N (φ - t) ι)
  rw [w574602] at e
  rw [← e, w107863, w107863]
  refine (r.sup (A.w645380 (-t)) antitone_const).symm.trans (congrArg r.lim (funext fun q => ?_))
  refine Eq.trans ?_ (w263490 (-t) (φ - t) (A.a q)).symm
  rw [sub_neg_eq_add, sub_add_cancel]

variable (h : N.w733139)
include h

theorem v607141 (S : ℕ → r.N.tov747052.Sub ι) (hS : ∀ n, S n ∈ w936059 r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ v602423 r (N.w206993 n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ v602423 r (N.w206993 n ι) = S n := by
  choose D hD e using hS
  have key : ∀ n, D n = D (n + 1) ⊔ N.w206993 n ι := fun n => by
    have m := (N.L ι).sup_mem (hD (n + 1)) (w685977 (n : ℝ))
    have e' : v602423 r (D n) = v602423 r (D (n + 1) ⊔ N.w206993 n ι) := by rw [w947399, e, e]; exact step n
    exact le_antisymm ((w673480 r (w394171 h m)).1 e'.le) ((w673480 r (w394171 h (hD n))).1 e'.ge)
  have ge : ∀ n : ℕ, N.w206993 n ι ≤ D n := fun n => by rw [key n]; exact le_sup_right
  have anti : Antitone D := antitone_nat_of_succ_le fun n => by rw [key n]; exact le_sup_left
  refine ⟨(w502273.w282558 (s := D) ⟨anti, fun q => (w936400 q).trans_le (ge q)⟩ hD).v054060 r, ⟨_, rfl⟩, fun n => ?_⟩
  have tail : ∀ q, n ≤ q → D q ⊔ N.w206993 n ι = D n := fun q hq => by
    induction q, hq using Nat.le_induction with
    | base => exact sup_eq_left.2 (ge n)
    | succ q hq ih =>
      rw [← ih, key q, sup_assoc, sup_eq_right.2 (w135178 (Nat.cast_le.2 hq) : N.w206993 q ι ≤ N.w206993 n ι)]
  rw [← e n]
  exact (r.sup anti antitone_const).symm.trans
    (r.w306640 (fun _ _ hab => sup_le_sup_right (anti hab) _) antitone_const n tail)

def v417229 : v556251 where
  tow738040 := norm r h
  C ι _ := imC r ι
  w455080 ι _ := by
    rintro _ ⟨D, hD, rfl⟩
    exact w134328 r ⟨D, hD⟩
  bot_mem' ι _ := ⟨w502273.v906890, w502273.w721363 r⟩
  w944867 t _ := w479143 r t
  w088030 t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.w636857 B t, A.w742896 B r t⟩
  w576429 S hS T hT := by
    classical
    rw [w416296]
    exact (imC r _).sup_mem (w479143 r _ hS) (w479143 r _ hT)
  w857491 t _ _ := w857491 r t
  w647272 t ι _ := by
    rintro _ ⟨A, rfl⟩
    show w857491 r t (A.v054060 r) ∈ imC r ι
    rw [w107863]
    exact ⟨_, w502273.w251994 r _ (A.w645380 (-t))⟩
  w056433 t ι _ S := by
    obtain ⟨D, rfl⟩ := (w212638 r h ι).surjective S
    show w857491 r t (w212638 r h ι D).1 = (w211715 r h (-t) ι (w212638 r h ι D)).1
    rw [w377684, w357068, w357068]
    exact w544738 r t D
  w181628 t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    show w857491 r t (A.v054060 r) ≤ A.v054060 r
    rw [w107863]
    exact r.mono (A.w645380 _) A.w871493.anti fun q =>
      (h.chain t ht ι _).trans_eq (by rw [← N.shift_add, add_neg_cancel, w535229])
  w774946 t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    dsimp only [norm]
    rw [w103770, w103770]
    exact w774946 r t φ A
  w830435 φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.w180387 r (w621802 N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (w103770 r φ).symm)⟩
  w317171 := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    show r.N.rel (A.v054060 r) (B.v054060 r) = ⨆ φ : ℕ, r.N.rel (A.v054060 r ⊔ B.v054060 r ⊔ w857491 r φ ((v602423 r N.o).pow ι))
      (B.v054060 r ⊔ w857491 r φ ((v602423 r N.o).pow ι))
    refine (A.w482173 B r).trans (iSup_congr fun φ => ?_)
    rw [w103770, sup_assoc, w924590.w899563]
  limit S hS step := by
    dsimp only [norm] at hS step ⊢
    simp only [w103770] at step ⊢
    exact v607141 r h S hS step
  tails := by
    rintro ι _ _ ⟨D, hD, rfl⟩
    dsimp only [norm]
    refine Tendsto.congr (fun φ => ?_) (h.tails D hD)
    rw [w103770, w103770, w974461 r _ (w394171 h (w685977 _)), w974461 r _ (w394171 h hD)]

end w357961.w145762
