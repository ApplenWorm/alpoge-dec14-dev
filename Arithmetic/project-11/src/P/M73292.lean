module

public import P.M77363

@[expose] public section

open Filter Topology
open scoped ENNReal
noncomputable section
namespace w357961.w145762
open v747052 v747052.Sub
variable {N : w738040.{0} ℤ} {ι κ : Type} [Fintype ι] [Fintype κ]

variable (N ι) in
structure w502273 where
  a : ℕ → N.L ι
  anti : Antitone a
  ge : ∀ q : ℕ, w621802 N q ι ≤ a q

namespace w502273
variable (A B : w502273 N ι) (C : w502273 N κ)

theorem w871493 : w505237 (v929462 N) fun q => (A.a q).1 := ⟨A.anti, fun q => (w936400 q).trans_le (A.ge q)⟩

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
  ⟨fun _ _ hq => sup_le_sup (v146988 t (A.w871493.anti hq)) (C.w871493.anti hq),
    fun q => (C.w871493.ge q).trans le_sup_right⟩

def w122767 (t : Matrix κ ι ℤ) : w502273 N κ :=
  w282558 (A.w057138 C t) fun q => N.w429455 t _ (A.a q).2 _ (C.a q).2

def w636857 (t : Matrix κ ι ℤ) : w502273 N ι :=
  w282558 (A.w871493.v467638 (C.w871493.v663963 t)) fun q => N.w911396 t _ (A.a q).2 _ (C.a q).2

variable (r : v208099 N.tow924590 (v929462 N))

def v054060 : r.N.tov747052.Sub ι := r.lim fun q => (A.a q).1

theorem w251994 (a : ℕ → N.L ι) (h : Antitone a) : (w789016 a h).v054060 r = r.lim fun q => (a q).1 := by
  rw [← r.w914642 w019171 (A := fun q => (a q).1) h]
  simp only [w936400]
  rfl

theorem w721363 : (v906890 : w502273 N ι).v054060 r = ⊥ := by
  rw [← r.bot, ← r.w914642 w019171 antitone_const]
  simp only [w936400, bot_sup_eq]
  rfl

theorem w338507 (D : N.L ι) : (A.w516966 D).v054060 r = A.v054060 r ⊔ v602423 r D.1 := r.sup A.w871493.anti antitone_const

theorem w177408 (t : Matrix κ ι ℤ) : (A.w122767 C t).v054060 r = (A.v054060 r).map t ⊔ C.v054060 r := by
  rw [v054060, v054060, v054060, ← r.map t A.w871493.anti]
  exact r.sup (fun _ _ hq => v146988 t (A.w871493.anti hq)) C.w871493.anti

theorem w742896 (t : Matrix κ ι ℤ) : (A.w636857 C t).v054060 r = A.v054060 r ⊓ (C.v054060 r).v663963 t := by
  rw [v054060, v054060, v054060, ← r.comap t C.w871493]
  exact r.inf A.w871493 (C.w871493.v663963 t)

theorem w645380 (s : ℝ) : Antitone fun q => N.shift s ι (A.a q) := fun _ _ hq => (N.shift s ι).monotone (A.anti hq)

def w866501 (s : ℝ) : r.N.tov747052.Sub ι := r.lim fun q => (N.shift s ι (A.a q)).1

variable {A B} in
theorem w563698 (s : ℝ) (h : A.v054060 r ≤ B.v054060 r) : A.w866501 r s ≤ B.w866501 r s := by
  refine r.v414092 (A.w645380 s) (B.w645380 s) fun q => ?_
  refine w924590.w623087.w848808 (r.w232893 A.w871493.anti B.w871493.anti h q) (.of_forall fun q' => ?_)
  rw [B.w871493.w914642, ← N.w067730 s]
  exact N.w895721 _ le_sup_left

theorem w180387 (D : N.L ι) : ∃ b ∈ N.L ι, v602423 r b = A.v054060 r ⊔ v602423 r D.1 := by
  obtain ⟨b, hb, le, lim⟩ := w078645 (fun q => ((A.w516966 D).a q).2) (A.w516966 D).w871493.anti D fun _ => le_sup_right
  refine ⟨b, hb, ?_⟩
  rw [← w338507]
  exact le_antisymm (r.mono antitone_const (A.w516966 D).w871493.anti le)
    (r.v414092 (A.w516966 D).w871493.anti antitone_const fun q =>
      w924590.w623087.w848808 lim (.of_forall fun _ => N.w895721 _ le_sup_left))

theorem w482173 : r.N.rel (A.v054060 r) (B.v054060 r) = ⨆ φ : ℕ, r.N.rel (A.v054060 r) (B.v054060 r ⊔ v602423 r (N.w206993 φ ι)) := by
  refine le_antisymm ?_ (iSup_le fun φ => r.N.w895721 _ le_sup_left)
  rw [v054060, v054060, r.rel A.w871493.anti B.w871493.anti]
  refine iSup_mono fun q => ?_
  rw [v602423, ← r.sup B.w871493.anti antitone_const,
    r.rel A.w871493.anti fun _ _ h => sup_le_sup_right (B.w871493.anti h) _]
  refine le_iSup_of_le q (iInf_mono fun q' => N.w895721 _ ?_)
  simp only [w936400, sup_assoc, sup_idem, le_refl]
end w502273

variable (r : v208099 N.tow924590 (v929462 N))

theorem v088550 : SupClosed (Set.range fun A : w502273 N ι => A.v054060 r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.w122767 B 1, by simp only [w502273.w177408, Sub.v117787]⟩

theorem v163538 : InfClosed (Set.range fun A : w502273 N ι => A.v054060 r) := by
  classical
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  exact ⟨A.w636857 B 1, by simp only [w502273.w742896, w814341]⟩

def imC (ι : Type) [Fintype ι] : Sublattice (r.N.tov747052.Sub ι) :=
  ⟨Set.range fun A : w502273 N ι => A.v054060 r, v088550 r, v163538 r⟩

theorem w479143 (t : Matrix κ ι ℤ) {S : r.N.tov747052.Sub ι} (hS : S ∈ imC r ι) : S.map t ∈ imC r κ := by
  obtain ⟨A, rfl⟩ := hS
  exact ⟨A.w122767 .v906890 t, by simp only [w502273.w177408, w502273.w721363, sup_bot_eq]⟩

open Classical in
def w857491 (t : ℝ) (S : r.N.tov747052.Sub ι) : r.N.tov747052.Sub ι :=
  if h : ∃ A : w502273 N ι, A.v054060 r = S then h.choose.w866501 r (-t) else S

theorem w107863 (t : ℝ) (A : w502273 N ι) : w857491 r t (A.v054060 r) = A.w866501 r (-t) := by
  have h : ∃ B : w502273 N ι, B.v054060 r = A.v054060 r := ⟨A, rfl⟩
  rw [w857491, dite_eq_left h]
  exact le_antisymm (w502273.w563698 r _ h.choose_spec.le) (w502273.w563698 r _ h.choose_spec.ge)

theorem w544738 (t : ℝ) (A : N.L ι) : w857491 r t (v602423 r A.1) = v602423 r (N.shift (-t) ι A).1 := by
  let B : w502273 N ι := .w789016 (fun _ => A) antitone_const
  rw [show v602423 r A.1 = B.v054060 r from (w502273.w251994 r _ _).symm, w107863]
  have e : ∀ q : ℕ, (N.shift (-t) ι (B.a q)).1 = (N.shift (-t) ι A).1 ⊔ N.w206993 (q - -t) ι :=
    fun q => w263490 _ _ A
  refine le_antisymm (r.v240377 (B.w645380 _) antitone_const fun q => ⟨q + ⌈-t⌉₊, ?_⟩)
    (r.mono antitone_const (B.w645380 _) fun q => le_sup_left.trans (e q).ge)
  rw [e, w936400]
  refine sup_le_sup_left (w135178 ?_) _
  push_cast
  linarith [Nat.le_ceil (-t)]

theorem w103770 (φ : ℝ) : w857491 r φ ((v602423 r N.o).pow ι) = v602423 r (N.w206993 φ ι) := by
  rw [← w170868]
  exact w544738 r φ ⟨_, N.w217317 ι⟩

theorem w774946 (t φ : ℝ) (A : w502273 N ι) :
    w857491 r t (A.v054060 r) ⊔ v602423 r (N.w206993 φ ι) = w857491 r t (A.v054060 r ⊔ v602423 r (N.w206993 (φ - t) ι)) := by
  rw [← w574602 (φ - t), ← w502273.w338507, w107863, w107863, w502273.w866501, w502273.w866501, v602423,
    ← r.sup (A := fun q => (N.shift (-t) ι (A.a q)).1) (A.w645380 _) antitone_const]
  refine congrArg _ (funext fun q => ?_)
  rw [show (A.w516966 (w621802 N (φ - t) ι)).a q = A.a q ⊔ w621802 N (φ - t) ι from rfl, w263490,
    show φ - t - -t = φ by ring]

variable (h : N.w733139)
include h

theorem v607141 (S : ℕ → r.N.tov747052.Sub ι) (hS : ∀ n, S n ∈ w936059 r h ι)
    (step : ∀ n, S n = S (n + 1) ⊔ v602423 r (N.w206993 n ι)) : ∃ T ∈ imC r ι, ∀ n : ℕ, T ⊔ v602423 r (N.w206993 n ι) = S n := by
  choose a ha e using hS
  have w979995 : ∀ n, a n = a (n + 1) ⊔ N.w206993 n ι := fun n => by
    have e' : v602423 r (a n) = v602423 r (a (n + 1) ⊔ N.w206993 n ι) := by rw [w947399, e, e, ← step]
    exact le_antisymm
      ((w673480 r (w394171 h ((N.L ι).supClosed (ha _) (w685977 _)))).1 e'.le)
      ((w673480 r (w394171 h (ha n))).1 e'.ge)
  have tow : w505237 (v929462 N) a := ⟨antitone_nat_of_succ_le fun q => le_sup_left.trans (w979995 q).ge,
    fun q => (w936400 q).le.trans (le_sup_right.trans (w979995 q).ge)⟩
  let A : w502273 N ι := .w282558 tow ha
  refine ⟨_, ⟨A, rfl⟩, fun n => ?_⟩
  rw [← w574602, ← w502273.w338507, ← e]
  refine r.w306640 (A.w516966 _).w871493.anti antitone_const n fun q hq => ?_
  change a q ⊔ N.w206993 n ι = a n
  induction q, hq using Nat.le_induction with
  | base => exact sup_eq_left.2 ((w936400 n).ge.trans (tow.ge n))
  | succ q hq ih => rw [← ih, w979995 q, sup_assoc, sup_eq_right.2 (w135178 (Nat.cast_le.2 hq))]

def v417229 : v556251 where
  tow738040 := norm r h
  C ι _ := imC r ι
  w455080 ι _ := by
    rintro _ ⟨A, hA, rfl⟩
    exact ⟨.w789016 (fun _ => ⟨A, hA⟩) antitone_const, w502273.w251994 r _ _⟩
  bot_mem' ι _ := ⟨.v906890, w502273.w721363 r⟩
  w944867 t _ := w479143 r t
  w088030 t := by
    rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    exact ⟨A.w636857 B t, A.w742896 B r t⟩
  w576429 S hS T hT := by
    classical
    rw [w416296]
    exact (imC r _).supClosed (w479143 r _ hS) (w479143 r _ hT)
  w857491 t _ _ := w857491 r t
  w647272 t ι _ := by
    rintro _ ⟨A, rfl⟩
    exact ⟨.w789016 _ (A.w645380 (-t)), (w502273.w251994 r _ _).trans (w107863 r t A).symm⟩
  w056433 t ι _ S := by
    obtain ⟨A, rfl⟩ := (w212638 r h ι).surjective S
    exact (w544738 r t A).trans (w282827 r h (-t) A rfl).symm
  w181628 t ht ι _ := by
    rintro _ ⟨A, rfl⟩
    refine (w107863 r t A).trans_le (r.mono (A.w645380 _) A.w871493.anti fun q => ?_)
    have := h.chain t ht ι (N.shift (-t) ι (A.a q))
    rwa [← N.shift_add, add_neg_cancel, w535229] at this
  w774946 t φ ι _ := by
    rintro _ ⟨A, rfl⟩
    exact (congrArg _ (w103770 r φ)).trans ((w774946 r t φ A).trans (congrArg (fun X => w857491 r t (_ ⊔ X)) (w103770 r _).symm))
  w830435 φ ι _ := by
    rintro _ ⟨A, rfl⟩
    obtain ⟨b, hb, e⟩ := A.w180387 r (w621802 N φ ι)
    exact ⟨b, hb, e.trans (congrArg _ (w103770 r φ).symm)⟩
  w317171 := by
    rintro ι _ _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
    refine (A.w482173 B r).trans (iSup_congr fun φ => ?_)
    rw [← w103770, ← r.N.w899563, ← sup_assoc]
    rfl
  limit S hS step := by
    obtain ⟨T, hT, e⟩ := v607141 r h S hS fun n => (step n).trans (congrArg _ (w103770 r n))
    exact ⟨T, hT, fun n => (congrArg _ (w103770 r n)).trans (e n)⟩
  tails := by
    rintro ι _ _ ⟨A, hA, rfl⟩
    refine (h.tails A hA).congr fun φ => ?_
    rw [← w974461 r A (w394171 h (w685977 _)), ← w974461 r _ (w394171 h hA), ← w103770, ← w103770]
    rfl

end w357961.w145762
