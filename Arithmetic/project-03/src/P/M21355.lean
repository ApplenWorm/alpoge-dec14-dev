module

public import P.M17649

@[expose] public section

namespace w357961.v810778
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace w333723

def w528174 (ch : Option Bool) (v v' : Fin 4) : Prop := ch.elim True fun b => w055375 v b = w055375 v' b
def v542655 {E : Type} (m : Option Bool → E → F) (d : Fin 4 → E → F) : Prop :=
  ∀ ch e, m ch e = 1 → ∀ v v', w528174 ch v v' → d v e = d v' e

structure w911996 (St E w227138 Y : Type) where
  mask : St → Option Bool → E → F
  flag : St → w227138 → F
  τ : Fin 4 → St → (Y → F) → (E → F) → SignType × ℤ

namespace w911996
variable {St w598796 E w227138 Y w865836 w688233 ι : Type} [Fintype E] [Fintype w865836] [Fintype w227138] (S : w911996 St E w227138 Y)

def term (i : ℕ) (st : St) (x : Fin 4 → Y → F) : w654877 :=
  ∑ d : Fin 4 → E → F, v777704 (v542655 (S.mask st) d) * ∏ v, mono i (S.τ v st (x v) (d v))
def w123946 (Q : w227138 → ℕ → Prop) (st : w865836 → St) : Prop := ∀ k, Q k (wt fun b => S.flag (st b) k)
def v333374 [Fintype St] (i : ℕ) (Q : w227138 → ℕ → Prop) (x : w865836 → Fin 4 → Y → F) : w654877 :=
  ∑ st : w865836 → St, v777704 (S.w123946 Q st) * ∏ b, S.term i (st b) (x b)
def w142773 (st : w865836 → St) (ch : Option Bool) (p : w865836 × E) : F := S.mask (st p.1) ch p.2
def v042171 (i : ℕ) (v : Fin 4) (st : w865836 → St) (x : w865836 → Y → F) (d : w865836 × E → F) : w654877 :=
  ∏ b, mono i (S.τ v (st b) (x b) fun e => d (b, e))

lemma w852636 (st : w865836 → St) (ch) : wt (S.w142773 st ch) = ∑ b, wt (S.mask (st b) ch) := by
  rw [wt, card_filter, Fintype.sum_prod_type]
  exact sum_congr rfl fun b _ => (card_filter ..).symm

lemma w137522 (i : ℕ) (st : w865836 → St) (x : w865836 → Fin 4 → Y → F) : ∏ b, S.term i (st b) (x b) =
    ∑ d : Fin 4 → w865836 × E → F, v777704 (v542655 (S.w142773 st) d) * ∏ v, S.v042171 i v st (x · v) (d v) := by
  simp only [term, ← w763400]
  refine Fintype.sum_equiv ⟨fun a v p => a p.1 v p.2, fun d b v e => d v (b, e), fun _ => rfl, fun _ => rfl⟩ _ _
    fun a => ?_
  rw [prod_mul_distrib, w781523, prod_comm]
  refine congrArg₂ _ (w279204 ?_) rfl
  exact ⟨fun h ch p => h p.1 ch p.2, fun h b ch e => h ch (b, e)⟩

def v775217 (enc : St → w598796) (dec : w598796 → St) : w911996 w598796 E w227138 Y where
  mask c := S.mask (dec c)
  flag c := S.flag (dec c)
  τ v c x d := if enc (dec c) = c then S.τ v (dec c) x d else (0, 0)

lemma w731220 [Fintype St] [Fintype w598796] {enc : St → w598796} {dec : w598796 → St} (h : ∀ st, dec (enc st) = st) (i Q)
    (x : w865836 → Fin 4 → Y → F) : (S.v775217 enc dec).v333374 i Q x = S.v333374 i Q x := by
  refine (Fintype.sum_of_injective (fun st b => enc (st b)) (fun a a' e => funext fun b => ?_) _ _
    (fun c hc => ?_) fun st => ?_).symm
  · rw [← h (a b), ← h (a' b)]; exact congrArg dec (congrFun e b)
  · obtain ⟨b, hb⟩ : ∃ b, enc (dec (c b)) ≠ c b := by
      by_contra hh
      exact hc ⟨fun b => dec (c b), funext fun b => by_contra fun k => hh ⟨b, k⟩⟩
    rw [prod_eq_zero (mem_univ b), mul_zero]
    simp [term, v775217, hb, w701050]
  · simp only [w123946, term, v775217, h, if_true]

def w683657 (S : w911996 (w688233 → F) E w227138 Y) (v : Fin 4) (y : w688233 ⊕ Y ⊕ E → F) : SignType × ℤ :=
  S.τ v (fun k => y (.inl k)) (fun k => y (.inr (.inl k))) fun k => y (.inr (.inr k))
structure w131981 (S : w911996 (w688233 → F) E w227138 Y) (V : Val) (i : ℕ) : Prop where
  mask : ∀ ch, w331486 V i (v076777 fun c => S.mask c ch)
  flag : w331486 V i (v076777 S.flag)
  τ : ∀ v, w331486 V i (S.w683657 v)

lemma w448773 [Fintype w688233] [Fintype Y] (S : w911996 (w688233 → F) E w227138 Y) {a R : ℕ} (h1 : card w688233 + card w227138 ≤ a)
    (h2 : card w688233 + (card Y + card E) ≤ a) (hR : ∀ v c x d, |(S.τ v c x d).2| ≤ R) :
    ∃ φ : (Fin (a + 8) → F) → SignType × ℤ, (∀ y, |(φ y).2| ≤ R) ∧ ∀ V i, V.v753664 i φ → S.w131981 V i := by
  obtain ⟨φ, w456038, w475049⟩ := w333696 (M := Option Bool ⊕ Unit ⊕ Fin 4) (by simp)
    (Sum.elim (fun ch => ⟨_, v076777 fun c => S.mask c ch⟩) (Sum.elim (fun _ => ⟨_, v076777 S.flag⟩) fun v => ⟨_, S.w683657 v⟩))
    (a := a) (R := R) (by
      rintro (m | m | m)
      · exact (Fintype.card_sum.trans_le (by omega) : card (w688233 ⊕ E) ≤ a)
      · exact (Fintype.card_sum.trans_le h1 : card (w688233 ⊕ w227138) ≤ a)
      · exact (by simpa using h2 : card (w688233 ⊕ Y ⊕ E) ≤ a)) (by
      rintro (m | m | m) y
      · exact (congrArg abs (w346093 _ y)).trans_le (by simp)
      · exact (congrArg abs (w346093 _ y)).trans_le (by simp)
      · exact hR ..)
  exact ⟨φ, w456038, fun V i h => ⟨fun ch => w475049 V i h (.inl ch), w475049 V i h (.inr (.inl ())),
    fun v => w475049 V i h (.inr (.inr v))⟩⟩

section w290404
variable [V : Val] {S : w911996 (w688233 → F) E w227138 Y} {i : ℕ} [Nonempty ι] {cd : (ι → F) → w865836 → w688233 → F}

lemma w199947 (hS : S.w131981 V i) (hc : ∀ b k, w843220 (cd · b k)) (Q : w227138 → ℕ → Prop) :
    w516496 (5000 * (card w227138 + 1) * (card w865836 + 1)) fun x => v777704 (S.w123946 Q (cd x)) := by
  refine w550935 (w678261 hS.flag hc (w624417 fun k : w227138 => w000793 (a := fun x b => x (.inr (b, k)))
    (fun b => w843220.v910903 _) (Q k))) ?_
  rw [Fintype.card_prod]
  nlinarith [Nat.zero_le (card w865836 * card w227138)]

lemma w936706 (hS : S.w131981 V i) (hc : ∀ b k, w843220 (cd · b k)) (v : Fin 4) {y : (ι → F) → w865836 → Y → F}
    (hy : ∀ b k, w843220 (y · b k)) {d : (ι → F) → w865836 × E → F} (hd : ∀ p, w843220 (d · p)) :
    w516496 (card w865836) fun x => S.v042171 i v (cd x) (y x) (d x) :=
  w550935 (w613196 fun b => hS.τ v ι (fun x => Sum.elim (cd x b) (Sum.elim (y x b) fun e => d x (b, e)))
    (by rintro (k | k | k); exacts [hc _ _, hy _ _, hd _])) (by simp)

lemma w356442 (hS : S.w131981 V i) (hc : ∀ b k, w843220 (cd · b k)) {d : (ι → F) → Fin 4 → w865836 × E → F}
    (hd : ∀ v p, w843220 (d · v p)) : w516496 (3 * card w865836 + 51 * card (w865836 × E)) fun x => v777704 (v542655 (S.w142773 (cd x)) (d x)) := by
  have := w624417 fun ch : Option Bool => w678261 (hS.mask ch) hc (w624417 fun p : w865836 × E =>
    w624417 fun v : Fin 4 => w624417 fun v' : Fin 4 => w722664 (w843220.v910903 (.inr p)) ((hd v p).w876644 Sum.inl)
      ((hd v' p).w876644 Sum.inl) fun m a b => m = 1 → w528174 ch v v' → a = b)
  refine w987486 (w550935 this (by simp only [Fintype.card_option, Fintype.card_bool, Fintype.card_fin]; omega))
    fun x => w279204 ⟨fun h ch p v v' hm => h ch p hm v v', fun h ch p hm v v' => h ch p v v' hm⟩

lemma w223075 [Fintype w688233] (hS : S.w131981 V i) (Q : w227138 → ℕ → Prop) {y : (ι → F) → w865836 → Fin 4 → Y → F}
    (hy : ∀ b v k, w843220 (y · b v k)) : w516496 (card (w865836 × w688233) + 5000 * (card w227138 + 2) * (card w865836 + 1) + 55 * card (w865836 × E))
      fun x => S.v333374 i Q (y x) := by
  let A := (ι ⊕ w865836 × w688233) ⊕ Fin 4 × w865836 × E
  have h1 : w516496 _ fun x : A → F => v777704 (v542655 (S.w142773 fun b k => x (.inl (.inr (b, k)))) fun v p => x (.inr (v, p))) *
      ∏ v, S.v042171 i v (fun b k => x (.inl (.inr (b, k)))) (fun b => y (fun j => x (.inl (.inl j))) b v)
        fun p => x (.inr (v, p)) :=
    (w356442 hS (fun _ _ => w843220.v910903 _) fun _ _ => w843220.v910903 _).mul (w613196 fun v => w936706 hS (fun _ _ => w843220.v910903 _) v
      (fun b k => (hy b v k).w876644 fun j => (.inl (.inl j) : A)) fun _ => w843220.v910903 _)
  have h2 := w481191 ((w199947 (ι := ι ⊕ w865836 × w688233) (cd := fun x b k => x (.inr (b, k))) hS (fun _ _ => w843220.v910903 _) Q).mul
    (w481191 h1))
  refine w987486 (w550935 h2 ?_) fun x => ?_
  · rw [Fintype.card_prod (Fin 4)]
    simp only [Fintype.card_fin]
    nlinarith
  · simp only [v333374, w137522, Sum.elim_inl, Sum.elim_inr]
    rw [← w058609]
    refine sum_congr rfl fun c _ => ?_
    rw [← w058609 (A := Fin 4)]
end w290404
end w911996
end w333723
end
end w357961.v810778
