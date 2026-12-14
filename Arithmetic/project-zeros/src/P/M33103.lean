module

public import P.M14917
public import P.M23293
import P.M15760

@[expose] public section

namespace w357961.v810778.w787142
open Finset w933934 Classical
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i : ℕ} {p : w049791} {J w613442 : Type} [Fintype J] [Fintype w613442] (A : w617791 x w)

def w672336 (D i : ℕ) (p : w049791) : Prop := ∀ (y : Bool → w433119 x w → F) t,
  w279396 D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st =>
    ∑ a, v777704 (w933563 a st) * ∑ m, ∑ θ, ∑ σ,
      ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
abbrev v347674 (b : Bool) : w018871 x w ⊕ w681938 x w := .inl (.inl (.inl (.inl b)))
def w459039 (c : J → Bool ⊕ w613442 → F) (y : J → w433119 x w → F) (t : J → Bool × w433119 x w → F)
    (v : J → w018871 x w ⊕ w681938 x w → F) : w654877 :=
  v777704 (w071100 c) * (v777704 (∀ j, v j = v (w762674 c j)) *
    ∏ j, v054334 A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))

variable {A}
lemma w023484 {R : Type} {a : Bool ⊕ R → F} (h : w573381 a ≤ 1) (k : Bool → ℕ) :
    ∑ st : w599270, v777704 ((fun c => if st = some c then 1 else 0) = k) * v777704 (w933563 a st) =
      (v777704 ((fun c => if a (.inl c) = 1 then 1 else 0) = k) : w654877) := by
  obtain ⟨s, hs⟩ := v518328.w159716 (a := Sum.elim (fun c => a (.inl c)) Empty.elim) h
  have hs' : ∀ st, w933563 a st ↔ st = s := hs
  simp only [hs', mul_comm _ (v777704 (_ = s)), w967944, (hs' s).2 rfl _, w831236]

lemma w135658 (h0 : w773527 A) (h1 : w359708 A) (h2 : w672336 A D i p) (y y' : w433119 x w → F)
    (t t' : Bool × w433119 x w → F) :
    v860484 D i p 1 0 (fun _ : Unit => v777704 (y = y') * w702952 t * w702952 t')
      (fun _ (v : w018871 x w ⊕ w681938 x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t')) *
          w702952 t'))
      fun _ v c => if v (v347674 c) = 1 then 1 else 0 := by
  refine (v450570 (m' := 0) (v860484.v122109 fun _ => h2 (fun b => cond b y' y) t) (fun _ => w702952 t')
    (fun _ => (w849728.v777704 _).f670928) fun _ => (w345654 _).trans (by simp)).congr
    (fun _ => by simp only [← w123454, cond_false, cond_true, w702952]; ring) fun _ k => ?_
  conv_lhs => rw [w995779, w995779, w995779]
  simp only [v347674, Sum.elim_inl, Sum.elim_inr, mul_sum, Fintype.prod_bool, cond_true, cond_false,
    sum_comm (s := (univ : Finset w599270))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  rw [h0 _ _ t' t]
  by_cases ha : w573381 a ≤ 1
  · erw [← w023484 ha k, sum_mul]
    exact sum_congr rfl fun st _ => by ring
  · rw [not_not.1 (mt (fun h => (h1 false a m θ y σ t h).2.2.2.1) ha)]
    simp

lemma w809487 (t : Bool × w433119 x w → F) : v860484 D i p 1 0 (fun _ : Unit => w702952 t)
    (fun _ (v : w018871 x w ⊕ w681938 x w → F) =>
      v777704 ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) * w702952 t)
    fun _ v c => if v (v347674 c) = 1 then 1 else 0 := by
  have z (v : w018871 x w ⊕ w681938 x w → F) :
      ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0 := by
    simp only [funext_iff, Pi.zero_apply, Sum.forall (α := w018871 x w) (β := w681938 x w)]
  refine ((v860484.const (f := fun _ : Unit => w702952 t) (m := 0) (fun _ => (w849728.v777704 _).f670928)
    fun _ => (w345654 _).trans (by simp)).mono zero_le_one le_rfl).congr (fun _ => rfl)
    fun _ k => ?_
  simp only [w279204 (z _), mul_left_comm _ (v777704 (_ = (0 : w018871 x w ⊕ w681938 x w → F))), w967944]
  simp [v347674]

lemma w208837 (h0 : w773527 A) (h1 : w359708 A) (h2 : w672336 A D i p) (c : J → Bool ⊕ w613442 → F)
    (y : J → w433119 x w → F) (t : J → Bool × w433119 x w → F) :
    v860484 D i p (card J) 0
      (fun _ : Unit => v777704 (w071100 c ∧ ∀ i j, v244647 c i j → ∀ k, y i k = y j k) * ∏ j, w702952 (t j))
      (fun _ => w459039 A c y t) fun _ v b => wt fun j => v j (v347674 b) * c j (.inl false) := by
  by_cases hV : w071100 c
  swap
  · exact v847551 (fun _ => by simp [hV]) fun _ _ => by simp [w459039, hV]
  have hπ := w315304 c hV
  have pair (j : {j // v208099 c j}) : v860484 D i p 1 0
      (fun _ : Unit => if w762674 c j = j then w702952 (t j) else
        v777704 (y j = y (w762674 c j)) * w702952 (t j) * w702952 (t (w762674 c j)))
      (fun _ (v : w018871 x w ⊕ w681938 x w → F) =>
        v054334 A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j) *
          if w762674 c j = j then 1 else v054334 A (c (w762674 c j)) (fun k => v (.inl k))
            (fun k => v (.inr k)) (y (w762674 c j)) (t (w762674 c j)))
      fun _ v b => if v (v347674 b) = 1 then 1 else 0 := by
    by_cases n : w762674 c j = j
    · exact (w809487 (t j)).congr (fun _ => if_pos n) fun _ k => sum_congr rfl fun v _ => by
        simp [v054334, n, w425283 hπ n]
    · obtain ⟨a1, a2, a3, w560602⟩ := w506883 hπ n j.2
      exact (w135658 h0 h1 h2 (y j) (y (w762674 c j)) (t j) (t (w762674 c j))).congr (fun _ => if_neg n)
        fun _ k => sum_congr rfl fun v _ => by simp [v054334, n, a1, a2, a3, w560602]
  refine w663743 (n := fun _ v b => ∑ j : {j // v208099 c j}, if v j (v347674 b) = 1 then 1 else 0)
    (((v860484.v227210 pair).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr
      (fun _ => ?_) fun _ k => ?_) ?_
  · rw [w279204 (and_iff_right hV), w279204 (w626446 hπ y), ← w781523, ← prod_mul_distrib,
      prod_pair (w916718 hπ)]
    refine prod_congr rfl fun j _ => ?_
    by_cases n : w762674 c j = j
    · simp [n, w425283 hπ n]
    · obtain ⟨a1, -, a3, -⟩ := w506883 hπ n j.2
      have e k : y (w762674 c j) k = y j k ↔ y j k = y (w762674 c j) k := eq_comm
      simp only [if_neg n, (hπ j.1).1, a1, a3, eq_self_iff_true, true_implies, e, funext_iff]
      rw [mul_mul_mul_comm, w123454, and_self, mul_assoc]
  · simp only [w459039, w147641 hV, one_mul]
    exact w250929 (w916718 hπ) (fun (u : _ → _ → F) =>
        v777704 ((fun b => ∑ j, if u j (v347674 b) = 1 then 1 else 0) = k))
      fun j v => v054334 A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  · intro _ v hF
    ext b
    unfold w459039 at hF
    rw [w268307, ← sum_subtype (univ.filter (v208099 c)) (by simp)
      fun j => if v j (v347674 b) = 1 then 1 else 0, sum_filter]
    refine sum_congr rfl fun j _ => ?_
    have mk := (v928440 h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul hF)) j
      (mem_univ _))).1
    rcases w506225 (v j (v347674 b)) with e | e
    · simp [e]
    · have act : c j (.inl true) = 1 := not_not.1 fun o =>
        one_ne_zero (e.symm.trans (congrFun (mk.1 o) (.inl (.inl b))))
      rcases w506225 (c j (.inl false)) with r | r <;> simp [e, r, v208099, act]

end
end w357961.v810778.w787142
