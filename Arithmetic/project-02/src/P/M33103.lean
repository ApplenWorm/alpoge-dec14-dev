module

public import P.M14917
public import P.M23293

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
  w279396 D i p (y false = y true ∧ ∀ k, t (false, k) = t (true, k)) fun st => ∑ a, v777704 (w933563 a st) * ∑ m, ∑ θ, ∑ σ,
    ∏ b, A b (Sum.elim (Sum.elim (Sum.elim a m) θ) (Sum.elim (Sum.elim (y b) σ) t))
abbrev v347674 (b : Bool) : w018871 x w ⊕ w681938 x w := .inl (.inl (.inl (.inl b)))
def w459039 (c : J → Bool ⊕ w613442 → F) (y : J → w433119 x w → F) (t : J → Bool × w433119 x w → F) (v : J → w018871 x w ⊕ w681938 x w → F) : w654877 :=
  v777704 (w071100 c) * (v777704 (∀ j, v j = v (w762674 c j)) *
    ∏ j, v054334 A (c j) (fun k => v j (.inl k)) (fun k => v j (.inr k)) (y j) (t j))

variable {A}
lemma w023484 {R : Type} {a : Bool ⊕ R → F} (h : w573381 a ≤ 1) (k : Bool → ℕ) :
    ∑ st : w599270, v777704 ((fun c => if st = some c then 1 else 0) = k) * v777704 (w933563 a st) =
      (v777704 ((fun c => if a (.inl c) = 1 then 1 else 0) = k) : w654877) := by
  obtain ⟨s, hs⟩ : ∃ s : w599270, ∀ c, a (.inl c) = 1 ↔ s = some c := by
    simp only [w573381, w268307, Fintype.sum_bool] at h
    by_cases h0 : a (.inl false) = 1 <;> by_cases h1 : a (.inl true) = 1
    · simp [h0, h1] at h
    exacts [⟨some false, by simp [h0, h1]⟩, ⟨some true, by simp [h0, h1]⟩, ⟨none, by simp [h0, h1]⟩]
  have e : ∀ st, w933563 a st ↔ st = s := fun st => by
    refine ⟨fun o => ?_, fun o c => by rw [o, ← w279204 (hs c), w200800]⟩
    have o' : ∀ c, s = some c ↔ st = some c := fun c => by rw [← hs, o c, w831236]
    rcases st with _ | b
    · rcases s with _ | b
      exacts [rfl, (o' b).1 rfl]
    · exact ((o' b).2 rfl).symm
  simp only [e, hs, mul_comm _ (v777704 (_ = s)), w967944]

lemma w135658 (h0 : w773527 A) (h1 : w359708 A) (h2 : w672336 A D i p) (y y' : w433119 x w → F) (t t' : Bool × w433119 x w → F) :
    v860484 D i p 1 0 (fun _ : Unit => v777704 (y = y') * w702952 t * w702952 t')
      (fun _ (v : w018871 x w ⊕ w681938 x w → F) =>
        A false (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y fun k => v (.inr k)) t)) *
        (A true (Sum.elim (fun k => v (.inl k)) (Sum.elim (Sum.elim y' fun k => v (.inr k)) t')) * w702952 t'))
      fun _ v c => if v (v347674 c) = 1 then 1 else 0 := by
  refine (v450570 (m' := 0) (v860484.v122109 fun _ : Unit => h2 (cond · y' y) t) (fun _ => w702952 t') (fun _ => (w849728.v777704 _).f670928)
    fun _ => by simpa [w702952] using w345654 _).congr (fun _ => by simp only [w702952, ← w123454, cond]; ring) fun _ k => ?_
  simp only [w995779, Sum.elim_inl, Sum.elim_inr, mul_sum, Fintype.prod_bool, cond, h0 _ _ t' t]
  simp only [sum_comm (s := (univ : Finset w599270))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => sum_congr rfl fun m _ => sum_congr rfl fun θ _ =>
    sum_congr rfl fun σ _ => ?_
  by_cases z : A false (Sum.elim (Sum.elim (Sum.elim (Sum.elim a a') m) θ) (Sum.elim (Sum.elim y σ) t)) = 0
  · simp only [z, mul_zero, zero_mul, sum_const_zero]
  refine (congrArg (· * _) (w023484 (h1 _ _ _ _ _ _ _ z).2.2.2.1 k).symm).trans ?_
  rw [sum_mul]
  exact sum_congr rfl fun st _ => by ring

lemma w809487 (t : Bool × w433119 x w → F) : v860484 D i p 1 0 (fun _ : Unit => w702952 t)
    (fun _ (v : w018871 x w ⊕ w681938 x w → F) => v777704 ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) * w702952 t)
    fun _ v c => if v (v347674 c) = 1 then 1 else 0 := by
  refine ((v860484.const (f := fun _ : Unit => w702952 t) (m := 0) (fun _ => (w849728.v777704 _).f670928)
    fun _ => by simpa [w702952] using w345654 _).mono zero_le_one le_rfl).congr (fun _ => rfl) fun _ k => ?_
  have e : ∀ v : w018871 x w ⊕ w681938 x w → F, ((fun k => v (.inl k)) = 0 ∧ (fun k => v (.inr k)) = 0) ↔ v = 0 := fun v => by
    simp [funext_iff]
  simp only [e, mul_left_comm _ (v777704 (_ = (0 : w018871 x w ⊕ w681938 x w → F))), w967944]
  simp

lemma w208837 (h0 : w773527 A) (h1 : w359708 A) (h2 : w672336 A D i p) (c : J → Bool ⊕ w613442 → F) (y : J → w433119 x w → F)
    (t : J → Bool × w433119 x w → F) :
    v860484 D i p (card J) 0 (fun _ : Unit => v777704 (w071100 c ∧ ∀ i j, v244647 c i j → ∀ k, y i k = y j k) * ∏ j, w702952 (t j))
      (fun _ => w459039 A c y t) fun _ v b => wt fun j => v j (v347674 b) * c j (.inl false) := by
  by_cases w573381 : w071100 c
  swap
  · exact v847551 (fun _ => by simp [w573381]) fun _ _ => by simp [w459039, w573381]
  have h := w315304 c w573381
  let f := fun j (v : w018871 x w ⊕ w681938 x w → F) => v054334 A (c j) (fun k => v (.inl k)) (fun k => v (.inr k)) (y j) (t j)
  let g := fun j => v777704 (c j (.inl true) = 1 → ∀ k, y j k = y (w762674 c j) k) * w702952 (t j)
  have one : ∀ j : {j // v208099 c j}, v860484 D i p 1 0 (fun _ : Unit => g j * if w762674 c j = j then 1 else g (w762674 c j))
      (fun _ v => f j v * if w762674 c j = j then 1 else f (w762674 c j) v)
      fun _ v b => if v (v347674 b) = 1 then 1 else 0 := fun ⟨j, a⟩ => by
    by_cases n : w762674 c j = j
    · simpa only [f, g, v054334, n, w425283 h n, ite_true, ite_false, mul_one, false_imp_iff, w841908, one_mul]
        using w809487 (t j)
    · have k := w506883 h n a
      refine (w135658 h0 h1 h2 (y j) (y (w762674 c j)) (t j) (t (w762674 c j))).congr (fun _ => ?_) fun _ _ => ?_
      · simp only [g, n, k, ite_false, true_imp_iff, (h j).1, ← funext_iff (f := y _)]
        by_cases e : y j = y (w762674 c j) <;> simp [e]
      · simp only [f, v054334, n, k, ite_true, ite_false]
  refine w663743 (n := fun _ v b => ∑ j : {j // v208099 c j}, if v j (v347674 b) = 1 then 1 else 0)
    (((v860484.v227210 one).mono (by simpa using Fintype.card_subtype_le _) (by simp)).congr (fun _ => ?_) fun _ k => ?_)
    fun _ v z => funext fun b => ?_
  · rw [w279204 (and_iff_right w573381), w626446 h, ← w781523, ← prod_mul_distrib, prod_pair (w916718 h)]
  · simp only [w459039, w573381, w841908, one_mul]
    exact w250929 (w916718 h) (fun v : {j // v208099 c j} → w018871 x w ⊕ w681938 x w → F =>
      v777704 ((fun b => ∑ j, if v j (v347674 b) = 1 then 1 else 0) = k)) f
  · have z := fun j => (v928440 h1 (prod_ne_zero_iff.1 (right_ne_zero_of_mul (right_ne_zero_of_mul z)) j
      (mem_univ _))).1.1
    rw [← sum_subtype (univ.filter (v208099 c)) (by simp) fun j => if v j (v347674 b) = 1 then 1 else 0, sum_filter,
      w268307]
    refine sum_congr rfl fun j _ => ?_
    by_cases a : v j (v347674 b) = 1
    · have := not_not.1 fun o => v327271.2 (congrFun (z j o) (.inl (.inl b))) a
      simp [a, v208099, this]
    · simp [v327271.1 a]

end
end w357961.v810778.w787142
