module

public import P.M33103
import P.M03968

@[expose] public section

namespace w357961.v810778.w787142
open Finset w933934 Classical
open W (F)
open Comp (w843220)
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
variable [Val]

variable {x w D i s u m : ℕ} {p : w049791} {J w613442 T : Type} [Fintype J] [Fintype w613442] [Fintype T]
  (A : w617791 x w) (w859874 : w547491 J w613442 T x w) (w368920 : w613442 ↪ T) (em : w704268 x ↪ Fin w) (c : J → Bool ⊕ w613442 → F)
  (y : J → w433119 x w → F) (t : J → Bool × w433119 x w → F)

def w389865 (u : J → w018871 x w → F) (σ : J → w681938 x w → F) : w654877 := ∏ j, v054334 A (c j) (u j) (σ j) (y j) (t j)
def v394223 (u : J → w018871 x w → F) (σ : J → w681938 x w → F) (Y : w227138 x → w468266 J T x w → F) : w654877 :=
  w389865 A c y t u σ * ∏ κ, v159054 w859874 c (fun j k => u j (.inl k)) σ κ (Y κ)
def w550917 (u : J → w018871 x w → F) (Y : w227138 x → w468266 J T x w → F) : w654877 :=
  (∏ o, w682678 (v754230 w368920 em c u o)) * ∏ κ, w682678 (Y κ)
def w320810 (D i : ℕ) (p : w049791) (u m : ℕ) : Prop := ∀ (κ : Fin (x + 2)) (c : J × (Bool ⊕ w613442) → F),
  w071100 (fun j k => c (j, k)) → v860484 D i p u m
    (fun z : J × w433119 κ w → F =>
      v777704 (∀ a b, v244647 (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => w859874 κ (Sum.elim (Sum.elim c z) y) * w682678 y) fun _ y => w876548 y

variable {A c y t}
lemma w024482 (h1 : w359708 A) {u σ} (h : w389865 A c y t u σ ≠ 0) (j : J) :
    w268656 (c j (.inl true)) (fun k => u j (.inl k)) ∧
    (∀ r i, u j (.inl (.inl r)) = 0 → u j (.inr (r, i)) = 0) ∧
    ∀ h c i, u j (.inl (.inr (h, c))) = 0 → σ j (h, ⟨c, i⟩) = 0 :=
  v928440 h1 fun e => h (prod_eq_zero (mem_univ j) e)

lemma w154321 (h1 : w359708 A) (u σ Y) : v394223 A w859874 c y t u σ Y * w550917 w368920 em c u Y =
    v777704 (w071100 c ∧ ∀ j, u j = u (w762674 c j)) * w389865 A c y t u σ *
      ∏ κ, v159054 w859874 c (fun j k => u j (.inl k)) σ κ (Y κ) * w682678 (Y κ) := by
  by_cases h : w389865 A c y t u σ = 0
  · simp [v394223, h]
  rw [v394223, w550917, w617724 w368920 em fun j => ⟨(w024482 h1 h j).1, (w024482 h1 h j).2.1⟩,
    prod_mul_distrib]
  ring

lemma w153362 {a : w654877} {r : ℝ} (h : w225675 D a ≤ r) (q : Prop) : w225675 D (a * v777704 q) ≤ r := by
  rw [mul_comm]
  exact v518328.w406323.trans h
lemma w536514 {I : Type} [Fintype I] {f : I → w654877} {n : ℕ} (h : ∀ j, w225675 D (f j) ≤ 2 ^ n) :
    w225675 D (∏ j, f j) ≤ 2 ^ (card I * n) :=
  v518328.w536514 h

lemma w797484 (hA : ∀ b y, w988864 i (i + 1) (A b y) ∧ w225675 D (A b y) ≤ 2 ^ (2 * s)) (u σ) :
    w988864 i (i + 1) (w389865 A c y t u σ) ∧ w225675 D (w389865 A c y t u σ) ≤ 2 ^ (card J * (2 * s)) := by
  have h j : w988864 i (i + 1) (v054334 A (c j) (u j) (σ j) (y j) (t j)) ∧
      w225675 D (v054334 A (c j) (u j) (σ j) (y j) (t j)) ≤ 2 ^ (2 * s) := by
    unfold v054334 w702952
    split_ifs
    · exact hA _ _
    · exact ⟨(hA _ _).1.mul (w849728.v777704 _).f670928, w153362 (hA _ _).2 _⟩
    · rw [w123454]
      exact ⟨(w849728.v777704 _).f670928, (w345654 _).trans (one_le_pow₀ one_le_two)⟩
  exact ⟨w988864.v227210 fun j _ => (h j).1, w536514 fun j => (h j).2⟩

lemma w651230 (h1 : w359708 A) (hA : ∀ b y, w988864 i (i + 1) (A b y) ∧ w225675 D (A b y) ≤ 2 ^ (2 * s))
    (h3 : w320810 w859874 D (i + 1) p u m) (U : J → w018871 x w → F) (σ : J → w681938 x w → F) :
    v860484 D (i + 1) p (card (w227138 x) * u) (card J * (2 * s) + card (w227138 x) * m)
      (fun _ : Unit => v777704 (w071100 c ∧ ∀ j, U j = U (w762674 c j)) * w389865 A c y t U σ *
        v777704 (∀ j, σ j = σ (w762674 c j)))
      (fun _ (Y : w227138 x → w468266 J T x w → F) => v777704 (w071100 c ∧ ∀ j, U j = U (w762674 c j)) * w389865 A c y t U σ *
        ∏ κ, v159054 w859874 c (fun j k => U j (.inl k)) σ κ (Y κ) * w682678 (Y κ))
      fun _ Y b => ∑ κ, w876548 (Y κ) b := by
  by_cases h0 : v777704 (w071100 c ∧ ∀ j, U j = U (w762674 c j)) * w389865 A c y t U σ = 0
  · exact v847551 (fun _ => by rw [h0, zero_mul]) fun _ _ => by rw [h0, zero_mul]
  have w573381 := w703454 (left_ne_zero_of_mul h0)
  have hi := w315304 c w573381.1
  have z := w024482 h1 (right_ne_zero_of_mul h0)
  have e j : (fun k => U j (.inl k)) = fun k => U (w762674 c j) (.inl k) := by rw [w573381.2 j]
  rw [w279204 (w929645 hi (fun j => (z j).1) (fun j => (z j).2.2) e), ← w781523]
  exact v450570 (v860484.v227210 fun κ : w227138 x => w962895 (h3 κ.2 _ (w200995 (L := Unit) hi
      (fun j => (z j).1) e κ).1) fun q => σ q.1 (κ.1, ⟨κ.2, q.2⟩)) _
    (fun _ => (w849728.v777704 _).f670928.mul ((w797484 hA U σ).1.mono (Nat.zero_le _) le_rfl))
    fun _ => v518328.w406323.trans (w797484 hA U σ).2

lemma w422105 (h1 : w359708 A) (hA : ∀ b y, w988864 i (i + 1) (A b y) ∧ w225675 D (A b y) ≤ 2 ^ (2 * s))
    (h3 : w320810 w859874 D (i + 1) p u m) (v : J → w018871 x w ⊕ w681938 x w → F) :
    v860484 D (i + 1) p (card (w227138 x) * u) (card J * (2 * s) + card (w227138 x) * m)
      (fun _ : Unit => w459039 A c y t v)
      (fun _ Y => v394223 A w859874 c y t (fun j k => v j (.inl k)) (fun j k => v j (.inr k)) Y *
        w550917 w368920 em c (fun j k => v j (.inl k)) Y) fun _ Y b => ∑ κ, w876548 (Y κ) b := by
  refine (w651230 w859874 h1 hA h3 (fun j k => v j (.inl k)) fun j k => v j (.inr k)).congr
    (fun _ => ?_) fun _ _ => sum_congr rfl fun Y _ => congrArg _ (w154321 w859874 w368920 em h1 _ _ Y)
  simp only [w459039, w389865, ← w123454, funext_iff, Sum.forall, forall_and]
  ring

end
end w357961.v810778.w787142
