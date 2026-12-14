module

public import P.M55193
public import P.M72641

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

namespace w432953
variable [Val] {J J' w613442 P Y W₀ W₁ : Type} [Fintype J] [Fintype J']

def w642591 (j : J') : ℕ := Fintype.equivFin J' j

lemma w229191 (j : J') : w642591 j < card J' := (Fintype.equivFin J' j).2
lemma w309424 {i j : J'} (h : w642591 i = w642591 j) : i = j := (Fintype.equivFin J').injective (Fin.ext h)
lemma w747880 {n : ℕ} (h : n < card J') : ∃ j : J', w642591 j = n :=
  ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [w642591]⟩

def w799123 (cd : ℕ → w613442 → F) (S : J → Prop) (j : J) : Bool ⊕ w613442 → F :=
  Sum.elim (fun b => cond b (v777704 (S j)) 0) (cd (v857391 S j))
def w060179 (cd : ℕ → w613442 → F) (S : J → Prop) (j : J') : Bool ⊕ w613442 → F :=
  Sum.elim (fun b => cond b (v777704 (w642591 j < v990159 S)) 1) (cd (w642591 j))
def w678231 (cd : ℕ → w613442 → F) (c : J → Bool ⊕ w613442 → F) (c' : J' → Bool ⊕ w613442 → F) : Prop :=
  c = w799123 cd (fun j => c j (.inl true) = 1) ∧ c' = w060179 cd fun j => c j (.inl true) = 1
def w868128 (c : J → Bool ⊕ w613442 → F) (c' : J' → Bool ⊕ w613442 → F) (v : J → Y) (v' : J' → Y) : Prop :=
  w394501 (fun i => Sum.elim c c' i (.inl true) = 1) (fun i => Sum.elim c c' i (.inl false))
    (fun i k => Sum.elim c c' i (.inr k)) (Sum.elim v v')

variable {cd : ℕ → w613442 → F} {S : J → Prop}

lemma w958546 (c : J → Bool ⊕ w613442 → F) (c' : J' → Bool ⊕ w613442 → F) :
    w678231 cd c c' ∧ (∀ j, c j (.inl true) = 1 ↔ S j) ↔ c = w799123 cd S ∧ c' = w060179 cd S := by
  constructor
  · rintro ⟨h, e⟩
    rwa [w678231, funext fun j => propext (e j)] at h
  · rintro ⟨rfl, rfl⟩
    have e : ∀ j, w799123 cd S j (.inl true) = 1 ↔ S j := fun j => w831236
    exact ⟨by rw [w678231, funext fun j => propext (e j)]; exact ⟨rfl, rfl⟩, e⟩

lemma w577223 (hS : v990159 S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v : J → Y)
    (v' : J' → Y) : w868128 (w799123 cd S) (w060179 cd S) v v' ↔ ∀ j j', S j → v857391 S j = w642591 j' → v j = v' j' := by
  have lt : ∀ j, S j → v857391 S j < card J' := fun j h => (w860225 h).trans_le hS
  simp only [w868128, w394501, Sum.forall, Sum.exists, Sum.elim_inl, Sum.elim_inr, w799123, w060179, cond, w831236]
  constructor
  · rintro ⟨H, -⟩ j j' a e
    obtain ⟨m, -, -, r, -⟩ | ⟨m, -, -, -, q, -, u⟩ := H j a
    · exact absurd rfl r
    · obtain h | h := u j' (e ▸ w860225 a) (by rw [e])
      · exact absurd h (by simp)
      · rw [q, Sum.inr.inj h]
  · intro H
    refine ⟨fun j a => ?_, fun j' a => ?_⟩
    · obtain ⟨j', e⟩ := w747880 (lt j a)
      refine .inr ⟨j', e ▸ w860225 a, by rw [e], zero_ne_one, H j j' a e.symm, fun i b t => ?_, fun i b t => ?_⟩
      · exact .inl (congrArg _ (w165958 b a (hcd _ (lt j a) _ (lt i b) t).symm))
      · exact .inr (congrArg _ (w309424 ((hcd _ (lt j a) _ (w229191 i) t).symm.trans e.symm)))
    · obtain ⟨j, b, e⟩ := w557839 a
      refine .inl ⟨j, b, by rw [e], one_ne_zero, (H j j' b e).symm, fun i b' t => ?_, fun i b' t => ?_⟩
      · exact .inr (congrArg _ (w165958 b' b ((hcd _ (w229191 j') _ (lt i b') t).symm.trans e.symm)))
      · exact .inl (congrArg _ (w309424 (hcd _ (w229191 j') _ (w229191 i) t).symm))

lemma w486799 [Fintype Y] [Zero Y] (hS : v990159 S ≤ card J') (p : J → Y) (V : Y → w654877) :
    ∑ y : J' → Y, v777704 (∀ j j', S j → v857391 S j = w642591 j' → p j = y j') *
      ∏ j', (if w642591 j' < v990159 S then V (y j') else v777704 (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have one : ∀ j' : J', ∑ v : Y, v777704 (∀ j, S j → v857391 S j = w642591 j' → p j = v) *
      (if w642591 j' < v990159 S then V v else v777704 (v = 0)) =
      (v201439 S (w642591 j')).elim 1 fun j => if S j then V (p j) else 1 := fun j' => by
    rcases e : v201439 S (w642591 j') with _ | j
    · have h := w524638.1 e
      have : ∀ v, ∀ j, S j → v857391 S j = w642591 j' → p j = v := fun v j a b => absurd (w860225 a) (b ▸ h.not_gt)
      simpa [w147641 (this _), h.not_gt] using w967944 (K := w654877) (0 : Y) fun _ => 1
    · obtain ⟨a, b⟩ := w324936.1 e
      have : ∀ v, (∀ i, S i → v857391 S i = w642591 j' → p i = v) ↔ p j = v := fun v =>
        ⟨fun h => h j a b, fun h i a' b' => by rwa [w165958 a' a (b'.trans b.symm)]⟩
      have l : w642591 j' < v990159 S := b ▸ w860225 a
      simp [this, l, a]
  rw [← w973816 (fun j' : J' => v201439 S (w642591 j')) _ fun j h => ?_]
  · simp only [← one, ← w763400]
    refine sum_congr rfl fun y _ => ?_
    rw [prod_mul_distrib, w781523, w279204 forall_comm]
  · have a : S j := by_contra fun a => h (by simp [a])
    obtain ⟨j', e⟩ := w747880 ((w860225 a).trans_le hS)
    exact ⟨j', w324936.2 ⟨a, e.symm⟩, fun i q => w309424 ((w324936.1 q).2.symm.trans e.symm)⟩

def w117493 (w283858 : (P ⊕ W₀ → F) → w654877) (a : F) (p : P → F) (w : W₀ → F) : w654877 :=
  if a = 1 then v777704 (w = 0) else w283858 (Sum.elim p w)
def w346881 (w283858 : (P ⊕ W₀ → F) → w654877) (a : F) (p : P → F) (w : W₀ → F) : w654877 :=
  if a = 1 then w283858 (Sum.elim p w) else v777704 (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype w613442]

lemma w483618 (w283858 : (P ⊕ W₀ → F) → w654877) {E : (W₀ → F) → w654877} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, w117493 w283858 (v777704 s) p w * E w = if s then 1 else ∑ w, w283858 (Sum.elim p w) * E w := by
  by_cases a : s <;> simp [w117493, a, h]
lemma w279680 (w283858 : (P ⊕ W₀ → F) → w654877) {E : (W₀ → F) → w654877} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, w346881 w283858 (v777704 s) p w * E w = if s then ∑ w, w283858 (Sum.elim p w) * E w else v777704 (p = 0) := by
  by_cases a : s
  · simp [w346881, a]
  · by_cases b : p = 0 <;> simp [w346881, a, b, h]

def w917848 (cd : ℕ → w613442 → F) (R₀ : (P ⊕ W₀ → F) → w654877) (R₁ : (P ⊕ W₁ → F) → w654877) (S : J → Prop) (p : J → P → F)
    (c : J → Bool ⊕ w613442 → F) (c' : J' → Bool ⊕ w613442 → F) (y : J' → P → F) (w : J → W₀ → F) (w' : J' → W₁ → F) : w654877 :=
  v777704 (w678231 cd c c') * ((∏ j, v777704 (c j (.inl true) = 1 ↔ S j) * w117493 R₀ (c j (.inl true)) (p j) (w j)) *
    ∏ j', w346881 R₁ (c' j' (.inl true)) (y j') (w' j'))

theorem w078902 (hS : v990159 S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b)
    (R₀ : (P ⊕ W₀ → F) → w654877) (R₁ : (P ⊕ W₁ → F) → w654877) {E₀ : (W₀ → F) → w654877} {E₁ : (W₁ → F) → w654877} (h₀ : E₀ 0 = 1)
    (h₁ : E₁ 0 = 1) {w312279 : (P → F) → Y} (hp : w312279.Injective) (p : J → P → F) :
    ∑ c, ∑ c' : J' → Bool ⊕ w613442 → F, ∑ y, ∑ w, ∑ w', w917848 cd R₀ R₁ S p c c' y w w' *
      (v777704 (w868128 c c' (fun j => w312279 (p j)) fun j => w312279 (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      ∏ j, if S j then ∑ w, R₁ (Sum.elim (p j) w) * E₁ w else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w := by
  have split : ∀ c (c' : J' → Bool ⊕ w613442 → F) y w w', w917848 cd R₀ R₁ S p c c' y w w' *
      (v777704 (w868128 c c' (fun j => w312279 (p j)) fun j => w312279 (y j)) * ((∏ j, E₀ (w j)) * ∏ j, E₁ (w' j))) =
      v777704 (c = w799123 cd S) * (v777704 (c' = w060179 cd S) * (v777704 (w868128 c c' (fun j => w312279 (p j)) fun j => w312279 (y j)) *
        ((∏ j, w117493 R₀ (c j (.inl true)) (p j) (w j) * E₀ (w j)) *
          ∏ j, w346881 R₁ (c' j (.inl true)) (y j) (w' j) * E₁ (w' j)))) := fun c c' y w w' => by
    rw [← mul_assoc (v777704 (c = _)), w123454, ← w279204 (w958546 c c'), ← w123454]
    simp only [w917848, prod_mul_distrib, w781523]
    ring
  simp only [split, ← mul_sum, ← sum_mul, w967944]
  rw [w763400 fun j w => w117493 R₀ (w799123 cd S j (.inl true)) (p j) w * E₀ w]
  simp only [fun y : J' → P → F => w763400 fun j w => w346881 R₁ (w060179 cd S j (.inl true)) (y j) w * E₁ w]
  simp only [w577223 hS hcd, hp.eq_iff, w799123, w060179, Sum.elim_inl, cond, w483618 _ h₀, w279680 _ h₁,
    mul_left_comm (v777704 _), ← mul_sum]
  rw [w486799 hS p fun v => ∑ w, R₁ (Sum.elim v w) * E₁ w, ← prod_mul_distrib]
  exact prod_congr rfl fun j _ => by split_ifs <;> simp

end w432953
end
end w357961.v810778
