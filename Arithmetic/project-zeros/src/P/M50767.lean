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

lemma w229191 (j : J') : w642591 j < card J' := by
  exact (Fintype.equivFin J' j).2
lemma w309424 {i j : J'} (h : w642591 i = w642591 j) : i = j := by
  exact (Fintype.equivFin J').injective (Fin.ext h)
lemma w747880 {n : ℕ} (h : n < card J') : ∃ j : J', w642591 j = n := by
  exact ⟨(Fintype.equivFin J').symm ⟨n, h⟩, by simp [w642591]⟩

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
  have key : ∀ c : J → Bool ⊕ w613442 → F, (∀ j, c j (.inl true) = 1 ↔ S j) → (fun j => c j (.inl true) = 1) = S :=
    fun c h => funext fun j => propext (h j)
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    rw [key c h3] at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    have h3 : ∀ j, w799123 cd S j (.inl true) = 1 ↔ S j := fun j => by simp [w799123, w123014]
    exact ⟨⟨by rw [key _ h3], by rw [key _ h3]⟩, h3⟩

lemma w577223 (hS : v990159 S ≤ card J') (hcd : ∀ a < card J', ∀ b < card J', cd a = cd b → a = b) (v : J → Y)
    (v' : J' → Y) : w868128 (w799123 cd S) (w060179 cd S) v v' ↔ ∀ j j', S j → v857391 S j = w642591 j' → v j = v' j' := by
  have act : ∀ q : Prop, (v777704 q : F) = 1 → q := fun q h => by rwa [w123014] at h
  have hN : ∀ j, S j → v857391 S j < card J' := fun j hj => (w860225 hj).trans_le hS
  constructor
  · intro H j j' hj e
    obtain ⟨i, -, ht, hr, w573381, -⟩ := H (.inl j) (show (v777704 (S j) : F) = 1 from w147641 hj)
    rcases i with i | i
    · exact (hr rfl).elim
    · have ht' : cd (v857391 S j) = cd (w642591 i) := ht
      obtain rfl : i = j' := w309424 ((hcd _ (hN j hj) _ (w229191 i) ht').symm.trans e)
      exact w573381
  · intro H i hi
    rcases i with j | j'
    · have hj : S j := act (S j) hi
      obtain ⟨j', hj'⟩ := w747880 (hN j hj)
      refine ⟨.inr j', show (v777704 (w642591 j' < v990159 S) : F) = 1 from w147641 (hj' ▸ w860225 hj),
        show cd (v857391 S j) = cd (w642591 j') by rw [hj'], show (0 : F) ≠ 1 from zero_ne_one, H j j' hj hj'.symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' : S k := act (S k) hk
        have ht' : cd (v857391 S j) = cd (v857391 S k) := ht
        exact .inl (congrArg _ (w165958 hk' hj (hcd _ (hN j hj) _ (hN k hk') ht').symm))
      · have ht' : cd (v857391 S j) = cd (w642591 k) := ht
        exact .inr (congrArg _ (w309424 ((hcd _ (hN j hj) _ (w229191 k) ht').symm.trans hj'.symm)))
    · obtain ⟨j, hj, e⟩ := w557839 (act (w642591 j' < v990159 S) hi)
      refine ⟨.inl j, show (v777704 (S j) : F) = 1 from w147641 hj,
        show cd (w642591 j') = cd (v857391 S j) by rw [e], show (1 : F) ≠ 0 from one_ne_zero, (H j j' hj e).symm, ?_⟩
      rintro (k | k) hk ht
      · have hk' : S k := act (S k) hk
        have ht' : cd (w642591 j') = cd (v857391 S k) := ht
        exact .inr (congrArg _ (w165958 hk' hj ((hcd _ (w229191 j') _ (hN k hk') ht').symm.trans e.symm)))
      · have ht' : cd (w642591 j') = cd (w642591 k) := ht
        exact .inl (congrArg _ (w309424 (hcd _ (w229191 j') _ (w229191 k) ht').symm))

lemma w486799 [Fintype Y] [Zero Y] (hS : v990159 S ≤ card J') (p : J → Y) (V : Y → w654877) :
    ∑ y : J' → Y, v777704 (∀ j j', S j → v857391 S j = w642591 j' → p j = y j') *
      ∏ j', (if w642591 j' < v990159 S then V (y j') else v777704 (y j' = 0)) = ∏ j, if S j then V (p j) else 1 := by
  have hQ : ∀ y : J' → Y, (∀ j j', S j → v857391 S j = w642591 j' → p j = y j') ↔
      ∀ j', ∀ j, v201439 S (w642591 j') = some j → p j = y j' := fun y => by
    simp only [w324936]
    exact ⟨fun h j' j hj => h j j' hj.1 hj.2, fun h j j' hj e => h j' j ⟨hj, e⟩⟩
  have e1 : ∀ y : J' → Y, v777704 (∀ j j', S j → v857391 S j = w642591 j' → p j = y j') *
      ∏ j', (if w642591 j' < v990159 S then V (y j') else v777704 (y j' = 0)) =
      ∏ j', (v777704 (∀ j, v201439 S (w642591 j') = some j → p j = y j') *
        (if w642591 j' < v990159 S then V (y j') else v777704 (y j' = 0))) := fun y => by
    rw [w279204 (hQ y), ← w781523 (fun j' => ∀ j, v201439 S (w642591 j') = some j → p j = y j'),
      ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun y _ => e1 y, w763400 (X := fun _ : J' => Y) (fun j' y => v777704 (∀ j, v201439 S (w642591 j') = some j → p j = y) *
    (if w642591 j' < v990159 S then V y else v777704 (y = 0)))]
  rw [← w973816 (fun j' : J' => v201439 S (w642591 j')) (fun j => if S j then V (p j) else 1) ?_]
  · refine Finset.prod_congr rfl fun j' _ => ?_
    rcases hn : v201439 S (w642591 j') with _ | j
    · have hc : ¬ w642591 j' < v990159 S := not_lt.2 (w524638.1 hn)
      simp [hc, w077934]
    · obtain ⟨hj, e⟩ := w324936.1 hn
      have hc : w642591 j' < v990159 S := e ▸ w860225 hj
      have hi : ∀ y, (∀ j₀, some j = some j₀ → p j₀ = y) ↔ p j = y := fun y => by simp
      simp only [hc, ↓reduceIte, hi, w963056, Option.elim, hj]
  · intro j hj
    have hS' : S j := by by_contra h; exact hj (by simp [h])
    obtain ⟨j', hj'⟩ := w747880 ((w860225 hS').trans_le hS)
    refine ⟨j', w324936.2 ⟨hS', hj'.symm⟩, fun i hi => w309424 ((w324936.1 hi).2.symm.trans hj'.symm)⟩

def w117493 (w283858 : (P ⊕ W₀ → F) → w654877) (a : F) (p : P → F) (w : W₀ → F) : w654877 :=
  if a = 1 then v777704 (w = 0) else w283858 (Sum.elim p w)
def w346881 (w283858 : (P ⊕ W₀ → F) → w654877) (a : F) (p : P → F) (w : W₀ → F) : w654877 :=
  if a = 1 then w283858 (Sum.elim p w) else v777704 (p = 0 ∧ w = 0)

variable [Fintype P] [Fintype W₀] [Fintype W₁] [Fintype w613442]

lemma w483618 (w283858 : (P ⊕ W₀ → F) → w654877) {E : (W₀ → F) → w654877} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, w117493 w283858 (v777704 s) p w * E w = if s then 1 else ∑ w, w283858 (Sum.elim p w) * E w := by
  by_cases hs : s
  · simp [w117493, hs, w967944, h]
  · simp [w117493, hs]
lemma w279680 (w283858 : (P ⊕ W₀ → F) → w654877) {E : (W₀ → F) → w654877} (h : E 0 = 1) (s : Prop) [Decidable s]
    (p : P → F) :
    ∑ w, w346881 w283858 (v777704 s) p w * E w = if s then ∑ w, w283858 (Sum.elim p w) * E w else v777704 (p = 0) := by
  by_cases hs : s
  · simp [w346881, hs]
  · rw [w689352 hs]
    simp only [w346881, hs, zero_ne_one, ↓reduceIte, ← w123454, mul_assoc]
    rw [← Finset.mul_sum, w967944, h, mul_one]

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
  classical
  have w325299 : ∀ (c : J → Bool ⊕ w613442 → F) (c' : J' → Bool ⊕ w613442 → F) (y : J' → P → F) (w : J → W₀ → F)
      (w' : J' → W₁ → F), w917848 cd R₀ R₁ S p c c' y w w' = v777704 (c = w799123 cd S) * v777704 (c' = w060179 cd S) *
      ((∏ j, w117493 R₀ (c j (.inl true)) (p j) (w j)) * ∏ j', w346881 R₁ (c' j' (.inl true)) (y j') (w' j')) := by
    intro c c' y w w'
    have key : v777704 (w678231 cd c c') * v777704 (∀ j, c j (.inl true) = 1 ↔ S j) = (v777704 (c = w799123 cd S) * v777704 (c' = w060179 cd S) : w654877) := by
      rw [w123454, w279204 (w958546 c c'), ← w123454]
    rw [w917848, Finset.prod_mul_distrib, w781523, ← key]
    ring
  rw [Finset.sum_eq_single (w799123 cd S) (fun c _ hc => by simp [w325299, hc]) (by simp),
    Finset.sum_eq_single (w060179 cd S) (fun c _ hc => by simp [w325299, hc]) (by simp)]
  simp only [w325299, w279204 (w577223 hS hcd _ _), hp.eq_iff, w841908, one_mul]
  simp only [w799123, w060179, Sum.elim_inl, Bool.cond_true]
  calc _ = ∑ y : J' → P → F, v777704 (∀ j j', S j → v857391 S j = w642591 j' → p j = y j') *
          ((∏ j, ∑ x, w117493 R₀ (v777704 (S j)) (p j) x * E₀ x) *
            ∏ j', ∑ x, w346881 R₁ (v777704 (w642591 j' < v990159 S)) (y j') x * E₁ x) := Finset.sum_congr rfl fun y _ => by
        rw [← w763400 (X := fun _ : J => W₀ → F) (fun j x => w117493 R₀ (v777704 (S j)) (p j) x * E₀ x),
          ← w763400 (X := fun _ : J' => W₁ → F) (fun j' x => w346881 R₁ (v777704 (w642591 j' < v990159 S)) (y j') x * E₁ x),
          Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun w' _ => ?_
        simp only [Finset.prod_mul_distrib]
        ring
    _ = (∑ y : J' → P → F, v777704 (∀ j j', S j → v857391 S j = w642591 j' → p j = y j') *
          ∏ j', (if w642591 j' < v990159 S then ∑ w, R₁ (Sum.elim (y j') w) * E₁ w else v777704 (y j' = 0))) *
        ∏ j, (if S j then 1 else ∑ w, R₀ (Sum.elim (p j) w) * E₀ w) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [w483618 R₀ h₀, w279680 R₁ h₁]
      ring
    _ = _ := by
      have hs := w486799 (J' := J') hS p (fun x => ∑ w, R₁ (Sum.elim x w) * E₁ w)
      rw [hs, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs <;> simp

end w432953
end
end w357961.v810778
