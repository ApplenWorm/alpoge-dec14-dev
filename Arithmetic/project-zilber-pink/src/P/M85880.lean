module
public import P.M44042

@[expose] public section

namespace w357961.v810778.w877358
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
attribute [local instance] Val.v509967

variable {O P Q G J J' : Type}

abbrev v481252 [Fintype O] (φ : O → Option P) (v : O → F) (p : P) : F := w043798 (fun _ => 1) φ v (some p)

def w356089 (φ : O → Option P) : Prop := ∀ a b p, φ a = some p → φ b = some p → a = b

section
variable [Fintype O] {φ : O → Option P} {v : O → F} {p : P}

lemma w422388 (φ : O → Option P) (v : O → F) (p : P) : v481252 φ v p = ∑ o, v777704 (φ o = some p) * v o := by
  simp [v481252, w043798]

lemma w252973 (h : w356089 φ) {o : O} (e : φ o = some p) : v481252 φ v p = v o := by
  rw [w422388, sum_eq_single o (fun b _ hb => by rw [w689352 (fun e' => hb (h _ _ _ e' e)), zero_mul]) (by simp)]
  rw [w147641 e, one_mul]

lemma w108739 (e : ∀ o, φ o ≠ some p) : v481252 φ v p = 0 := by
  rw [w422388]
  exact sum_eq_zero fun o _ => by rw [w689352 (e o), zero_mul]

lemma w641808 (e : v481252 φ v p = 1) : ∃ o, φ o = some p := by
  by_contra hn
  exact zero_ne_one ((w108739 fun o ho => hn ⟨o, ho⟩).symm.trans e)

lemma w690476 {φ' : O → Option Q} {q : Q} (e : ∀ o, φ o = some p ↔ φ' o = some q) : v481252 φ v p = v481252 φ' v q := by
  rw [w422388, w422388]
  exact sum_congr rfl fun o _ => by rw [w279204 (e o)]

lemma w976840 [Fintype P] (φ : O → Option P) (ψ : P → Option Q) (v : O → F) (q : Q) :
    v481252 ψ (v481252 φ v) q = v481252 (fun o => (φ o).bind ψ) v q := by
  simp only [w422388, mul_sum, ← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun o _ => ?_
  rw [← sum_mul]
  congr 1
  rcases φ o with _ | p₀
  · simp
  · rw [sum_eq_single p₀ (fun b _ hb => by rw [w689352 (p := some p₀ = some b) (by simpa using Ne.symm hb), mul_zero]) (by simp)]
    simp
end

def w620623 (Ψ : O → Option (G × (J ⊕ P))) (o : O) : Option (G × J) :=
  (Ψ o).bind fun p => p.2.elim (fun s => some (p.1, s)) fun _ => none

lemma w217403 {Ψ : O → Option (G × (J ⊕ P))} {o : O} {p : G × J} : w620623 Ψ o = some p ↔ Ψ o = some (p.1, .inl p.2) := by
  unfold w620623
  rcases Ψ o with _ | ⟨g, s | j⟩ <;> simp [Prod.ext_iff]

lemma w356089.w620623 {Ψ : O → Option (G × (J ⊕ P))} (h : w356089 Ψ) : w356089 (w620623 Ψ) := by
  intro a b p ha hb
  rw [w217403] at ha hb
  exact h a b _ ha hb

def v387518 (Ψ : O → Option (G × (J ⊕ P))) (w306442 : G × J → Option (G × Q)) (o : O) : Option (G × (Q ⊕ P)) :=
  (Ψ o).bind fun p => p.2.elim (fun s => (w306442 (p.1, s)).map (Prod.map id .inl)) fun j => some (p.1, .inr j)

section
variable {Ψ : O → Option (G × (J ⊕ P))} {w306442 : G × J → Option (G × Q)} {o : O} {g : G}

lemma w873179 {q : Q} : v387518 Ψ w306442 o = some (g, .inl q) ↔ (w620623 Ψ o).bind w306442 = some (g, q) := by
  unfold v387518 w620623
  rcases Ψ o with _ | ⟨g', s | j⟩ <;> simp

lemma w172692 {j : P} : v387518 Ψ w306442 o = some (g, .inr j) ↔ Ψ o = some (g, .inr j) := by
  unfold v387518
  rcases Ψ o with _ | ⟨g', s | j'⟩ <;> simp

lemma w356089.v387518 (h : w356089 Ψ) (h' : w356089 w306442) : w356089 (v387518 Ψ w306442) := by
  rintro a b ⟨g, q | j⟩ ha hb
  · rw [w873179, Option.bind_eq_some_iff] at ha hb
    obtain ⟨x, hx, hx'⟩ := ha
    obtain ⟨y, hy, hy'⟩ := hb
    obtain rfl := h' _ _ _ hx' hy'
    exact h.w620623 a b _ hx hy
  · rw [w172692] at ha hb
    exact h _ _ _ ha hb

lemma w491116 (h : Ψ o ≠ none) (h' : ∀ p, w620623 Ψ o = some p → w306442 p ≠ none) : v387518 Ψ w306442 o ≠ none := by
  obtain ⟨⟨g', s | j⟩, e⟩ := Option.ne_none_iff_exists'.mp h
  · obtain ⟨r, w485201⟩ := Option.ne_none_iff_exists'.mp (h' (g', s) (w217403.mpr e))
    simp [v387518, e, w485201]
  · simp [v387518, e]

variable [Fintype O] [Fintype G] [Fintype J] (v : O → F)
lemma w569584 (q : Q) : v481252 (v387518 Ψ w306442) v (g, .inl q) = v481252 w306442 (v481252 (w620623 Ψ) v) (g, q) := by
  rw [w976840]
  exact w690476 fun o => w873179
lemma w905209 (j : P) : v481252 (v387518 Ψ w306442) v (g, .inr j) = v481252 Ψ v (g, .inr j) := by
  exact w690476 fun o => w172692
lemma w950733 (p : G × J) : v481252 (w620623 Ψ) v p = v481252 Ψ v (p.1, .inl p.2) := by
  exact w690476 fun o => w217403
end

def w672876 {T : ℕ} (d : P → v188849 T) (φ : v188849 T → J → Option P) (o : v188849 T × J) : Option (v188849 T × P) :=
  (φ o.1 o.2).map fun p => (o.1 + d p, p)

section
variable {T : ℕ} {d : P → v188849 T} {φ : v188849 T → J → Option P}
lemma w155664 {o : v188849 T × J} {p : v188849 T × P} : w672876 d φ o = some p ↔ φ o.1 o.2 = some p.2 ∧ o.1 + d p.2 = p.1 := by
  unfold w672876
  rcases φ o.1 o.2 with _ | r
  · simp
  · simp only [Option.map_some, Option.some.injEq, Prod.ext_iff]
    constructor
    · rintro ⟨h1, rfl⟩
      exact ⟨rfl, h1⟩
    · rintro ⟨rfl, h1⟩
      exact ⟨h1, rfl⟩

lemma w356089.w672876 (h : ∀ g, w356089 (φ g)) : w356089 (w672876 d φ) := by
  intro a b p ha hb
  rw [w155664] at ha hb
  have e1 : a.1 = b.1 := add_right_cancel (ha.2.trans hb.2.symm)
  have e2 : a.2 = b.2 := h b.1 _ _ _ (by rw [← e1]; exact ha.1) hb.1
  exact Prod.ext e1 e2

lemma w403199 [Fintype J] (v : v188849 T × J → F) (g : v188849 T) (p : P) :
    v481252 (w672876 d φ) v (g + d p, p) = v481252 (φ g) (fun a => v (g, a)) p := by
  rw [w422388, w422388, Fintype.sum_prod_type, sum_eq_single g]
  · refine sum_congr rfl fun a _ => ?_
    congr 1
    exact w279204 (by rw [w155664]; simp)
  · intro x _ hx
    refine sum_eq_zero fun a _ => ?_
    rw [w689352, zero_mul]
    rw [w155664]
    rintro ⟨-, e⟩
    exact hx (by simpa using e)
  · simp
end

end
end w357961.v810778.w877358
