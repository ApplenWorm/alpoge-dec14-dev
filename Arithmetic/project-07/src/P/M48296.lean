module

public import P.M44252

@[expose] public section

namespace w357961.v810778.v518328
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
variable [Val]
variable {J w613442 L : Type} [Fintype J] [Fintype w613442] [Fintype L] {t n : ℕ} (g : ℕ → Equiv.Perm J) (D : ℕ)
  (e₄ : w613442 ↪ Fin t) (e₅ : Fin n ↪ Fin t)

def v639489 (D : ℕ) : ℕ := (D + 1) * (2 * 6 ^ D + 2 * 6 ^ D) + (D + 1) + 5

abbrev w367138 (D : ℕ) := ((Fin (D + 1) → Prop) × (Fin (D + 1) → F)) × (Bool → Prop) × F × F

lemma w777581 {κ : Type} (ρ : J × (Bool ⊕ w613442) → κ) (o : κ) (y : J) {v : (κ → F) → J → F} {u : (κ → F) → F}
    (w573381 : ∀ j, w843220 (v · j)) (hu : w843220 u) (ψ : w367138 D → F) : w516496 (8 * 2 ^ v639489 D) fun z => v777704 (z o =
      ψ ((v650697 g (v685860 fun p => z (ρ p)) D y, fun s => v z ((v481252 g D s)⁻¹ y)), v685860 (fun p => z (ρ p)) y, v z y, u z)) := by
  have l : ∀ {f : (κ → F) → F}, w843220 f → w153461 1 f := fun ⟨i, φ, h⟩ => funext h ▸ w153461.v122109 i φ
  have t : ∀ j, w153461 2 fun z : κ → F => v685860 (fun p => z (ρ p)) j := fun j => (w153461.v910903 _).v224196 (.v910903 _) fun a b t =>
    a = 1 ∧ (b = 1 ↔ t = true)
  have f := fun (s : Fin (D + 1)) j => (w472884 g t s j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) s.is_le))
  have w536946 := w220866 fun s => (f s ((v481252 g D s)⁻¹ y)).v224196 (f s y) fun a b =>
    a.1 false ∧ a.2 ∧ b.2 ∧ (s.1 ≠ D → b.1 true)
  have view := (w536946.v224196 (w220866 fun s => l (w573381 ((v481252 g D s)⁻¹ y))) Prod.mk).v224196
    ((t y).v224196 ((l (w573381 y)).v224196 (l hu) Prod.mk) Prod.mk) fun a b => ψ (a, b)
  exact w874353 (((w153461.v910903 o).v224196 view fun a b => v777704 (a = b)).mono (by simp [v639489]; omega))

def w367138.v208596 {D : ℕ} (b : Bool) (p : w367138 D) : Prop := cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)
def w367138.v341924 {D : ℕ} (b : Bool) (p : w367138 D) : F := cond b (v777704 (p.2.1 true) * p.2.2.1) (w996693 p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ w613442) → ι) (ρ' : J × L → ι)

lemma w534073 : w523590 (card (Bool × J) * (8 * 2 ^ v639489 D))
    fun (z : ι → F) (p : Bool × J) => v777704 (v208596 g D (fun p => z (ρ p)) p.1 p.2) := by
  let _ := Val.v509967
  exact w987486 (w624417 fun p : Bool × J => w777581 g D (fun p => .inl (ρ p)) (.inr p) p.2 (fun _ => .const 0)
    (.const 0) fun u => v777704 (u.v208596 p.1)) fun z => w279204 funext_iff

lemma w346511 (hk : card J < 2 ^ n) (r : Bool × J → ι) : w523590 (card Bool * ((card J + 1) * (6 * n + 1)))
    fun (z : ι → F) (p : Bool × Fin (card J + 1) × Fin n) => w687516 n (w130284 (fun j => z (r (p.1, j)) = 1) p.2.1) p.2.2 := by
  let _ := Val.v509967
  refine w987486 (w624417 fun b => w646692 (act := fun z j => z (.inl (r (b, j))))
    (r := fun z t i => z (.inr (b, t, i))) (fun _ => .v910903 _) fun _ _ => .v910903 _) fun z => w279204 ?_
  simp only [funext_iff, Prod.forall]
  exact forall₂_congr fun b t => ⟨fun h => by rw [funext h]; exact w042790 ((card_le_univ _).trans_lt hk),
    fun h => congrFun (w348184 h)⟩

def w933840 (c : J × (Bool ⊕ w613442) → F) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) : w435135 (t + 1) L → F :=
  Sum.elim (v337716 g D e₄ e₅ c ν j) fun p => v341924 g D c (fun y => z (y, p.2)) p.1 j

lemma w362966 (r : Bool → J → Fin n → ι) : w523590 (card (J × w435135 (t + 1) L) * (8 * 2 ^ v639489 D))
    fun (z : ι → F) (p : J × w435135 (t + 1) L) =>
      w933840 g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2 := by
  let _ := Val.v509967
  let κ := ι ⊕ J × w435135 (t + 1) L
  refine w987486 (w624417 ?_) fun z => w279204 funext_iff
  rintro ⟨y, (_ | ⟨b, i⟩) | i⟩
  · exact w777581 g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => v777704 (u.2.1 true ∨ u.v208596 true)
  · refine i.cases (w777581 g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun _ => .const 0) (.const 0)
      fun u => v777704 (u.v208596 b)) fun j => ?_
    exact w777581 g D (κ := κ) (fun p => .inl (ρ p)) _ y
      (fun y => w046022 e₄ (fun i => Sum.inl (ρ (y, .inr i))) j) (w046022 e₅ (fun i => Sum.inl (r b y i)) j)
      fun u => if u.v208596 b then u.2.2.2 else u.v341924 b
  · exact w777581 g D (κ := κ) (fun p => .inl (ρ p)) _ y (fun y => .v910903 (.inl (ρ' (y, i.2)))) (.const 0)
      (w367138.v341924 i.1)

lemma w368529 [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ} {Φ : (ι ⊕ J × w435135 (t + 1) L → F) → w654877} (h : w516496 s Φ) :
    w516496 (card J * (50 * 2 ^ v639489 D * (n + card (w435135 (t + 1) L) + 1)) + s) fun z : ι → F => Φ (Sum.elim z fun p =>
      w933840 g D e₄ e₅ (fun p => z (ρ p)) (w057762 g D (fun p => z (ρ p)) n) (fun p => z (ρ' p)) p.1 p.2) := by
  have f := (w534073 g D ρ).use ((w346511 hk Sum.inr).use
    ((w362966 g D e₄ e₅ (fun p => .inl (.inl (ρ p))) (fun p => .inl (.inl (ρ' p)))
      fun b y i => .inr (b, (Fintype.equivFin J y).castSucc, i)).use
      (w609473 h (Sum.map (fun i => .inl (.inl i)) id))))
  refine w550935 (w987486 f fun z => congrArg Φ ?_) ?_
  · ext (i | i)
    · rfl
    · simp only [Sum.map_inr, id, Sum.elim_inl, Sum.elim_inr, w831236]; congr!
  · have n0 : 1 ≤ card J := Fintype.card_pos
    have w079641 : 1 ≤ 2 ^ v639489 D := Nat.one_le_two_pow
    simp only [Fintype.card_prod J, Fintype.card_prod Bool, Fintype.card_prod (Fin _), Fintype.card_fin,
      Fintype.card_bool]
    clear f h
    generalize card J = N, 2 ^ v639489 D = a, card (w435135 (t + 1) L) = l at *
    obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le n0
    obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le w079641
    ring_nf
    omega

end
end w357961.v810778.v518328
