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
variable {J w613442 L : Type} [Fintype J] [Fintype w613442] [Fintype L] {t n : ℕ}
  (g : ℕ → Equiv.Perm J) (D : ℕ) (e₄ : w613442 ↪ Fin t) (e₅ : Fin n ↪ Fin t)

def v639489 (D : ℕ) : ℕ := (D + 1) * (2 * 6 ^ D + 2 * 6 ^ D) + (D + 1) + 5

abbrev w367138 (D : ℕ) := ((Fin (D + 1) → Prop) × (Fin (D + 1) → F)) × (Bool → Prop) × F × F

lemma w777581 {κ : Type} (ρ : J × (Bool ⊕ w613442) → κ) (o : κ) (y : J) {v : (κ → F) → J → F}
    {u : (κ → F) → F} (w573381 : ∀ j, w843220 (v · j)) (hu : w843220 u) (ψ : w367138 D → F) :
    w516496 (8 * 2 ^ v639489 D) fun z => v777704 (z o = ψ ((v650697 g (v685860 fun p => z (ρ p)) D y,
      fun s => v z ((v481252 g D s)⁻¹ y)), v685860 (fun p => z (ρ p)) y, v z y, u z)) := by
  have lit : ∀ f : (κ → F) → F, w843220 f → w153461 1 f := by
    rintro f ⟨i, φ, h⟩
    rw [funext h]
    exact w153461.v122109 i φ
  have w722735 (j : J) : w153461 2 fun z : κ → F => v685860 (fun p => z (ρ p)) j :=
    (w153461.v910903 (ρ (j, .inl true))).v224196 (w153461.v910903 (ρ (j, .inl false)))
      fun a b c => a = 1 ∧ (b = 1 ↔ c = true)
  have hfr (r : Fin (D + 1)) (j : J) := (w472884 g w722735 r j).mono
    (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) r.is_le))
  have w950397 := w220866 fun r => (hfr r ((v481252 g D r)⁻¹ y)).v224196 (hfr r y)
    fun a b => a.1 false ∧ a.2 ∧ b.2 ∧ (r.1 ≠ D → b.1 true)
  have hvs := w220866 fun s : Fin (D + 1) => lit _ (w573381 ((v481252 g D s)⁻¹ y))
  refine w874353 (((w153461.v910903 o).v224196 ((w950397.v224196 hvs Prod.mk).v224196 ((w722735 y).v224196
    ((lit _ (w573381 y)).v224196 (lit _ hu) Prod.mk) Prod.mk) Prod.mk) fun a w => v777704 (a = ψ w)).mono ?_)
  exact le_of_eq (by simp [v639489]; ring)

def w367138.v208596 {D : ℕ} (b : Bool) (p : w367138 D) : Prop :=
  cond b (p.1.1 (.last D)) (p.2.1 true ∧ ¬ ∃ s, p.1.1 s)
def w367138.v341924 {D : ℕ} (b : Bool) (p : w367138 D) : F :=
  cond b (v777704 (p.2.1 true) * p.2.2.1) (w996693 p.1.1 p.1.2)

variable {ι : Type} [Nonempty ι] (ρ : J × (Bool ⊕ w613442) → ι) (ρ' : J × L → ι)

lemma w534073 : w523590 (card (Bool × J) * (8 * 2 ^ v639489 D))
    fun (z : ι → F) (p : Bool × J) => v777704 (v208596 g D (fun p => z (ρ p)) p.1 p.2) := by
  let _ := Val.v509967
  exact w987486 (w624417 fun p : Bool × J => w777581 g D (fun q => .inl (ρ q)) (.inr p) p.2
    (fun _ => .const 0) (.const 0) fun w => v777704 (w367138.v208596 p.1 w))
    fun x => w279204 funext_iff

lemma w346511 (hk : card J < 2 ^ n) (r : Bool × J → ι) :
    w523590 (card Bool * ((card J + 1) * (6 * n + 1)))
    fun (z : ι → F) (p : Bool × Fin (card J + 1) × Fin n) =>
      w687516 n (w130284 (fun j => z (r (p.1, j)) = 1) p.2.1) p.2.2 := by
  let _ := Val.v509967
  refine w987486 (w624417 fun b => w646692 (act := fun x j => x (.inl (r (b, j))))
    (r := fun x t k => x (.inr (b, t, k))) (fun _ => w843220.v910903 _) fun _ _ => w843220.v910903 _)
    fun x => w279204 ?_
  simp only [funext_iff, Prod.forall]
  exact ⟨fun h b t => (congrArg w733006 (funext (h b t))).trans
      (w042790 ((card_le_univ _).trans_lt hk)),
    fun h b t k => congrFun (w348184 (h b t)) k⟩

def w933840 (c : J × (Bool ⊕ w613442) → F) (ν : Bool → J → Fin n → F) (z : J × L → F) (j : J) :
    w435135 (t + 1) L → F :=
  Sum.elim (v337716 g D e₄ e₅ c ν j) fun p => v341924 g D c (fun y => z (y, p.2)) p.1 j

lemma w362966 (r : Bool → J → Fin n → ι) : w523590 (card (J × w435135 (t + 1) L) * (8 * 2 ^ v639489 D))
    fun (z : ι → F) (p : J × w435135 (t + 1) L) =>
      w933840 g D e₄ e₅ (fun p => z (ρ p)) (fun b y i => z (r b y i)) (fun p => z (ρ' p)) p.1 p.2 := by
  let _ := Val.v509967
  refine w987486 (w624417 fun p => ?_) fun x => w279204 funext_iff
  have w165243 := w777581 g D (κ := ι ⊕ J × w435135 (t + 1) L) fun q => .inl (ρ q)
  obtain ⟨j, (_ | ⟨b, i⟩) | ⟨b, l⟩⟩ := p
  · exact w165243 _ j (fun _ => .const 0) (.const 0)
      fun w => v777704 (w.2.1 true ∨ w367138.v208596 true w)
  · cases i using Fin.cases with
    | zero =>
      exact w165243 _ j (fun _ => .const 0) (.const 0)
        fun w => v777704 (w367138.v208596 b w)
    | succ i =>
      exact w165243 _ j (fun y => w046022 e₄ (fun k => .inl (ρ (y, .inr k))) i)
        (w046022 e₅ (fun k => .inl (r b j k)) i)
        fun w => if w367138.v208596 b w then w.2.2.2 else w367138.v341924 b w
  · exact w165243 _ j (fun y => w843220.v910903 (.inl (ρ' (y, l)))) (w843220.v910903 (.inr (j, .inr (b, l))))
      (w367138.v341924 b)

lemma w368529 [Nonempty J] (hk : card J < 2 ^ n) {s : ℕ} {Φ : (ι ⊕ J × w435135 (t + 1) L → F) → w654877}
    (h : w516496 s Φ) : w516496 (card J * (50 * 2 ^ v639489 D * (n + card (w435135 (t + 1) L) + 1)) + s)
      fun z : ι → F => Φ (Sum.elim z fun p => w933840 g D e₄ e₅ (fun p => z (ρ p))
        (w057762 g D (fun p => z (ρ p)) n) (fun p => z (ρ' p)) p.1 p.2) := by
  refine ((w534073 g D ρ).use <| (w346511 hk fun q => .inr q).use <|
    (w362966 g D e₄ e₅ (fun q => .inl (.inl (ρ q))) (fun q => .inl (.inl (ρ' q)))
      fun b y i => .inr (b, (Fintype.equivFin J y).castSucc, i)).use <|
    w609473 h (Sum.elim (fun i => .inl (.inl (.inl i))) .inr)).mono ?_
    fun z => congrArg Φ <| funext fun i => by
      cases i <;> simp [w057762, w130284, v857391, w831236]
      congr 1
  · simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := J))
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_two_pow (n := v639489 D))
    rw [hc, hm]
    ring_nf
    omega

end
end w357961.v810778.v518328
