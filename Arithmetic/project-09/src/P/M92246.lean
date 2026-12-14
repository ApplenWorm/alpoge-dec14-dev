module

public import P.M48296
public import P.M61698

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

section
variable {I I' T T' U : Type} (w790517 : I ≃ I') (eT : T ↪ T')
def w892261 : I × ((Bool ⊕ T) ⊕ U) ↪ I' × ((Bool ⊕ T') ⊕ U) :=
  w790517.toEmbedding.prodMap (((Function.Embedding.refl Bool).sumMap eT).sumMap (.refl U))
def w019884 (y : I × ((Bool ⊕ T) ⊕ U) → F) : I' × ((Bool ⊕ T') ⊕ U) → F := Function.extend (w892261 w790517 eT) y 0
lemma w283389 (y : I × ((Bool ⊕ T) ⊕ U) → F) (p) : w019884 w790517 eT y (w892261 w790517 eT p) = y p :=
  (w892261 w790517 eT).injective.extend_apply ..
lemma w081966 (y : I × ((Bool ⊕ T) ⊕ U) → F) (i b) : w019884 w790517 eT y (w790517 i, .inl (.inl b)) = y (i, .inl (.inl b)) :=
  w283389 w790517 eT y (i, .inl (.inl b))
lemma w524306 (y : I × ((Bool ⊕ T) ⊕ U) → F) (i u) : w019884 w790517 eT y (w790517 i, .inr u) = y (i, .inr u) :=
  w283389 w790517 eT y (i, .inr u)
lemma w607463 (y : I × ((Bool ⊕ T) ⊕ U) → F) (i t) :
    w019884 w790517 eT y (w790517 i, .inl (.inr t)) = Function.extend eT (fun t => y (i, .inl (.inr t))) 0 t := by
  by_cases q : ∃ s, eT s = t
  · obtain ⟨s, rfl⟩ := q
    exact (w283389 w790517 eT y (i, .inl (.inr s))).trans
      (eT.injective.extend_apply (fun t => y (i, .inl (.inr t))) 0 s).symm
  · rw [Function.extend_apply' _ _ _ q, w019884, Function.extend_apply']; · rfl
    rintro ⟨⟨_, (_ | s) | _⟩, h⟩ <;> simp [w892261] at h
    exact q ⟨s, h.2⟩
lemma w236995 (y : I × ((Bool ⊕ T) ⊕ U) → F) : w682678 (w019884 w790517 eT y) = w682678 y := by
  rw [w005883, w005883]
  simp only [w394501, w790517.surjective.forall, w790517.surjective.exists, w081966, w524306, w607463, funext_iff, w286000,
    w790517.injective.eq_iff]
lemma w247887 {y : I' × ((Bool ⊕ T') ⊕ U) → F} (h : ∀ p, (¬ ∃ a, w892261 w790517 eT a = p) → y p = 0) :
    y = w019884 w790517 eT fun p => y (w892261 w790517 eT p) := funext fun p => by
  by_cases q : ∃ a, w892261 w790517 eT a = p
  · obtain ⟨a, rfl⟩ := q; rw [w283389]
  · rw [h p q, w019884, Function.extend_apply' _ _ _ q]; rfl
end

variable {J w613442 R L S T : Type} [Fintype J] [Fintype w613442] [Fintype R] [Fintype L] [Fintype S] [Fintype T]
  {k t n w s D i : ℕ} {p : w049791} {γ : ℝ}

structure w412838 (w613442 R S T : Type) (k t n w : ℕ) where
  e₁ : Bool × Fin k ↪ Fin (t + 1)
  e₂ : Fin 3 × Fin k ↪ Fin w
  e₃ : Bool ⊕ R ↪ Fin w
  e₄ : w613442 ↪ Fin t
  e₅ : Fin n ↪ Fin t
  e₆ : w812906 (Bool ⊕ R) ≃ (Bool × Bool) ⊕ S
  e₇ : w253276 (Bool ⊕ R) (t + 1) ↪ T
  flag : ∀ s b, e₆ (.inr (s, some (.inl b))) = .inl (s, b)

variable (E : w412838 w613442 R S T k t n w) (g : ℕ → Equiv.Perm J) (M : ℕ)
  (A : Bool → (w468266 (Bool ⊕ R) w ⊕ Bool × L → F) → w654877)

def w412838.w790517 (J : Type) : J × w812906 (Bool ⊕ R) ≃ J × ((Bool × Bool) ⊕ S) := (Equiv.refl J).prodCongr E.e₆
def w412838.v537254 (c : J × (Bool ⊕ w613442) → F) (z : J × L → F) (y : (J × w812906 (Bool ⊕ R)) × w809348 (Bool ⊕ R) (t + 1) w → F) : w654877 :=
  w917848 E.e₁ E.e₂ E.e₃ A (v337716 g M E.e₄ E.e₅ c (w057762 g M c n)) (fun p => v341924 g M c (fun y => z (y, p.2.2)) p.2.1 p.1) y
def w412838.w859874 (z : (J × (Bool ⊕ w613442) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) : w654877 :=
  v777704 (∀ p, (¬ ∃ a, w892261 (E.w790517 J) E.e₇ a = p) → z (.inr p) = 0) *
    E.v537254 g M A (fun p => z (.inl (.inl p))) (fun p => z (.inl (.inr p))) fun p => z (.inr (w892261 (E.w790517 J) E.e₇ p))

variable {A}
lemma w534861 (hA : ∀ b, w516496 s (A b)) (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) :
    w516496 (card J * (card (((Bool × Bool) ⊕ S) × ((Bool ⊕ T) ⊕ Fin w)) + 50 * 2 ^ v639489 M * (n + card (w435135 (t + 1) L) + 1) +
      1000 * (s + card (w812906 (Bool ⊕ R) × w809348 (Bool ⊕ R) (t + 1) w) + card (w632775 (Bool ⊕ R) k w L) + 1)))
      (E.w859874 g M A) := by
  rcases isEmpty_or_nonempty J with w513829 | w513829
  · exact w987486 w051011 fun z => by simp [w412838.w859874, w412838.v537254, w917848]
  let ι := (J × (Bool ⊕ w613442) ⊕ J × L) ⊕ (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w)
  have nodes := w613196 fun j : J => w609473 (κ := ι ⊕ J × w435135 (t + 1) L)
    (w793335 E.e₁ E.e₂ E.e₃ A hA ((Fintype.equivFin J j).2.trans_le hk))
    (Sum.elim (fun i => .inr (j, i)) fun p => .inl (.inr (w892261 (E.w790517 J) E.e₇ ((j, p.1), p.2))))
  have w556193 := w368529 g M E.e₄ E.e₅ (ι := ι) (fun p => .inl (.inl p)) (fun p => .inl (.inr p)) hn nodes
  have zero := w624417 fun p => w722664 (ι := ι) (.v910903 (.inr p)) (.v910903 (.inr p)) (.v910903 (.inr p)) fun a _ _ =>
    (¬ ∃ a, w892261 (E.w790517 J) E.e₇ a = p) → a = 0
  refine w550935 (w987486 (zero.mul w556193) fun z => congrArg (_ * ·) (prod_congr rfl fun j _ => congrArg _ ?_))
    (le_of_eq ?_)
  · ext ((i | i) | i) <;> rfl
  · simp only [Fintype.card_prod J, Fintype.card_prod (J × _), Fintype.card_prod (_ ⊕ S)]; ring

lemma w951914 (hA : ∀ b y, w988864 i (i + 1) (A b y) ∧ w225675 D (A b y) ≤ 2 ^ (2 * s)) (z) :
    w988864 i (i + 1) (E.w859874 g M A z) ∧ w225675 D (E.w859874 g M A z) ≤ 2 ^ (card J * (card (w632775 (Bool ⊕ R) k w L) + 4 * s)) :=
  ⟨(w849728.v777704 _).f670928.mul (.v227210 fun _ _ => (w237489 _ _ _ A hA ..).1),
    w406323.trans (w536514 fun _ => (w237489 _ _ _ A hA ..).2)⟩

lemma w841064 (c z) (G : ((J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) → w654877) :
    ∑ y, G y * (E.w859874 g M A (Sum.elim (Sum.elim c z) y) * w682678 y) =
      ∑ y, G (w019884 (E.w790517 J) E.e₇ y) * (E.v537254 g M A c z y * w682678 y) := by
  simp only [w412838.w859874, Sum.elim_inl, Sum.elim_inr, mul_assoc, mul_left_comm (G _) (v777704 _), w585228]
  exact sum_congr rfl fun y _ => by
    change G (w019884 _ _ y) * (E.v537254 g M A c z (fun p => w019884 _ _ y _) * w682678 (w019884 _ _ y)) = _
    simp only [w283389, w236995]

lemma w232439 {c z y} (h : E.w859874 g M A (Sum.elim (Sum.elim c z) y) * w682678 y ≠ 0) :
    ∃ y₀, y = w019884 (E.w790517 J) E.e₇ y₀ ∧ E.v537254 g M A c z y₀ * w682678 y₀ ≠ 0 := by
  rw [w412838.w859874, mul_assoc] at h
  have e := w247887 (y := y) _ _ (w703454 (left_ne_zero_of_mul h))
  refine ⟨_, e, ?_⟩
  rw [← w236995 (E.w790517 J) E.e₇, ← e]
  exact right_ne_zero_of_mul h

lemma w180416 (y : (J × w812906 (Bool ⊕ R)) × w809348 (Bool ⊕ R) (t + 1) w → F) (j s b r) :
    w019884 (E.w790517 J) E.e₇ y ((j, .inl (s, b)), .inl (.inl r)) = y ((j, .inr (s, some (.inl b))), .inl (.inl r)) := by
  rw [← E.flag]; exact w081966 (E.w790517 J) E.e₇ y (j, _) r

def w481141 (y : (J × ((Bool × Bool) ⊕ S)) × ((Bool ⊕ T) ⊕ Fin w) → F) (b : Bool) : ℕ :=
  #{p : J × Bool | y ((p.1, .inl (p.2, b)), .inl (.inl true)) = 1 ∧ y ((p.1, .inl (p.2, b)), .inl (.inl false)) = 1}
lemma w721197 (y : (J × w812906 (Bool ⊕ R)) × w809348 (Bool ⊕ R) (t + 1) w → F) : w481141 (w019884 (E.w790517 J) E.e₇ y) = w361913 y := by
  funext b; simp only [w481141, w361913, w180416]

variable (hk : card J ≤ 2 ^ k) (hn : card J < 2 ^ n) (h : v166225 D i p γ A) {c : J × (Bool ⊕ w613442) → F} {μ : J → J}
  (hμ : w544864 c μ)
include hk hn h hμ

theorem w774524 : v860484 D i p (2 * card J) (card J * card L)
    (fun z : J × L → F => v777704 (∀ a b, v244647 (fun j k => c (j, k)) a b → ∀ k, z (a, k) = z (b, k)))
    (fun z y => E.w859874 g M A (Sum.elim (Sum.elim c z) y) * w682678 y) fun _ y => w481141 y := by
  obtain ⟨π, h1, h2⟩ := hμ.v639631 (g := g) (D := M) E.e₄ E.e₅ hn
  refine (w195922 (w979611 E.e₁ E.e₂ E.e₃ hk h h1) fun (z : J × L → F) p =>
    v341924 g M c (fun y => z (y, p.2.2)) p.2.1 p.1).congr (fun z => w279204 ?_) fun z m => ?_
  · exact ⟨fun H y k => (h2 fun y => z (y, k)).1 (fun a b m => H a b m k) y,
      fun H a b m k => (h2 fun y => z (y, k)).2 (fun y => H y k) a b m⟩
  · simp only [w841064, w721197, w412838.v537254]

theorem w352854 (z y) (H : E.w859874 g M A (Sum.elim (Sum.elim c z) y) * w682678 y ≠ 0) (b) :
    wt (fun r : J × Bool => y ((r.1, .inl (r.2, b)), .inl (.inl true))) ≤ 2 * w481141 y b := by
  obtain ⟨π, h1, -⟩ := hμ.v639631 (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨y, rfl, H'⟩ := w232439 E g M H
  simp only [w721197, w180416]
  exact w378996 E.e₁ E.e₂ E.e₃ hk h.mask h1 H' b

theorem w990169 : ∃ ρ : J × Bool × Bool → F, ∀ z y, E.w859874 g M A (Sum.elim (Sum.elim c z) y) * w682678 y ≠ 0 →
    ∀ r : J × Bool × Bool, y ((r.1, .inl r.2), .inl (.inl false)) = ρ r := by
  obtain ⟨π, h1, -⟩ := hμ.v639631 (g := g) (D := M) E.e₄ E.e₅ hn
  obtain ⟨ρ, hρ⟩ := w051390 E.e₁ E.e₂ E.e₃ hk h.mask h1
  refine ⟨fun r => ρ r.1 r.2.1, fun z y H r => ?_⟩
  obtain ⟨y, rfl, H'⟩ := w232439 E g M H
  exact (w180416 E y r.1 r.2.1 r.2.2 _).trans (hρ _ _ H' ..)

theorem w926586 (w331914 : 0 ≤ γ) (α : J × ((Bool × Bool) ⊕ S) → F) :
    v468098 (fun r : J × L => decide (c (r.1, .inl false) = 1))
      (wt (v337716 g M E.e₄ E.e₅ c (w057762 g M c n) · none) * (card L + 3 * w) - wt α * w / 4 +
        γ * wt fun r : J × Bool × Bool => α (r.1, .inl r.2))
      fun z => ∑ y, v777704 (∀ j, y (j, .inl (.inl true)) = α j) * (E.w859874 g M A (Sum.elim (Sum.elim c z) y) * w682678 y) := by
  obtain ⟨π, h1, -⟩ := hμ.v639631 (g := g) (D := M) E.e₄ E.e₅ hn
  refine (((w883496 E.e₁ E.e₂ E.e₃ hk w331914 h h1 fun j => α (E.w790517 J j)).v121055 (fun (z : J × L → F) p =>
    v341924 g M c (fun y => z (y, p.2.2)) p.2.1 p.1) ?_).mono (le_of_eq ?_)).congr fun z => ?_
  · rintro ⟨y, _ | _, i⟩ x x' e
    · simp only [w276627]
      split_ifs with t
      exacts [e _ (by simp [(w936679 t).2]), rfl]
    · simp only [w981312]
      split_ifs with t
      exacts [e _ (by simp [t.2, w701909, t]), rfl]
  · have e1 : wt (fun j => α (E.w790517 J j)) = wt α := card_equiv (E.w790517 J) (by simp)
    rw [e1]
    simp [w412838.w790517, E.flag]
  · simp only [w841064, (E.w790517 J).surjective.forall, w081966, w412838.v537254]

end
end w357961.v810778.v518328
