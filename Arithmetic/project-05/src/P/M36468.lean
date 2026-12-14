module

public import P.M75134
public import P.M58773
public import P.M22174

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

structure w412838 where
  (T' l T H π b w392597 w816339 w342685 k₀ : ℕ)
  ε : v188849 T' × v188849 (l + 1) ≃+ v188849 T
  (w464435 w046264 w812906 : Type)
  [w674330 : Fintype w464435] [w399631 : Fintype w046264] [w514551 : Fintype w812906]
  ψ : (v188849 T × Fin (H + 1) × Fin π → Fin b → F) → v188849 T × Fin (H + 1) × Fin π →
    v188849 T × (Fin (H + 1) × Fin π ⊕ Fin w392597)
  cn : Fin (H + 1) × Fin π ⊕ Fin w816339 × Bool ⊕ Fin w342685 ↪ v188849 T
attribute [instance] w412838.w674330 w412838.w399631 w412838.w514551

namespace w412838
variable (𝓛 : w412838)
abbrev w376745 := Fin (𝓛.H + 1) × Fin 𝓛.π
abbrev w536022 := v188849 𝓛.T × (𝓛.w376745 ⊕ Fin 𝓛.w816339 × Bool ⊕ Fin 𝓛.w342685)
abbrev w236689 := v188849 𝓛.T × Fin (𝓛.H + 1) × 𝓛.w464435
abbrev w613442 := Fin 𝓛.T ⊕ Fin 𝓛.T
abbrev w836223 := Fin 𝓛.w392597 ⊕ Fin 𝓛.w816339 ⊕ Fin 𝓛.w342685
abbrev w779882 := 𝓛.w464435 × 𝓛.w812906 ⊕ Fin 𝓛.π ⊕ Fin 𝓛.w392597 ⊕ Fin 𝓛.w816339 × Bool ⊕ Fin 𝓛.w342685
abbrev w189078 := 𝓛.w464435 × 𝓛.w046264 ⊕ 𝓛.w779882 × (Bool ⊕ 𝓛.w613442)
abbrev w775528 := 𝓛.w189078 ⊕ 𝓛.w836223 × v188849 (𝓛.l + 1) ⊕ Bool × Fin 𝓛.π × v188849 𝓛.l
abbrev w609625 := Fin 𝓛.H × Fin 𝓛.π × v188849 𝓛.l
abbrev w421579 := v188849 𝓛.T → 𝓛.w376745 × v188849 𝓛.l → F
abbrev w585698 := v188849 𝓛.T → Fin 𝓛.π × v188849 𝓛.l → F
abbrev w141995 := v188849 𝓛.T → Fin 𝓛.k₀ ⊕ 𝓛.w836223 × v188849 (𝓛.l + 1) → F
abbrev v921748 := v188849 (𝓛.l + 1) × (𝓛.w376745 ⊕ Fin 𝓛.w342685)
abbrev w102026 := 𝓛.w046264 ⊕ 𝓛.w812906 × v188849 (𝓛.l + 1)

def w919249 (c : Fin (𝓛.H + 1)) : 𝓛.w421579 ≃ 𝓛.w585698 × (v188849 𝓛.T → 𝓛.w609625 → F) where
  toFun s := (fun g p => s g ((c, p.1), p.2), fun g p => s g ((c.succAbove p.1, p.2.1), p.2.2))
  invFun u g p := (finSuccEquiv' c p.1.1).elim (u.1 g (p.1.2, p.2)) fun k => u.2 g (k, p.1.2, p.2)
  left_inv s := by
    funext g ⟨⟨d, p⟩, j⟩
    rcases eq_or_ne d c with rfl | h
    · simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq h; simp
  right_inv u := by ext <;> simp
def v775217 (n : 𝓛.w536022) : 𝓛.w613442 → F := Sum.elim n.1 (𝓛.cn n.2)
def w343252 (x : v188849 𝓛.T → 𝓛.v921748 → F) (o : v188849 𝓛.T × (𝓛.w376745 ⊕ Fin 𝓛.w342685)) : w689164 (𝓛.l + 1) :=
  fun j => x (𝓛.ε ((𝓛.ε.symm o.1).1, j)) ((𝓛.ε.symm o.1).2, o.2)
def w755921 (s : F) (x : v188849 𝓛.T → 𝓛.v921748 → F) : 𝓛.w421579 := fun g p => 𝓛.w343252 x (g, .inl p.1) (Fin.cons s p.2)
def w473265 : Prop := ∀ k, (∀ γ : Fin (𝓛.H + 1), #{o | w733006 (k o) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
  (∀ o, w733006 (k o) < 𝓛.H + 1) → (𝓛.ψ k).Injective ∧ ∀ o g p, 𝓛.ψ k o = (g, .inl p) → w733006 (k o) = p.1
def w508093 (c : ℕ) : Prop := ∀ (Kv : Type) [Fintype Kv],
  ∃ Θ : (v188849 𝓛.T → 𝓛.w376745 × Fin 𝓛.b ⊕ (𝓛.w376745 ⊕ 𝓛.w376745 ⊕ Fin 𝓛.w392597) × Kv → F) → w654877,
    @w851932 Val.v509967 _ _ (c * card 𝓛.w376745 * (card Kv + (𝓛.T + 1) ^ 4)) Θ ∧ ∀ x, (∀ γ : Fin (𝓛.H + 1),
      #{o : v188849 𝓛.T × 𝓛.w376745 | w733006 (fun t => x o.1 (.inl (o.2, t))) = γ} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T) →
      (∀ o : v188849 𝓛.T × 𝓛.w376745, w733006 (fun t => x o.1 (.inl (o.2, t))) < 𝓛.H + 1) →
      Θ x = v777704 (∀ g p v, x g (.inr (.inr p, v)) = w043798 (fun _ => 1) (𝓛.ψ fun o t => x o.1 (.inl (o.2, t)))
        (fun o => x o.1 (.inr (.inl o.2, v))) (g, p))

def w312279 (x : 𝓛.w775528 → F) (sl : (𝓛.w464435 × 𝓛.w812906) × v188849 (𝓛.l + 1) → F) (i : 𝓛.w779882) (j : v188849 (𝓛.l + 1)) : F :=
  i.elim (fun s => sl (s, j)) (Sum.elim (fun p => x (.inr (.inr (decide (j 0 = 1), p, Fin.tail j))))
    fun u => x (.inr (.inl (u.map id (Sum.map Prod.fst id), j))))
def v382616 (Φ : (v188849 𝓛.T → 𝓛.w464435 × 𝓛.w102026 → F) → w654877) (x : v188849 𝓛.T → 𝓛.w775528 → F) : w654877 :=
  ∑ sl : v188849 𝓛.T → (𝓛.w464435 × 𝓛.w812906) × v188849 (𝓛.l + 1) → F,
    v777704 (∀ g s j, x g (.inl (.inr (.inl s, .inl true))) = 0 → sl g (s, j) = 0) *
    (w362597 (fun g (p : 𝓛.w779882 × ((Bool ⊕ 𝓛.w613442) ⊕ v188849 (𝓛.l + 1))) =>
      p.2.elim (fun k => x g (.inl (.inr (p.1, k)))) (𝓛.w312279 (x g) (sl g) p.1)) *
    Φ fun g p => p.2.elim (fun k => x g (.inl (.inl (p.1, k)))) fun s => sl g ((p.1, s.1), s.2))
end w412838

def w174206 {T : ℕ} {J w102026 : Type} [Fintype J] (E : (w102026 → F) → w654877) (x : v188849 T → J × w102026 → F) : w654877 :=
  ∏ g, ∏ j, E fun k => x g (j, k)

structure w308973 (𝓛 : w412838) where
  w222901 : 𝓛.w236689 → 𝓛.w046264 → F
  src : 𝓛.w236689 → 𝓛.w812906 → Option 𝓛.w536022

namespace w308973
variable {𝓛 : w412838} (p : w308973 𝓛)
def w049990 (n : 𝓛.w536022) : Option (Fin (𝓛.H + 1)) :=
  if h : ∃ s : 𝓛.w236689 × 𝓛.w812906, p.src s.1 s.2 = some n then some h.choose.1.2.1 else none
def v233583 (o : v188849 𝓛.T × 𝓛.w376745) : Fin 𝓛.b → F := w687516 𝓛.b ((p.w049990 (o.1, .inl o.2)).elim 0 Fin.val)
def v364617 : Prop := (∀ n j s j' s', p.src j s = some n → p.src j' s' = some n → j = j' ∧ s = s') ∧
  (∀ g q, p.w049990 (g, .inl q) ≠ none) ∧ (∀ g a, p.w049990 (g, .inr (.inr a)) ≠ none) ∧
  (∀ g r, p.w049990 (g, .inr (.inl (r, false))) = none ↔ p.w049990 (g, .inr (.inl (r, true))) = none) ∧
  ∀ c, #{o : v188849 𝓛.T × 𝓛.w376745 | p.w049990 (o.1, .inl o.2) = some c} ≤ (𝓛.π + 1) * 2 ^ 𝓛.T
def val (E : (𝓛.w102026 → F) → w654877) (w : v188849 𝓛.T × (𝓛.w376745 ⊕ Fin 𝓛.w342685) → w689164 (𝓛.l + 1)) : w654877 :=
  ∑ y : v188849 𝓛.T × Fin 𝓛.w816339 → w689164 (𝓛.l + 1),
    v777704 (∀ t, p.w049990 (t.1, .inr (.inl (t.2, false))) = none → y t = 0) * ∏ j, E (Sum.elim (p.w222901 j) fun s =>
      (p.src j s.1).elim 0 (fun n => n.2.elim (fun q => w (n.1, .inl q))
        (Sum.elim (fun r => y (n.1, r.1)) fun a => w (n.1, .inr a))) s.2)
def v672741 (c : Fin (𝓛.H + 1)) (g : v188849 𝓛.T) : 𝓛.w779882 → Option 𝓛.w536022 :=
  Sum.elim (fun s => p.src (g, c, s.1) s.2) (Sum.elim
    (fun q => if h : ∃ o, 𝓛.ψ p.v233583 o = (g, .inl (c, q)) then some (h.choose.1, .inl h.choose.2) else none) (Sum.elim
    (fun r => if h : ∃ o, 𝓛.ψ p.v233583 o = (g, .inr r) ∧ p.w049990 (o.1, .inl o.2) = some c
      then some (h.choose.1, .inl h.choose.2) else none)
    fun u => if p.w049990 (g, .inr u) = some c then some (g, .inr u) else none))
def w556193 (c : Fin (𝓛.H + 1)) (g : v188849 𝓛.T) : 𝓛.w189078 → F :=
  Sum.elim (fun k => p.w222901 (g, c, k.1) k.2) fun k => k.2.elim
    (fun a => v777704 (p.v672741 c g k.1 ≠ none ∧ (a = true ∨ k.1.isLeft))) ((p.v672741 c g k.1).elim 0 𝓛.v775217)
def w615379 (s : F) (γ : 𝓛.w141995) (x sg : 𝓛.w421579) : w654877 :=
  v777704 (∀ g j, (∀ q, sg g (q, j) = w043798 (fun _ => 1) (𝓛.ψ p.v233583) (fun o => x o.1 (o.2, j)) (g, .inl q)) ∧
    ∀ r, γ g (.inr (.inl r, Fin.cons s j)) = w043798 (fun _ => 1) (𝓛.ψ p.v233583) (fun o => x o.1 (o.2, j)) (g, .inr r))
def w887237 (γ : 𝓛.w141995) (w : v188849 𝓛.T × Fin 𝓛.w342685 → w689164 (𝓛.l + 1)) : w654877 :=
  v777704 (∀ g j, (∀ r, p.w049990 (g, .inr (.inl (r, false))) = none → γ g (.inr (.inr (.inl r), j)) = 0) ∧
    ∀ a, γ g (.inr (.inr (.inr a), j)) = w (g, a) j)
def w321856 (c : Fin (𝓛.H + 1)) (z : 𝓛.w141995 × 𝓛.w585698 × 𝓛.w585698) (g : v188849 𝓛.T) : 𝓛.w775528 → F :=
  Sum.elim (p.w556193 c g) (Sum.elim (fun k => z.1 g (.inr k)) fun k => cond k.1 z.2.2 z.2.1 g k.2)
def v970709 (g : v188849 𝓛.T) : (Fin (𝓛.H + 1) × 𝓛.w464435) × (𝓛.w046264 ⊕ 𝓛.w812906 × Option 𝓛.w613442) ⊕
    (𝓛.w376745 ⊕ Fin 𝓛.w816339 × Bool ⊕ Fin 𝓛.w342685) × Option (Fin 𝓛.b) → F :=
  Sum.elim (fun k => k.2.elim (p.w222901 (g, k.1)) fun s => (p.src (g, k.1) s.1).elim 0 fun n => s.2.elim 1 (𝓛.v775217 n))
    fun k => (p.w049990 (g, k.1)).elim 0 fun c => k.2.elim 1 (w687516 𝓛.b c)
end w308973

structure v853187 (𝓛 : w412838) (x : ℕ) where
  good : (v188849 𝓛.T → Fin 𝓛.k₀ → F) → Prop
  w758493 : (v188849 𝓛.T → Fin 𝓛.k₀ → F) → w308973 𝓛
  ok : ∀ κ, good κ → (w758493 κ).v364617
  fn : w523590 (x * 2 ^ 𝓛.T) fun (κ : v188849 𝓛.T × Fin 𝓛.k₀ → F) (y : v188849 𝓛.T × Option _) =>
    v777704 (good fun g k => κ (g, k)) * y.2.elim 1 ((w758493 fun g k => κ (g, k)).v970709 y.1)

def v853187.v489398 {𝓛 : w412838} {x : ℕ} (P : v853187 𝓛 x) (w : v188849 𝓛.T × Fin 𝓛.w342685 → w689164 (𝓛.l + 1))
    (w823596 : Fin (𝓛.H + 1) → (v188849 𝓛.T → 𝓛.w775528 → F) → (v188849 𝓛.T → 𝓛.w609625 → F) → (v188849 𝓛.T → 𝓛.w609625 → F) → w654877)
    (xl w804753 : 𝓛.w421579) : w654877 :=
  v532100 𝓛.w919249 (fun (γ : 𝓛.w141995) x s => v777704 (P.good fun g k => γ g (.inl k)) *
      ((P.w758493 fun g k => γ g (.inl k)).w887237 γ w * (P.w758493 fun g k => γ g (.inl k)).w615379 0 γ x s))
    (fun γ x s => (P.w758493 fun g k => γ g (.inl k)).w615379 1 γ x s)
    (fun c z => w823596 c ((P.w758493 fun g k => z.1 g (.inl k)).w321856 c z)) xl w804753

end
end w357961.v810778
