import Mathlib
import P.M68187
import P.M20576
import P.M78230
import P.M29894

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w902030

open Filter NumberField IsDedekindDomain w099071 w733392 w598703
open w211692.Z (hyp w964983 w091487 w283116)

noncomputable section

structure Base : Prop where
  w747348 : w971503
  w583709 : w643057
  w462446 : w101995
  w810668 : w529457
  w623347 : w553107
  w355749 : w399263
  w331617 : w442963
  ext : w745613
  res : w411425
  w273546 : w092639
  p1 : w047994
  p2 : w260135
  w042049 : w645496
  w182631 : w239012
  w868376 : w413376
  w773159 : w598703.w886707
  w126696 : w598703.w141886
  t2 : w598703.w074002
  w823203 : w598703.w561525

open Classical in
def w643598 {α : Type} (w016332 : α → Prop) (R : α → α → Prop) : Submodule ℤ (α → ℤ) :=
  Submodule.span ℤ ({v | ∃ i, w016332 i ∧ v = Pi.single i 1} ∪
    {v | ∃ i k, R i k ∧ v = Pi.single i 1 - Pi.single k 1})

def w234207 {α : Type} (T : Finset α) : Submodule ℤ (α → ℤ) := w643598 (fun i => i ∈ T) fun i k => i = k

def w902061 {α : Type} (x : α → ℂ) : Submodule ℤ (α → ℤ) :=
  w643598 (fun i => w974330 (x i)) fun i k => ∃ N, w528275 N (x i) (x k)

def w289060 {α : Type} (x : α → ℂ) : Submodule ℤ (α → ℤ) :=
  w643598 (fun i => IsAlgebraic ℚ (x i)) fun i k => ∃ N, w528275 N (x i) (x k)

def w165270 {α : Type} (x : ℕ → α → ℂ) (i k : α) : Prop := ∃ N, ∀ᶠ m in hyp, w528275 N (x m i) (x m k)

def w524799 {α : Type} (x : ℕ → α → ℂ) : Submodule ℤ (α → ℤ) :=
  w643598 (fun i => ∃ c, w974330 c ∧ ∀ᶠ m in hyp, x m i = c) (w165270 x)

def w401041 {α : Type} (x : ℕ → α → ℂ) : Submodule ℤ (α → ℤ) :=
  w643598 (fun i => ∀ᶠ m in hyp, IsAlgebraic ℚ (x m i)) (w165270 x)

def w040329 {α : Type} (x : α → w340002) : α → ℂ := fun i => (x i : ℂ)

def v780494 {F α ι : Type} (x : ℕ → α → F) (y : ℕ → ι → F) : ℕ → α ⊕ ι → F := fun m => Sum.elim (x m) (y m)

def w468464 {a n : ℕ} (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002) (m : ℕ) : ℕ := v201174 (v780494 x y m) + 2
def v273172 {a n : ℕ} (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002) (m : ℕ) : ℝ := v568159 (x m) + v568159 (y m)

def w248924 (a n : ℕ) : Prop :=
  ∀ (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002), (∀ m, w070671 (y m)) → w524799 (fun m => w040329 (x m)) = ⊥ →
    w420949 y = ⊥ → ∀ᶠ m in hyp, w758239 (w902061 (w040329 (x m))) + w758239 (w156585 (y m)) ≤ w627172 ℚ (v512875 (v780494 x y))

def w951271 {a n : ℕ} (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002) : Prop :=
  ∀ (T : Finset (Fin a)) (k : ℕ) (b : Fin k → Fin n → ℤ), (T ≠ Finset.univ ∨ k < n) →
    LinearIndependent ℤ b → ∀ᶠ m in hyp, w627172 ℚ (v512875 (v780494 x y)) + T.card + k <
      w627172 ℚ (v512875 (v780494 (fun m (i : T) => x m i) fun m => w857491 b (y m))) + w758239 (w234207 T ⊔ w902061 (w040329 (x m))) +
        w758239 (Submodule.span ℤ (Set.range b) ⊔ w156585 (y m))

def w570214 {a n : ℕ} (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002) : Prop :=
  0 < a + n ∧ (∀ m, w070671 (y m)) ∧ w524799 (fun m => w040329 (x m)) = ⊥ ∧ w420949 y = ⊥ ∧ w951271 x y

def w058485 : Prop := ∃ c κ : ℝ, w283116 c κ

open Classical in
def w966260 : Prop :=
  ∀ (α : Type) [Fintype α] (w016332 : α → Prop) (R : α → α → Prop), Equivalence R →
    (∀ i k, R i k → w016332 i → w016332 k) →
    (∀ v : α → ℤ, v ∈ w643598 w016332 R ↔ ∀ i, ¬ w016332 i → ∑ k ∈ Finset.univ.filter (fun k => R i k), v k = 0) ∧
    (∃ T : Finset α, (∀ i ∈ T, ¬ w016332 i) ∧ (∀ i ∈ T, ∀ k ∈ T, R i k → i = k) ∧
      ∀ i, ¬ w016332 i → ∃ k ∈ T, R k i) ∧
    (∀ T : Finset α, (∀ i ∈ T, ¬ w016332 i) → (∀ i ∈ T, ∀ k ∈ T, R i k → i = k) →
      T.card + w758239 (w643598 w016332 R) ≤ Fintype.card α) ∧
    (∀ T : Finset α, (∀ i, ¬ w016332 i → ∃ k ∈ T, R k i) → Fintype.card α ≤ T.card + w758239 (w643598 w016332 R)) ∧
    ∀ T : Finset α, w758239 (w234207 T) = T.card ∧
      w234207 T ⊔ w643598 w016332 R = w643598 (fun i => w016332 i ∨ ∃ k ∈ T, R k i) R ∧
      w758239 (w234207 T ⊓ w643598 w016332 R) = w758239 (w643598 (fun i : T => w016332 i) fun i k : T => R i k)

def v461021 : Prop :=
  (∀ x : ℂ, w528275 1 x x) ∧ (∀ N x y, w528275 N x y → w528275 N y x ∧ 1 ≤ N ∧ (w974330 x ↔ w974330 y) ∧
    (IsAlgebraic ℚ x ↔ IsAlgebraic ℚ y)) ∧
  (∀ N M x y w, w528275 N x y → w528275 M y w → ∃ K ≤ N * M, w528275 K x w) ∧
  (∀ N x, {y | w528275 N x y}.Finite ∧ {y | w528275 N x y}.ncard ≤ N ^ 4) ∧
  (∀ x, (w974330 x ↔ ∃ N, 2 ≤ N ∧ w528275 N x x) ∧ (w974330 x → IsAlgebraic ℚ x)) ∧
  (∀ N, 2 ≤ N → {x | w528275 N x x}.Finite) ∧
  (∀ (σ : w915440) (x y : w340002) (N : ℕ), (w528275 N (σ x : w340002) (σ y : w340002) ↔ w528275 N x y) ∧
    (w974330 (σ x : w340002) ↔ w974330 x)) ∧
  ∀ (α : Type) [Fintype α] (x : ℕ → α → ℂ), Equivalence (w165270 x) ∧
    (∀ i k, w165270 x i k → (∃ c, w974330 c ∧ ∀ᶠ m in hyp, x m i = c) → ∃ c, w974330 c ∧ ∀ᶠ m in hyp, x m k = c) ∧
    (∀ᶠ m in hyp, w524799 x ≤ w902061 (x m)) ∧ ∀ᶠ m in hyp, w401041 x ≤ w289060 (x m)

def w364640 : Prop :=
  ∃ (c : ℕ) (Φ : ℕ → MvPolynomial (Fin 2) ℤ), ∀ N, 1 ≤ N → w733392.G.w632472 (Φ N) ((N + 1) ^ c) ∧
    (∀ x y : ℂ, MvPolynomial.aeval ![x, y] (Φ N) = 0 ↔ w528275 N x y) ∧
    ∀ (E : Type) [Field E] [CharZero E] (u v : E), MvPolynomial.aeval ![u, v] (Φ N) = 0 →
      IsAlgebraic (IntermediateField.adjoin ℚ {u}) v

def w447294 : Prop :=
  (∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E] [Fintype ι]
    [Fintype κ] [Fintype π] (p : π → E) (P : ι → E) (c : κ → E),
    (∀ l, c l ∈ IntermediateField.adjoin ℚ (Set.range P)) →
    (∀ l, IsAlgebraic (IntermediateField.adjoin C (Set.range p)) (c l)) →
      w627172 C (Sum.elim p P) + w627172 ℚ c ≤ w627172 C p + w627172 ℚ P) ∧
  ∀ (E E' α ι τ κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype α] [Fintype ι]
    [Fintype τ] [Fintype κ] (x : α → E) (y : ι → E) (x' : α → E') (y' : ι → E') (f : τ → α)
    (b : κ → ι → ℤ), w070671 y → w070671 y' → (∀ G : MvPolynomial (α ⊕ ι) ℤ,
      MvPolynomial.aeval (Sum.elim x y) G = 0 ↔ MvPolynomial.aeval (Sum.elim x' y') G = 0) →
      w627172 ℚ (Sum.elim (x ∘ f) (w857491 b y)) = w627172 ℚ (Sum.elim (x' ∘ f) (w857491 b y')) ∧
        w627172 ℚ (Sum.elim x y) = w627172 ℚ (Sum.elim x' y')

def w677466 : Prop :=
  (w058485 → ∃ j : ℕ, ∀ (ι : Type) [Fintype ι] (P : ι → w340002) (i k : ι),
    (∀ N, ¬ w974330 (P i) → w528275 N (P i) (P k) → N ≤ (v201174 P + 2) ^ j) ∧
    (w974330 (P i) → v818239 (P i) ≤ ((v201174 P : ℝ) + 2) ^ j ∧ ∃ N, 2 ≤ N ∧ N ≤ (v201174 P + 2) ^ j ∧ w528275 N (P i) (P i))) ∧
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (l : F), l ≠ 0 → l ≠ 1 →
    v818239 (w211692.S.w560522 l) ≤ 20 * (v818239 l + 1) ∧ v818239 l ≤ 100 * (v818239 (w211692.S.w560522 l) + 1)

def w647341 : Prop := w012384 → w058485

def w013951 : Prop := Base → w447294
def w957526 : Prop := Base → v461021 → w364640 → w677466
def w383820 : Prop := Base → w647341

def w829094 : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (τ ι L : Type) [Fintype τ] [Fintype ι] [Fintype L] (t P Q R : τ → F) (η : ι → F) (c : L → ι → C)
      (w : L → F), (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) → w070671 η →
      (∀ lam : L → C, (∑ l, lam l • c l) ∈ w689222 C (w404307 C η) → lam = 0) →
      (∀ l, D (w l) = ∑ i, c l i • (D (η i) / η i)) → (Nonempty τ ∨ ∃ i, D (η i) ≠ 0) →
      Fintype.card τ + Fintype.card L + 1 ≤ w627172 C (Sum.elim t w) + w627172 C (Sum.elim (w211692.w178212 Q R) η) ∨
        ∃ i k : τ, i ≠ k ∧ w211692.v857391 C ({t i, t k} : Set F) ≤ 1 ∧
          w211692.v857391 C ({w211692.w178212 Q R i, w211692.w178212 Q R k} : Set F) ≤ 1

instance w082366 : IsDomain w964983 := w211692.Z.w878467.w333833

abbrev w902096 : Type := FractionRing w964983

def toM {κ : Type} (f : κ → w964983) : κ → w902096 := fun i => algebraMap w964983 w902096 (f i)

def w779472 (f : w964983) : Prop := ∃ c : ℂ, ∀ s : w091487, (f : w091487 → ℂ) s = c

def w369767 {α ι : Type} (z x : α → w964983) (w η : ι → w964983) : Prop :=
  (∀ i (s : w091487), 0 < ((z i : w091487 → ℂ) s).im ∧ (x i : w091487 → ℂ) s = w211692.w478872 ((z i : w091487 → ℂ) s)) ∧
    ∀ j (s : w091487), (η j : w091487 → ℂ) s = w211692.F.w221971 ((w j : w091487 → ℂ) s)

def w938944 : Prop :=
  ∀ (τ ι L : Type) [Fintype τ] [Fintype ι] [Fintype L] (z x : ℕ → τ → w964983) (w η : ℕ → ι → w964983)
    (c : L → ι → ℤ), (∀ᶠ m in hyp, w369767 (z m) (x m) (w m) (η m) ∧ ∀ i, ¬ w779472 (z m i)) →
    (∀ i k N, i ≠ k → ¬ ∀ᶠ m in hyp, ∀ s : w091487, w528275 N ((x m i : w091487 → ℂ) s) ((x m k : w091487 → ℂ) s)) →
    (∀ lam : L → ℤ, (∀ᶠ m in hyp, w779472 (∑ j, (∑ l, lam l * c l j) • w m j)) → lam = 0) →
    (Nonempty τ ∨ ∃ j, ∀ᶠ m in hyp, ¬ w779472 (w m j)) →
      Fintype.card τ + Fintype.card L + 1 ≤
        w726142 ℂ (fun m => toM (Sum.elim (z m) fun l => ∑ j, c l j • w m j)) +
          w726142 ℂ (fun m => toM (Sum.elim (x m) (η m)))

def w322647 : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (ξ : α → ℂ) (y : ι → ℂ) (I : Finset (α ⊕ ι)), w070671 y →
    AlgebraicIndependent w340002 (fun i : I => Sum.elim ξ y i) →
    (∀ i, IsAlgebraic (IntermediateField.adjoin w340002 (Set.range fun i : I => Sum.elim ξ y i))
      (Sum.elim ξ y i)) →
    ∃ (z x : α → w964983) (w η : ι → w964983), w369767 z x w η ∧
      (∀ G : MvPolynomial (α ⊕ ι) w340002, (∀ s : w091487, MvPolynomial.aeval
        (fun i => ((Sum.elim x η i : w964983) : w091487 → ℂ) s) G = 0) ↔ MvPolynomial.aeval (Sum.elim ξ y) G = 0) ∧
      (∀ i ∈ I, ∃ u v : ℂ, ∀ s : w091487, ((Sum.elim z w i : w964983) : w091487 → ℂ) s = u + v * ((s : ℝ) : ℂ)) ∧
      (∀ i, w779472 (z i) ↔ IsAlgebraic ℚ (ξ i)) ∧ ∀ b : ι → ℤ, w779472 (∑ j, b j • w j) ↔ b ∈ w404307 w340002 y

def w150221 : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (ξ : ℕ → α → ℂ) (η : ℕ → ι → ℂ), (∀ m, w070671 (η m)) →
    ∀ᶠ m in hyp, w758239 (w289060 (ξ m)) + w758239 (w404307 w340002 (η m)) + w627172 w340002 (v780494 ξ η m) ≤
      w758239 (w401041 ξ) + w758239 (w102096 w340002 η) + w726142 w340002 (v780494 ξ η)

def w908511 : Prop := Base → w829094
def w620415 : Prop := Base → w829094 → w938944
def w575476 : Prop := Base → w322647
def w367377 : Prop := Base → w966260 → v461021 → w364640 → w938944 → w322647 → w150221

def w064955 : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002), (∀ a' n', a' + n' < a + n → w248924 a' n') →
    (∀ m, w070671 (y m)) → w524799 (fun m => w040329 (x m)) = ⊥ → w420949 y = ⊥ →
    (∀ᶠ m in hyp, w627172 ℚ (v512875 (v780494 x y)) < w758239 (w902061 (w040329 (x m))) + w758239 (w156585 (y m))) → w570214 x y

def v773960 : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002), w570214 x y →
    (∀ σ : ℕ → w915440, w570214 (fun m => w391106 (σ m) (x m)) fun m => w391106 (σ m) (y m)) ∧
    (∀ L : ℕ, ∀ᶠ m in hyp, w886667 (y m) L) ∧
    (∀ᶠ m in hyp, ∀ l, w974330 (x m l) ∨ ∃ l', l' ≠ l ∧ ∃ N, w528275 N (x m l) (x m l')) ∧
    ∀ w314287 : ℕ, ∀ᶠ m in hyp, ∀ l l' N, w099071.v667774 N (w040329 (x m)) l l' → w314287 < N

def w654583 : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002), w570214 x y →
    ∀ B : Submodule ℤ (Fin n → ℤ), w758239 B < n →
    ∃ (k N : ℕ) (b : Fin k → Fin n → ℤ) (α : Fin (N + 1) → Fin n → ℤ)
      (g : Fin (N + 1) → MvPolynomial (Fin a ⊕ Fin k) ℤ), (∀ l, b l ∈ B) ∧
      (∀ i j, i ≠ j → α i - α j ∉ B) ∧
      ∀ᶠ m in hyp, (∀ i, MvPolynomial.aeval (Sum.elim (x m) (w857491 b (y m))) (g i) ≠ 0) ∧
        ∑ i, MvPolynomial.aeval (Sum.elim (x m) (w857491 b (y m))) (g i) * w544947 (α i) (y m) = 0

def w114365 : Prop := Base → w966260 → v461021 → w064955
def w780959 : Prop := Base → w966260 → v461021 → w447294 → v773960
def w602209 : Prop := Base → w966260 → w447294 → w654583

def w206550 {a c : ℕ} (pp : Fin c → Fin a × Fin a) (T : Finset (Fin a)) (x : Fin a → ℂ) : Prop :=
  (∀ i ∈ T, ¬ w974330 (x i)) ∧ (∀ i ∈ T, ∀ k ∈ T, (∃ N, w528275 N (x i) (x k)) → i = k) ∧
    (∀ e, ((pp e).1 = (pp e).2 ∧ w974330 (x (pp e).1)) ∨
      ((pp e).1 ∈ T ∧ (pp e).2 ∉ T ∧ ∃ N, w528275 N (x (pp e).1) (x (pp e).2))) ∧
    ∀ l, l ∉ T → ∃ e, (pp e).2 = l

open Classical in
def w354033 {a n : ℕ} (x : Fin a → w340002) (y : Fin n → w340002) (ξ : Fin a → ℂ) (η : Fin n → ℂ) : Prop :=
  (∀ G : MvPolynomial (Fin a ⊕ Fin n) w340002, MvPolynomial.aeval (Sum.elim ξ η) G = 0 →
    MvPolynomial.aeval (Sum.elim x y) G = 0) ∧ 0 < w627172 w340002 (Sum.elim ξ η) ∧
  w758239 (w234207 (Finset.univ.filter fun i => IsAlgebraic ℚ (ξ i)) ⊔ w902061 (w040329 x)) + w758239 (w404307 w340002 η ⊔ w156585 y) ≤
    w758239 (w289060 ξ) + w758239 (w404307 w340002 η) + w627172 w340002 (Sum.elim ξ η)

def w171972 : Prop :=
  ∀ (a n c c' : ℕ) (pp : Fin c → Fin a × Fin a) (T : Finset (Fin a))
    (w413139 : Finset (MvPolynomial (w211692.w026710.w533961 a n) ℂ)) (b : Fin c' → Fin n → ℤ) (p : w211692.w026710.w533961 a n → ℂ)
    (x : Fin a → w340002) (y : Fin n → w340002), w211692.w026710.w177288 pp w413139 b p → w211692.w026710.v482476 p = Sum.elim (w040329 x) (w040329 y) →
    w206550 pp T (w040329 x) → (∀ v ∈ w156585 y, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range b)) →
      ∃ (ξ : Fin a → ℂ) (η : Fin n → ℂ), w070671 η ∧ (∀ G ∈ w413139, MvPolynomial.eval (Sum.elim ξ η) G = 0) ∧
        w354033 x y ξ η

def v739701 : Prop :=
  ∀ a n : ℕ, ∃ j : ℕ, ∀ (c c' S : ℕ) (pp : Fin c → Fin a × Fin a)
    (w413139 : Finset (MvPolynomial (w211692.w026710.w533961 a n) ℂ)) (b : Fin c' → Fin n → ℤ) (x : Fin a → w340002)
    (y : Fin n → w340002), 2 ≤ S → w070671 y → v201174 (Sum.elim x y) ≤ S → v568159 x + v568159 y ≤ S →
    (∀ e, ∃ N ≤ S, w099071.v667774 N (w040329 x) (pp e).1 (pp e).2) → (∀ l, w544947 (b l) y = 1 ∧ ∀ i, |b l i| ≤ (S : ℤ)) →
    (∀ G ∈ w413139, MvPolynomial.eval (Sum.elim (w040329 x) (w040329 y)) G = 0) →
      ∃ ζ : w211692.w026710.w533961 a n → ℂ, w211692.w026710.v482476 ζ = Sum.elim (w040329 x) (w040329 y) ∧
        ∃ d : w211692.w026710.w775746 c c' → ℤ, w211692.w026710.w235409 pp w413139 ((S : ℝ) ^ j) b d ζ

def w729669 {a n : ℕ} (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002) : Prop :=
  ∃ (σ : ℕ → w915440) (ξ : ℕ → Fin a → ℂ) (η : ℕ → Fin n → ℂ), (∀ m, w070671 (η m)) ∧
    (∀ G : MvPolynomial (Fin a ⊕ Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (v780494 x y m) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (v780494 ξ η m) G = 0) ∧
    ∀ᶠ m in hyp, w354033 (w391106 (σ m) (x m)) (w391106 (σ m) (y m)) (ξ m) (η m)

def w534748 : Prop :=
  w058485 → ∀ (a n : ℕ) (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002), w570214 x y →
    (∃ j : ℕ, ∀ᶠ m in hyp, v273172 x y m ≤ (w468464 x y m : ℝ) ^ j) → w729669 x y

def w790561 : Prop := ∀ (a n : ℕ) (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002), w570214 x y → w729669 x y → False

def w398268 : Prop := Base → v461021 → v739701
def w518454 : Prop := Base → w966260 → v461021 → w364640 → w938944 → w171972
def w531729 : Prop := Base → w966260 → v461021 → w677466 → v773960 → v739701 → w171972 → w211692.w026710.w024267 → w534748
def w164152 : Prop := Base → w966260 → v461021 → w447294 → w364640 → v773960 → w150221 → w790561

def w211892 : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (x : ℕ → α → w340002) (y : ℕ → ι → w340002) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    (∀ m, w070671 (y m)) → ∃ (ξ : ℕ → α → ℂ) (η : ℕ → ι → ℂ), (∀ m, w070671 (η m)) ∧
      (∀ G : MvPolynomial (α ⊕ ι) ℤ,
        MvPolynomial.aeval (v512875 (v780494 ξ η)) G = 0 ↔ MvPolynomial.aeval (v512875 (v780494 x y)) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, (∀ b : ι → ℤ, (∀ i, |b i| ≤ (X m : ℤ) ^ j) →
        (w544947 b (y m) = 1 → w544947 b (η m) = 1) ∧ (b ∈ w404307 w340002 (η m) → v818239 (w544947 b (y m)) ≤ (X m : ℝ) ^ j')) ∧
        (∀ i k N, N ≤ X m ^ j → (w528275 N (x m i) (x m k) ↔ w528275 N (ξ m i) (ξ m k))) ∧
        ∀ i, IsAlgebraic ℚ (ξ m i) → v818239 (x m i) ≤ (X m : ℝ) ^ j'

def w506625 : Prop :=
  w058485 → ∀ (a n : ℕ) (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002) (A : ℕ → Fin n → Fin n → ℤ)
    (σ : ℕ → ℕ → w915440), w570214 x y → Proj y (w468464 x y) A →
    (∀ k m, w857491 (A m) (w391106 (σ k m) (y m)) = w857491 (A m) (y m)) →
      ∃ i, 1 ≤ i ∧ i ≤ a + n + 1 ∧ ∃ r φ j, ∀ᶠ m in hyp,
        w889690 (w468464 x y) (fun k m => w391106 (σ k m) (y m)) i r φ j m (w391106 (σ i m) (y m)) ∧
        ∀ l, v818239 (x m l) ≤ (w468464 x y m : ℝ) ^ j ∨
          ∃ k < i, ∃ l', ∃ N ≤ r, w528275 N (σ k m (x m l') : w340002) (σ i m (x m l) : w340002)

def w269864 : Prop :=
  w058485 → ∀ (a n : ℕ) (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002) (A : ℕ → Fin n → Fin n → ℤ), w570214 x y →
    Proj y (w468464 x y) A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : w915440 → Fin (t0 + 1), ∀ σ τ : w915440,
      w857491 (A m) (w391106 σ (y m)) = w857491 (A m) (y m) → w857491 (A m) (w391106 τ (y m)) = w857491 (A m) (y m) → cl σ = cl τ →
        (∀ l, v818239 (σ (y m l) / τ (y m l)) ≤ (w468464 x y m : ℝ) ^ j) ∧
          ∀ l, v818239 (x m l) ≤ (w468464 x y m : ℝ) ^ j ∨ σ (x m l) = τ (x m l)

def w170904 {a n : ℕ} (x : Fin a → w340002) (y u : Fin n → w340002) (Y : ℝ) : Set (Fin a ⊕ Fin n → w340002) :=
  (fun σ => w391106 σ (Sum.elim x y)) ''
    {σ | σ ∈ v050344 y u Y ∧ ∀ (τ : w915440) (l : Fin a), v818239 (x l) ≤ Y → σ (τ (x l)) = τ (x l)}

def w406518 : Prop :=
  w058485 → ∀ (a n : ℕ) (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002) (A : ℕ → Fin n → Fin n → ℤ), w570214 x y →
    Proj y (w468464 x y) A → ∃ μ w271445 : ℕ, ∀ᶠ m in hyp, ∀ Y : ℝ, (w468464 x y m : ℝ) ^ w271445 ≤ Y →
      (w170904 (x m) (y m) (w857491 (A m) (y m)) Y).ncard ≤ μ

def w355661 : Prop := Base → v461021 → w364640 → w211892
def w681541 : Prop := Base → w966260 → v461021 → w447294 → w677466 → w364640 → w150221 → v773960 → w211892 → w506625
def w895385 : Prop := Base → v461021 → w506625 → w269864
def w031676 : Prop := Base → w654583 → w269864 → w406518

def w585370 : Prop :=
  ∀ w496529 : ℕ, 1024 ≤ w496529 → ∃ M : ℕ, ∀ (lam x' : w340002) (N : ℕ), lam ≠ 0 → lam ≠ 1 →
    ¬ w974330 (w211692.S.w560522 lam : w340002) → w528275 N (w211692.S.w560522 lam : w340002) x' → (M : ℝ) < v818239 lam → M < N →
    ∃ w381933 : Finset w340002, ∀ (w131897 : Type) [Field w131897] [NumberField w131897] [IsGalois ℚ w131897] (φ : w131897 →+* w340002)
      (K : IntermediateField ℚ w131897) (l l' : K) (μ : ℕ) (H : Subgroup (w131897 ≃ₐ[ℚ] w131897)),
      (∀ z ∈ w381933, z ∈ Set.range φ) → φ l = lam → φ l' = x' → K.fixingSubgroup ≤ H →
      K.fixingSubgroup.relIndex H ≤ μ → ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
        (∀ v ∈ T, v.valuation K l = 1 ∧ v.valuation K (1 - l) = 1 ∧
          (∃ p : ℕ, p.Prime ∧ M < p ∧ ¬ p ∣ 6 * N ∧ (p : 𝓞 K) ∈ v.asIdeal) ∧
          ∃ w : HeightOneSpectrum (𝓞 w131897), w.asIdeal.LiesOver v.asIdeal ∧
            ∃ σ ∈ H, σ ∈ Ideal.inertia (w131897 ≃ₐ[ℚ] w131897) w.asIdeal ∧ σ (l : w131897) ≠ (l : w131897)) →
        ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (μ : ℝ) ^ 2 *
          ((10 * (v818239 lam + 1) + 50 * Real.log (6 * N)) / w496529 + M)

def w153466 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : K →+* ℂ) (l l' : K) (N : ℕ), l ≠ 0 → l ≠ 1 →
    ¬ w974330 (φ (w211692.S.w560522 l)) → w528275 N (φ (w211692.S.w560522 l)) (φ l') →
      w558669 K ![l, 1 - l] (Real.log (2 * N) +
        24 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (2 * (v818239 l + 1) + 20 * Real.log (2 * N)))

def w212014 : Prop :=
  ∀ (w131897 : Type) [Field w131897] [NumberField w131897] [IsGalois ℚ w131897] (K : IntermediateField ℚ w131897) (μ : ℕ)
    (Θ : ℝ) (H : Subgroup (w131897 ≃ₐ[ℚ] w131897)) (Ps : Finset ℕ), K.fixingSubgroup ≤ H →
    K.fixingSubgroup.relIndex H ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 w131897),
      (p : 𝓞 w131897) ∈ w.asIdeal → Ideal.inertia (w131897 ≃ₐ[ℚ] w131897) w.asIdeal ≤ H) →
    (∀ T : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∈ T, (∃ p : ℕ, p.Prime ∧ p ∉ Ps ∧ (p : 𝓞 K) ∈ v.asIdeal) ∧
        ∃ w : HeightOneSpectrum (𝓞 w131897), w.asIdeal.LiesOver v.asIdeal ∧ ∃ σ ∈ H,
          σ ∈ Ideal.inertia (w131897 ≃ₐ[ℚ] w131897) w.asIdeal ∧ σ ∉ K.fixingSubgroup) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Θ) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      w280798 K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      w280798 K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * Θ

def w931673 {a n : ℕ} (x : Fin a → w340002) (y : Fin n → w340002) (c : ℕ) (w926895 E : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* w340002) (x' : Fin a → K) (y' : Fin n → K)
    (K1 : IntermediateField ℚ K), (∀ i, φ (x' i) = x i) ∧ (∀ i, φ (y' i) = y i) ∧
      Module.finrank ℚ K ≤ c * v201174 (Sum.elim x y) ∧ Module.finrank K1 K ≤ c ∧ w280798 K1 ≤ w926895 ∧
      w280798 K ≤ E ∧ w558669 K y' E ∧ ∀ l, v818239 (x l) ≤ E ∨
        ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1 ∧ w211692.S.w560522 lam = x' l ∧ w558669 K ![lam, 1 - lam] E

def w881752 : Prop :=
  ∀ a n μ : ℕ, ∃ c : ℕ, ∀ w496529 : ℕ, 1024 ≤ w496529 → ∃ M : ℕ, ∀ (w413276 w565278 w331074 w671707 : ℕ) (x : Fin a → w340002)
    (y : Fin n → w340002) (A : Fin n → Fin n → ℤ) (Y : ℝ), w070671 y → 1 ≤ w413276 → 1 ≤ w565278 → M ≤ w331074 → (M : ℝ) ≤ Y →
    w886667 y (w413276 ^ (n * n)) → w886667 (w857491 A y) (w565278 ^ (n * n)) → (w170904 x y (w857491 A y) Y).ncard ≤ μ →
    (∀ l, v818239 (x l) ≤ Y ∨ (¬ w974330 (x l) ∧ ∃ l' N, w331074 ≤ N ∧ N ≤ w671707 ∧ w528275 N (x l) (x l'))) →
      w931673 x y c (((v201174 (Sum.elim x y) : ℝ) + 2) ^ c * (Y + v568159 (w857491 A y) / w565278 + w671707 + 1))
        (((v201174 (Sum.elim x y) : ℝ) + 2) ^ c * (Y + v568159 (w857491 A y) / w565278 + w671707 + 1) +
          c * (v568159 x + v568159 y) * (1 / w413276 + 1 / w496529 + (w331074 : ℝ) ^ (-(1 / 6 : ℝ))))

def w085155 {a n : ℕ} (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002) : Prop :=
  ∀ j : ℕ, ∀ᶠ m in hyp, (w468464 x y m : ℝ) ^ j < v273172 x y m

def w757699 {a n : ℕ} (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002) : Prop :=
  ∃ c : ℕ, ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ m in hyp,
    w931673 (x m) (y m) c (v273172 x y m / (w468464 x y m : ℝ) ^ j) (ε * v273172 x y m)

def w926895 : Prop :=
  w058485 → ∀ (a n : ℕ) (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002), w570214 x y → w085155 x y → w757699 x y
def v297605 : Prop :=
  w012384 → ∀ (a n : ℕ) (x : ℕ → Fin a → w340002) (y : ℕ → Fin n → w340002), w570214 x y → w085155 x y → w757699 x y → False

def w243497 : Prop := Base → v461021 → w677466 → w585370 → w153466 → w212014 → w881752
def w659979 : Prop := Base → w677466 → v773960 → w881752 → w406518 → w926895
def w762534 : Prop := Base → w677466 → w654583 → v297605

theorem w671986 (u0 : w647341) (m1 : w064955) (w915672 : w534748) (w905775 : w790561) (e1 : w926895) (e2 : v297605) (h : w012384) (s : ℕ) :
    ∀ a n, a + n = s → w248924 a n := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a n hs x y hy h0 h1
    by_contra hc
    have hb : w570214 x y := m1 a n x y (fun a' n' hlt => ih _ (hs ▸ hlt) a' n' rfl) hy h0 h1
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases w387345 : ∃ j : ℕ, ∀ᶠ m in hyp, v273172 x y m ≤ (w468464 x y m : ℝ) ^ j
    · exact w905775 a n x y hb (w915672 (u0 h) a n x y hb w387345)
    · have hl : w085155 x y := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => w387345 ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      exact e2 h a n x y hb hl (e1 (u0 h) a n x y hb hl)

def w114642 : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (x : ℕ → α → w340002) (y : ℕ → ι → w340002), (∀ m, w070671 (y m)) →
    ∀ᶠ m in hyp, w758239 (w902061 (w040329 (x m))) + w758239 (w156585 (y m)) ≤
      w758239 (w524799 fun m => w040329 (x m)) + w758239 (w420949 y) + w627172 ℚ (v512875 (v780494 x y))

def w746238 : Prop :=
  ∀ (α ι κ : Type) [Fintype α] [Fintype ι] [Fintype κ] (x : ℕ → α → ℂ) (y : ℕ → ι → ℂ) (T : ℕ → κ → ℂ),
    (∀ m, w070671 (y m)) → (∀ᶠ m in hyp, AlgebraicIndependent ℚ (T m)) → ∀ᶠ m in hyp,
      w758239 (w902061 (x m)) + w758239 (w156585 (y m)) + Fintype.card κ ≤
        w758239 (w524799 x) + w758239 (w420949 y) + w627172 ℚ (Sum.elim (v512875 (v780494 x y)) (v512875 T))

def w979360 : Prop :=
  ∀ (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n q → ∀ P ∈ w687955 q,
    (∀ F : MvPolynomial (Fin (a + n)) w340002, MvPolynomial.aeval P F = 0 →
      MvPolynomial.map (algebraMap w340002 ℂ) F ∈ q) →
      w070671 (w917920 P) ∧ w316019 a n q = (a : ℤ) + n - w758239 (w902061 (w130748 P)) - w758239 (w156585 (w917920 P)) - w211692.w455328 q

def w254642 : Prop :=
  ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p →
    ∃ S : Finset (MvPolynomial (Fin (a + n)) ℂ), (∀ F ∈ S, F ∉ p) ∧
      ∀ q, Sub a n q → p ≤ q → w316019 a n q < w316019 a n p → ∃ F ∈ S, F ∈ q

def w689687 : Prop := Base → w966260 → v461021 → (∀ a n, w248924 a n) → w114642
def w707786 : Prop := Base → w966260 → v461021 → w364640 → w114642 → w746238
def w843791 : Prop := Base → w966260 → v461021 → w364640 → w979360
def w234736 : Prop := Base → w966260 → v461021 → w364640 → w979360 → w746238 → w254642
def w908462 : Prop := (w012384 → w254642) → w413159
def w092927 : Prop := w413159 → w797695

theorem w846923 (b : Base) (n1 : w966260) (w570428 : v461021) (phi : w364640) (w074350 : w013951) (w809400 : w957526) (u0 : w383820)
    (w433438 : w908511) (w441404 : w620415) (w754461 : w575476) (wz : w367377) (m1 : w114365) (w066881 : w780959) (w894543 : w602209)
    (c1 : w398268) (c2 : w518454) (w915672 : w531729) (w905775 : w164152) (w880723 : w211692.w026710.w024267) (w670587 : w355661) (w884570 : w681541)
    (w597132 : w895385) (w969214 : w031676) (w630743 : w585370) (w367541 : w153466) (w682313 : w212014) (w734003 : w243497) (e1 : w659979) (e2 : w762534)
    (w450000 : w689687) (w484959 : w707786) (g1 : w843791) (w802905 : w234736) (w939410 : w908462) (opt : w092927) : w413159 ∧ w797695 := by
  have w360284 := w074350 b
  have w880662 := w809400 b w570428 phi
  have w258091 := w441404 b (w433438 b)
  have w067157 := wz b n1 w570428 phi w258091 (w754461 b)
  have hM2 := w066881 b n1 w570428 w360284
  have hM3 := w894543 b n1 w360284
  have w999325 := w969214 b hM3 (w597132 b w570428 (w884570 b n1 w570428 w360284 w880662 phi w067157 hM2 (w670587 b w570428 phi)))
  have hO : w012384 → w254642 := fun h => w802905 b n1 w570428 phi (g1 b n1 w570428 phi) (w484959 b n1 w570428 phi (w450000 b n1 w570428
    fun a n => w671986 (u0 b) (m1 b n1 w570428) (w915672 b n1 w570428 w880662 hM2 (c1 b w570428) (c2 b n1 w570428 phi w258091) w880723)
      (w905775 b n1 w570428 w360284 phi hM2 w067157) (e1 b w880662 hM2 (w734003 b w570428 w880662 w630743 w367541 w682313) w999325) (e2 b w880662 hM3) h _ a n rfl))
  exact ⟨w939410 hO, opt (w939410 hO)⟩

end

end w902030
