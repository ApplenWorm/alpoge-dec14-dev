import P.M21913
import P.M70465
import P.M50120

noncomputable section

namespace w439130.w902588

open Module Polynomial
open scoped NNReal Classical

structure w338792 (L : Type) {Ω : Type} [Field L] [Field Ω] [Algebra L Ω] (b : Valuation Ω ℝ≥0) : Prop where
  char : CharZero L
  w861047 : IsAlgClosed L
  closed : IsAlgClosed Ω
  const : ∀ a : L, a ≠ 0 → b (algebraMap L Ω a) = 1
  residue : ∀ a, b a ≤ 1 → ∃ c : L, b (a - algebraMap L Ω c) < 1
  small : ∃ c, c ≠ 0 ∧ b c < 1

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

def w902116 (b : Valuation Ω ℝ≥0) (p : Polynomial Ω) : ℝ≥0 := p.support.sup fun k => b (p.coeff k)

def w781595 (b : Valuation Ω ℝ≥0) (p : Polynomial Ω) (p' : Polynomial L) : Prop :=
  ∀ k, b (p.coeff k - algebraMap L Ω (p'.coeff k)) < 1

variable (L) in
structure w184750 (b : Valuation Ω ℝ≥0) : Prop where
  coeff : ∀ p k, b (p.coeff k) ≤ w902116 b p
  w571671 : ∀ p, ∃ k, w902116 b p = b (p.coeff k)
  zero : ∀ p, w902116 b p = 0 ↔ p = 0
  add : ∀ p q, w902116 b (p + q) ≤ max (w902116 b p) (w902116 b q)
  mul : ∀ p q, w902116 b (p * q) = w902116 b p * w902116 b q
  const : ∀ c, w902116 b (C c) = b c
  lin : ∀ c, w902116 b (X - C c) = max 1 (b c)
  eval : ∀ p c, b c ≤ 1 → b (p.eval c) ≤ w902116 b p
  red : ∀ p, w902116 b p ≤ 1 → ∃ p' : Polynomial L, w781595 b p p'
  uniq : ∀ p (p' p'' : Polynomial L), w781595 b p p' → w781595 b p p'' → p' = p''
  size : ∀ p (p' : Polynomial L), w781595 b p p' → w902116 b p ≤ 1 ∧ (p' = 0 ↔ w902116 b p < 1)
  lift : ∀ p' : Polynomial L, w781595 b (p'.map (algebraMap L Ω)) p'
  w315292 : ∀ p q (p' q' : Polynomial L), w781595 b p p' → w781595 b q q' → w781595 b (p + q) (p' + q')
  w574632 : ∀ p q (p' q' : Polynomial L), w781595 b p p' → w781595 b q q' → w781595 b (p * q) (p' * q')
  w019863 : ∀ (d : ℕ) (m : Matrix (Fin d) (Fin d) (Polynomial Ω)) (m' : Matrix (Fin d) (Fin d) (Polynomial L)),
    (∀ i j, w781595 b (m i j) (m' i j)) → w781595 b m.det m'.det
  between : ∀ c c' : Ω, b c < b c' → ∃ e, b c < b e ∧ b e < b c'
  w350050 : ∀ s : ℝ≥0, 0 < s → ∃ c, c ≠ 0 ∧ b c < s

def v954533 (b : Valuation Ω ℝ≥0) {ι : Type} (v : ι → Valuation F ℝ≥0) (z : F) : Prop :=
  ∀ w, w549286 b w z ↔ ∃ i, v i = w

def w223440 {ι : Type} [Fintype ι] (v : ι → Valuation F ℝ≥0) (a : F) : ℝ≥0 := Finset.univ.sup fun i => v i a

def w024565 (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) : Prop :=
  (∀ c, w (algebraMap Ω F c) = b c) ∧ ∀ f, ∃ c, w f = b c

variable (Ω) in
abbrev w220534 (c : L) : F := algebraMap Ω F (algebraMap L Ω c)

def w739387 (x : F) (a a' : Ω) : F := (x - algebraMap Ω F a) / algebraMap Ω F (a' - a)

structure w476805 (b : Valuation Ω ℝ≥0) (B : Finset Ω) (p : Ω × Ω → Ω) : Prop where
  w756910 : ∀ π ∈ B.offDiag, b (p π - π.1) = b (π.2 - π.1)
  off : ∀ π ∈ B.offDiag, ∀ a ∈ B, b (π.2 - π.1) ≤ b (p π - a)
  w278090 : ∀ π ∈ B.offDiag, ∀ π' ∈ B.offDiag, π ≠ π' → b (π.2 - π.1) ≤ b (p π - p π')

def v445051 (x : F) (p : Ω × Ω → Ω) (π : Ω × Ω) : F := algebraMap Ω F (π.2 - π.1) / (x - algebraMap Ω F (p π))

def w753444.w091031 (S : w753444 L) (β : S.w931005) : ℤ := (S.X β.1).K β.2

namespace w815563
variable {S : w753444 L} (V : w815563 F S) (b : Valuation Ω ℝ≥0)

variable (Ω) in
def A (f : F) : Set F := {a | (∀ x : w877358 Ω F, x.v494659 0 f → x.v494659 0 a) ∧ ∀ i, V.v i a ≤ 1}

def ev (β : S.w931005) (a : F) : L := β.2.val (V.red β.1 a)

def w799124 (f : F) (β : S.w931005) : Prop := β.2.v494659 0 (V.red β.1 f)

def w929671 (β : S.w931005) (a : F) : Prop := V.v β.1 a ≤ 1 ∧ β.2.v494659 1 (V.red β.1 a)

variable (Ω) in
def w993481 (f : F) (β β' : S.w931005) : Prop := V.w799124 f β ∧ V.w799124 f β' ∧ ∀ a ∈ V.A Ω f, V.ev β a = V.ev β' a

def w056596 (f : F) (β : S.w931005) (x : w877358 Ω F) : Prop :=
  V.w799124 f β ∧ x.v494659 0 f ∧ ∀ a ∈ V.A Ω f, b (x.val a - algebraMap L Ω (V.ev β a)) < 1

variable (Ω) in
def v276258 (β : S.w931005) (a : F) : ℤ := β.2.v121985 (V.red β.1 ((Classical.epsilon fun c : Ω => V.v β.1 (c • a) = 1) • a))

def Loc (β : S.w931005) (C : w877358 Ω F → Prop) : Set F :=
  {a | (∀ x, C x → x.v494659 0 a) ∧ V.v β.1 a ≤ 1 ∧ V.v (S.w224517 β).1 a ≤ 1}

structure w032377 : Prop where
  w321506 : ∀ i, w024565 b (V.v i)
  smul : ∀ i (c : Ω) a, V.v i (c • a) = b c * V.v i a
  scale : ∀ i a, a ≠ 0 → ∃ c : Ω, V.v i (c • a) = 1
  zero : ∀ i, V.red i 0 = 0
  one : ∀ i, V.red i 1 = 1
  neg : ∀ i a, V.v i a ≤ 1 → V.red i (-a) = -V.red i a
  sub : ∀ i a a', V.v i a ≤ 1 → V.v i a' ≤ 1 → V.red i (a - a') = V.red i a - V.red i a'
  pow : ∀ i a (n : ℕ), V.v i a ≤ 1 → V.red i (a ^ n) = V.red i a ^ n
  inv : ∀ i a, V.v i a = 1 → V.red i a⁻¹ = (V.red i a)⁻¹
  sum : ∀ i (J : Type) (s : Finset J) (a : J → F), (∀ j ∈ s, V.v i (a j) ≤ 1) →
    V.red i (∑ j ∈ s, a j) = ∑ j ∈ s, V.red i (a j)
  prod : ∀ i (J : Type) (s : Finset J) (a : J → F), (∀ j ∈ s, V.v i (a j) ≤ 1) →
    V.red i (∏ j ∈ s, a j) = ∏ j ∈ s, V.red i (a j)
  const : ∀ i (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → V.red i (algebraMap Ω F c) = algebraMap L (S.K i) l
  w048352 : ∀ i (c : Ω) (l : L) a, b (c - algebraMap L Ω l) < 1 → V.v i a ≤ 1 → V.red i (c • a) = l • V.red i a
  poly : ∀ i f (p : Polynomial Ω) (p' : Polynomial L), V.v i f ≤ 1 → w781595 b p p' →
    V.red i (aeval f p) = aeval (V.red i f) p'
  w290733 : ∀ i f, w549286 b (V.v i) f ↔ V.v i f ≤ 1 ∧ ∀ l : L, V.red i f ≠ algebraMap L (S.K i) l
  w764543 : ∀ i, w549286 b (V.v i) (V.z i)
  w697669 : ∀ (β : S.w931005) a (c : Ω), V.v β.1 (c • a) = 1 → V.v276258 Ω β a = β.2.v121985 (V.red β.1 (c • a))
  w681958 : ∀ β a a', a ≠ 0 → a' ≠ 0 → V.v276258 Ω β (a * a') = V.v276258 Ω β a + V.v276258 Ω β a'
  w461952 : ∀ β (c : Ω), c ≠ 0 → V.v276258 Ω β (algebraMap Ω F c) = 0

structure w549041 (f : F) : Prop where
  w290733 : ∀ i, w549286 b (V.v i) f
  w063401 : ∀ c : Ω, f ≠ algebraMap Ω F c
  ring : ∃ R : Subring F, (R : Set F) = V.A Ω f
  self : f ∈ V.A Ω f
  const : ∀ c : Ω, b c ≤ 1 → algebraMap Ω F c ∈ V.A Ω f
  reg : ∀ a ∈ V.A Ω f, ∀ β, V.w799124 f β → V.w799124 a β
  point : ∀ a ∈ V.A Ω f, ∀ x : w877358 Ω F, x.v494659 0 f → b (x.val f) ≤ 1 → b (x.val a) ≤ 1
  val : ∀ a ∈ V.A Ω f, ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → w f ≤ 1 →
    w a ≤ 1 ∧ ∀ l : L, w (f - w220534 Ω l) < 1 → ∃ l' : L, w (a - w220534 Ω l') < 1
  w265443 : ∀ β, V.w799124 f β → ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, V.ev β (a + a') = V.ev β a + V.ev β a'
  w254328 : ∀ β, V.w799124 f β → ∀ a ∈ V.A Ω f, ∀ a' ∈ V.A Ω f, V.ev β (a * a') = V.ev β a * V.ev β a'
  w046667 : ∀ β (c : Ω) (l : L), b (c - algebraMap L Ω l) < 1 → V.ev β (algebraMap Ω F c) = l
  fibre : ∀ l : L, {β : S.w931005 | V.w799124 f β ∧ V.ev β f = l}.Finite ∧
    ∀ i, ∃ P : w877358 L (S.K i), V.w799124 f ⟨i, P⟩ ∧ V.ev ⟨i, P⟩ f = l
  fin : ∀ β, {β' | V.w993481 Ω f β β'}.Finite
  w844588 : ∀ β β' x, V.w056596 b f β x → (V.w056596 b f β' x ↔ V.w993481 Ω f β β')
  clear : ∀ a : F, ∃ p : Polynomial Ω, w902116 b p = 1 ∧ (∀ x : w877358 Ω F, x.v494659 0 f → x.v494659 0 (aeval f p * a)) ∧
    ∀ c, p.IsRoot c → ∃ x : w877358 Ω F, x.v494659 0 f ∧ x.val f = c ∧ ¬x.v494659 0 a

structure w984841 (f : F) : Prop where
  full : v954533 b V.v f
  glue : ∀ β ∈ S.v259673, V.w993481 Ω f β (S.w224517 β)
  count : 2 * (w236986 Ω F + S.n) ≤ 2 * ∑ i, w236986 L (S.K i) + S.v259673.card + 2

structure Germ (β : S.w931005) (C : w877358 Ω F → Prop) : Prop where
  w571671 : ∃ x, C x
  value : ∀ a ∈ V.Loc β C, V.w799124 a β ∧ ∀ x, C x → b (x.val a - algebraMap L Ω (V.ev β a)) < 1
  lift : ∀ y, β.2.v494659 0 y → ∃ a ∈ V.Loc β C, V.red β.1 a = y ∧
    (β ∈ S.v259673 → V.red (S.w224517 β).1 a = algebraMap L _ (β.2.val y))
  slope : ∀ a, a ≠ 0 → ∑ᶠ (x) (_ : C x), x.v121985 a = V.v276258 Ω β a + if β ∈ S.v259673 then V.v276258 Ω (S.w224517 β) a else 0

def w739545 (β β' : S.w931005) (C : w877358 Ω F → Prop) (t : F) : Prop := (∀ x, C x → x.v121985 t = 0) ∧ V.v β.1 t ≠ V.v β'.1 t

structure v370472 (X : Frame Ω F) (B : Finset Ω) (f : F) : Prop where
  full : v954533 b V.v f
  w444202 : ∀ y : w877358 Ω F, y.v494659 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B
  vert : ∀ i, ∃ π ∈ B.offDiag, V.z i = w739387 X.x π.1 π.2
  pole : ∃ p, w476805 b B p ∧ ∀ π ∈ B.offDiag, v445051 X.x p π ∈ V.A Ω f
  w305471 : ∀ y : w877358 Ω F, (y.v494659 0 X.x → y.val X.x ∈ B) → y.v494659 0 f ∧ b (y.val f) ≤ 1
  inf : ∀ β : S.w931005, ¬β.2.v494659 0 (S.X β.1).x → V.w799124 f β

variable (Ω) in
def o097893 (f : F) (β : S.w931005) : ℕ := {β' | V.w993481 Ω f β β'}.ncard

def up (X : Frame Ω F) (f : F) (β : S.w931005) : ℤ := ∑ᶠ (x) (_ : V.w056596 b f β x), X.K x

variable (Ω) in
def v105279 (f : F) (β : S.w931005) : ℤ := ∑ᶠ (β') (_ : V.w993481 Ω f β β'), S.w091031 β'

def w733139 (X : Frame Ω F) (f : F) (β : S.w931005) : Prop := (∀ β', V.w993481 Ω f β β' → β' = β) ∨
  ∃ β', β' ≠ β ∧ (∀ γ, V.w993481 Ω f β γ ↔ γ = β ∨ γ = β') ∧ (S.w091031 β ≠ 0 ∨ S.w091031 β' ≠ 0) ∧
    ∃ a : Ω, V.w739545 β β' (V.w056596 b f β) (X.x - algebraMap Ω F a)

variable (Ω) in
def w355524 (f : F) (R : Finset S.w931005) : Prop :=
  (∀ β ∈ R, V.w799124 f β) ∧ ∀ β ∈ R, ∀ β' ∈ R, V.w993481 Ω f β β' → β = β'

end w815563

def w821214 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F],
    Valuation Ω ℝ≥0 → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] (b : Valuation Ω ℝ≥0),
    w338792 L b → p L Ω F b

def w699121 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]
    (_ : Valuation Ω ℝ≥0) (S : w753444 L), w815563 F S → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] (b : Valuation Ω ℝ≥0)
    (S : w753444 L) (V : w815563 F S), w338792 L b → w398337 b V → p L Ω F b S V

def w357362 (p : ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F], Ω → Prop) : Prop :=
  ∀ (L Ω F : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [w030724 Ω F] (t : Ω),
    v696127 L t → p L Ω F t

end w439130.w902588
