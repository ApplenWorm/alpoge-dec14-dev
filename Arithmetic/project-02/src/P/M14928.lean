import P.M26994

noncomputable section

namespace w439130.w902588

open Module
open scoped NNReal Classical

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

structure w744949 {K : Type} [Field K] [Algebra L K] (T : K) (pt : Option L → w877358 L K) : Prop where
  bij : Function.Bijective pt
  inf : ∀ c, (pt none).v121985 (T - algebraMap L K c) = -1
  fin : ∀ l c, (pt (some l)).v121985 (T - algebraMap L K c) = if l = c then 1 else 0
  w236986 : w236986 L K = 0

variable (L Ω F) in
structure v468098 where
  K : Type
  [field : Field K]
  [alg : Algebra L K]
  [w482450 : w030724 L K]
  X : Frame L K
  pt : Option L → w877358 L K
  line : w744949 X.x pt
  m : Valuation F ℝ≥0
  red : F → K
  z : F
  τ : w877358 Ω F → Option L

attribute [instance] v468098.field v468098.alg v468098.w482450

abbrev v468098.v801653 (C : v468098 L Ω F) : w753444 L where
  ι := Unit
  K _ := C.K
  X _ := C.X
  w224517 := id
  pos := ⟨()⟩
  w460929 _ := rfl
  fin := by simp
  other _ h := (h rfl).elim

abbrev v468098.v508934 (C : v468098 L Ω F) : w815563 F C.v801653 := ⟨fun _ => C.m, fun _ => C.red, fun _ => C.z⟩

structure v916798 (b : Valuation Ω ℝ≥0) {S : w753444 L} (M : w289150 Ω F S) (β : S.w931005) (c : Ω) (C : v468098 L Ω F) : Prop where
  w570589 : M.w698470 b β c
  mid : M.w655218 b β c C.m
  verts : w398337 b C.v508934
  coord : C.z = M.par β / algebraMap Ω F c
  out : ∀ x, M.Over x β → (C.τ x = none ↔ b c < b (x.val (M.par β)))
  dir : ∀ x, M.Over x β → ∀ l, C.τ x = some l ↔ b (x.val (M.par β) / c - algebraMap L Ω l) < 1

namespace w753444
variable (S : w753444 L)

def w469873 (E : Finset S.w931005) : Prop := ∀ β ∈ E, β ∈ S.v259673 ∧ S.w224517 β ∉ E

def w219720 {E : Finset S.w931005} (C : E → v468098 L Ω F) : S.ι ⊕ E → Type
  | .inl i => S.K i
  | .inr e => (C e).K

instance w146975 {E : Finset S.w931005} (C : E → v468098 L Ω F) : ∀ i, Field (S.w219720 C i)
  | .inl i => S.field i
  | .inr e => (C e).field

instance w260255 {E : Finset S.w931005} (C : E → v468098 L Ω F) : ∀ i, Algebra L (S.w219720 C i)
  | .inl i => S.alg i
  | .inr e => (C e).alg

instance w752707 {E : Finset S.w931005} (C : E → v468098 L Ω F) : ∀ i, w030724 L (S.w219720 C i)
  | .inl i => S.w482450 i
  | .inr e => (C e).w482450

def w570199 {E : Finset S.w931005} (C : E → v468098 L Ω F) (β : S.w931005) : Σ i, w877358 L (S.w219720 C i) := ⟨.inl β.1, β.2⟩

def v175610 {E : Finset S.w931005} (C : E → v468098 L Ω F) (e : E) (l : Option L) : Σ i, w877358 L (S.w219720 C i) :=
  ⟨.inr e, (C e).pt l⟩

structure w293591 {E : Finset S.w931005} (C : E → v468098 L Ω F) where
  w224517 : (Σ i, w877358 L (S.w219720 C i)) → Σ i, w877358 L (S.w219720 C i)
  w460929 : ∀ β, w224517 (w224517 β) = β
  fin : {β | w224517 β ≠ β}.Finite
  other : ∀ β, w224517 β ≠ β → (w224517 β).1 ≠ β.1
  keep : ∀ β, β ∉ E → S.w224517 β ∉ E → w224517 (S.w570199 C β) = S.w570199 C (S.w224517 β)
  head : ∀ e : E, w224517 (S.w570199 C e.1) = S.v175610 C e none
  tail : ∀ e : E, w224517 (S.w570199 C (S.w224517 e.1)) = S.v175610 C e (some 0)
  free : ∀ e l, l ≠ 0 → w224517 (S.v175610 C e (some l)) = S.v175610 C e (some l)

def w293591.v801653 {S : w753444 L} {E : Finset S.w931005} {C : E → v468098 L Ω F} (I : S.w293591 C) : w753444 L where
  ι := S.ι ⊕ E
  K := S.w219720 C
  X | .inl i => S.X i
    | .inr e => (C e).X
  w224517 := I.w224517
  pos := S.pos.map .inl
  w460929 := I.w460929
  fin := I.fin
  other := I.other

def w293591.v508934 {S : w753444 L} {E : Finset S.w931005} {C : E → v468098 L Ω F} (I : S.w293591 C) (V : w815563 F S) : w815563 F I.v801653 where
  v := Sum.elim V.v fun e => (C e).m
  red | .inl i => V.red i
      | .inr e => (C e).red
  z := Sum.elim V.z fun e => (C e).z

def next (T : Set S.ι) (β : S.w931005) : S.w931005 := if (S.w224517 β).1 ∈ T then S.w278090 β else S.w224517 β

structure w637681 (T : Set S.ι) : Prop where
  small : ∀ i ∈ T, w236986 L (S.K i) = 0 ∧ (S.val i = 1 ∨ S.val i = 2)
  w560302 : S.w355524 T
  w076362 : ∀ β ∈ S.v259673, (S.w224517 β).1 ∈ T → S.w278090 β ≠ β → (S.w278090 β).1 ≠ β.1

def w341588 (T : Set S.ι) (β : Σ i : {i // i ∉ T}, w877358 L (S.K i.1)) : S.w931005 := ⟨β.1.1, β.2⟩

structure w637976 (T : Set S.ι) where
  w224517 : (Σ i : {i // i ∉ T}, w877358 L (S.K i.1)) → Σ i : {i // i ∉ T}, w877358 L (S.K i.1)
  pos : Nonempty {i // i ∉ T}
  w460929 : ∀ β, w224517 (w224517 β) = β
  fin : {β | w224517 β ≠ β}.Finite
  other : ∀ β, w224517 β ≠ β → (w224517 β).1 ≠ β.1
  spec : ∀ β, S.w341588 T (w224517 β) = S.next T (S.w341588 T β)

def w637976.v801653 {S : w753444 L} {T : Set S.ι} (D : S.w637976 T) : w753444 L where
  ι := {i // i ∉ T}
  K i := S.K i.1
  X i := S.X i.1
  w224517 := D.w224517
  pos := D.pos
  w460929 := D.w460929
  fin := D.fin
  other := D.other

def v562112 : Prop := ∀ i, 0 ≤ S.d i ∧ (S.d i = 0 → w236986 L (S.K i) = 0)

end w753444

namespace w289150
variable {S S' : w753444 L} (M : w289150 Ω F S)

def v895175 (i : S.ι) (x : w877358 Ω F) : Prop := ∃ γ : S.w931005, γ.1 = i ∧ M.Over x γ

def w628215 (b : Valuation Ω ℝ≥0) (β : S.w931005) (m : Valuation F ℝ≥0) : Prop :=
  ∃ c, c ≠ 0 ∧ 2 * w553964 (b c) = M.v725453 β ∧ M.w655218 b β c m

def v601406 (j : w205338 Ω F F) : Prop := ∀ i, ∃ i', ∀ f, M.v i' (j.σ f) = M.v i f

def v494048 : Prop := ∀ β a (c c' : Ω), M.v β.1 (c • a) = 1 → M.v (S.w224517 β).1 (c' • a) = 1 →
  ∑ᶠ (x) (_ : M.Over x β), x.v121985 a = β.2.v121985 (M.red β.1 (c • a)) +
    if β ∈ S.v259673 then (S.w224517 β).2.v121985 (M.red (S.w224517 β).1 (c' • a)) else 0

def w478944 (b : Valuation Ω ℝ≥0) : Prop := ∀ β, M.par β ∈ M.v129527 β ∧ β.2.v121985 (M.red β.1 (M.par β)) = 1 ∧
  (β ∈ S.v259673 → ∃ c, c ≠ 0 ∧ b c < 1 ∧ M.par β * M.par (S.w224517 β) = algebraMap Ω F c)

def w615998 (b : Valuation Ω ℝ≥0) : Prop :=
  ∀ w : Valuation F ℝ≥0, (∀ c, w (algebraMap Ω F c) = b c) → ∃ β, ∀ a ∈ M.v129527 β, w a ≤ 1

def v818778 (M' : w289150 Ω F S') (e : S.w931005 ≃ S'.w931005) : Prop := ∀ β, M'.v (e β).1 = M.v β.1 ∧ ∀ f, M.v β.1 f ≤ 1 →
  (e β).2.v121985 (M'.red (e β).1 f) = β.2.v121985 (M.red β.1 f) ∧ (e β).2.val (M'.red (e β).1 f) = β.2.val (M.red β.1 f)

def w678714 (β : S.w931005) (p : F) : Prop :=
  (∀ x, M.v895175 (S.w224517 β).1 x → x.v494659 0 p) ∧ M.v β.1 p = 1 ∧ β.2.v121985 (M.red β.1 p) = 1

structure v200799 (M' : w289150 Ω F S') where
  ι : S.ι ↪ S'.ι
  up : S.w931005 ↪ S'.w931005
  fst : ∀ β, (up β).1 = ι β.1
  w069986 : ∀ (β' : S'.w931005) i, β'.1 = ι i → ∃ β, up β = β'
  w236986 : ∀ i, w236986 L (S'.K (ι i)) = w236986 L (S.K i)
  v : ∀ i, M'.v (ι i) = M.v i
  ord : ∀ β a, (up β).2.v121985 (M'.red (up β).1 a) = β.2.v121985 (M.red β.1 a)

def v809484 {T : Set S.ι} (D : S.w637976 T) (sp : w877358 Ω F → D.v801653.w931005) (p : S.w931005 → F) : w289150 Ω F D.v801653 where
  v i := M.v i.1
  red i := M.red i.1
  z i := M.z i.1
  sp := sp
  par β := if (S.w224517 (S.w341588 T β)).1 ∈ T then p (S.w341588 T β) else M.par (S.w341588 T β)

def v955376 {E : Finset S.w931005} {C : E → v468098 L Ω F} (I : S.w293591 C) (sp : w877358 Ω F → I.v801653.w931005) (p : I.v801653.w931005 → F) :
    w289150 Ω F I.v801653 := { I.v508934 M.tow815563 with sp := sp, par := p }

end w289150

variable (L) in
def w668408 (b : Valuation Ω ℝ≥0) (j : w205338 Ω F F) : Prop :=
  (∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c) ∧ ∀ c, b (j.τ c) = b c

structure w454006 {S S' : w753444 L} {M : w289150 Ω F S} {M' : w289150 Ω F S'} (e : M.v200799 M') (E : Finset S.w931005)
    (new : S.w931005 → S'.ι) : Prop where
  all : ∀ i', (∃ i, e.ι i = i') ∨ ∃ β ∈ E, new β = i'
  w215328 : ∀ β ∈ E, (∀ i, e.ι i ≠ new β) ∧ w236986 L (S'.K (new β)) = 0 ∧ S'.val (new β) = 2
  inj : Set.InjOn new E
  nodes : ∀ β, e.up β ∈ S'.v259673 ↔ β ∈ S.v259673
  val : ∀ i, S'.val (e.ι i) = S.val i
  keep : ∀ β, β ∉ E → S.w224517 β ∉ E → S'.w224517 (e.up β) = e.up (S.w224517 β)
  cut : ∀ β ∈ E, (S'.w224517 (e.up β)).1 = new β ∧ (S'.w224517 (e.up (S.w224517 β))).1 = new β
  par : ∀ β, M'.par (e.up β) = M.par β

structure w465801 {S : w753444 L} (M : w289150 Ω F S) {E : Finset S.w931005} {C : E → v468098 L Ω F} (I : S.w293591 C)
    (sp : w877358 Ω F → I.v801653.w931005) (p : I.v801653.w931005 → F) : Prop where
  keep : ∀ β, β ∉ E → S.w224517 β ∉ E → ∀ x, (M.v955376 I sp p).Over x (S.w570199 C β) ↔ M.Over x β
  cut : ∀ e l x, (M.v955376 I sp p).Over x (S.v175610 C e l) ↔ M.Over x e.1 ∧ (C e).τ x = l
  w570199 : ∀ β, p (S.w570199 C β) = M.par β
  inf : ∀ e, p (S.v175610 C e none) = (C e).z⁻¹
  fin : ∀ e l, p (S.v175610 C e (some l)) = (C e).z - algebraMap Ω F (algebraMap L Ω l)
  nodes : (∀ β, S.w570199 C β ∈ I.v801653.v259673 ↔ β ∈ S.v259673) ∧
    ∀ e l, S.v175610 C e l ∈ I.v801653.v259673 ↔ l = none ∨ l = some 0
  cases : ∀ β' : I.v801653.w931005, (∃ β, β' = S.w570199 C β) ∨ ∃ e l, β' = S.v175610 C e l

end w439130.w902588
