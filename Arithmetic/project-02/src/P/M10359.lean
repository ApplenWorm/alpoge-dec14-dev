import P.M51939
import P.M68899

noncomputable section

namespace w439130.w618655.w752228

open Module w902588 IntermediateField w848704 w893729 w893729.v999155 w893729.v234420
open w893729.v999155.w386538 (w851305)
open scoped Classical

abbrev w932335 (S : v088177) (w : ℕ) : Type := Fin S.g × Fin (dim S.g w) × Fin S.M

abbrev w052829 (S : v088177) : Type := Fin S.g ⊕ w932335 S 2 ⊕ w932335 S S.n₀ ⊕ w932335 S S.n₀ ⊕ w932335 S S.n₁ ⊕
  w932335 S (2 * S.n₀ + S.n₁ - 1) ⊕ w932335 S (2 * S.n₀ + S.n₁ + 1) ⊕ (Fin S.g × Fin S.r × Fin (dim S.g 2))

abbrev v167553 (S : v088177) : Type := w052829 S ⊕ Fin S.s ⊕ (Fin S.r × Fin S.s) ⊕ Fin S.M ⊕ Fin S.M' ⊕ Fin S.M₁ ⊕
  (Fin (dim S.g S.m) × Fin S.M') ⊕ (Fin S.g × Fin S.M₁)

def v114596 (S : v088177) : v037641 (v167553 S) S :=
  ⟨fun i => .inr (.inl i), fun a i => .inr (.inr (.inl (a, i))), fun j => .inr (.inr (.inr (.inl j))),
    fun j => .inr (.inr (.inr (.inr (.inl j)))), fun j => .inr (.inr (.inr (.inr (.inr (.inl j))))),
    fun i j => .inr (.inr (.inr (.inr (.inr (.inr (.inl (i, j))))))),
    fun i j => .inr (.inr (.inr (.inr (.inr (.inr (.inr (i, j))))))), fun ν =>
    ⟨.inl (.inl ν), fun i j => .inl (.inr (.inl (ν, i, j))), fun i j => .inl (.inr (.inr (.inl (ν, i, j)))),
      fun i j => .inl (.inr (.inr (.inr (.inl (ν, i, j))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inl (ν, i, j)))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inl (ν, i, j))))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inl (ν, i, j)))))))),
      fun i j => .inl (.inr (.inr (.inr (.inr (.inr (.inr (.inr (ν, i, j))))))))⟩⟩

variable {S : v088177}

def v724479 {k : Type} (z : v037641 k S) : v167553 S → k :=
  Sum.elim (Sum.elim (fun ν => (z.c ν).q) <| Sum.elim (fun t => (z.c t.1).A t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).B t.2.1 t.2.2) <| Sum.elim (fun t => (z.c t.1).B' t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).C t.2.1 t.2.2) <| Sum.elim (fun t => (z.c t.1).D t.2.1 t.2.2) <|
    Sum.elim (fun t => (z.c t.1).E t.2.1 t.2.2) fun t => (z.c t.1).p t.2.1 t.2.2) <|
  Sum.elim z.b <| Sum.elim (fun t => z.u t.1 t.2) <| Sum.elim z.ξ <| Sum.elim z.w005195 <| Sum.elim z.ξ₁ <|
    Sum.elim (fun t => z.V t.1 t.2) fun t => z.V₁ t.1 t.2

theorem w887717 {k : Type} (z : v037641 k S) : (v114596 S).map (v724479 z) = z := rfl

theorem w513575 {k W : Type} (y : W ⊕ v167553 S → k) (z : v037641 k S) (h : y ∘ Sum.inr = v724479 z) :
    ((v114596 S).map Sum.inr).map y = z := by
  rw [← w887717 z, ← h]
  rfl

theorem w561848 {k k' : Type} (z : v037641 k S) (φ : k → k') : v724479 (z.map φ) = φ ∘ v724479 z := by
  funext i
  rcases i with (i | i | i | i | i | i | i | i) | i | i | i | i | i | i | i <;> rfl

theorem w408226 {k : Type} {z : v037641 k S} {T : Set k} (h : z.v251885 T) (i : v167553 S) : v724479 z i ∈ T := by
  obtain ⟨h1, h2, h3, h4, h5, w911673, h7, w376869⟩ := h
  rcases i with (i | i | i | i | i | i | i | i) | i | i | i | i | i | i | i
  exacts [(w376869 _).1, (w376869 _).2.1 _ _, ((w376869 _).2.2.1 _ _).1, ((w376869 _).2.2.1 _ _).2, (w376869 _).2.2.2.1 _ _,
    (w376869 _).2.2.2.2.1 _ _, (w376869 _).2.2.2.2.2.1 _ _, (w376869 _).2.2.2.2.2.2 _ _, h1 _, h2 _ _, h3 _, h4 _, h5 _, w911673 _ _,
    h7 _ _]

abbrev v810589 (S : v088177) (n : ℕ) : Type := w851305 S.g n S.n₀ S.n₁ S.s S.r

section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (c : v810589 S n → k)

def w715738 : Fin S.s → k := fun j => c (.inr (.inl j))

def w088792 : Fin S.r → Fin S.s → k := fun a j => c (.inr (.inr (.inl (a, j))))

def w683317 (ν : Fin S.g) (w : ℕ) : Matrix (Fin (dim S.g w)) (Fin (dim S.g w)) k := fun i j =>
  if h : w ∈ v673867 S.n₀ S.n₁ then c (.inr (.inr (.inr (.inr ⟨(ν, ⟨w, h⟩), (i, j)⟩)))) else 0

variable (X : Frame k K) (e : ∀ w, Fin (dim S.g w) → K)

def w996675 (f : Fin (dim S.g S.m) ⊕ Fin S.g → K) (Q : Fin S.M ⊕ Fin S.M' ⊕ Fin S.M₁ → w877358 k K) : w194980 k K S :=
  ⟨X, w715738 c, w088792 c, fun ν => c (.inr (.inr (.inr (.inl ν)))), fun ν w i => ∑ j, w683317 c ν w i j • e w j,
    fun i => f (.inl i), fun i => f (.inr i), fun j => Q (.inl j), fun j => Q (.inr (.inl j)),
    fun j => Q (.inr (.inr j))⟩

def Core (t : v167553 S → k) : Prop := ∃ f Q, (w996675 c X e f Q).w619450 ∧ t = v724479 (w996675 c X e f Q).v952775

def w662836 (t : v167553 S → k) (z : Fin 2 → K) : Prop := v827334 (fun i => c (.inl i)) z ∧
  ∃ X e, v414455 S.g S.n₀ S.n₁ S.L S.L z X (w715738 c) e ∧ Core c X e t

def v169393 (f : w710469 S.g S.n₀ S.n₁ → K) (w : ℕ) (j : Fin (dim S.g w)) : K :=
  if h : w ∈ v673867 S.n₀ S.n₁ then f ⟨⟨w, h⟩, j⟩ else 0

theorem w736165 : Core c X (v169393 fun j => e j.1 j.2) = Core c X e := by
  have : w996675 c X (v169393 fun j => e j.1 j.2) = w996675 c X e := by
    funext f Q
    unfold w996675
    congr 1
    funext ν w i
    by_cases h : w ∈ v673867 S.n₀ S.n₁ <;> simp [w683317, v169393, h]
  unfold Core
  rw [this]

end

def v667774 {n n' : ℕ} (p : Fin n' → MvPolynomial (Fin S.s) ℤ) (y : v810589 S n ⊕ v167553 S → ℂ) : Prop :=
  w673959 p (w715738 (y ∘ .inl)) (w088792 (y ∘ .inl)) ∧ ∃ C : w523303, C.w943908 (2 * n) ∧ w662836 (y ∘ .inl) (y ∘ .inr) C.z

section
variable {P : Type} [v074912 P] {S : P → v088177}

structure w710782 (S : P → v088177) : Prop where
  g : w733139 fun π => (S π).g
  n₀ : w733139 fun π => (S π).n₀
  n₁ : w733139 fun π => (S π).n₁
  m : w733139 fun π => (S π).m
  s : w733139 fun π => (S π).s
  r : w733139 fun π => (S π).r
  M : w733139 fun π => (S π).M
  M' : w733139 fun π => (S π).M'
  M₁ : w733139 fun π => (S π).M₁
  L : w733139 fun π => (S π).L
  L' : w733139 fun π => (S π).L'
  L₁ : w733139 fun π => (S π).L₁

theorem w046968 (S : v088177) :
    sz S = S.g + S.n₀ + S.n₁ + S.A + S.m + S.s + S.r + S.M + S.M' + S.M₁ + S.L + S.L' + S.L₁ := rfl

theorem v975481 (h : w733139 S) : w710782 S := by
  constructor <;> exact h.w614719 fun π => by rw [w046968, w214079]; omega

theorem w411035 {g w : P → ℕ} (hg : w733139 g) (hw : w733139 w) : w733139 fun π => dim (g π) (w π) := by
  unfold w893729.dim
  fun_prop

theorem w873998 {a b w : P → ℕ} (ha : w733139 a) (hb : w733139 b) (hw : ∀ π, w π ∈ v673867 (a π) (b π)) : w733139 w :=
  w733139.v558824 (g := fun π => 2 * a π + b π + 2) (by fun_prop) fun π => by
    have := hw π
    simp only [v673867, Finset.mem_insert, Finset.mem_singleton] at this
    omega

theorem w577522 (a b : P → ℕ) : w133511 fun π => v673867 (a π) (b π) :=
  ⟨fun _ => inferInstance, (w733139.const 5).v558824 fun π => by
    rw [Nat.card_eq_finsetCard]
    exact Finset.card_le_five⟩

theorem w936073 (h : w733139 S) : w133511 fun π => v167553 (S π) := by
  obtain ⟨g, n₀, n₁, m, s, r, M, M', M₁, -, -, -⟩ := v975481 h
  have e {w : P → ℕ} (hw : w733139 w) : w133511 fun π => w932335 (S π) (w π) :=
    (w133511.fin g).v227210 ((w133511.fin (w411035 g hw)).v227210 (.fin M))
  exact ((w133511.fin g).v078602 <| (e (.const 2)).v078602 <| (e n₀).v078602 <| (e n₀).v078602 <| (e n₁).v078602 <| (e (by fun_prop)).v078602 <|
    (e (by fun_prop)).v078602 ((w133511.fin g).v227210 ((w133511.fin r).v227210 (.fin (w411035 g (.const 2)))))).v078602 <|
    (w133511.fin s).v078602 <| ((w133511.fin r).v227210 (.fin s)).v078602 <| (w133511.fin M).v078602 <| (w133511.fin M').v078602 <| (w133511.fin M₁).v078602 <|
    ((w133511.fin (w411035 g m)).v227210 (.fin M')).v078602 ((w133511.fin g).v227210 (.fin M₁))

theorem w885036 (h : w733139 S) {n : P → ℕ} (hn : w733139 n) : w133511 fun π => v810589 (S π) (n π) := by
  obtain ⟨g, n₀, n₁, -, s, r, -, -, -, -, -, -⟩ := v975481 h
  have f1 : w133511 fun π => Fin (n π + 1) := .fin (by fun_prop)
  have f2 : w133511 fun p : Σ π, Fin (S π).g × v673867 (S π).n₀ (S π).n₁ => Fin (dim (S p.1).g p.2.2) :=
    .fin (w411035 (g.comp (.v754757 .id')) (w873998 (n₀.comp (.v754757 .id')) (n₁.comp (.v754757 .id')) fun p => p.2.2.2))
  exact (f1.v227210 f1).v078602 <| (w133511.fin s).v078602 <| ((w133511.fin r).v227210 (.fin s)).v078602 <| (w133511.fin g).v078602 <|
    ((w133511.fin g).v227210 (w577522 _ _)).v754757 (f2.v227210 f2)

end

end w439130.w618655.w752228
