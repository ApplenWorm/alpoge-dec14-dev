import P.M39775

namespace w823596.w454465

open w686899 w454763

abbrev w579524 := List ℕ × ℕ
abbrev U := ℕ × w579524

def v602622 (b t : ℕ) (e : w579524) : ℕ :=
  Nat.pair (Nat.pair b t) (Nat.pair (Encodable.encode e.1) e.2) + 1

def A (a b : ℕ) : ℕ := v602622 0 (v425721.add (.var 0) (.var 1)).v775217 ([a, b], 0)
def M (a b : ℕ) : ℕ := v602622 0 (v425721.mul (.var 0) (.var 1)).v775217 ([a, b], 0)
def N (a : ℕ) : ℕ := v602622 0 (v425721.neg (.var 0)).v775217 ([a], 0)
def I (a : ℕ) : ℕ := v602622 0 (v425721.inv (.var 0)).v775217 ([a], 0)
def Z : ℕ := v602622 0 (v425721.nat 0).v775217 ([], 0)
def E : ℕ := v602622 0 (v425721.nat 1).v775217 ([], 0)
def Q (a b : ℕ) : U := ((w651995.eq (.var 0) (.var 1)).v775217, [a, b], 0)
def w419489 (a : ℕ) : U := ((w651995.base (.var 0)).v775217, [a], 0)
def w118437 (a : ℕ) : U := ((w651995.int (.var 0)).v775217, [a], 0)
def w706839 (i : ℕ) : ℕ := Nat.pair 0 i
def w748456 (i : ℕ) : ℕ := Nat.pair 1 i

def w800122 (x y z w : ℕ) : List (List U × List U) :=
  [([], [Q x x]),
    ([Q x y], [Q y x]),
    ([Q x y, Q y z], [Q x z]),
    ([Q x y, Q z w], [Q (A x z) (A y w)]),
    ([Q x y, Q z w], [Q (M x z) (M y w)]),
    ([Q x y], [Q (N x) (N y)]),
    ([Q x y], [Q (I x) (I y)]),
    ([Q x y, w419489 x], [w419489 y]),
    ([Q x y, w118437 x], [w118437 y]),
    ([], [Q (A (A x y) z) (A x (A y z))]),
    ([], [Q (A Z x) x]),
    ([], [Q (A (N x) x) Z]),
    ([], [Q (M (M x y) z) (M x (M y z))]),
    ([], [Q (M x y) (M y x)]),
    ([], [Q (M E x) x]),
    ([], [Q x Z, Q (M x (I x)) E]),
    ([], [Q (I Z) Z]),
    ([], [Q (M x (A y z)) (A (M x y) (M x z))]),
    ([Q Z E], [])]

def w975265 (s t x : ℕ) (e : w579524) : List (List U × List U) :=
  [([], [Q (v602622 0 (w706839 x) e) (e.1.getD x e.2)]),
    ([], [Q (v602622 0 (w748456 0) e) Z]),
    ([], [Q (v602622 0 (w748456 (x + 1)) e) (A (v602622 0 (w748456 x) e) E)]),
    ([], [Q (v602622 0 (Nat.pair 2 (Nat.pair s t)) e) (A (v602622 0 s e) (v602622 0 t e))]),
    ([], [Q (v602622 0 (Nat.pair 3 (Nat.pair s t)) e) (M (v602622 0 s e) (v602622 0 t e))]),
    ([], [Q (v602622 0 (Nat.pair 4 s) e) (N (v602622 0 s e))]),
    ([], [Q (v602622 0 (Nat.pair 5 s) e) (I (v602622 0 s e))]),
    ([(Nat.pair 0 (Nat.pair s t), e)], [Q (v602622 0 s e) (v602622 0 t e)]),
    ([Q (v602622 0 s e) (v602622 0 t e)], [(Nat.pair 0 (Nat.pair s t), e)]),
    ([(Nat.pair 1 s, e)], [w419489 (v602622 0 s e)]),
    ([w419489 (v602622 0 s e)], [(Nat.pair 1 s, e)]),
    ([(Nat.pair 2 s, e)], [w118437 (v602622 0 s e)]),
    ([w118437 (v602622 0 s e)], [(Nat.pair 2 s, e)])]

def w461880 (φ ψ x : ℕ) (l : List ℕ) (e : w579524) : List (List U × List U) :=
  [([(Nat.pair 3 φ, e), (φ, e)], []),
    ([], [(φ, e), (Nat.pair 3 φ, e)]),
    ([(Nat.pair 4 (Nat.pair φ ψ), e)], [(φ, e)]),
    ([(Nat.pair 4 (Nat.pair φ ψ), e)], [(ψ, e)]),
    ([(φ, e), (ψ, e)], [(Nat.pair 4 (Nat.pair φ ψ), e)]),
    ([(φ, x :: e.1, e.2)], [(Nat.pair 5 φ, e)]),
    ([(Nat.pair 5 φ, e)], [(φ, v602622 1 φ e :: e.1, e.2)]),
    ([(Nat.pair 6 (Nat.pair (Encodable.encode l) φ), e)],
      [(φ, l.map (e.1.getD · e.2), e.1.getD 0 e.2)]),
    ([(φ, l.map (e.1.getD · e.2), e.1.getD 0 e.2)],
      [(Nat.pair 6 (Nat.pair (Encodable.encode l) φ), e)])]

section
variable {α : Type} [Primcodable α] {f g k : α → ℕ} {e : α → w579524}

@[fun_prop] theorem w999088 (hf : Computable f) (hg : Computable g) (he : Computable e) :
    Computable fun a => v602622 (f a) (g a) (e a) := by unfold v602622; fun_prop
@[fun_prop] theorem w565425 (hf : Computable f) (hg : Computable g) :
    Computable fun a => A (f a) (g a) := by unfold A; fun_prop
@[fun_prop] theorem w175609 (hf : Computable f) (hg : Computable g) :
    Computable fun a => M (f a) (g a) := by unfold M; fun_prop
@[fun_prop] theorem w870480 (hf : Computable f) (hg : Computable g) :
    Computable fun a => Q (f a) (g a) := by unfold Q; fun_prop
@[fun_prop] theorem w635406 (hf : Computable f) : Computable fun a => N (f a) := by
  unfold N; fun_prop
@[fun_prop] theorem w898938 (hf : Computable f) : Computable fun a => I (f a) := by
  unfold I; fun_prop
@[fun_prop] theorem w718725 (hf : Computable f) : Computable fun a => w419489 (f a) := by
  unfold w419489; fun_prop
@[fun_prop] theorem w412468 (hf : Computable f) : Computable fun a => w118437 (f a) := by
  unfold w118437; fun_prop
@[fun_prop] theorem w325634 (hf : Computable f) : Computable fun a => w706839 (f a) := by
  unfold w706839; fun_prop
@[fun_prop] theorem w714791 (hf : Computable f) : Computable fun a => w748456 (f a) := by
  unfold w748456; fun_prop

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem w421699 {r : α → ℕ} (hf : Computable f) (hg : Computable g) (hk : Computable k)
    (hr : Computable r) : Computable fun a => w800122 (f a) (g a) (k a) (r a) := by
  unfold w800122; fun_prop (config := { maxSteps := 1000000 })

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem w682286 (hf : Computable f) (hg : Computable g) (hk : Computable k)
    (he : Computable e) : Computable fun a => w975265 (f a) (g a) (k a) (e a) := by
  unfold w975265; fun_prop (config := { maxSteps := 1000000 })

set_option maxHeartbeats 1000000 in
@[fun_prop] theorem w811924 {l : α → List ℕ} (hf : Computable f) (hg : Computable g)
    (hk : Computable k) (hl : Computable l) (he : Computable e) :
    Computable fun a => w461880 (f a) (g a) (k a) (l a) (e a) := by
  unfold w461880; fun_prop (config := { maxSteps := 1000000 })

end

def w056596 (w273546 : ℕ → ℕ) (c : ℕ) (k : List U × List U) : Prop :=
  (∃ y : ℕ × ℕ × ℕ × ℕ, k ∈ w800122 y.1 y.2.1 y.2.2.1 y.2.2.2) ∨
  (∃ y : (ℕ × ℕ) × ℕ × w579524, (∃ s : v425721, s.v775217 = y.1.1) ∧ (∃ t : v425721, t.v775217 = y.1.2) ∧
    k ∈ w975265 y.1.1 y.1.2 y.2.1 y.2.2) ∨
  (∃ y : (ℕ × ℕ) × ℕ × List ℕ × w579524, (∃ s : w651995, s.v775217 = y.1.1) ∧ (∃ t : w651995, t.v775217 = y.1.2) ∧
    k ∈ w461880 y.1.1 y.1.2 y.2.1 y.2.2.1 y.2.2.2) ∨
  (∃ y : ℕ × w579524, k = ([], [(w273546 y.1, y.2)])) ∨ k = ([(c, [], Z)], [])

theorem w196065 {w273546 : ℕ × ℕ → ℕ} (h : Computable w273546) :
    REPred fun x : (ℕ × ℕ) × List U × List U => w056596 (fun n => w273546 (x.1.1, n)) x.1.2 x.2 := by
  refine w535605 (w751590 (q := fun z : ((ℕ × ℕ) × List U × List U) × ℕ × ℕ × ℕ × ℕ =>
      z.1.2 ∈ w800122 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (by w462320))
    (w535605 (w751590 (q := fun z : ((ℕ × ℕ) × List U × List U) × (ℕ × ℕ) × ℕ × w579524 =>
      (∃ s : v425721, s.v775217 = z.2.1.1) ∧ (∃ t : v425721, t.v775217 = z.2.1.2) ∧
        z.1.2 ∈ w975265 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2)
      (w912576 (w536098 w587581 (by fun_prop)) (w912576 (w536098 w587581 (by fun_prop)) (by w462320))))
    (w535605 (w751590 (q := fun z : ((ℕ × ℕ) × List U × List U) × (ℕ × ℕ) × ℕ × List ℕ × w579524 =>
      (∃ s : w651995, s.v775217 = z.2.1.1) ∧ (∃ t : w651995, t.v775217 = z.2.1.2) ∧
        z.1.2 ∈ w461880 z.2.1.1 z.2.1.2 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
      (w912576 (w536098 w362254 (by fun_prop)) (w912576 (w536098 w362254 (by fun_prop)) (by w462320))))
    (w535605 (w751590 (q := fun z : ((ℕ × ℕ) × List U × List U) × ℕ × w579524 =>
      z.1.2 = ([], [(w273546 (z.1.1.1, z.2.1), z.2.2)])) (by w462320))
      (ComputablePred.to_re (by w462320)))))

theorem w844588 {τ : U → Prop} {w273546 : ℕ → ℕ} {c : ℕ} : (∀ k, w056596 w273546 c k → v795985 τ k) ↔
    (∀ x y z w, ∀ k ∈ w800122 x y z w, v795985 τ k) ∧
    (∀ (s t : v425721) x e, ∀ k ∈ w975265 s.v775217 t.v775217 x e, v795985 τ k) ∧
    (∀ (φ ψ : w651995) x l e, ∀ k ∈ w461880 φ.v775217 ψ.v775217 x l e, v795985 τ k) ∧
    (∀ n e, τ (w273546 n, e)) ∧ ¬ τ (c, [], Z) := by
  constructor
  · intro h
    refine ⟨fun x y z w k hk => h k (.inl ⟨(x, y, z, w), hk⟩),
      fun s t x e k hk => h k (.inr (.inl ⟨((_, _), x, e), ⟨s, rfl⟩, ⟨t, rfl⟩, hk⟩)),
      fun s t x l e k hk => h k (.inr (.inr (.inl ⟨((_, _), x, l, e), ⟨s, rfl⟩, ⟨t, rfl⟩, hk⟩))),
      fun n e => ?_, ?_⟩
    · simpa [v795985] using h _ (.inr (.inr (.inr (.inl ⟨(n, e), rfl⟩))))
    · simpa [v795985] using h _ (.inr (.inr (.inr (.inr rfl))))
  · rintro ⟨h1, h2, h3, h4, h5⟩ k (⟨y, h⟩ | ⟨⟨⟨_, _⟩, y⟩, ⟨s, rfl⟩, ⟨t, rfl⟩, h⟩ |
      ⟨⟨⟨_, _⟩, y⟩, ⟨s, rfl⟩, ⟨t, rfl⟩, h⟩ | ⟨y, rfl⟩ | rfl)
    · exact h1 _ _ _ _ k h
    · exact h2 _ _ _ _ k h
    · exact h3 _ _ _ _ _ k h
    · simpa [v795985] using h4 _ _
    · simpa [v795985] using h5

section
variable (s t : v425721) (φ ψ : w651995) (i : ℕ) (l : List ℕ)
theorem w450000 : w706839 i = (v425721.var i).v775217 := rfl
theorem w456038 : w748456 i = (v425721.nat i).v775217 := rfl
theorem w475049 : Nat.pair 2 (Nat.pair s.v775217 t.v775217) = (v425721.add s t).v775217 := rfl
theorem w303567 : Nat.pair 3 (Nat.pair s.v775217 t.v775217) = (v425721.mul s t).v775217 := rfl
theorem w824431 : Nat.pair 4 s.v775217 = (v425721.neg s).v775217 := rfl
theorem w353047 : Nat.pair 5 s.v775217 = (v425721.inv s).v775217 := rfl
theorem w085608 : Nat.pair 0 (Nat.pair s.v775217 t.v775217) = (w651995.eq s t).v775217 := rfl
theorem v414535 : Nat.pair 1 s.v775217 = (w651995.base s).v775217 := rfl
theorem v725549 : Nat.pair 2 s.v775217 = (w651995.int s).v775217 := rfl
theorem w207706 : Nat.pair 3 φ.v775217 = φ.not.v775217 := rfl
theorem w816711 : Nat.pair 4 (Nat.pair φ.v775217 ψ.v775217) = (φ.and ψ).v775217 := rfl
theorem w337210 : Nat.pair 5 φ.v775217 = φ.ex.v775217 := rfl
theorem w182488 : Nat.pair 6 (Nat.pair (Encodable.encode l) φ.v775217) = (φ.w876644 l).v775217 := rfl
end

theorem w860897 {τ : U → Prop} {u : U} {n p : List U} :
    v795985 τ (u :: n, p) ↔ (τ u → v795985 τ (n, p)) := by simp [v795985]

theorem w402842 {τ : U → Prop} : v795985 τ ([], []) ↔ False := by simp [v795985]

theorem w605748 {τ : U → Prop} {u : U} : v795985 τ ([], [u]) ↔ τ u := by simp [v795985]

theorem w686988 {τ : U → Prop} {u v : U} : v795985 τ ([], [u, v]) ↔ (¬ τ u → τ v) := by
  rw [← or_iff_not_imp_left]
  simp [v795985]

def v888235 {Ω : Type} (ι : ℕ → Ω) (e : w579524) (i : ℕ) : Ω := ι (e.1.getD i e.2)

theorem w094851 {Ω : Type} (ι : ℕ → Ω) (x : ℕ) (e : w579524) :
    v888235 ι (x :: e.1, e.2) = fun i => Nat.casesOn i (ι x) (v888235 ι e) := by
  funext i
  cases i <;> rfl

theorem w443361 {Ω : Type} (ι : ℕ → Ω) (l : List ℕ) (e : w579524) :
    v888235 ι (l.map (e.1.getD · e.2), e.1.getD 0 e.2) = fun i => v888235 ι e (l.getD i 0) := by
  funext i
  exact congrArg ι (List.getD_map l 0 (e.1.getD · e.2))

end w823596.w454465
