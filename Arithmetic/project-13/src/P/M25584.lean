module

public import P.M95927
public import P.M44885

@[expose] public section

open Finset
noncomputable section
namespace w357961.v174784.w891550
variable {B Z W V Z₀ W₀ : Type} {X X₀ : V → Type}

abbrev Q (D : w974874 B) : Type := D.A ⊕ D.J ⊕ D.J

def v253188 (D : w974874 B) : Q D → B := Sum.elim D.node (Sum.elim D.w860584 D.w860584)

def w345442 (D : w974874 B) : Q D → Option D.C := Sum.elim D.w263723 (Sum.elim (fun j => some (D.w522467 j)) fun _ => none)

variable {D : w974874 B}

def w579790 (H : Finset D.C) (q : Q D) : Prop := ∃ i ∈ H, w345442 D q = some i

def w165908 (H : Finset D.C) (q : Q D) : Prop := w579790 H q ∨ (q.isLeft ∧ D.pt (v253188 D q) = true)

theorem w798362 (q : Q D) : ¬w579790 ∅ q := fun ⟨_, h, _⟩ => notMem_empty _ h

theorem w102263 {H : Finset D.C} {i : D.C} {q : Q D} :
    w579790 (insert i H) q ↔ w345442 D q = some i ∨ w579790 H q := by simp [w579790]

theorem w407889 {i : D.C} {q : Q D} : w579790 {i} q ↔ w345442 D q = some i := by simp [w579790]

theorem w091306 {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D} (hq : w345442 D q = some i) :
    ¬w579790 H q := fun ⟨_, h, e⟩ => hi (Option.some.inj (e.symm.trans hq) ▸ h)

section good
variable [Fintype B] [DecidableEq B] {ε γ₀ : ℝ} (hD : D.w767388 ε γ₀)
include hD

omit [Fintype B] in
theorem w243588 (j : D.J) : D.w860584 j = D.w120581 (D.w522467 j) := hD.w066481 _ _ (hD.w434994 j)

omit [Fintype B] in
theorem w048653 {i : D.C} : ∀ {q : Q D}, w345442 D q = some i → v253188 D q = D.w120581 i
  | .inl a, h => hD.w066481 a i h
  | .inr (.inl j), h => (w243588 hD j).trans (congrArg D.w120581 (Option.some.inj h))
  | .inr (.inr _), h => nomatch h

omit [Fintype B] in
theorem w539613 {H : Finset D.C} {i : D.C} (hi : i ∉ H) {q : Q D} (hq : w345442 D q = some i) :
    ¬w165908 H q := by
  rintro (h | ⟨-, h⟩)
  · exact w091306 hi hq h
  · rw [w048653 hD hq, hD.w872708] at h
    exact Bool.false_ne_true h

end good

variable (t : w771790 D Z W)

abbrev w932335 : Type := (B → t.w084172) × (D.J → t.w806956)
abbrev w630910 : Type := t.w084172 × t.w806956
abbrev v426013 : Type := ∀ j, t.Dc j

def w519636 : Q D → w932335 t → w630910 t
  | .inl a, e => (e.1 (D.node a), Classical.arbitrary _)
  | .inr (.inl j), e => (e.1 (D.w860584 j), e.2 j)
  | .inr (.inr j), e => (Classical.arbitrary _, e.2 j)

def post : Q D → w630910 t → v426013 t → ℚ
  | .inr (.inl j), k, o => t.η j k.1 (o j) k.2
  | _, _, _ => 1

open Classical in
def w238639 (a : Prop) (q : Q D) (k x : w630910 t) (o : v426013 t) : ℚ := if a then post t q k o else v777704 (x = k)

theorem w546648 {a : Prop} (h : a) (q : Q D) (k x : w630910 t) (o : v426013 t) : w238639 t a q k x o = post t q k o :=
  ite_eq_left h

theorem w991290 {a : Prop} (h : ¬a) (q : Q D) (k x : w630910 t) (o : v426013 t) : w238639 t a q k x o = v777704 (x = k) :=
  ite_eq_right h

def v135461 (a : Prop) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → w630910 t) (o : v426013 t) : ℚ :=
  w238639 t a q (k ι₀) (x ι₀) o * v777704 (∀ ι, ι ≠ ι₀ → x ι = k ι)

theorem w346920 {a : Prop} (h : ¬a) (q : Q D) (ι₀ : Z₀) (k x : Z₀ → w630910 t) (o : v426013 t) :
    v135461 t a q ι₀ k x o = v777704 (x = k) := by
  rw [v135461, w991290 t h, ← w935483]
  refine w279204 ⟨fun ⟨h₀, h₁⟩ => funext fun ι => ?_, fun e => by simp [e]⟩
  by_cases hι : ι = ι₀
  exacts [hι ▸ h₀, h₁ ι hι]

def w262843 (V : Type) (H : Finset D.C) : V ⊕ Q D → w932335 t → w630910 t × v426013 t → ℚ :=
  Sum.elim (fun _ _ _ => 1) fun q e x => w238639 t (w579790 H q) q (w519636 t q e) x.1 x.2

def v493246 [Fintype B] [DecidableEq B] (V : Type) [Fintype V] (H : Finset D.C) : (V ⊕ Q D → w630910 t × v426013 t) → ℚ :=
  v840495 (fun _ => 1) (w262843 t V H)

section swap
variable [DecidableEq Z₀] (c : B → Option Z₀)

def w598421 (e : w932335 t × (Z₀ → w932335 t)) : w932335 t × (Z₀ → w932335 t) :=
  ((fun b => (c b).elim (e.1.1 b) fun ι => (e.2 ι).1 b,
      fun j => (c (D.w860584 j)).elim (e.1.2 j) fun ι => (e.2 ι).2 j),
    fun ι => (fun b => if c b = some ι then e.1.1 b else (e.2 ι).1 b,
      fun j => if c (D.w860584 j) = some ι then e.1.2 j else (e.2 ι).2 j))

theorem w062677 (e : w932335 t × (Z₀ → w932335 t)) : w598421 t c (w598421 t c e) = e := by
  refine Prod.ext (Prod.ext (funext fun b => ?_) (funext fun j => ?_))
    (funext fun ι => Prod.ext (funext fun b => ?_) (funext fun j => ?_))
  · cases h : c b <;> simp [w598421, h]
  · cases h : c (D.w860584 j) <;> simp [w598421, h]
  · by_cases h : c b = some ι <;> simp [w598421, h]
  · by_cases h : c (D.w860584 j) = some ι <;> simp [w598421, h]

theorem w042226 (e : w932335 t × (Z₀ → w932335 t)) (q : Q D) :
    w519636 t q (w598421 t c e).1 = (c (v253188 D q)).elim (w519636 t q e.1) fun ι => w519636 t q (e.2 ι) := by
  rcases q with a | j | j
  · cases h : c (D.node a) <;> simp [w519636, w598421, v253188, h]
  · cases h : c (D.w860584 j) <;> simp [w519636, w598421, v253188, h]
  · cases h : c (D.w860584 j) <;> simp [w519636, w598421, v253188, h]

theorem w363479 (e : w932335 t × (Z₀ → w932335 t)) (q : Q D) (ι : Z₀) :
    w519636 t q ((w598421 t c e).2 ι) = if c (v253188 D q) = some ι then w519636 t q e.1 else w519636 t q (e.2 ι) := by
  rcases q with a | j | j
  · by_cases h : c (D.node a) = some ι <;> simp [w519636, w598421, v253188, h]
  · by_cases h : c (D.w860584 j) = some ι <;> simp [w519636, w598421, v253188, h]
  · by_cases h : c (D.w860584 j) = some ι <;> simp [w519636, w598421, v253188, h]

theorem w879193 (e : w932335 t × (Z₀ → w932335 t)) (q : Q D) {ι : Z₀} (h : c (v253188 D q) = some ι) :
    (fun ι' => w519636 t q ((w598421 t c e).2 ι')) =
      Function.update (fun ι' => w519636 t q (e.2 ι')) ι (w519636 t q e.1) := by
  funext ι'
  rw [w363479, h, Function.update_apply]
  simp only [Option.some.injEq, eq_comm]

theorem w390989 (e : w932335 t × (Z₀ → w932335 t)) (q : Q D) (h : c (v253188 D q) = none) :
    (fun ι' => w519636 t q ((w598421 t c e).2 ι')) = fun ι' => w519636 t q (e.2 ι') := by
  funext ι'
  rw [w363479, h, ite_eq_right (by simp)]

def w395320 {G : Type} (c : G → B → Option Z₀) :
    (G × (Z₀ → w932335 t)) × w932335 t ≃ w932335 t × G × (Z₀ → w932335 t) where
  toFun h := ((w598421 t (c h.1.1) (h.2, h.1.2)).1, h.1.1, (w598421 t (c h.1.1) (h.2, h.1.2)).2)
  invFun h := ((h.2.1, (w598421 t (c h.2.1) (h.1, h.2.2)).2), (w598421 t (c h.2.1) (h.1, h.2.2)).1)
  left_inv h := by simp only [Prod.mk.eta, w062677]
  right_inv h := by simp only [Prod.mk.eta, w062677]

theorem w303355 (x k : Z₀ → w630910 t) (ι : Z₀) (y : w630910 t) :
    v777704 (Function.update x ι y = k) = v777704 (y = k ι) * v777704 (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [← w935483, Function.update_eq_iff]

theorem w488162 (x k : Z₀ → w630910 t) (ι : Z₀) (y l : w630910 t) :
    v777704 (∀ ι', ι' ≠ ι → Function.update x ι y ι' = Function.update k ι l ι') =
      v777704 (∀ ι', ι' ≠ ι → x ι' = k ι') :=
  w279204 (forall₂_congr fun ι' h => by rw [Function.update_of_ne h, Function.update_of_ne h])

theorem w839900 (x k : Z₀ → w630910 t) (ι : Z₀) (y l : w630910 t) :
    v777704 (Function.update x ι y = Function.update k ι l) = v777704 (y = l) * v777704 (∀ ι', ι' ≠ ι → x ι' = k ι') := by
  rw [w303355, Function.update_self]
  exact congrArg _ (w279204 (forall₂_congr fun ι' h => by rw [Function.update_of_ne h]))

theorem w897029 (a : Prop) (q : Q D) {ι₀ ι : Z₀} (h : ι₀ ≠ ι) (k x : Z₀ → w630910 t) (y l : w630910 t) (o : v426013 t) :
    v777704 (x ι = k ι) * v135461 t a q ι₀ (Function.update k ι l) (Function.update x ι y) o =
      v135461 t a q ι₀ k x o * v777704 (y = l) := by
  rw [v135461, v135461, Function.update_of_ne h, Function.update_of_ne h, mul_left_comm, mul_assoc, ← w935483,
    ← w935483]
  congr 1
  refine w279204 ⟨fun ⟨h₁, h₂⟩ => ⟨fun ι' h' => ?_, by simpa using h₂ ι h.symm⟩,
    fun ⟨h₁, h₂⟩ => ⟨h₁ ι h.symm, fun ι' h' => ?_⟩⟩
  · by_cases e : ι' = ι
    · exact e ▸ h₁
    · simpa [e] using h₂ ι' h'
  · by_cases e : ι' = ι
    · simp [e, h₂]
    · simp [e, h₁ ι' h']

end swap

variable (X X₀ Z₀ W₀) in
abbrev w501933 : Type := ((∀ v, X v × X₀ v) × (B → Z₀) × (B → W₀)) × (Z₀ → w932335 t)

variable (Z₀ W₀) in
abbrev w131897 : Type := (Z₀ × W₀) × (Z₀ → w630910 t) × v426013 t

def gen (hz a : Prop) (q : Q D) (ι₀ : Z₀) (w : W₀) (k : Z₀ → w630910 t) (x : w131897 Z₀ W₀ t) : ℚ :=
  v777704 (q.isLeft → x.1.2 = w) * v777704 (hz → x.1.1 = ι₀) * v135461 t a q ι₀ k x.2.1 x.2.2

def w803113 (hz a : Q D → Prop) (ι₀ : Q D → (B → Z₀) → Z₀) :
    ∀ p, w501933 Z₀ W₀ X X₀ t → w933840 (fun v => X v × X₀ v) (fun _ : Q D => w131897 Z₀ W₀ t) p → ℚ
  | .inl v, h, x => v777704 (x = h.1.1 v)
  | .inr q, h, x => gen t (hz q) (a q) q (ι₀ q h.1.2.1) (h.1.2.2 (v253188 D q)) (fun ι => w519636 t q (h.2 ι)) x

variable [Fintype B] [DecidableEq B] [Fintype Z]

def w044568 (T : w889322 B Z W V X) (l : B → t.w084172) : (∀ v, X v) → ℚ :=
  T.v038025 (fun b => t.u b (l b)) fun b => t.θ b (l b)

variable (T : w889322 B Z W V X) (T₀ : w889322 B Z₀ W₀ V X₀)

def wt (s : B → Finset Z₀) (h : w501933 Z₀ W₀ X X₀ t) : ℚ :=
  v777704 (∀ b, h.1.2.1 b ∈ s b) * (T₀ h.1.2.1 h.1.2.2 (fun v => (h.1.1 v).2) *
    w044568 t T (fun b => (h.2 (h.1.2.1 b)).1 b) fun v => (h.1.1 v).1)

variable [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (X₀ v)] [Fintype Z₀] [DecidableEq Z₀]
  [Fintype W₀]

def w524283 (s : B → Finset Z₀) (H : Finset D.C) :
    (∀ p, w933840 (fun v => X v × X₀ v) (fun _ : Q D => w131897 Z₀ W₀ t) p) → ℚ :=
  v840495 (wt t T T₀ s) (w803113 t (w165908 H) (w579790 H) fun q z => z (v253188 D q))

end w357961.v174784.w891550
