import P.M09754
import P.M87425

noncomputable section

namespace w439130.w618655

open MvPolynomial V.w052580 w824234 Encodable

structure v483322 : Prop where
  code : w173926
  w647156 : w323431
  enum : w200664
  w439389 : w724813
  w773799 : w717639
  term : w032250
  empty : w423857
  bounded : V.w618655.w450958

def w694117 {ι k k' : Type} [CommRing k] [CommRing k'] (x : ι → k) (x' : ι → k') : Prop :=
  ∀ p : MvPolynomial ι ℤ, aeval x p = 0 ↔ aeval x' p = 0

def w027625 {V : Type} (b : ℕ) (R : (V → ℂ) → Prop) : Prop := ∃ (E : List v107705) (v : ℕ → Option V), encode E ≤ b ∧
  ∀ y, R y ↔ v922859 E fun i => (v i).elim 0 y

structure w289150 : Type 2 where
  P : Type
  [size : v074912 P]
  X : P → Type 1
  V : P → Type
  rep : ∀ π, X π → (V π → ℂ) → Prop
  ex : ∀ π x, ∃ y, rep π x y

attribute [instance] w289150.size

structure Hom (Γ' Γ : w289150) : Type 1 where
  par : Γ'.P → Γ.P
  w050328 : w733139 par
  pt : ∀ {π}, Γ'.X π → Γ.X (par π)
  var : ∀ π, Γ.V (par π) → Γ'.V π
  rep : ∀ π x y, Γ'.rep π x y → Γ.rep (par π) (pt x) (y ∘ var π)

namespace w289150

abbrev v929462 (P : Type) [v074912 P] : w289150 := ⟨P, fun _ => PUnit, fun _ => Empty, fun _ _ _ => True, fun _ _ => ⟨0, trivial⟩⟩

variable (Γ : w289150)

abbrev v498322 (J : Γ.P → Type) : w289150 :=
  ⟨Σ π, J π, fun p => Γ.X p.1, fun p => Γ.V p.1, fun p => Γ.rep p.1, fun p => Γ.ex p.1⟩

abbrev v284890 : w289150 := ⟨Γ.P × ℕ, fun p => Γ.X p.1, fun p => Γ.V p.1, fun p => Γ.rep p.1, fun p => Γ.ex p.1⟩

abbrev v952775 (W : Γ.P → Type) : w289150 := ⟨Γ.P, fun π => Γ.X π × (W π → ℂ), fun π => Γ.V π ⊕ W π,
  fun π x y => Γ.rep π x.1 (y ∘ .inl) ∧ x.2 = y ∘ .inr, fun π x =>
    let ⟨y, h⟩ := Γ.ex π x.1; ⟨Sum.elim y x.2, h, rfl⟩⟩

abbrev ext (Y : ∀ π, Γ.X π → Type 1) (W : Γ.P → Type) (r : ∀ π x, Y π x → (W π → ℂ) → Prop)
    (h : ∀ π x a, ∃ y, r π x a y) : w289150 := ⟨Γ.P, fun π => Σ x, Y π x, fun π => Γ.V π ⊕ W π,
  fun π x y => Γ.rep π x.1 (y ∘ .inl) ∧ r π x.1 x.2 (y ∘ .inr), fun π x =>
    let ⟨y, hy⟩ := Γ.ex π x.1; let ⟨y', hy'⟩ := h π x.1 x.2; ⟨Sum.elim y y', hy, hy'⟩⟩

end w289150

namespace Hom
variable {Γ Γ' Γ'' : w289150}

def v419109 (Γ : w289150) : Hom Γ Γ := ⟨fun π => π, .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def trans (ρ' : Hom Γ'' Γ') (ρ : Hom Γ' Γ) : Hom Γ'' Γ := ⟨fun π => ρ.par (ρ'.par π), ρ.w050328.comp ρ'.w050328,
  fun x => ρ.pt (ρ'.pt x), fun π v => ρ'.var π (ρ.var _ v), fun π x y h => ρ.rep _ _ _ (ρ'.rep π x y h)⟩

def v866576 (Γ : w289150) (J : Γ.P → Type) : Hom (Γ.v498322 J) Γ :=
  ⟨fun p => p.1, .v754757 .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def v509348 (Γ : w289150) : Hom Γ.v284890 Γ := ⟨fun p => p.1, .v206528 .id', fun x => x, fun _ v => v, fun _ _ _ h => h⟩

def w642841 (Γ : w289150) (W : Γ.P → Type) : Hom (Γ.v952775 W) Γ :=
  ⟨fun π => π, .id', fun x => x.1, fun _ v => .inl v, fun _ _ _ h => h.1⟩

def w974621 (Γ : w289150) (Y W r h) : Hom (Γ.ext Y W r h) Γ :=
  ⟨fun π => π, .id', fun x => x.1, fun _ v => .inl v, fun _ _ _ h => h.1⟩

def tov167553 (ρ : Hom Γ' Γ) {J : Γ.P → Type} (j : ∀ π, J (ρ.par π)) : Hom Γ' (Γ.v498322 J) :=
  ⟨fun π => ⟨ρ.par π, j π⟩, ρ.w050328.w734068 j, ρ.pt, ρ.var, ρ.rep⟩

def v200066 (ρ : Hom Γ' Γ) {n : Γ'.P → ℕ} (h : w733139 n) : Hom Γ' Γ.v284890 :=
  ⟨fun π => (ρ.par π, n π), ρ.w050328.v908891 h, ρ.pt, ρ.var, ρ.rep⟩

def v498322 (ρ : Hom Γ' Γ) (J : Γ.P → Type) : Hom (Γ'.v498322 fun π => J (ρ.par π)) (Γ.v498322 J) :=
  ((v866576 Γ' _).trans ρ).tov167553 fun p => p.2

def v284890 (ρ : Hom Γ' Γ) : Hom Γ'.v284890 Γ.v284890 := ((v509348 Γ').trans ρ).v200066 (n := fun p => p.2) (.snd .id')

def v952775 (ρ : Hom Γ' Γ) (W : Γ.P → Type) : Hom (Γ'.v952775 fun π => W (ρ.par π)) (Γ.v952775 W) :=
  ⟨ρ.par, ρ.w050328, fun x => (ρ.pt x.1, x.2), fun π => Sum.map (ρ.var π) id, fun π x _ h => ⟨ρ.rep π x.1 _ h.1, h.2⟩⟩

end Hom

variable (Γ : w289150)

def v282432 (R : ∀ π, Γ.X π → Prop) : Prop := ∃ c : Γ.P → ℕ, w733139 c ∧ ∀ π, ∃ R' : (Γ.V π → ℂ) → Prop, w027625 (c π) R' ∧
  ∀ x y, Γ.rep π x y → (R π x ↔ R' y)

def w537421 (φ : ∀ π, Γ.X π → ℂ) : Prop := v282432 (Γ.v952775 fun _ => Unit) fun π x => x.2 () = φ π x.1

def w431947 (W : Γ.P → Type) (φ : ∀ π, Γ.X π → W π → ℂ) : Prop := w537421 (Γ.v498322 W) fun p x => φ p.1 x p.2

variable {Γ} {Γ' : w289150}

theorem w027625.w876644 {V V' : Type} {b : ℕ} {R : (V → ℂ) → Prop} (h : w027625 b R) (e : V → V') :
    w027625 b fun y : V' → ℂ => R (y ∘ e) := by
  obtain ⟨E, v, le, h⟩ := h
  refine ⟨E, fun i => (v i).map e, le, fun y => (h _).trans ?_⟩
  congr! 2 with i
  beta_reduce
  cases v i <;> rfl

theorem v282432.pull {R} (h : v282432 Γ R) (ρ : Hom Γ' Γ) : v282432 Γ' fun π x => R (ρ.par π) (ρ.pt x) := by
  obtain ⟨c, t, h⟩ := h
  refine ⟨fun π => c (ρ.par π), t.comp ρ.w050328, fun π => ?_⟩
  obtain ⟨R', d, h⟩ := h (ρ.par π)
  exact ⟨_, d.w876644 (ρ.var π), fun x y r => h _ _ (ρ.rep π x y r)⟩

theorem v282432.congr {R S} (h : v282432 Γ R) (e : ∀ π x, S π x ↔ R π x) : v282432 Γ S := by
  rwa [show S = R from funext fun π => funext fun x => propext (e π x)]

theorem w537421.pull {φ} (h : w537421 Γ φ) (ρ : Hom Γ' Γ) : w537421 Γ' fun π x => φ (ρ.par π) (ρ.pt x) :=
  v282432.pull h (ρ.v952775 _)

theorem w537421.congr {φ ψ} (h : w537421 Γ φ) (e : ∀ π x, ψ π x = φ π x) : w537421 Γ ψ := by
  rwa [show ψ = φ from funext fun π => funext fun x => e π x]

theorem w431947.pull {W φ} (h : w431947 Γ W φ) (ρ : Hom Γ' Γ) :
    w431947 Γ' (fun π => W (ρ.par π)) fun π x => φ (ρ.par π) (ρ.pt x) := w537421.pull h (ρ.v498322 W)

theorem w431947.v601682 {W φ} (h : w431947 Γ W φ) (ρ : Hom Γ' Γ) (j : ∀ π, W (ρ.par π)) :
    w537421 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π) := w537421.pull h (ρ.tov167553 j)

theorem w431947.intro {W : Γ.P → Type} {φ : ∀ π, Γ.X π → W π → ℂ} (h : ∀ (Γ' : w289150) (ρ : Hom Γ' Γ)
    (j : ∀ π, W (ρ.par π)), w537421 Γ' fun π x => φ (ρ.par π) (ρ.pt x) (j π)) : w431947 Γ W φ :=
  h _ (.v866576 Γ W) fun p => p.2

def w065599 {P : Type} [v074912 P] (V : P → Type) (R : ∀ π, (V π → ℂ) → Prop) : Prop :=
  v282432 ((w289150.v929462 P).v952775 V) fun π x => R π x.2

end w439130.w618655
