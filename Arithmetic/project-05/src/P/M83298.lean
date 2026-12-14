module
public import P.M87300
public import P.M30813

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v131027
open Module w351061 Filter w439130.V.w564828.v786994

def w581994 {𝒮 : w192698} (X : w156643 𝒮) {κ : Type} (Φ : Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ) (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.w806907 i w f then 𝒮.𝔸.val i (m f a) else 0

def v485645 (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime := ⟨q.2⟩; Rat.AbsoluteValue.padic q

def w380655 {𝒮 : w192698} (X : w156643 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) (f : X.K) : κ → 𝒮.𝔸.L :=
  fun a => X.ι (v a f / f)

def v810589 {𝒮 : w192698} (X : w156643 𝒮) {κ : Type} (v : κ → Derivation ℚ X.K X.K) : Prop :=
  (∀ a, ∀ x ∈ X.κ, v a x = 0) ∧ LinearIndependent X.K v

def w927390 {𝒮 : w192698} (X : w156643 𝒮) {κ : Type} [Fintype κ] [DecidableEq κ] (Φ : Finset X.K)
    (v : κ → Derivation ℚ X.K X.K) (i : ℕ) : ℝ := ∑ᶠ w, Real.log (v542752 (v485645 w) (w581994 X Φ (w380655 X v) i w))

def bound (𝒮 : w192698) (μ : ℝ) (i : ℕ) (w : Option Nat.Primes) : ℝ := w.elim (Real.exp (-μ * 𝒮.J i)) fun _ => 1

def w136014 {𝒮 : w192698} (X : w156643 𝒮) {r : ℕ} (Φ : Finset X.K) (v : Fin r → Derivation ℚ X.K X.K) (μ : ℝ) :
    Prop := ∃ θ : Fin r → 𝒮.𝔸.L, θ ≠ 0 ∧ ∀ᶠ i in 𝒮.U, ∀ w, ∃ (f : Fin r → X.K) (c : Fin r → ℚ),
  (∀ k, f k ∈ Φ ∧ X.w806907 i w (f k) ∧ w440787 w (c k) ≤ bound 𝒮 μ i w) ∧ w693344 v f ≠ 0 ∧
    ∀ a, 𝒮.𝔸.val i (θ a) = ∑ k, c k * 𝒮.𝔸.val i (X.w628129 v (f k) a)

def w870039 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.w302273 Φ → X.w026923 v → ∀ ε > (0 : ℝ), w136014 X Φ v μ ∨ X.w794445 Φ v (μ + ε)

def w286896 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (Φ : Finset X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
  (μ : ℝ), X.w302273 Φ → X.w901989 v → w136014 X Φ v μ →
    ∃ (X' : w156643 𝒮) (Φ' : Finset X'.K) (r' : ℕ) (v' : Fin r' → Derivation ℚ X'.K X'.K),
      r' < r ∧ X'.w302273 Φ' ∧ X'.w901989 v' ∧ X.w481695 Φ v + min μ (r * μ) ≤ X'.w481695 Φ' v'

def w110534 : Prop := (∀ w x, v485645 w x = w440787 w x) ∧ (∀ q, IsNonarchimedean (v485645 (some q))) ∧
  ∀ x : ℚ, x ≠ 0 → (Function.support fun w => Real.log (w440787 w x)).Finite ∧ ∑ᶠ w, Real.log (w440787 w x) = 0 ∧
    ∑ᶠ w, |Real.log (w440787 w x)| ≤ 2 * ht x

def w205268 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (Φ : Finset X.K) (κ : Type) [Fintype κ] [DecidableEq κ]
  (u : κ → Derivation ℚ X.K X.K) (r : ℕ) (v : Fin r → Derivation ℚ X.K X.K), X.w302273 Φ → v810589 X u → X.w026923 v →
  Submodule.span X.K (Set.range u) = Submodule.span X.K (Set.range v) →
    (∀ᶠ i in 𝒮.U, (∀ w, 0 < v542752 (v485645 w) (w581994 X Φ (w380655 X u) i w)) ∧
      (Function.support fun w => Real.log (v542752 (v485645 w) (w581994 X Φ (w380655 X u) i w))).Finite) ∧
    Tendsto (fun i => w927390 X Φ u i / 𝒮.J i) 𝒮.U (nhds (X.w907786 Φ (X.w628129 v)))

def w625208 : Prop := ∀ (𝒮 : w192698) (a a' : ℕ → Option Nat.Primes → ℝ) (x x' μ N : ℝ) (n : ℕ) (y : 𝒮.𝔸.L), y ≠ 0 →
  (∀ᶠ i in 𝒮.U, (Function.support fun w => Real.log (a i w)).Finite ∧
    (Function.support fun w => Real.log (a' i w)).Finite ∧ ∀ w, 0 < a i w ∧ 0 < a' i w ∧
      w440787 w (𝒮.𝔸.val i y) * a i w ≤ w542240 (v485645 w) N * bound 𝒮 μ i w ^ n * a' i w) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a i w)) / 𝒮.J i) 𝒮.U (nhds x) →
  Tendsto (fun i => (∑ᶠ w, Real.log (a' i w)) / 𝒮.J i) 𝒮.U (nhds x') → x + n * μ ≤ x'

structure w732250 {𝒮 : w192698} (X X' : w156643 𝒮) (j : X.K →+* X'.K) {r : ℕ} (v : Fin r → Derivation ℚ X.K X.K)
    (W : Submodule X'.K (Derivation ℚ X'.K X'.K)) : Prop where
  comp : ∀ x, X'.ι (j x) = X.ι x
  mem_iff : ∀ u, u ∈ W ↔ (∀ x ∈ X'.κ, u x = 0) ∧ ∃ c : Fin r → X'.K, ∀ x, u (j x) = ∑ a, c a * j (v a x)

def v258121 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (τ : Type) [Fintype τ] (y : τ → 𝒮.𝔸.L),
  ∃ (X' : w156643 𝒮) (j : X.K →+* X'.K) (g : τ → X'.K), (∀ x, X'.ι (j x) = X.ι x) ∧ (∀ t, X'.ι (g t) = y t) ∧
    ∀ u : Derivation ℚ X'.K X'.K, (∀ x, u (j x) = 0) → (∀ t, u (g t) = 0) → u = 0

def w097669 : Prop := ∀ (𝒮 : w192698) (X X' : w156643 𝒮) (j : X.K →+* X'.K) (r : ℕ)
  (v : Fin r → Derivation ℚ X.K X.K), (∀ x, X'.ι (j x) = X.ι x) → X.w026923 v → ∃ W, w732250 X X' j v W ∧
    (∀ c : Fin r → X'.K, ∃ u ∈ W, ∀ x, u (j x) = ∑ a, c a * j (v a x)) ∧ (X.w901989 v → v116952 W)

def w890630 : Prop := ∀ (𝒮 : w192698) (X X' : w156643 𝒮) (j : X.K →+* X'.K) (Φ : Finset X.K) (Φ' : Finset X'.K)
  (r r' : ℕ) (v : Fin r → Derivation ℚ X.K X.K) (v' : Fin r' → Derivation ℚ X'.K X'.K), X.w302273 Φ → X'.w302273 Φ' →
  (∀ f ∈ Φ, j f ∈ Φ') → X.w026923 v → X'.w026923 v' → w732250 X X' j v (Submodule.span X'.K (Set.range v')) →
    X.w481695 Φ v ≤ X'.w481695 Φ' v'

def w936845 : Prop := ∀ (𝒮 : w192698) (X : w156643 𝒮) (Φ : Finset X.K) (n r c r' : ℕ) (f₀ g₀ : Fin n → X.K)
  (b : (Fin r ⊕ Fin c) ⊕ Unit → Derivation ℚ X.K X.K) (v : Fin r' → Derivation ℚ X.K X.K) (t : 𝒮.𝔸.L) (μ : ℝ)
  (𝒯 : Finset ((Fin n → X.K) × (Fin n → X.K))), X.w302273 Φ → v810589 X b → X.w026923 v → t ≠ 0 →
  Submodule.span X.K (Set.range b) = Submodule.span X.K (Set.range v) → v116952 (Submodule.span X.K (Set.range b)) →
  (∀ x, w563317 f₀ g₀ (b (.inl x)) = 0) → w563317 f₀ g₀ (b (.inr ())) ≠ 0 →
  (∀ a x, w563317 f₀ g₀ ⁅b (.inl (.inl a)), b (.inl x)⁆ = 0) →
  (Matrix.of fun a a' => w563317 f₀ g₀ ⁅b (.inl (.inr a)), b (.inl (.inr a'))⁆).det ≠ 0 →
  (∀ p ∈ 𝒯, (∀ x, w563317 p.1 p.2 (b x) = w563317 f₀ g₀ (b x)) ∧ ∀ k l,
    (p.2 k / p.2 l = 0 ∨ p.2 k / p.2 l ∈ Φ) ∧ (1 + p.2 k / p.2 l = 0 ∨ 1 + p.2 k / p.2 l ∈ Φ)) →
  (∀ᶠ i in 𝒮.U, ∀ w, ∃ p ∈ 𝒯, ∀ k, p.1 k ∈ Φ ∧ X.w806907 i w (p.1 k) ∧
    w440787 w (𝒮.𝔸.val i (t * X.ι (p.2 k))) ≤ bound 𝒮 μ i w) →
  2 * X.w907786 Φ (X.w628129 fun a => b (.inl (.inl a))) + (c + 2) * μ ≤ 2 * X.w907786 Φ (X.w628129 v)

def w274403 : Prop := w189488 → w110534 → w306177 → w205268
def w955727 : Prop := w189488 → w110534 → w625208
def w157621 : Prop := w605869 → v258121
def w147977 : Prop := w866641 → w306177 → w097669
def w985666 : Prop := w189488 → w605869 → w306177 → w097669 → w205268 → w625208 →
  w391868 → w890630
def w864908 : Prop := w189488 → w110534 → w205268 → w625208 → w280519 → w404546 →
  w476389 → w936845
def w485187 : Prop := w890630 → w316587
def w948294 : Prop := w189488 → w339979 → w110534 → w205268 → w503090 → w870039
def w859125 : Prop := w189488 → v258121 → w097669 → w312441 → w890630 →
  w936845 → w286896
def w484859 : Prop :=
  w605869 → w870039 → w316587 → w286896 → w248512 → w501200 → w139311

theorem w308749 (values : w189488) (w580392 : w339979) (expansion : w306177) (dual : w866641)
    (w793227 : w605869) (w926195 : w248512) (space : w501200) (w683356 : w110534) (pivot : w084728)
    (w483221 : w540074) (transfer : w154855) (lattice : w852439) (short : w506587)
    (bracket : w476389) (w215121 : w378104) (limit : w274403) (sum : w955727)
    (adjoin : w157621) (w799321 : w147977) (w481695 : w985666) (w464261 : w864908)
    (mono : w485187) (dichotomy : w948294) (step : w859125) (free : w484859) : w139311 :=
  let w412403 := limit values w683356 expansion
  let w609506 := w481695 values w793227 expansion (w799321 dual expansion) w412403 (sum values w683356) (w483221 pivot).2.2
  free w793227 (dichotomy values w580392 w683356 w412403 (short transfer lattice)) (mono w609506)
    (step values (adjoin w793227) (w799321 dual expansion) (w215121 bracket) w609506
      (w464261 values w683356 w412403 (sum values w683356) (w483221 pivot).1 (w483221 pivot).2.1 bracket)) w926195 space

end w439130.V.w564828.v131027
