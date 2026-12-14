module
public import P.M93139

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open w439130 w439130.w966260.Core MvPolynomial NumberField IsDedekindDomain

def w526300 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

def v721114 (X b : ℕ) {σ : Type} (P : MvPolynomial σ ℤ) : Prop := P.totalDegree ≤ b ∧ w526300 P ≤ X ^ b

def w901085 (X b : ℕ) {σ : Type} (q : Polynomial (MvPolynomial σ ℤ)) : Prop :=
  q.natDegree ≤ b ∧ ∀ k, v721114 X b (q.coeff k)

def w158794 (X b : ℕ) {s : ℕ} {Φ B : Type} (𝓜 : v827334 Empty s Φ B) : Prop :=
  v721114 X b 𝓜.dl ∧ w901085 X b 𝓜.W ∧ (∀ f, w901085 X b (𝓜.el f) ∧ w901085 X b (𝓜.mp f)) ∧ ∀ β, v721114 X b (𝓜.P β)

section Symbols
variable {L : Type} [Field L]

def w228258 : Fin 3 → L → L := ![fun x => x, fun x => 1 - x, fun x => x⁻¹]

def w172581 : Fin 3 → L → L := ![fun _ => 1, fun _ => -1, fun x => -(x ^ 2)⁻¹]

structure v719381 (d : ℕ) where
  perm : Equiv.Perm (Fin d)
  coord : Fin 3
  start : Fin d
  w236555 : Fin d.factorial
  shift : Bool
deriving DecidableEq, Fintype

variable {d s : ℕ} (ζ : L) (x : Fin d → L) (g : Fin d → Fin s → L)

def v719381.w225876 (b : v719381 d) : Prop := b.shift = true → (b.w236555 : ℕ) = 0

def v719381.v929462 (b : v719381 d) : L :=
  (∑ j ∈ Finset.range d.factorial, ζ ^ (j * (b.w236555 : ℕ)) * w228258 b.coord (x ((b.perm ^ j) b.start))) +
    if b.shift then 1 else 0

def v719381.val (b : v719381 d) : L := b.v929462 ζ x ^ d.factorial

def v719381.w466165 (b : v719381 d) : Fin s → L :=
  ∑ j ∈ Finset.range d.factorial,
    (ζ ^ (j * (b.w236555 : ℕ)) * w172581 b.coord (x ((b.perm ^ j) b.start))) • g ((b.perm ^ j) b.start)

def v882934 (H : Fin s → v719381 d) : L :=
  (Matrix.of fun a => ((d.factorial : L) / (H a).v929462 ζ x) • (H a).w466165 ζ x g).det

structure w597018 : Prop where
  prim : IsPrimitiveRoot ζ d.factorial
  ne : ∀ i, x i ≠ 0 ∧ x i ≠ 1
  w118474 : ∀ b : v719381 d, b.w466165 ζ x g ≠ 0 → b.v929462 ζ x ≠ 0

def w140551 [NumberField L] (γ : L ≃ₐ[ℚ] L) (π : Equiv.Perm (Fin d)) : Prop := γ ζ = ζ ∧ ∀ i, γ (x i) = x (π i)

end Symbols

section w262670
variable {L : Type} [Field L] [NumberField L]

def w401505 {d s : ℕ} (ζ : L) (x : Fin d → L) (w : w682678 L) (H : Fin s → v719381 d) : ℝ := by
  classical exact if ∀ a, w.valuation L ((H a).v929462 ζ x) = 1 then 0 else 1

def w081247 (w : w682678 L) (γ : L ≃ₐ[ℚ] L) : Prop := w827422 w γ ∧ ∀ h, w827422 w h → h ∈ Subgroup.zpowers γ

def w173320 (v : L → ℝ) (y : L) : ℝ := max (v y) 0 + max (v (1 - y)) 0 - max (-v y) 0

end w262670

def w551459 : Prop :=
  ∀ (L F : Type) [Field L] [NumberField L] [IsGalois ℚ L] [Field F] [NumberField F] {d s : ℕ}
    (σ : Fin d ≃ (F →ₐ[ℚ] L)) (x₀ : F) (ζ : L) (g : Fin d → Fin s → L) (A : Fin s → Fin d),
    Module.finrank ℚ F = d → w597018 ζ (fun i => σ i x₀) g → (Matrix.of fun a => g (A a)).det ≠ 0 →
    ∃ (w : Nat.Primes → w682678 L) (H : Nat.Primes → Fin s → v719381 d) (τ : L →+* ℂ) (w573637 : Fin s → v719381 d),
      (∀ q : Nat.Primes, Over (w q) q ∧ v882934 ζ (fun i => σ i x₀) g (H q) ≠ 0 ∧ (∀ a, (H q a).w225876) ∧
        ((q : ℕ) ≤ Nat.card (L ≃ₐ[ℚ] L) → ∀ a, (H q a).perm = 1) ∧
        (Nat.card (L ≃ₐ[ℚ] L) < q → ∃ γ π, w081247 (w q) γ ∧ w140551 ζ (fun i => σ i x₀) γ π ∧ ∀ a, (H q a).perm = π)) ∧
      v882934 ζ (fun i => σ i x₀) g w573637 ≠ 0 ∧ (∀ a, (w573637 a).perm = 1 ∧ (w573637 a).w225876) ∧
      s * (w351061.ht x₀ - w351061.w647290 x₀ - Real.log |(discr F : ℝ)| / d) -
          4 * (s + 1) * (Nat.card (L ≃ₐ[ℚ] L) + 1) ^ 2 ≤
        (∑ᶠ q : Nat.Primes, (-w628036 (w q) q (v882934 ζ (fun i => σ i x₀) g (H q)) -
          w401505 ζ (fun i => σ i x₀) (w q) (H q)) * Real.log (q : ℕ)) +
          Real.log ‖τ (v882934 ζ (fun i => σ i x₀) g w573637)‖

def w331583 : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] {d : ℕ} (ζ : L) (x : Fin d → L) (γ : L ≃ₐ[ℚ] L) (b : v719381 d),
    IsPrimitiveRoot ζ d.factorial → b.w225876 → w140551 ζ x γ b.perm → γ (b.val ζ x) = b.val ζ x

abbrev Frame (d s : ℕ) := Fin s → Option (v719381 d)

abbrev w747716 (d s : ℕ) (S : Finset (Frame d s)) : Type :=
  Bool × (Fin s ⊕ v719381 d ⊕ v719381 d ⊕ Fin d × Bool ⊕ Fin d × Fin s ⊕ Unit ⊕ S × Fin 3)

structure w191277 {s : ℕ} {Φ B : Type} (𝓜 : v827334 Empty s Φ B) (b : ℕ) (t : Fin s → ℚ) (L : Type) [Field L]
    [NumberField L] (ϑ : L) : Prop where
  w765667 : 𝓜.w165908 Empty.elim
  ne : w294026 Empty.elim t 𝓜.dl ≠ 0
  sep : ∀ f, ((𝓜.mp f).map (w294026 Empty.elim t)).Separable
  card : Nat.card (L ≃ₐ[ℚ] L) ≤ b
  split : (𝓜.W.map (w294026 Empty.elim fun i => (t i : L))).Splits ∧
    ∀ f, ((𝓜.mp f).map (w294026 Empty.elim fun i => (t i : L))).Splits
  root : w634623 Empty.elim (fun i => (t i : L)) ϑ 𝓜.W = 0

def w811703 (d : ℕ) (w927159 : ℕ → ℕ) (w668957 : ℕ → ℕ → ℕ) : Prop :=
  ∀ (s : ℕ) (S : Finset (Frame d s)) (𝓜 : v827334 Empty s (w747716 d s S) S) (X b m : ℕ) (J : ℝ) (t : Fin s → ℚ)
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (ϑ : L) (w : Nat.Primes → w682678 L) (β : Nat.Primes → S)
    (τ : L →+* ℂ) (βi : S),
    0 < s → s ≤ d → d ≤ b → 2 ≤ X → w158794 X b 𝓜 → w668957 b m * Real.log X ≤ J → w191277 𝓜 b t L ϑ →
    (∀ i, Height.logHeight₁ (t i) ≤ b * J) →
    (∀ q : Nat.Primes, Over (w q) q ∧ (b < (q : ℕ) → ∀ i, w581013 (w q) (𝓜.val Empty.elim t ϑ (𝓜.fr (β q) i)))) →
    J / b ≤ (∑ᶠ q : Nat.Primes, (w628036 (w q) q (𝓜.val Empty.elim t ϑ (𝓜.w353116 (β q))) -
        𝓜.v874003 Empty.elim t ϑ (w q) (β q)) * Real.log (q : ℕ)) -
      Real.log ‖τ (𝓜.val Empty.elim t ϑ (𝓜.w353116 βi))‖ →
    v667774 (w927159 b) m J t

def w796835 : Prop :=
  w950512 → ∀ d, ∃ (w927159 : ℕ → ℕ) (w668957 : ℕ → ℕ → ℕ), ∀ G : ℕ → ℕ, (∀ b, w927159 b ≤ G b) → w811703 d G w668957

def w913974 {F : Type} [Field F] [NumberField F] (d : ℕ) (x₀ : F) : Fin d → ℚ :=
  fun i => (Algebra.lmul ℚ F x₀).charpoly.coeff i

def w739731 (X κ : ℕ) {s : ℕ} (t : Fin s → ℚ) : Prop :=
  ∃ H : MvPolynomial (Fin s) ℤ, H ≠ 0 ∧ v721114 X κ H ∧ aeval t H = 0

structure v750023 (X b s r : ℕ) {d : ℕ} (a : Fin d → ℚ) where
  left : Matrix (Fin s ⊕ Fin r) (Fin d) ℤ
  right : Matrix (Fin d) (Fin s ⊕ Fin r) ℤ
  inv : left * right = 1 ∧ right * left = 1 ∧ (∀ i j, (left i j).natAbs ≤ X ^ b) ∧ ∀ i j, (right i j).natAbs ≤ X ^ b
  scale : ℤ
  w087159 : scale ≠ 0 ∧ scale.natAbs ≤ X ^ b
  eqn : Fin r → Polynomial (MvPolynomial (Fin s) ℤ)
  w211844 : ∀ i, (eqn i).Monic ∧ w901085 X b (eqn i) ∧
    (eqn i).eval₂ (aeval fun j => ∑ l, (left (.inl j) l : ℚ) * a l).toRingHom
      (scale * ∑ l, (left (.inr i) l : ℚ) * a l) = 0

def v750023.v812463 {X b s r d : ℕ} {a : Fin d → ℚ} (S : v750023 X b s r a) : Fin s → ℚ :=
  fun j => ∑ l, (S.left (.inl j) l : ℚ) * a l

def w949550 (P : (ℕ → ℕ) → Prop) : Prop := ∃ G₀ : ℕ → ℕ, ∀ G : ℕ → ℕ, Monotone G → (∀ b, G₀ b ≤ G b) → P G

def w393822 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (a : Fin d → ℚ) (S : v750023 X b (s + 1) r a), s + 1 + r = d → 2 ≤ X → d ≤ b →
    w739731 X b S.v812463 → Nonempty (v750023 X (G b) s (r + 1) a)

def w558775 (G : ℕ → ℕ) : Prop :=
  ∀ (X b d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F), Module.finrank ℚ F = d → 2 ≤ X → d ≤ b →
    v750023 X b 0 d (w913974 d x₀) → w351061.ht x₀ < G b * Real.log X

def w757616 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S : v750023 X b s r (w913974 d x₀)),
    Module.finrank ℚ F = d → 2 ≤ X → d ≤ b → Real.log X ≤ w351061.ht x₀ →
    ∀ i, Height.logHeight₁ (S.v812463 i) ≤ G b * w351061.ht x₀

def w344966 (G : ℕ → ℕ) : Prop :=
  ∀ (X b s r d : ℕ) (F : Type) [Field F] [NumberField F] (x₀ : F) (S₀ : v750023 X b s r (w913974 d x₀)),
    Module.finrank ℚ F = d → s + r = d → x₀ ≠ 0 → x₀ ≠ 1 → 2 ≤ X → d ≤ b → 0 < s →
    w739731 X (G b) S₀.v812463 ∨
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsGalois ℚ L) (σ : Fin d ≃ (F →ₐ[ℚ] L)) (ζ ϑ : L)
      (g : Fin d → Fin s → L) (A : Fin s → Fin d) (S : Finset (Frame d s)) (𝓜 : v827334 Empty s (w747716 d s S) S),
      w158794 X (G b) 𝓜 ∧ w191277 𝓜 (G b) S₀.v812463 L ϑ ∧ w597018 ζ (fun i => σ i x₀) g ∧
      (Matrix.of fun a => g (A a)).det ≠ 0 ∧
      ∀ H : Fin s → v719381 d, v882934 ζ (fun i => σ i x₀) g H ≠ 0 → ∃ (β : S) (π : Equiv.Perm (Fin s)),
        (∀ a, 𝓜.val Empty.elim S₀.v812463 ϑ (𝓜.fr β a) = (H (π a)).val ζ fun i => σ i x₀) ∧
        (𝓜.val Empty.elim S₀.v812463 ϑ (𝓜.w353116 β) * v882934 ζ (fun i => σ i x₀) g H) ^ 2 = 1

def w413586 : Prop :=
  (∀ (X X' b b' s r d : ℕ) (a : Fin d → ℚ) (S : v750023 X b s r a), 2 ≤ X → X ≤ X' → b ≤ b' →
    ∃ S' : v750023 X' b' s r a, S'.v812463 = S.v812463) ∧
  ∀ (X X' κ κ' s : ℕ) (t : Fin s → ℚ), 2 ≤ X → X ≤ X' → κ ≤ κ' → w739731 X κ t → w739731 X' κ' t

def w821661 (G : ℕ → ℕ) (w668957 : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, b => G b
  | s + 1, b => w668957 (G b) (2 * w821661 G w668957 s (G^[4] b)) + 4 * w821661 G w668957 s (G^[4] b) +
      2 * G (G b)

def w704379 (G : ℕ → ℕ) (w668957 : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ := w821661 G w668957 d (d + 2 * n + 5)

def w095991 : Prop :=
  ∀ (d : ℕ) (G : ℕ → ℕ) (w668957 : ℕ → ℕ → ℕ), Monotone G → (∀ b, 100 * (b + 1) ^ 5 ≤ G b) →
    w393822 G → w558775 G → w757616 G → w344966 G → w811703 d G w668957 → w551459 → w331583 → w413586 →
    ∀ n : ℕ, w351061.w725609 d (1 / (n + 1)) (w704379 G w668957 d n)

end w439130.w966260.w930355
