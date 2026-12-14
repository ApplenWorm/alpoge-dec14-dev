module
public import P.M32088
public import P.M00268
public import P.M80188

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial w439130.V.w618655 NumberField Height Module Fintype Matrix

def w793959 : Prop := ∀ (F τ : Type) [Field F] [CharZero F] [Finite τ] (k : ℕ)
  (B : τ → Matrix (Fin k) (Fin k) F), (∀ t, (B t).IsSymm) → (∀ x, (∀ t, B t *ᵥ x = 0) → x = 0) →
    ∃ N ∈ Submodule.span F (Set.range B ∪ {N | ∃ t t' C, N = B t * C * B t' - B t' * C * B t}), N.det ≠ 0

def v542752 {E τ F : Type} [Fintype τ] [DecidableEq τ] [CommRing F] {g : ℕ} (B : τ → Matrix (Fin g) (Fin g) F)
    (H : E → Fin g → F) (q : τ → E × E) : F := (Matrix.of fun s t => H (q t).1 ⬝ᵥ B s *ᵥ H (q t).2).det

def w954254 {E κ F : Type} [CommRing F] {k : ℕ} (N : E → κ → F) (col : Fin k → κ) : Prop :=
  w368697 N col ≠ 0 ∧ ∀ col' : Fin (k + 1) → κ, w368697 N col' = 0

variable (G : ℕ → ℕ)

def w885148 : Prop := ∀ (s g : ℕ) (θ E τ F : Type) [Fintype θ] [Fintype E] [Fintype τ] [DecidableEq τ] [Field F]
  [NumberField F] (y : θ → F) (v : τ → θ → F) (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F)
  (r : θ × E × E × θ → F), card θ + card τ ≤ s → v542752 B H ≠ 0 → (∀ a e e', ∑ c, r (a, e, e', c) * y c = 0) →
  (∀ a e e' t, y a ^ 2 * (H e ⬝ᵥ B t *ᵥ H e') = ∑ c, r (a, e, e', c) * v t c) → y ≠ 0 →
    logHeight (v542752 B H) + (2 * card τ + 1) * logHeight y ≤
      logHeight (w290733 y v) + card τ * logHeight r + G s * finrank ℚ F

def w302823 : Prop := ∀ (s g k : ℕ) (E τ F : Type) [Fintype E] [Fintype τ] [DecidableEq τ] [Nonempty τ]
  [Field F] [NumberField F] (H : E → Fin g → F) (B : τ → Matrix (Fin g) (Fin g) F) (col : Fin k → τ × E) (A : ℝ),
  card E + g ≤ s → (∀ t, (B t).IsSymm) → LinearIndependent F B → Submodule.span F (Set.range H) = ⊤ →
  let N := fun e (q : τ × E) => H e ⬝ᵥ B q.1 *ᵥ H q.2
  w954254 N col → v939668 H ((2 * card τ - 2) * k) A →
    v542752 B H ≠ 0 ∧ 2 * logHeight (w368697 N col) + A ≤ k * logHeight (v542752 B H) + G s * finrank ℚ F

def w715775 : Prop := w371875 fun N d n => G (N + d + n)

def w833366 (p : ℕ) {α S : Type} [Field S] (O : ValuationSubring S) (x ξ : α → S) (a : α) : Prop :=
  x a ≠ 0 ∧ ∀ b, x b / x a ∈ O ∧ (x a ^ p * ξ b - x b ^ p * ξ a) / x a ^ (2 * p) ∈ O

def w409181 (s ρ b : ℕ) {ι α β γ K : Type} [Field K] [CharZero K] (w : ι → K) (θ : α → ι) (u : β → ι)
    (v : γ → ι) : Prop := ∀ (p : ℕ) [Fact p.Prime], s < p → ∀ (d : ℕ) (z : Fin d → ι → w357961.w080701.w702044 p),
  (∀ j, w440010 w (z j)) → ∃ c : MvPolynomial ι (w357961.w080701.w702044 p), (∀ j, aeval (z j) c ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra (w357961.w080701.w702044 p) S] (O : ValuationSubring S) (x : ι → S) δ a,
      w440010 w x → w477103 p (w364882.v064536 w) x δ → w833366 p O (x ∘ θ) (fun b => δ (X (θ b))) a →
        ∀ j, ∃ i, O.valuation (aeval x c * x (v j) ^ p) ≤ O.valuation (x (u i) ^ p * x (θ a) ^ (p * ρ + b))

def w112445 : Prop := ∀ (E : w198150) (s ρ b : ℕ) (ι α β γ : Type) [Fintype ι] [Fintype α] [Fintype β] [Fintype γ]
  [Nonempty E.τ] (w : ι → E.K) (θ : α → ι) (u : β → ι) (v : γ → ι) (T : E.τ → α), E.w889322 s w →
  card α + card β + card γ + ρ + b ≤ s → w ∘ θ ∘ T = E.y → (∃ a, w (θ a) = 1) → w ∘ u ≠ 0 → w ∘ v ≠ 0 →
  w409181 s ρ b w θ u v → ∀ (F : Type) [Field F] [NumberField F] (x : ι → F), finrank ℚ F ≤ s →
    w440010 w x → w536890 (G s) (x ∘ θ ∘ T) ∨ logHeight (x ∘ v) ≤ logHeight (x ∘ u) + ρ * logHeight (x ∘ θ) +
      (logHeight (x ∘ u) + logHeight (x ∘ θ) + Real.log |(discr F : ℝ)|) / (s + 1) + G s

structure w597018 (s : ℕ) (E : w198150) [DecidableEq E.τ] {ι F : Type} [Fintype ι] [Field F] (w : ι → E.K) (a₀ : ι)
    (T : E.τ → ι) (w107538 : E.τ → Derivation ℚ E.K E.K) (x : ι → F) (v : E.τ → ι → F) : Prop where
  w002935 : E.w889322 s w
  one : w a₀ = 1
  free : w ∘ T = E.y
  dual : ∀ t t', w107538 t (E.y t') = if t = t' then 1 else 0
  w312409 : w440010 (Sum.elim w fun q : E.τ × ι => w107538 q.1 (w q.2)) (Sum.elim x fun q => v q.1 q.2)

def w598519 : Prop := ∀ (s g b k : ℕ) (𝒞 : Cone) (𝓗 : w303889 𝒞 g) (E : w198150) [DecidableEq E.τ] [Nonempty E.τ]
  (F : Type) [Field F] [NumberField F] (w : 𝒞.θ ⊕ 𝒞.η → E.K) a₀ (T : E.τ → 𝒞.θ) w107538 (x : 𝒞.θ ⊕ 𝒞.η → F) v E₀
  (col : Fin k → E.τ × 𝓗.E), 𝓗.v686540 s → 𝓗.v602443 → b ≤ s → 𝓗.w636955 b s → finrank ℚ F ≤ s →
  w597018 s E w (.inl a₀) (.inl ∘ T) w107538 x v → 𝓗.v606273 w → aeval w (𝓗.D E₀) ≠ 0 → (∃ f, aeval w (𝒞.W f) ≠ 0) →
  w954254 (fun e q => 𝓗.v137121 w a₀ (fun l => w107538 q.1 (w l)) e q.2) col →
  let π := w368697 (fun e (q : E.τ × 𝓗.E) => 𝓗.v137121 x a₀ (v q.1) e q.2) col
  w536890 (G s) (x ∘ .inl ∘ T) ∨ logHeight (fun E => aeval x (𝓗.D E)) +
    (g - k) * logHeight (fun f => aeval x (𝒞.W f)) ≤ logHeight π + (g - k) * (𝒞.k₁ + 1) * logHeight (x ∘ .inl) +
      (logHeight π + logHeight (x ∘ .inl) + Real.log |(discr F : ℝ)|) / (s + 1) + G s

def w427384 : Prop := ∀ (s : ℕ) (θ : Type) [Fintype θ] (E : w198150) [DecidableEq E.τ] (L L' : Type) [Field L]
  [NumberField L] [Field L'] [NumberField L'] [Algebra L L'] (w : θ → E.K) a₀ T w107538 (y : θ → L) (v : E.τ → θ → L'),
  finrank ℚ L ≤ s → w597018 s E w a₀ T w107538 (algebraMap L L' ∘ y) v → w536890 (G s) (y ∘ T) ∨
    w274347 L (w290733 (algebraMap L L' ∘ y) v) ≤
      (card E.τ + 1 + 1 / (s + 1 : ℝ)) * logHeight y + Real.log |(discr L : ℝ)| + G s

def w689481 : Prop := ∀ (s : ℕ) (ι F : Type) [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] (T : Finset ι)
  (ρ : ι → MvPolynomial ι ℤ) (x : ι → F) (a₀ : ι), card ι ≤ s → (∀ i, v992012 s (ρ i)) → w991101 T ρ x → x a₀ = 1 →
  w536890 (G s) (fun t : T => x t) ∨ ∃ (K : Type) (_ : Field K) (_ : CharZero K) (w : ι → K)
    (h : AlgebraicIndependent ℚ fun t : T => w t) (w107538 : T → Derivation ℚ K K) (v : T → ι → F),
      w597018 (G s) (w198150.mk K T _ h) w a₀ Subtype.val w107538 x v

def w194281 (g n : ℕ) : ℕ := 100 * (g + 1) ^ 2 * (n + 1)

def w990715 (P : ∀ (_ _ _ : ℕ) (θ η L L' : Type) [Fintype θ] [Fintype η] [Field L] [NumberField L] [Field L'],
    (θ → L) → (θ ⊕ η → L') → Prop) : Prop :=
  ∀ (s g n b : ℕ) (𝒞 : Cone) (𝓗 : w303889 𝒞 g) (L L' : Type) [Field L] [NumberField L] [Field L'] [NumberField L']
    [Algebra L L'] (y : 𝒞.θ → L) (x : 𝒞.θ ⊕ 𝒞.η → L') a₀ E₀, 𝓗.v686540 s → 𝓗.v602443 → b + n ≤ s → 𝓗.w636955 b s →
    𝓗.w767388 (w194281 g n) s y x a₀ E₀ → P s g n 𝒞.θ 𝒞.η L L' y x

def w098372 (g n C : ℕ) {θ L : Type} [Field L] [NumberField L] (y : θ → L) : Prop :=
  2 * logHeight y ≤ ((g : ℝ) / 2 + 1 / (n + 1 : ℝ)) * Real.log |(discr L : ℝ)| + C

def v155653 : Prop := w990715 fun s g n θ η _ _ _ _ _ _ _ y x => ∀ s', s ≤ s' → ∀ (T : Finset (θ ⊕ η))
  (ρ : θ ⊕ η → MvPolynomial (θ ⊕ η) ℤ), (∀ t ∈ T, t.isLeft) → (∀ i, v992012 s' (ρ i)) → w991101 T ρ x →
    w536890 (G s') (fun t : T => x t) ∨ w098372 g n (G s') y

def w945044 : Prop := w990715 fun s g n _ _ _ _ _ _ _ _ _ y _ => w098372 g n (G s) y

def v483322 : Prop := w364882.w991617 G ∧ w364882.v849713 G ∧ w364882.w062003 G ∧ w364882.w718599 G ∧
  w364882.w624621 G ∧ w364882.w013609 G

def w307469 : Prop := ∀ G G', Lift G G' → w885148 G'
def w774522 : Prop := ∀ G G', Lift G G' → v483322 G → V.w214750.w104254 G → w427384 G'
def w872542 : Prop := ∀ G G', Lift G G' → v483322 G → w689481 G'
def w266858 : Prop := ∀ G G', v383889 1 G G' → v155653 G → w945044 G'

end w439130.w611278.w960669
