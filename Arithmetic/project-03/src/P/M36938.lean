module
public import P.M99167
public import P.M86291
public import P.M46326
public import P.M69832
public import P.M97727

@[expose] public section

noncomputable section
namespace w439130.w611278.w960669
open MvPolynomial w439130.V.w618655 NumberField Height Module Fintype Matrix w808686
open scoped Nat

variable {g M : ℕ}

abbrev w246527 (g M : ℕ) : Type := {e : w935068 g M // ∀ j, Even (e.1 j : ℕ) ∧ Even (e.2 j : ℕ)}

def v049955 (τ : Matrix (Fin g) (Fin g) ℂ) (e : w246527 g M) (j : Fin g) : ℂ := w970752 {j} M τ 0 e

def v259780 (τ : Matrix (Fin g) (Fin g) ℂ) (c : w935068 g M × w935068 g M)
    (P : MvPolynomial (Fin g) ℂ) : ℂ := ∑' n : (Fin g → ℤ) × (Fin g → ℤ),
  let u : Fin g → ℝ := fun j => n.1 j + ((c.1.1 j : ℕ) : ℝ) / M
  let u' : Fin g → ℝ := fun j => n.2 j + ((c.2.1 j : ℕ) : ℝ) / M
  eval (fun j => u j + Complex.I * u' j) P * w745677 τ (fun j => ((c.1.2 j : ℕ) : ℂ) / M) u *
    w745677 τ (fun j => ((c.2.2 j : ℕ) : ℂ) / M) u'

def w391372 (τ : Matrix (Fin g) (Fin g) ℂ) (q : (Fin g → w246527 g M) × Fin g) :
    MvPolynomial (Fin g) ℂ := ((Matrix.of fun i l => C (v049955 τ (q.1 i) l)).updateRow q.2 X).det

def w205698 (τ : Matrix (Fin g) (Fin g) ℂ) {s D : ℕ} (q : (Fin s → w935068 g M × w935068 g M) ×
    (Fin D → Fin s × (Fin g → w246527 g M) × Fin g)) : ℂ :=
  ∏ j, v259780 τ (q.1 j) (∏ i with (q.2 i).1 = j, w391372 τ (q.2 i).2)

def w224922 (M₀ : ℕ → ℕ → ℕ) (P : ∀ (g _ M : ℕ) (_ : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L]
    [NumberField L], (L →+* ℂ) → (w935068 g M → L) → Prop) : Prop :=
  ∀ g n, 2 ≤ g → 0 < M₀ g n ∧ ∀ M, 0 < M → M₀ g n ∣ M → ∀ τ, w137641 τ → ∀ (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (y : w935068 g M → L), w046480 i (w667951 M τ) y → P g n M τ L i y

variable (M₀ : ℕ → ℕ → ℕ) (G : ℕ → ℕ)

def w077684 : Prop := w224922 M₀ fun g n M τ _ _ _ _ _ => ∀ P : MvPolynomial (Fin g) ℂ, P ≠ 0 →
  P.totalDegree ≤ n → ∃ c : w935068 g M × w935068 g M, v259780 τ c P ≠ 0

def w858332 : Prop := w224922 M₀ fun g n M τ L _ _ i y => ∀ s D, s + D ≤ n →
  ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (i' : L' →+* ℂ) (w : _ → L'),
    i'.comp (algebraMap L L') = i ∧ w046480 i' (w205698 (M := M) (s := s) (D := D) τ) w ∧
      w274347 L w ≤ (D * (g + 1) + 2 * s + 1) * logHeight y + G (g + n + M) * finrank ℚ L

def w102377 : Prop := w224922 M₀ fun g n M τ L _ _ i y =>
  let D := fun E : Fin g → w246527 g M => w652013 M τ (Subtype.val ∘ E)
  D ≠ 0 ∧ ∀ w : _ → L, w046480 i D w →
    (g + 2 - 1 / (n + 1 : ℝ)) * logHeight y ≤ logHeight w + G (g + n + M) * finrank ℚ L

def v204334 : Prop := w224922 M₀ fun g n M τ L _ _ i y => ∀ (H : w246527 g M → Fin g → L)
  (Λ : Matrix (Fin g) (Fin g) ℂ), (∀ e, v049955 τ e = (i ∘ H e) ᵥ* Λ) → ∀ D ≤ 2 * g ^ 3,
    v939668 H D ((D - 1 / (n + 1 : ℝ)) * logHeight y - G (g + n + M) * finrank ℚ L)

def w631448 (s : ℕ) (R : w935068 g M → w246527 g M → w246527 g M → w935068 g M →
    MvPolynomial (Option (w935068 g M)) ℤ) : Prop := ∀ a e e',
  (∀ c, v992012 s (R a e e' c) ∧ (R a e e' c).IsWeightedHomogeneous (fun o => o.elim 0 fun _ => 1) 3) ∧
  ∀ τ, w137641 τ → let r := fun c => aeval (fun o : Option _ => o.elim (w794249 M) (w667951 M τ)) (R a e e' c)
    ∑ c, r c * w667951 M τ c = 0 ∧ ∀ j k, 2 ^ g * w667951 M τ a ^ 2 *
      (v049955 τ e j * v049955 τ e' k + v049955 τ e k * v049955 τ e' j) = ∑ c, r c * w970752 {j, k} M τ 0 c

def w535545 : Prop := ∀ g M, 0 < M → 2 ∣ M → ∃ R, w631448 (g := g) (M := M) (G (g + M)) R

def w209312 (T : w651927 g M) (R : w935068 g M → w246527 g M → w246527 g M →
    w935068 g M → MvPolynomial (Option (w935068 g M)) ℤ)
    (U : T.cone.A → MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) : w303889 T.cone g where
  E := w246527 g M
  D E := T.D (Subtype.val ∘ E)
  R a e e' c := aeval (fun o : Option _ => o.elim T.root fun b => X (.inl (T.w693887.symm b))) (R (T.w693887 a) e e' (T.w693887 c))
  U := U

def w738352 (P : ∀ (g M _ : ℕ) (T : w651927 g M), w303889 T.cone g → Prop) : Prop :=
  ∀ (g M s : ℕ) (T : w651927 g M) R U, w131898 g M → w284411 T s → w631448 s R →
    (∀ α, v992012 s (U α) ∧ ∃ n a : ℕ, n ∣ s ! ^ a ∧ T.cone.Δ α = n • U α) → P g M s T (w209312 T R U)

def w033111 : Prop := w738352 fun _ _ s _ 𝓗 => 𝓗.v686540 (G s)

def w273462 : Prop := w738352 fun _ _ _ _ 𝓗 => 𝓗.v602443

def w797626 : Prop := w738352 fun g M s T 𝓗 =>
  ∃ (N : ℕ) (F : w558219 T.cone.w708171 (w660187 g) g) (ι : 𝓗.E → F.w400530), T.N₀ ∣ N ∧ N ∣ (G s)! ∧
    F.w757149 ∣ (G s)! ∧ F.rank ≤ G s ∧ F.w341637 ≤ G s ∧ card F.w069212 ≤ s ∧
    (∀ a, ∃ c, F.coord a = w907575 M c) ∧ Nonempty (T.w505523 N F) ∧
    w339436 F ι (𝓗.w223371 rfl (Ideal.Quotient.mk T.cone.I))

def w856274 : Prop := w738352 fun _ _ s _ 𝓗 => ∃ b ≤ G s, 𝓗.w636955 b (G s)

def w997316 : Prop := ∀ (g M : ℕ) (T : w651927 g M) (τ : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), w137641 τ → κ ≠ 0 →
  (∃ E, w652013 M τ E ≠ 0) → ∃ x : T.cone.θ ⊕ T.cone.η → ℂ, (∀ P ∈ T.cone.I, aeval x P = 0) ∧
    (∀ a, x (.inl a) = κ * w667951 M τ (T.w693887 a)) ∧ aeval x T.root = w794249 M ∧
    (∀ f, aeval x (T.cone.W f) = T.c * κ ^ w277345 g * w593078 M τ (T.w322887 f)) ∧
    (∀ E, aeval x (T.D E) = T.c * κ ^ (g + 2) * w652013 M τ E) ∧ (∃ α, aeval x (T.cone.Δ α) ≠ 0) ∧
    ∀ v, w303889.v864413 T.cone x v → ∃ (μ : ℂ) (B : Matrix (Fin g) (Fin g) ℂ), B.IsSymm ∧
      ∀ a, v (.inl a) = μ * x (.inl a) + ∑ j, ∑ k, B j k * w970752 {j, k} M τ 0 (T.w693887 a)

def w798252 : Prop := w738352 fun g M s T 𝓗 => ∀ N, M₀ g N ∣ M → ∀ τ, w137641 τ → ∀ (L : Type) [Field L]
  [NumberField L] (i : L →+* ℂ) (y : w935068 g M → L) a₀, w046480 i (w667951 M τ) y →
  y (T.w693887 a₀) = 1 → ∃ (L' : Type) (_ : Field L') (_ : NumberField L') (_ : Algebra L L') (x : _ → L') (E₀ : _),
    𝓗.w767388 N (G (s + N + finrank ℚ L)) (y ∘ T.w693887) x a₀ E₀

def w267325 (M₁ : ℕ → ℕ) : Prop := ∀ g, 2 ≤ g → 0 < M₁ g ∧ ∀ M, 0 < M → M₁ g ∣ M →
  w131898 g M ∧ ∀ s₀, ∃ s, s₀ ≤ s ∧ s ≤ G (g + M + s₀) ∧ ∃ T : w651927 g M, w284411 T s

def w368497 (g n : ℕ) : ℕ := 100 * (g + 1) ^ 8 * (n + 1)

def v429426 : Prop := w077684 M₀ ∧ ∀ G G', v383889 1 G G' → w858332 M₀ G' ∧ w102377 M₀ G'
def w571622 : Prop := ∀ M₁ G G', Lift G G' → w077684 M₁ → w858332 M₁ G → w102377 M₁ G →
  v204334 (fun g n => M₁ g (w368497 g n)) G'
def w561101 : Prop := ∀ G G', Lift G G' → w535545 G'
def w100955 : Prop := ∀ G G', Lift G G' → w033111 G'
def w125629 : Prop := ∀ G G', Lift G G' → w247482 G → w140969 G → w797626 G'
def w533257 : Prop := w308576 → w664278 → w881748 →
  ∀ G G', Lift G G' → w247482 G → w797626 G → w856274 G'
def w331952 : Prop := w997316 → ∀ M₁ M₂ M₃ G G', Lift G G' →
  (w770433 M₁ fun g n M d => G (g + n + M) * d) → w102377 M₂ G → v204334 M₃ G →
    w798252 (fun g n => M₁ g n * M₂ g n * M₃ g n) G'
def w082774 : Prop := w074458 → w273462 → ∀ M₁ M₂ G G', Lift G G' → (∀ g n, 2 ≤ g → 0 < M₂ g n) →
  w267325 G M₁ → w535545 G → w033111 G → w856274 G → w798252 M₂ G → w945044 G →
    w071044 (fun g n => M₁ (max g 2) * M₂ (max g 2) (w194281 (max g 2) n)) fun g n M d => G' (g + n + M + d)

end w439130.w611278.w960669
