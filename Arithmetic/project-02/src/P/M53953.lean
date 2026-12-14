import P.M78682

noncomputable section

namespace w439130.v917244

open w351061 NumberField Height MvPolynomial Module Matrix w439130.V w439130.V.w618655 w439130.V.w618655.Field w439130.V.w564828
open w439130.V.w564828.v879065 w439130.V.w214750
open Fintype (card)

def v724479 (X : w289150) : Fin (X.m + X.s) → X.K := X.y ∘ finSumFinEquiv.symm

structure w571033 (X : w289150) where
  w107538 : Basis (Fin (X.m + X.s)) X.K (Derivation ℚ X.K X.K)
  basis : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) (v724479 X)
  fg : (⊤ : IntermediateField (⊥ : IntermediateField ℚ X.K) X.K).FG
  w363722 : (⊤ : IntermediateField ℚ X.K).FG
  dual : ∀ i j, w107538 i (v724479 X j) = if i = j then 1 else 0
  vertical : ∀ a, w107538 (Fin.natAdd X.m a) = X.D a

abbrev w571033.w667821 {X : w289150} (A : w571033 X) : w289150 where
  K := X.K
  κ := ⊥
  w775708 := IntermediateField.fg_bot
  fg := A.fg
  s := X.m + X.s
  T := v724479 X
  basis := A.basis
  D := A.w107538
  vertical i x hx := by
    obtain ⟨q, rfl⟩ := IntermediateField.mem_bot.1 hx
    exact (A.w107538 i).map_algebraMap q
  dual := A.dual
  γ := Empty
  ι := X.γ ⊕ X.ι
  c := Empty.elim
  w := Sum.elim X.c X.w
  m := 0
  j := Fin.elim0
  z := X.z
  isLocal := X.isLocal
  mem := ⟨fun k => k.elim, Sum.rec X.mem.1 X.mem.2.1, fun i => by
    unfold v724479
    rcases h : finSumFinEquiv.symm i with k | a
    · simpa [h, w289150.y] using X.mem.1 (X.j k)
    · simpa [h, w289150.y] using X.mem.2.2 a⟩

def w885330 : Prop := ∀ (X : w289150) (g : ℕ), X.v074912 g → ∃ A : w571033 X, A.w667821.v074912 (2 * g) ∧
  IsTranscendenceBasis ℚ X.y ∧ ∀ (R : Type) [CommRing R] (φ : X.K → R) (e : ℕ),
    (w536890 e (φ ∘ A.w667821.y) ↔ w536890 e (φ ∘ X.y)) ∧
      ∀ f, w854558 e (φ ∘ A.w667821.y) f ↔ w854558 e (φ ∘ X.y) f

def v516805 : Prop := ∀ (F : Type) [Field F] (m s : ℕ) (k : Fin m) (d : Fin m → F)
  (M : Matrix (Fin (m + s)) (Fin (m + s)) F) (c : Fin s → F),
  (∀ i ≠ k, ∀ r, M r (Fin.castAdd s i) = if r = Fin.castAdd s i then d i else 0) →
  (∀ b, M (Fin.castAdd s k) (Fin.natAdd m b) + ∑ a, c a * M (Fin.natAdd m a) (Fin.natAdd m b) = 0) →
    M.det = (∏ i ∈ Finset.univ.erase k, d i) * (M.submatrix (Fin.natAdd m) (Fin.natAdd m)).det *
      (M (Fin.castAdd s k) (Fin.castAdd s k) + ∑ a, c a * M (Fin.natAdd m a) (Fin.castAdd s k))

def v075287 : Prop := ∀ (Φ κ τ : Type) [Fintype Φ] [Fintype κ] [Fintype τ] (E : Finset Nat.Primes) (Λ : ℝ)
  (f : Φ → ℚ) (m : Φ → τ → ℚ) (h : Φ → κ → ℚ), w545283 E Λ f m →
  (∀ k w, ∃ c : τ → ℚ, ∀ φ, w440787 w (h φ k + ∑ a, c a * m φ a) ≤ bound Λ w) →
    ∃ c : κ → τ → ℚ, w545283 E (Λ + card τ) f fun φ => Sum.elim (fun k => h φ k + ∑ a, c k a * m φ a) (m φ)

def v576873 : Prop := ∀ (F ι Φ τ : Type) [Field F] [NumberField F] [Fintype ι] [Fintype Φ] [Fintype τ] (N : ℕ)
  (E : Finset Nat.Primes) (Λ : ℝ) (x : ι → F) (ℓ : ι → τ → F) (f : Φ → ℚ) (m : Φ → τ → ℚ) (e : Matrix τ τ ℚ), 0 < N →
  (∀ l, x l ≠ 0) → (∀ φ, f φ ≠ 0) → (∀ q : Nat.Primes, (q : ℕ) ∣ N → q ∈ E) → (w545283 E Λ f fun φ => e *ᵥ m φ) →
  (∀ l, w011663 N (x l) (ℓ l) (fun φ => (f φ : F)) fun φ a => (m φ a : F)) →
    v721114 (Λ + 2 * N + card Φ) x fun a l => N * ∑ b, (e a b : F) * (x l * ℓ l b)

def w970938 : Prop := ∀ (F : Type) [Field F] [NumberField F] (w : FinitePlace F),
  ∃ π : F, w π = (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ)⁻¹

variable (G : ℕ → ℕ)

def w831621 : Prop := ∀ (X : w289150) (A : w571033 X) (Φ : Finset X.K) (g : ℕ) (J : ℝ), X.w131981 g (G g) J →
  X.w302273 g Φ → ∀ k : Fin X.m, ∃ t : ℚ, t ≠ 0 ∧ ∀ w, ∃ c : Fin X.s → ℚ, ∀ f ∈ Φ,
    w440787 w (t * X.row A.w107538 f (Fin.castAdd X.s k) + ∑ a, c a * X.row X.D f a) ≤ bound (J / (g + 1)) w

def w933486 : Prop := ∀ (X : w289150) (A : w571033 X) (E : Finset Nat.Primes) (Φ : Finset X.K) (g : ℕ) (J : ℝ),
  X.w262278 G g J → w133511 g X.y Φ → (∀ f ∈ Φ, f ≠ 0) → ∃ e : Matrix (Fin (X.m + X.s)) (Fin (X.m + X.s)) ℚ, e.det ≠ 0 ∧
    w545283 E (v296260 E + J / (g + 1)) (fun f : Φ => X.z.val f) fun f : Φ => e *ᵥ X.row A.w107538 f

def w251550 : Prop := ∀ (E : w198150) [DecidableEq E.τ] (g : ℕ) (ι F : Type) [Fintype ι] [Field F] (x : ι → E.K)
  (D : E.τ → Derivation ℚ E.K E.K) (z : v294081 E.K F), IsTranscendenceBasis ℚ E.y →
  (∀ i j, D i (E.y j) = if i = j then 1 else 0) → E.w889322 g x → w845992 (G g) E.y z →
    (∀ a l, z.val (D a (x l) / x l) = z.val (D a (x l)) / z.val (x l)) ∧
    (∀ a, w718181 g (z.val ∘ x) fun l => z.val (D a (x l))) ∧
      v862333 g (G g) (z.val ∘ x) fun a l => z.val (D a (x l))

def w003485 : Prop := ∀ (X : w289150) (g : ℕ) (J : ℝ) (ι F : Type) [Fintype ι] [Field F] [NumberField F] (x : ι → F)
  (α : ι → Fin (finrank ℚ F + 1) → X.ι), X.w262278 G g J → card ι ≤ g → finrank ℚ F ≤ g → (∀ l, x l ≠ 0) →
  (∀ l k, X.z.val (X.w (α l k)) = (minpoly ℚ (x l)).coeff k) → v664142 g (G g) (J / (g + 1)) x

def w959296 : Prop := ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (x : F),
  (finrank ℚ F ≤ g → ht x ≤ g → w536890 (G g) fun _ : Fin 1 => x) ∧
    ((w536890 g fun _ : Fin 1 => x) → ht x ≤ G g)

def w043280 : Prop := ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (a : F), finrank ℚ F ≤ g → a ≠ 0 → a ≠ 1 →
  logHeight₁ a ≤ (∑ᶠ (w : FinitePlace F) (_ : w a ≠ 1 ∨ w (1 - a) ≠ 1), w874488.w370835 w) + Real.log |(discr F : ℝ)| +
    logHeight₁ a / (g + 1) + G g

def w793520 : Prop := w866641 → w850248.w469660 → v786994.w306177 → w885330
def w643252 : Prop := w735649 → v576873
def w430960 : Prop := v516805 → w564828.v131027.w110534 → ∀ G G', Lift G G' → v074912.v602443 G → w189488 G →
  w364625 G → w831621 G'
def w376107 : Prop := w625587 → w214750.v131027.w406620 → v075287 → ∀ G G', Lift G G' →
  w189488 G → w831621 G → w214750.v879065.w830295 G → w933486 G'
def w654164 : Prop := w850248.w248227 → w850248.w469660 → ∀ G G', Lift G G' → v074912.v602443 G →
  v074912.w199437 G → w251550 G'
def w518291 : Prop := w625587 → w885330 → v576873 → ∀ G G', Lift G G' → v074912.v602443 G → w189488 G →
  w214750.v879065.w828372 G → v518328.w276188 G → w933486 G → w251550 G → w003485 G'
def w970858 : Prop := w214750.v879065.w082413 → ∀ G G', Lift G G' → w805659.w210951 G → w959296 G'
def w186184 : Prop := v126221.w120421 → w214750.v879065.w082413 → ∀ G H G', w767388 G → (∀ b, G b ≤ H b) →
  Lift H G' → v258121 G H → w003485 G → w959296 H → w695513 G'
def w656419 : Prop := w735649 → ∀ G G', Lift G G' → w959296 G → w695513 G → w428179 G'
def w825287 : Prop := w735649 → ∀ G G', Lift G G' → w332159 G → w428179 G → w600821 G'
def w764208 : Prop := w735649 → w970938 → ∀ G, w695513 G → w158652 G
def w525753 : Prop := ∀ G G', Lift G G' → w428179 G → w043280 G'

structure w836271 : Prop where
  absolute : w793520
  w847524 : v516805
  w840029 : v075287
  w305149 : w643252
  w495891 : w970938
  lifts : w430960
  pole : w376107
  w978851 : w654164
  deep : w518291
  low : w970858
  w072832 : w186184
  tautological : w656419
  w810306 : w825287
  tensor : w764208

theorem w850483 {G : ℕ → ℕ} (s : w836271) (k : w997902) (l : w170867) (g : w198663) (h₀ : w767388 G)
    (w564485 : w855058 G w914624) : w855058 (w126701^[4] G) fun H =>
      w695513 H ∧ w428179 H ∧ w600821 H ∧ w158652 H := by
  have t : w855058 G^[99 ^ 0] w914624 := w564485
  have h₁ := h₀.w126701
  have h₃ := h₁.w126701.w126701
  have li := h₀.w858901 0 fun _ h => s.lifts s.w847524 k.w683356 _ _ h (t.at h₀ 0).w961102.1.1 (t.at h₀ 0).w961102.2.1
    (t.at h₀ 0).w961102.1.2.2.2.2.2.1
  have ta := h₀.w858901 0 fun _ h => s.w978851 k.w543663 k.ext _ _ h (t.at h₀ 0).w961102.1.1 (t.at h₀ 0).w961102.1.2.1
  have lo := h₀.w858901 0 fun _ h => s.low g.minpoly _ _ h (t.at h₀ 0).weak.w616154
  have w613781 := h₀.w858901 1 fun _ h => s.pole l.mono l.level s.w840029 _ _ h (t.at h₀ 1).w961102.2.1 (li.at h₀ 1)
    (t.at h₀ 1).pole
  have de := h₀.w858901 2 fun _ h => s.deep l.mono (s.absolute k.dual k.ext k.expansion) (s.w305149 k.above) _ _ h
    (t.at h₀ 2).w961102.1.1 (t.at h₀ 2).w961102.2.1 (t.at h₀ 2).w961102.2.2.2.2.2.2.2.2.2.2.2.2.1
    (t.at h₀ 2).w961102.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (w613781.at h₀ 2) (ta.at h₀ 2)
  replace lo := ((lo.next h₀).next h₁).next h₁.w126701
  have t₃ := ((t.next h₀).next h₁).next h₁.w126701
  have d := h₃.w858901 0 fun _ h => s.w072832 g.base g.minpoly _ _ _ h₁
    (fun b => (h₁.w464388 b).trans (h₁.w126701.w464388 b)) h (((t.next h₀).at h₁ 0).adjoin h₁ _ fun _ => le_rfl)
    ((de.next h₀).at h₁ 0) (lo.at h₃ 0)
  have u := h₃.w858901 1 fun _ h => s.tautological k.above _ _ h (lo.at h₃ 1) (d.at h₃ 1)
  have c := h₃.w858901 2 fun _ h => s.w810306 k.above _ _ h (t₃.at h₃ 2).w961102.1.2.2.1 (u.at h₃ 2)
  exact fun H le => ⟨(d.next h₃) H le, (u.next h₃) H le, (c.next h₃) H le,
    s.tensor k.above s.w495891 _ ((d.next h₃) H le)⟩

theorem w034730 (s : w836271) (k : w997902) (l : w170867) (g : w198663) (j : w011933) (e : w313652) :
    w451509 :=
  have c : ∀ G : ℕ → ℕ, Computable G → Computable (w126701^[4] G) := fun _ h => j _ (j _ (j _ (j _ h)))
  ⟨c _ e.2.1, w850483 s k l g e.1 e.2.2 const fun _ => Nat.le_refl _⟩

end w439130.v917244
