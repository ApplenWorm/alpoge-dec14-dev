import P.M58254

noncomputable section
namespace w439130.v240138
open w563048.V IsLocalRing Polynomial IntermediateField Module TensorProduct
open scoped Classical Polynomial.Bivariate

def w373576 (P : ∀ (K L : Type) [Field K] [Field L] [Algebra K L], Prop) : Prop :=
  ∀ (K L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L], P K L

def w253974 (P : ∀ {K : Type} (L : Type) [Field K] [Field L] [Algebra K L], ValuationSubring K → Prop) : Prop :=
  w373576 fun K L _ _ _ => ∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → P L W

def w912152 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L], ValuationSubring K → L → Prop) : Prop :=
  w253974 fun {K} L _ _ _ W => ∀ f : L, Transcendental K f → P W f

def w982209 (P : ∀ {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L} {m : ℕ}
    {Q : Fin m → v921748 K L}, w984841 W f Q → Prop) : Prop :=
  w253974 fun {K} L _ _ _ W => ∀ (f : L) (m : ℕ) (Q : Fin m → v921748 K L) (ν : w984841 W f Q), P ν

def v776857 : Prop := w253974 fun {K} L _ _ _ W => IsAlgClosed (ResidueField W) ∧ CharZero (ResidueField W) ∧
  (∀ V : v005280 L W, w523590 (ResidueField W) V.v760515 ∧ (∀ x, ∃ a : K, V.V.valuation x = V.V.valuation (algebraMap K L a)) ∧
    (∀ x, w492574 K V.V x ↔ Transcendental (ResidueField W) (V.v040221 x)) ∧ ∀ x, w492574 K V.V x → Transcendental K x ∧
      ∀ p : K[X], aeval x p ∈ V.V ↔ ∀ n, p.coeff n ∈ W) ∧
  (∀ b : v782116 L W, w652623 W b.ring ∧ ∀ x, ¬ w492574 K b.ring x ∧ (x ∈ b.ring ↔ x ∈ b.1.V ∧ b.2.1 (b.1.v040221 x) ≤ 1) ∧
    (b.ring.valuation x < 1 ↔ x ∈ b.1.V ∧ b.2.1 (b.1.v040221 x) < 1)) ∧
  ∀ Q : v921748 K L, w652623 W (w404988 W Q) ∧ ∀ x, ¬ w492574 K (w404988 W Q) x ∧ (x ∈ w404988 W Q ↔ Q.1 x ≤ 1 ∧ Q.ev x ∈ W) ∧
    ((w404988 W Q).valuation x < 1 ↔ Q.1 x ≤ 1 ∧ W.valuation (Q.ev x) < 1)

def v251379 : Prop := w912152 fun {K L} _ _ _ W f => (w037300 W f).Finite ∧ (w037300 W f).Nonempty ∧ w037300 W f⁻¹ = w037300 W f ∧
  (∀ x, x ∈ w163803 (⊤ : Subring K) f ↔ ∀ Q : v921748 K L, Q.1 f ≤ 1 → Q.1 x ≤ 1) ∧
  (∀ x, x ∈ w163803 W.toSubring f ↔ x ∈ w163803 (⊤ : Subring K) f ∧ ∀ V ∈ w037300 W f, x ∈ V.V) ∧
  (∀ x ∈ w163803 W.toSubring f, ∃ p, w388255 f x p ∧ ∀ n, p.coeff n ∈ W) ∧
  (∀ x, (∀ V ∈ w037300 W f, x ∈ V.V) → ∃ p : K[X], (∀ V ∈ w037300 W f, V.V.valuation (aeval f p) = 1) ∧
    aeval f p * x ∈ w163803 W.toSubring f) ∧
  (∀ V ∈ w037300 W f, ∀ x ∈ V.V, ∃ s ∈ w163803 W.toSubring f, V.V.valuation s = 1 ∧ s * x ∈ w163803 W.toSubring f) ∧
  ∀ y : ∀ V : v005280 L W, V.v760515, ∃ x, ∀ V ∈ w037300 W f, x ∈ V.V ∧ V.v040221 x = y V

def Frame : Prop := w912152 fun {K L} _ _ _ W f =>
  ∑ᶠ V ∈ w037300 W f, finrank (ResidueField W)⟮V.v040221 f⟯ V.v760515 = finrank K⟮f⟯ L ∧
  (∀ y ∈ w163803 W.toSubring f, (∀ β ∈ w163803 W.toSubring f, ∀ p n, w388255 f (y * β) p → W.valuation (p.coeff n) < 1) →
    ∀ V ∈ w037300 W f, V.V.valuation y < 1) ∧
  ∃ (β : Basis (Fin (finrank K⟮f⟯ L)) K⟮f⟯ L) (p : Matrix _ _ K[X]) (i : ℕ), (∀ a, β a ∈ w163803 W.toSubring f) ∧
    (∀ a a', w388255 f (β a * β a') (p a a')) ∧ w883243 W.toSubring (p.det.coeff i) ∧
      ∀ x, (∀ V ∈ w037300 W f, x ∈ V.V) → ∀ a, ∀ V ∈ w037300 W f, (β.repr x a : L) ∈ V.V

def v973028 : Prop := w912152 fun {K L} _ _ _ W f => ∀ E : Submodule K L, FiniteDimensional K E →
  ∃ e : Fin (finrank K E) → L, LinearIndependent K e ∧ Submodule.span K (Set.range e) = E ∧
    LinearIndependent (ResidueField W) (fun i (V : w037300 W f) => V.1.v040221 (e i)) ∧
      ∀ x, w130144 W.toSubring e x ↔ x ∈ E ∧ ∀ V ∈ w037300 W f, x ∈ V.V

def w723644 : Prop := w253974 fun {K} L _ _ _ W => ∀ d : Derivation K L L, d ≠ 0 → ∀ (V : v005280 L W) x, w492574 K V.V x →
  d x ≠ 0 ∧ (∀ v, d v / v / d x ∈ V.V) ∧ ∃ δ : Derivation (ResidueField W) V.v760515 V.v760515, δ (V.v040221 x) = 1 ∧
    ∀ y ∈ V.V, d y / d x ∈ V.V ∧ V.v040221 (d y / d x) = δ (V.v040221 y)

def w002725 : Prop := w912152 fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, w652623 W U →
  (∀ φ ∈ ({f, f⁻¹} : Set L), φ ∈ U → ∀ x, x ∈ v807956 W f U ↔ ∃ s ∈ w163803 W.toSubring φ, U.valuation s = 1 ∧
    s * x ∈ w163803 W.toSubring φ) ∧ v807956 W f⁻¹ U = v807956 W f U ∧ v807956 W f U ≤ U.toSubring ∧
  (∀ x ∈ v807956 W f U, U.valuation x = 1 → x⁻¹ ∈ v807956 W f U) ∧ (∀ x, IsIntegral (v807956 W f U) x → x ∈ v807956 W f U) ∧
  (w492574 K U f → v807956 W f U = U.toSubring) ∧
  (¬ w492574 K U f → ∀ x ∈ v807956 W f U, ∃ a ∈ W, U.valuation (x - algebraMap K L a) < 1) ∧
  (∀ U', w652623 W U' → (v807956 W f U = v807956 W f U' ↔ ∀ x ∈ v807956 W f U, x ∈ U' ∧ (U.valuation x < 1 → U'.valuation x < 1))) ∧
  ∀ f', Transcendental K f' → f' ∈ v807956 W f U ∨ f'⁻¹ ∈ v807956 W f U → v807956 W f' U ≤ v807956 W f U ∧
    ∀ U', w652623 W U' → v807956 W f U = v807956 W f U' → v807956 W f' U = v807956 W f' U'

def w666384 : Prop := w912152 fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, w652623 W U → ¬ w492574 K U f →
  (∃ b : v782116 L W, b.1 ∈ w037300 W f ∧ b.v807956 f = v807956 W f U) ∧ (∃ Q, v807956 W f (w404988 W Q) = v807956 W f U) ∧
  (∀ V ∈ w037300 W f, v807956 W f U ≤ V.V.toSubring → ∃ P, v782116.v807956 ⟨V, P⟩ f = v807956 W f U) ∧
    ∀ Q : v921748 K L, (∀ x ∈ v807956 W f U, Q.1 x ≤ 1) → v807956 W f (w404988 W Q) = v807956 W f U

def w121913 : Prop := w912152 fun {K L} _ _ _ W f => ∀ U : ValuationSubring L, w652623 W U → ¬ w492574 K U f → ∀ x,
  (∀ b : v782116 L W, b.1 ∈ w037300 W f → b.v807956 f = v807956 W f U → x ∈ b.1.V) →
  (∀ Q : v921748 K L, v807956 W f (w404988 W Q) = v807956 W f U → Q.1 x ≤ 1) → x ∈ v807956 W f U

def v381901 : Prop := w912152 fun {_ L} _ _ _ W f => ∀ S ⊆ w037300 W f, S.Nonempty →
  (∀ b b' : v782116 L W, b.1 ∈ S → b'.1 ∈ w037300 W f → b.v807956 f = b'.v807956 f → b'.1 ∈ S) → S = w037300 W f

def w090445 : Prop := w373576 fun K L _ _ _ => (∀ D : w385141 K L, 2 * (w236986 K L : ℤ) - 1 ≤ D.degree →
  (v750528 D : ℤ) + w236986 K L = D.degree + 1) ∧ ∀ D E : w385141 K L, E ≤ D → 2 * (w236986 K L : ℤ) - 1 ≤ E.degree →
    ∀ α ∈ w691908 D, ∃ x ∈ w169090 D, (α - fun _ => x) ∈ w691908 E

def v768034 : Prop := w912152 fun {K _} _ _ _ W f => (∀ (c : w590459 W f), (∀ U, w652623 W U → ¬ w492574 K U f →
    c.t (v807956 W f U) ≠ 0) ∧ ∀ x ∈ w169090 c.D, (∀ V ∈ w037300 W f, x ∈ V.V) →
  (∀ U, w652623 W U → ¬ w492574 K U f → x / c.t (v807956 W f U) ∈ v807956 W f U) ∧ c.w650763 fun V => V.v040221 x) ∧
  (∃ c : w590459 W f, (∀ O, c.t O = if f ∈ O then 1 else f) ∧ c.D = (w269440 K f)⁻ ∧
    ∀ V ∈ w037300 W f, c.E V = (w269440 (ResidueField W) (V.v040221 f))⁻) ∧
  ∀ (c c' : w590459 W f) (n : ℤ), ∃ c'' : w590459 W f, (∀ O, c''.t O = c.t O * c'.t O ^ n) ∧ c''.D = c.D + n • c'.D ∧
    ∀ V, c''.E V = c.E V + n • c'.E V

def w881224 : Prop := w912152 fun {K L} _ _ _ W f => ∀ (c : w590459 W f) (N : Finset (v782116 L W)),
  (∀ b ∈ N, b.1 ∈ w037300 W f) → c.D.degree + ∑ᶠ V ∈ w037300 W f, (V.g - 1) + N.card ≤
    ∑ᶠ V ∈ w037300 W f, (c.E V).degree + ((w236986 K L : ℤ) - 1) + (N.image fun b => b.v807956 f).card

def v307400 : Prop := w982209 fun {K L} _ _ _ {W f _ Q} ν => 2 * (w236986 K L : ℤ) - 2 = ∑ᶠ V ∈ w037300 W f, (2 * V.g - 2) +
  ν.N.card ∧ (∀ b b' : v782116 L W, b.1 ∈ w037300 W f → b'.1 ∈ w037300 W f → b.v807956 f = b'.v807956 f → b ≠ b' → b ∈ ν.N ∧
    ∀ b'' : v782116 L W, b''.1 ∈ w037300 W f → b.v807956 f = b''.v807956 f → b'' = b ∨ b'' = b') ∧
  (∀ c : w590459 W f, c.D.degree = ∑ᶠ V ∈ w037300 W f, (c.E V).degree) ∧
  ∃ ν' : w984841 W f⁻¹ Q, ν'.N = ν.N ∧ ν'.w538610 = ν.w538610

def Lift : Prop := w982209 fun {_ L} _ _ _ {W f _ _} ν => ∀ (c : w590459 W f) (S : Set (v005280 L W)),
  (∀ V ∈ S, V.g = 0 ∧ c.E V = 0) → (∀ b ∈ ν.N, ∀ b' ∈ ν.N, b.1 ∈ S → b'.1 ∈ S → b.v807956 f = b'.v807956 f → b = b') →
  (∀ V ∈ w037300 W f, V ∉ S → 2 * V.g - 1 + ν.v259673 V ≤ (c.E V).degree) →
    ∀ y, c.w650763 y → ∃ x ∈ w169090 c.D, ∀ V ∈ w037300 W f, x ∈ V.V ∧ V.v040221 x = y V

def v219161 : Prop := w912152 fun {_ L} _ _ _ W f => ∃ s : Finset L, ↑s ⊆ (w163803 W.toSubring f : Set L) ∧
  ∀ x ∈ w163803 W.toSubring f, x ∈ Submodule.span (gen W.toSubring {f}) (s : Set L)

def w446596 : Prop := w982209 fun {K L} _ _ _ {W f _ _} ν => (∀ y : ∀ V : v005280 L W, V.v760515,
  (∀ b : v782116 L W, b.1 ∈ w037300 W f → f ∈ b.ring → b.2.1 (y b.1) ≤ 1) → (∀ b ∈ ν.N, ∀ b' ∈ ν.N, f ∈ b.ring →
    b.v807956 f = b'.v807956 f → b.2.ev (y b.1) = b'.2.ev (y b'.1)) →
      ∃ x ∈ w163803 W.toSubring f, ∀ V ∈ w037300 W f, V.v040221 x = y V) ∧
  ∀ b : v782116 L W, b.1 ∈ w037300 W f → b ∉ ν.N → ∀ Q : v921748 K L, v807956 W f (w404988 W Q) = b.v807956 f →
    (∃ c : w590459 W f, c.D = v749107 Q ∧ c.E b.1 = v749107 b.2 ∧ ∀ V ≠ b.1, c.E V = 0) ∧
    ∀ u ∈ b.v807956 f, b.2.v121985 (b.1.v040221 u) = 1 → Q.1 u < 1 → Q.v121985 u = 1 ∧
      ∀ Q' : v921748 K L, v807956 W f (w404988 W Q') = b.v807956 f → Q'.1 u < 1 → Q' = Q

def v850939 : Prop := w253974 fun {K} L _ _ _ W => ∀ s : Finset L, s.Nonempty → (∀ x ∈ s, Transcendental K x) →
  ∃ f, Transcendental K f ∧ w037300 W f = ⋃ x ∈ s, w037300 W x ∧ ∀ U, w652623 W U → ∀ x ∈ s, x ∈ v807956 W f U ∨ x⁻¹ ∈ v807956 W f U

def w970130 : Prop := w373576 fun K L _ _ _ => ∀ x : L, Transcendental K x → ∃ T₀ : Finset K, ∀ (T : Finset K)
  (A : Finset (v921748 K L)), (∀ P, P ∈ A ↔ 1 < P.1 x ∨ P.ev x ∈ T) →
    (finrank K⟮x⟯ L : ℤ) * (T.card - 1) ≤ 2 * (w236986 K L : ℤ) - 2 + A.card ∧
      (T₀ ⊆ T → (finrank K⟮x⟯ L : ℤ) * (T.card - 1) = 2 * (w236986 K L : ℤ) - 2 + A.card)

def w561494 : Prop := w253974 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → v921748 K L), Function.Injective Q →
  ∃ f, Nonempty (w984841 W f Q)

def v791290 : Prop := w982209 fun {K L} _ _ _ {W f m Q} ν => 2 < 2 * w236986 K L + m → ¬ ν.v776336 →
  ∃ f', Nonempty (w984841 W f' Q) ∧ (w037300 W f').ncard < (w037300 W f).ncard

def w544233 : Prop := w982209 fun {_ L} _ _ _ {W f _ Q} ν => ∀ c : w590459 W f,
  (∀ V ∈ w037300 W f, 2 * V.g + 2 * ν.w156835 V + 2 ≤ (c.E V).degree) → ∃ (η f' : L) (ν' : w984841 W f' Q),
    w269440 _ η + c.D = (w269440 _ f')⁻ ∧ w037300 W f' = w037300 W f ∧ ν'.N = ν.N ∧ ν'.w538610 = ν.w538610 ∧ ν'.w021741 ∧
      ∀ V ∈ w037300 W f, V.V.valuation η = 1 ∧ (w269440 (ResidueField W) (V.v040221 f'))⁻.degree = (c.E V).degree

def w289150.w115927 {K L : Type} [Field K] [Field L] [Algebra K L] {m : ℕ} (c : w289150 K L m) (W : ValuationSubring K)
    (U : ValuationSubring L) : Prop := c.z ∈ w163803 W.toSubring c.φ ∧ w163803 W.toSubring c.φ ≤ c.ring W.toSubring ∧
  c.ring W.toSubring ≤ U.toSubring

def w209440 : Prop := w982209 fun {K L} _ _ _ {W f m _} ν => ∀ b : v782116 L W, b.1 ∈ w037300 W f → f ∈ b.ring →
  (∀ b' ∈ ν.N, b'.v807956 f = b.v807956 f → ∃ a ∈ W, b'.2.v121985 (b'.1.v040221 (f - algebraMap K L a)) = 1) →
  ∃ c : w289150 K L m, c.φ = f ∧ c.w115927 W b.ring ∧ c.G.Monic ∧ c.G.natDegree = finrank K⟮f⟯ L ∧ c.val c.G = 0 ∧
    K⟮f, c.z⟯ = ⊤ ∧ (∀ i j, (c.G.coeff i).coeff j ∈ W ∧ (c.h.coeff i).coeff j ∈ W) ∧ c.val c.h ≠ 0

def w153433 {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring K) (d : Derivation K L L) (k : ℕ)
    (D : w385141 K L) (φ η : L) : Prop := (∀ V ∈ w037300 W φ, V.V.valuation (η / d φ ^ k) = 1) ∧
  ∀ P : v921748 K L, P.1 φ ≤ 1 → P.v121985 η = -(k • D) P

def w874488 : Prop := w982209 fun {K L} _ _ _ {W f m Q} ν => ν.w021741 → ∀ (d : Derivation K L L) C, d ≠ 0 → w714403 d C →
  (∃ ν' : w984841 W f⁻¹ Q, ν'.N = ν.N ∧ ν'.w538610 = ν.w538610 ∧ ν'.w021741) ∧ (∃ c : w590459 W f,
    c.D = C + ∑ j, v749107 (Q j) + w269440 K (d f) ∧ ∀ V ∈ w037300 W f, (c.E V).degree = 2 * V.g - 2 + ν.w156835 V) ∧
  ∀ k η, w153433 W d k (C + ∑ j, v749107 (Q j)) f η → ∀ U, w652623 W U → ¬ w492574 K U f → f ∈ U → ∃ c : w289150 K L m,
    c.φ = f ∧ c.w115927 W U ∧ c.w767388 W.toSubring Q ∧ w883243 (c.ring W.toSubring) (η / c.v222264 Q d ^ k)

def w518530 : Prop := w982209 fun {K L} _ _ _ {W f m Q} ν => ν.w021741 → ∀ (d : Derivation K L L) C, d ≠ 0 → w714403 d C →
  ∀ k η, w153433 W d k (C + ∑ j, v749107 (Q j)) f η → ∃ (c : w289150 K L m) (p : K[X]), c.φ = f ∧ p.Monic ∧
    c.h = Polynomial.C p ∧ c.w115927 W ⊤ ∧ c.w767388 W.toSubring Q ∧ w883243 (c.ring W.toSubring) (η / c.v222264 Q d ^ k)

def w363542 : Prop := w982209 fun {K _} _ _ _ {W f _ _} ν =>
  (∀ V ∈ w037300 W f, 2 * V.g - 1 + ν.v259673 V ≤ (w269440 (ResidueField W) (V.v040221 f))⁻.degree) →
    w163803 W.toSubring f ≤ gen W.toSubring {x | x ∈ w169090 (2 • (w269440 K f)⁻) ∧ ∀ V ∈ w037300 W f, x ∈ V.V}

def w097616 : Prop := w253974 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → v921748 K L) (d : Derivation K L L),
  Function.Injective Q → 2 < 2 * w236986 K L + m → d ≠ 0 → ∃ Δ : w194980 K L m, Δ.w767388 W.toSubring Q d 16

def w819056 : Prop := w373576 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → v921748 K L) (R : Subring K) (c : w289150 K L m),
  c.w767388 R Q → (∀ p, c.val p = 0 ↔ c.G ∣ p) ∧ c.val (derivative c.G) ≠ 0 ∧
    (∀ y, y ∈ gen R {c.φ, c.z} ↔ ∃ p : K[X][Y], p.degree < c.G.degree ∧ (∀ i j, (p.coeff i).coeff j ∈ R) ∧ c.val p = y) ∧
    (∀ y, y ∈ c.ring R ↔ ∃ n : ℕ, c.val c.h ^ n * y ∈ gen R {c.φ, c.z}) ∧ ∀ R', R ≤ R' →
      ∀ [Algebra R R'], (∀ a : R, (algebraMap R R' a : K) = a) → ∃ e : R' ⊗[R] c.ring R ≃+* c.ring R',
        ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y

def v539298 {K : Type} [Field K] (P : Subring K → Prop) : Prop :=
  ∀ R, P R → ∃ s : Finset K, ↑s ⊆ (R : Set K) ∧ ∀ R' : Subring K, ↑s ⊆ (R' : Set K) → P R'

def v234420 : Prop := w373576 fun K L _ _ _ => (∀ (s : Set L) y, v539298 fun R : Subring K => y ∈ gen R s) ∧ ∀ (m : ℕ)
  (Q : Fin m → v921748 K L) d k (Δ : w194980 K L m), (v539298 fun R => Δ.w767388 R Q d k) ∧ ∀ R R', Δ.w767388 R Q d k → R ≤ R' →
    ∀ [Algebra R R'], (∀ a : R, (algebraMap R R' a : K) = a) → ∀ s ∈ ({Set.range fun i => Δ.e i / Δ.u false,
      Set.range fun i => Δ.e i / Δ.u true, Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2} : Set (Set L)),
        ∃ e : R' ⊗[R] gen R s ≃+* gen R' s, ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y

def v240081 : Prop := w253974 fun {K} L _ _ _ W => ∀ (m : ℕ) (Q : Fin m → v921748 K L) d k (Δ : w194980 K L m), d ≠ 0 →
  Δ.w767388 W.toSubring Q d k → (∀ b, Δ.ring W.toSubring b = w163803 W.toSubring (Δ.φ b)) ∧ ∀ y, w130144 W.toSubring Δ.e y ↔
    y ∈ Submodule.span K (Set.range Δ.e) ∧ ∀ (V : v005280 L W) x, w492574 K V.V x → y / d x ^ k ∈ V.V

def w364395 : Prop := ∀ (K : Type) [Field K], (∀ (R : Subring K) (Ω : Type) [Field Ω] [IsAlgClosed Ω] (ψ : R →+* Ω),
  ∃ (W : ValuationSubring K) (h : R ≤ W.toSubring) (ψ' : W →+* Ω), (∀ a : R, ψ' ⟨a, h a.2⟩ = ψ a) ∧
    ∀ a : W, ψ' a = 0 ↔ W.valuation (a : K) < 1) ∧ ∀ (A : Set K) (s : ValuationSubring K → Finset K),
  (∀ W : ValuationSubring K, A ⊆ W → ↑(s W) ⊆ (W : Set K)) → ∃ T : Finset (ValuationSubring K),
    (∀ W ∈ T, A ⊆ W) ∧ ∀ W' : ValuationSubring K, A ⊆ W' → ∃ W ∈ T, ↑(s W) ⊆ (W' : Set K)

def w997636 : Prop := w373576 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → v921748 K L) d k (Δ : w194980 K L m) (R : Subring K),
  d ≠ 0 → (∀ q : ℚ, (q : K) ∈ R) → Δ.w767388 R Q d k → ∀ (Ω : Type) [Field Ω] [Algebra R Ω]
    (h : ∀ b, Δ.ring R b ≤ gen R (Set.range fun x : _ × _ => Δ.e x.1 / Δ.u x.2)), Nontrivial (Ω ⊗[R] Δ.ring R false) ∧
    ∀ ε : ∀ b, Ω ⊗[R] Δ.ring R b, (∀ b, IsIdempotentElem (ε b)) →
      Algebra.TensorProduct.map (AlgHom.id R Ω) (w831806 (h false)) (ε false) =
        Algebra.TensorProduct.map (AlgHom.id R Ω) (w831806 (h true)) (ε true) → (∀ b, ε b = 0) ∨ ∀ b, ε b = 1

def w202405 : Prop := ∀ (K L ι : Type) [Field K] [CharZero K] [Field L] [Algebra K L] [Fintype ι] (s : ι → Finset K)
  (n : ι → ℕ) (e : ∀ i, Fin (n i) → L), (∀ i, LinearIndependent K (e i)) →
  (∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → (∃ i, ↑(s i) ⊆ (W : Set K)) ∧ ∀ i i', ↑(s i) ⊆ (W : Set K) →
    ↑(s i') ⊆ (W : Set K) → ∀ a, w130144 W.toSubring (e i) (e i' a)) → ∃ (N : ℕ) (ρ r : Fin N → K) (J : Finset (Fin N))
    (τ : Fin N → ι), (∀ i, ∃ j ∈ J, τ j = i) ∧ (∀ j ∈ J, ρ j ≠ 0 ∧ r j ≠ 0 ∧ ↑(s (τ j)) ⊆ (v449027 ρ j : Set K)) ∧
    (∀ W : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ W) → ∃ j ∈ J, v449027 ρ j ≤ W.toSubring) ∧ ∀ j ∈ J, ∀ j' ∈ J,
      r j' / r j ∈ v449027 ρ j ∧ ∀ a, w130144 (v449027 ρ j) (e (τ j)) ((r j' / r j) • e (τ j') a)

def w572412 : Prop := w373576 fun K L _ _ _ => ∀ (m : ℕ) (Q : Fin m → v921748 K L) (d : Derivation K L L) (Δ : w194980 K L m)
  (s : Finset K), Function.Injective Q → 2 < 2 * w236986 K L + m → d ≠ 0 → Δ.w767388 ⊤ Q d 16 →
    ∃ A : v420879 Q d 16, ∃ j ∈ A.J, A.Δ j = Δ ∧ ↑s ⊆ (v449027 A.ρ j : Set K)

end w439130.v240138
