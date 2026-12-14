import P.M09754
import P.M56032

noncomputable section

namespace w439130.w824234

open MvPolynomial NumberField Module Height w351061 V.w052580 V.w618655

def v882934 {K : Type} [Field K] [CharZero K] {n : ℕ} (δ : Fin n → Derivation ℚ K K) (z : Fin n → K) : K :=
  (Matrix.of fun i j => δ j (z i)).det

def w206673 (K : Type) [Field K] [CharZero K] : Prop := ∀ (n : ℕ) (δ : Basis (Fin n) K (Derivation ℚ K K)), 0 < n →
  ∃ (m : ℕ) (f : Fin (n + 1) → K), (AlgebraicIndependent ℚ fun i : Fin n => f i.succ / f 0) ∧
    ∀ i (O : ValuationSubring K), (∀ q : ℚ, (q : K) ∈ O) →
      f i ∈ Submodule.span O {w | ∃ z : Fin m → Fin n → O, w = ∏ e, v882934 δ fun a => z e a}

def w742652 (N : ℕ) (x : ℕ → ℂ) : IntermediateField ℚ ℂ := .adjoin ℚ (x '' Set.Iio N)

def w135607 (c : ℕ → ℕ) (N : ℕ) (x : ℕ → ℂ) : Prop := ∀ (F : Type) [Field F] [NumberField F] (i : F →+* ℂ) (y : Fin N → F),
  (∀ j, i (y j) = x j) → logHeight (Fin.cons 1 y : Fin (N + 1) → F) ≤ c (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def v587365 : Prop := ∃ c : ℕ → ℕ → ℕ, Computable₂ c ∧ ∃ P : (ℕ × List v107705) × ℕ → Prop, REPred P ∧ ∀ N E,
  (∀ s, P ((N, E), s) → ∀ x, v922859 E x → w135607 (c s) N x) ∧
    ((∀ x, v922859 E x → w206673 (w742652 N x)) → ∃ s, P ((N, E), s))

def w751228 (G : ℕ → ℕ) : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K),
  P.M + P.r ≤ g → AlgebraicIndependent ℚ (P.x ∘ T) → (∀ b, w854558 g (P.x ∘ T) (P.x b)) → (∀ j, v992012 g (P.g j)) →
  m + (P.n + 1) ≤ g → (∀ i, w913216 g P.x (f i / P.w965591 (P.x ∘ T) ^ m)) → (∃ j, P.g j = 1) →
  (∀ i, P.w248041 m 0 (f i)) → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w440010 P.x y → w536890 (G g) (y ∘ T) ∨
      logHeight y / finrank ℚ F ≤ G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

abbrev w838412 : Type := v107705 × List v107705 × List v107705 × ℕ × List (v107705 × v107705) × List v107705 ×
  List (List (ℕ × List (v107705 × List (List ℕ))))

def w157996 (Q : v107705) (a : ℂ) (t : ℕ → ℂ) : Prop := Q.val (v189870 a t) = 0 ∧ (Q.v187407 0).val (v189870 a t) ≠ 0

namespace w838412

variable (c : w838412) (N : ℕ) (T : List ℕ) (η : ℕ → ℂ)

def v724479 (j : ℕ) : ℂ := (c.2.1.getD j []).val (v189870 (1 / c.1.val (v918387 T η)) (v918387 (List.range N) η))

def v739766 (l j : ℕ) : ℂ := 0 - ((c.2.2.1.getD j []).v187407 (l + 1)).val (v189870 (c.v724479 N T η j) (v918387 T η)) /
  ((c.2.2.1.getD j []).v187407 0).val (v189870 (c.v724479 N T η j) (v918387 T η))

def v489398 (i : ℕ) : ℂ :=
  (c.2.2.2.2.1.getD i ([], [])).1.val (c.v724479 N T η) / (c.2.2.2.2.1.getD i ([], [])).2.val (c.v724479 N T η)

def v015178 (b : ℕ) (I : List ℕ) : ℂ := (Matrix.of fun a l : Fin T.length =>
  (c.v739766 N T η l (I.getD a 0) * c.v724479 N T η b - c.v724479 N T η (I.getD a 0) * c.v739766 N T η l b) /
    c.v724479 N T η b ^ 2).det

def v225906 : Prop := c.1.val (v918387 T η) ≠ 0 ∧ c.v724479 N T η 0 = 1 ∧ c.2.2.1.length = c.2.1.length ∧
  (∀ j < c.2.1.length, c.v724479 N T η j ≠ 0 ∧ w157996 (c.2.2.1.getD j []) (c.v724479 N T η j) (v918387 T η)) ∧
  (∀ i < N, η i = 0 ∨ ∃ j < c.2.1.length, η i = c.v724479 N T η j) ∧
  (∀ l < T.length, w157996 (c.2.2.2.2.2.1.getD l []) (v918387 T η l)
    (v918387 (List.range T.length) fun i => c.v489398 N T η (i + 1) / c.v489398 N T η 0)) ∧
  ∀ i < T.length + 1, ∀ b < c.2.1.length, let e := (c.2.2.2.2.2.2.getD i []).getD b (0, [])
    (e.1 + 1) * c.v489398 N T η i = (e.2.map fun u => u.1.val (fun j => c.v724479 N T η j / c.v724479 N T η b) *
      ((List.range c.2.2.2.1).map fun k => c.v015178 N T η b (u.2.getD k [])).prod).sum

end w838412

def w098372 (N : ℕ) (η x : ℕ → ℂ) : Prop := w440010 (fun i : Fin N => η i) fun i => x i

def w371575 (s : ℕ) (T : List ℕ) (x : ℕ → ℂ) : Prop := w536890 s fun l : Fin T.length => x (T.get l)

def v834387 (s N r : ℕ) (x : ℕ → ℂ) : Prop := ∀ T : List ℕ, T.length = r → (∀ i ∈ T, i < N) → w371575 s T x

def v352400 (N : ℕ) (T : List ℕ) (Q : List v107705) (x : ℕ → ℂ) : Prop :=
  ∀ i < N, i ∈ T ∨ w157996 (Q.getD i []) (x i) (v918387 T x)

def w839236 : Prop := (v310521 fun (a : (ℕ × List ℕ) × w838412) η => a.2.v225906 a.1.1 a.1.2 η) ∧
  v310521 fun (a : (ℕ × List ℕ) × List v107705) η => v352400 a.1.1 a.1.2 a.2 η

def w562616 : Prop := ∃ σ : List ℕ × w838412 → ℕ, Computable σ ∧ ∀ G : ℕ → ℕ, w751228 G → ∀ N T c η x s,
  (∀ i ∈ T, i < N) → w597018 T η → w838412.v225906 c N T η → w098372 N η x → σ (T, c) ≤ s →
    w371575 (G s + s) T x ∨ w135607 (fun d => d * G (s + d)) N x

def w679521 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n N : ℕ) (δ : Basis (Fin n) K (Derivation ℚ K K))
  (η : Fin N → K), 0 < n → IntermediateField.adjoin ℚ (Set.range η) = ⊤ → w206673 K →
    ∃ (M m : ℕ) (x : Fin (M + 1) → K) (f : Fin (n + 1) → K), x 0 = 1 ∧ (∀ b, x b ≠ 0) ∧ (∀ i, η i = 0 ∨ ∃ j, η i = x j) ∧
      (AlgebraicIndependent ℚ fun i : Fin n => f i.succ / f 0) ∧ ∀ i b,
        f i ∈ Submodule.span (Algebra.adjoin ℚ (Set.range fun j => x j / x b))
          (Set.range fun I : Fin m → Fin n → Fin (M + 1) => ∏ e, v882934 δ fun a => x (I e a) / x b)

def w945519 : Prop := ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (t : Fin n → K), IsTranscendenceBasis ℚ t →
  (∃ δ : Basis (Fin n) K (Derivation ℚ K K), ∀ l a, δ l (t a) = if l = a then 1 else 0) ∧ ∀ a : K, ∃ Q : v107705,
    Q.val (v189870 a ((List.ofFn t).getD · 0)) = 0 ∧ (Q.v187407 0).val (v189870 a ((List.ofFn t).getD · 0)) ≠ 0

def w646857 : Prop := ∀ N T Q η, T ≠ [] → (∀ i ∈ T, i < N) → w597018 T η → v352400 N T Q η → w206673 (w742652 N η) →
  ∃ c : w838412, c.v225906 N T η

def w324644 : Prop := ∀ N T Q x, T.Nodup → (∀ i ∈ T, i < N) → v352400 N T Q x →
  ∃ η, w597018 T η ∧ v352400 N T Q η ∧ w098372 N η x

def w657308 : Prop := ∀ N T Q, (∀ i ∈ T, i < N) →
  (∃ Z : Finset (ℕ → ℂ), ∀ η, w597018 T η → v352400 N T Q η → ∃ ζ ∈ Z, w098372 N η ζ ∧ w098372 N ζ η) ∧
    ∀ η x, w597018 T x → v352400 N T Q η → w098372 N η x → ∃ σ : ℂ →+* ℂ, ∀ i < N, σ (η i) = x i

def w187659 : Prop := ∃ l : (ℕ × ℕ) × ℕ → List (List v107705), Computable l ∧ ∀ s N T x, (∀ i ∈ T, i < N) →
  v834387 s N (T.length + 1) x → w371575 (s * s + s + 1) T x ∨ T.Nodup ∧ ∃ Q ∈ l ((N, T.length), s), v352400 N T Q x

def w180488 : Prop := ∀ s N x, v834387 s N 1 x → w135607 (fun d => d * (N * (s + 1))) N x

def w558414 : Prop := ∃ P : ((ℕ × List v107705) × List ℕ × List v107705) × ℕ → Prop, REPred P ∧ ∀ N E T Q, (∀ i ∈ T, i < N) →
  (∀ s, P (((N, E), T, Q), s) → ∀ G : ℕ → ℕ, w751228 G → T.Nodup → ∀ x, v922859 E x → v352400 N T Q x →
    w371575 (G s + s) T x ∨ w135607 (fun d => d * G (s + d)) N x) ∧
  (T ≠ [] → (∀ x, v922859 E x → w206673 (w742652 N x)) → ∃ s₀, ∀ s, s₀ ≤ s → P (((N, E), T, Q), s))

def w037448 : Prop := (∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ),
    w502629 k K n → (0 < n → w612203 k K n) → w206673 K) ∧
  ∀ (K L : Type) [Field K] [CharZero K] [Field L] [CharZero L], K ≃+* L → w206673 K → w206673 L

def w975080 : Prop := ∀ (k : IntermediateField ℚ ℂ) [NumberField k] (N : ℕ) (S Δ : Set (Fin N → ℂ))
  (y : Fin N → ℂ) (b : Fin N) (e : ℕ) (h : MvPolynomial (Fin N) k), w772194.w910908 S Δ → y b = 1 →
  (∀ x : Fin N → ℂ, x ≠ 0 → (∀ a (f : MvPolynomial (Fin N) k), f.IsHomogeneous a → aeval y f = 0 → aeval x f = 0) →
    x ∈ S) → h.IsHomogeneous e → (∀ x ∈ Δ, aeval x h = 0) → aeval y h ≠ 0 →
      w206673 (IntermediateField.adjoin k (Set.range y))

def w725926 : Prop := w323431 → w717639 → w032250 → w839236

def w287546 : Prop := w173926 → w450958 → w323431 → w520654 → w945519 → w562616

def w119245 : Prop := w892421 → w960877 → w679521

def w310896 : Prop := w173926 → w394570 → w945519

def w000834 : Prop := w173926 → w945519 → w679521 → w646857

def w213464 : Prop := w173926 → w324644

def w792442 : Prop := w173926 → w657308

def w700125 : Prop := w173926 → w450958 → w323431 → w200664 → w187659

def w124432 : Prop := w173926 → w450958 → w323431 → w200664 → w717639 → w032250 → v462320 →
  w423857 → w839236 → w562616 → w646857 → w324644 → w657308 → w558414

def w277477 : Prop := (∃ G, Computable G ∧ Monotone G ∧ w751228 G) → w450958 → w200664 → w187659 →
  w180488 → w558414 → v587365

def w055017 : Prop := w930427 → w394570 → w892421 → w037448

def w331955 : Prop := w772194.w091438 → w037448 → w975080

end w439130.w824234
