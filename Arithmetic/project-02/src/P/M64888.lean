import P.M08086
import P.M02858
import P.M76511
import P.M52930
import P.M01546
import P.M46347
import P.M66983
import P.M88861

noncomputable section

set_option linter.unusedVariables false

namespace w439130.w893729

open w618655

section
open Module NumberField MvPolynomial

def w694208 : Prop := ∃ c : ℕ × ℕ × ℕ × w639696 → ℕ, w733139 c ∧
  ∀ (ι : Type) [Fintype ι] (A : Finset (MvPolynomial ι ℤ)) (d : ℕ) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, w467944 p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, w467944 p ≤ c (Fintype.card ι, d, a, v874003 ε)) ∧ ∀ (E : Type) [Field E] [NumberField E] (x : ι → E),
    finrank ℚ E ≤ d → (∀ l, x l ≠ 0) → ∃ (s : ℕ) (u : Fin s → ι → E),
      (∀ a, ∀ p ∈ A, aeval x p = 0 → ∑ l, u a l * aeval x (pderiv l p) = 0) ∧
      (∀ n ≤ d, ∀ T : Fin n → ι, (∃ p ∈ Z n, aeval (x ∘ T) p = 0) ∨ LinearIndependent E fun t a => u a (T t)) ∧
      (∀ (φ : E →+* E) l l', φ (x l) = x l' → ∀ a, φ (u a l) = u a l') ∧
      (∀ (v : InfinitePlace E) a l, v (u a l / x l) ≤ Real.exp (ε * ∑ l, Height.logHeight₁ (x l))) ∧
      ∀ q : Nat.Primes, ∃ ρ : Fin s → ℚ, (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ w : FinitePlace E,
        w ((q : ℕ) : E) < 1 → ∀ l, ∃ c : E, w c ≤ 1 ∧ (w (x l) = 1 → w c < 1) ∧ ∀ a, w (u a l / x l - c * ρ a) ≤ 1

end

section
open Module NumberField w285463

def w660504 : Prop := ∃ (c : ℕ × ℕ → ℕ) (c' : ℕ × ℕ → ℝ), w733139 c ∧ w733139 c' ∧ ∀ g d : ℕ, 2 ≤ g → ∃ (n : ℕ) (A : ℝ),
  n = c (g, d) ∧ A = c' (g, d) ∧ ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F) S, finrank ℚ F ≤ d →
    C.w236986 = g → C.w392824 S → ∃ z : Fin 2 → C.field, ∃ G : MvPolynomial (Fin 2) F,
      w486150 n z G ∧ w338772 G ≤ bound S A A A

end

namespace v010040
section
open Module NumberField w848704 MvPolynomial
open scoped Classical

def w038530 : Prop := ∃ c : ℕ → ℝ, w733139 c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∃ ω : Basis (Fin (finrank ℚ F)) ℚ F, ∀ i, IsIntegral ℤ (ω i) ∧
    ∀ v : InfinitePlace F, v (ω i) ≤ Real.exp (C * (v341924 F + 1))

def w955983 : Prop := ∃ c : ℕ → ℝ, w733139 c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
  ∀ (S : Finset (FinitePlace F)) (t : FinitePlace F → F) (Q : ℕ), Q ≠ 0 → (∀ l ∈ S, l (t l) ≤ 1) →
    ∃ z : F, (∀ l : FinitePlace F, l z ≤ 1) ∧ (∀ l ∈ S, l (z - t l) ≤ l Q) ∧
      ∀ v : InfinitePlace F, v z ≤ Q * Real.exp (C * (v341924 F + 1))

def w484930 : Prop := ∃ c : ℕ → ℝ, w733139 c ∧
  ∀ d : ℕ, ∃ C : ℝ, C = c d ∧ 0 ≤ C ∧ w066914 fun F _ _ _ => finrank ℚ F ≤ d → ∀ (ι : Type) [Finite ι]
  (S : Finset (FinitePlace F)) (t : FinitePlace F → ι → F) (κ : FinitePlace F → ℝ),
  (∀ l ∈ S, 0 ≤ κ l ∧ ∀ i, l (t l i) ≤ Real.exp (κ l)) → ∃ z : ι → F,
    (∀ l ∈ S, ∀ i, l (z i - t l i) < Real.exp (-κ l)) ∧
      ht (fun i => up (z i)) ≤ C * (∑ l ∈ S, (κ l + v558972 l) + v341924 F + 1)

def w611036 : Prop := ∃ c : ℕ × ℕ → ℕ, w733139 c ∧
  ∀ d s : ℕ, ∃ D : ℕ, D = c (d, s) ∧ w066914 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → w687479, v819083 F b →
  ∃ (E : Type) (_ : Field E) (_ : NumberField E) (_ : Algebra E w687479), finrank ℚ E ≤ D ∧ w231743 F ≤ w231743 E ∧
    (∀ i, w231743 E (b i)) ∧ ∀ γ : w687479 ≃ₐ[F] w687479, ∃ φ : E →+* E, ∀ a, up (φ a) = γ (up a)

def w379595 : Prop := ∃ c : ℕ → ℕ, w733139 c ∧
  ∀ (n : ℕ) (q : MvPolynomial (Fin n) ℤ), q ≠ 0 → ∃ Y : Finset (MvPolynomial (Fin n) ℤ),
  (∀ q' ∈ Y, w467944 q' ≤ c (w467944 q)) ∧
  ∀ b : Fin n → w687479, aeval b q = 0 → ∃ q' ∈ Y, aeval b q' = 0 ∧ w466165 b q' ≠ 0

def w758085 : Prop := ∃ c : ℕ × ℕ → ℝ, w733139 c ∧
  ∀ d s : ℕ, ∃ C : ℝ, C = c (d, s) ∧ 0 ≤ C ∧ w066914 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → w687479,
  v819083 F b → ∃ S : Finset (FinitePlace F), ∑ l ∈ S, v558972 l ≤ C * (ht b + 1) ∧
    ∀ l ∉ S, ∀ v, w652623 v l → w061923 v b

def w822426 : Prop := ∃ c : ℕ × ℕ → ℝ, w733139 c ∧
  ∀ d s : ℕ, ∃ C : ℝ, C = c (d, s) ∧ 0 ≤ C ∧ w066914 fun F _ _ _ => finrank ℚ F ≤ d →
  ∀ (b : Fin s → w687479) (r : ℕ) (u : Fin r → Fin s → w687479) (η : ℝ), 0 ≤ η → v819083 F b → w878740 F b u η →
    ∀ a, ht (u a) ≤ η + C * (ht b + v341924 F + 1)

def w533043 : Prop := ∃ c : ℕ × ℕ × ℕ × w639696 → ℕ, w733139 c ∧
  ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, w467944 p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, w467944 p ≤ c (d, s, a, v874003 ε)) ∧ ∀ (E : Type) [Field E] [NumberField E] (b : Fin s → E),
    finrank ℚ E ≤ d → Function.Injective b → (∀ i, b i ≠ 0) → ∃ (r : ℕ) (u : Fin r → Fin s → E), w386538 b u A Z ∧
      (∀ (φ : E →+* E) i j, φ (b i) = b j → ∀ a, φ (u a i) = u a j) ∧
      (∀ v : InfinitePlace E, v665907 v b u (ε * (∑ i, Height.logHeight₁ (b i) + 1))) ∧
      ∀ (w : FinitePlace E) (p : ℕ), p.Prime → w p < 1 → v088177 w b u p

def w756868 : Prop := ∃ c : ℕ × ℕ × ℕ × w639696 → ℕ, w733139 c ∧
  ∀ (d s : ℕ) (A : Finset (MvPolynomial (Fin s) ℤ)) (ε : ℝ), 0 < ε → ∀ a : ℕ, (∀ p ∈ A, w467944 p ≤ a) →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ (∀ n, ∀ p ∈ Z n, w467944 p ≤ c (d, s, a, v874003 ε)) ∧ w066914 fun F _ _ _ => finrank ℚ F ≤ d →
    ∀ b : Fin s → w687479, v819083 F b → ∃ (r : ℕ) (u : Fin r → Fin s → w687479), w386538 b u A Z ∧
      w878740 F b u (ε * (ht b + 1))

def w139211 : Prop := ∃ c : ℕ × ℕ × w639696 → ℕ, w733139 c ∧
  ∀ (d s : ℕ) (ε : ℝ), 0 < ε → ∃ P : Finset (Σ n, Fin n → MvPolynomial (Fin s) ℤ),
  (∀ p ∈ P, ∀ j, w467944 (p.2 j) ≤ c (d, s, v874003 ε)) ∧
  w066914 fun F _ _ _ => finrank ℚ F ≤ d → ∀ b : Fin s → w687479, v819083 F b →
    ∃ p ∈ P, ∃ (r : ℕ) (u : Fin r → Fin s → w687479), w678714 p.2 b u ∧ w878740 F b u (ε * (ht b + 1))

end

section
open Module w902588 NumberField w848704 Polynomial Val
open scoped NNReal Classical

def w840472 : Prop := ∃ c' : ℕ × ℝ → w639696, w733139 c' ∧
  ∀ (N : ℕ) (α : ℝ), 0 ≤ α → ∃ A > (0 : ℝ), A = (c' (N, α)).val ∧ ∀ (p : ℂ[X]) (c : ℂ) (ρ : ℝ), p.natDegree ≤ N → 0 < ρ →
  ENNReal.ofReal (A * ‖p.eval c‖ ^ α * ρ ^ 2) ≤ ∫⁻ T in Metric.ball c ρ, ENNReal.ofReal (‖p.eval T‖ ^ α)

def w310070 : Prop := ∃ c : ℕ × ℕ → ℝ, w733139 c ∧
  ∀ N m : ℕ, 0 < m → ∃ A : ℝ, A = c (N, m) ∧ 0 ≤ A ∧ w147547 fun _ K _ _ _ _ _ _ C => ∀ (X Y : Frame w687479 K)
  (s : ℕ) (b : Fin s → w687479) (σ : w687479 →+* ℂ), w566199 C Y b N → ∀ φ ∈ X.R m 0, w837924 C X σ m φ →
    ∀ Q : w877358 w687479 K, Q.v494659 0 Y.x → ∀ ρ > (0 : ℝ), (∀ j, ρ ≤ ‖σ (Q.val Y.x - b j)‖) →
      ‖σ (Q.val (φ * Y.D X.x ^ m))‖ * ρ ^ m ≤ Real.exp A

def w645258 : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, w733139 c ∧
  ∀ N₀ m N : ℕ, 0 < m → ∃ A : ℝ, A = c (N₀, m, N) ∧ w147547 fun _ K _ _ _ _ _ _ C => w066914 fun E _ _ _ =>
  w066914 fun E' _ _ _ => ∀ (T : Ext E') (X Y : Frame w687479 K) (s : ℕ) (b : Fin s → w687479) (f : Fin N → K)
  (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E), Std T →
  w231743 E ≤ w231743 E' → w566199 C Y b N₀ → (∀ j, f j ∈ X.R m 0) → v468383 C X m f γ γ' → ∃ l : AbsoluteValue w687479 ℝ → ℝ,
    (Function.support fun v => l (T.fin v)).Finite ∧
    (∀ v ∈ Set.range T.inf ∪ Set.range T.fin, ∀ Q : Fin N → w877358 w687479 K, (∀ j, (Q j).v494659 0 Y.x) →
      Real.exp (l v) * w881399 v Y b m (fun j => f j * Y.D X.x ^ m) Q ≤ 1) ∧
    finrank ℚ E' * (w907786 γ γ' / finrank ℚ E - A) ≤ T.v333875 l

def w895228 : Prop := ∃ c' : ℕ × ℕ → ℝ, w733139 c' ∧
  ∀ d J : ℕ, ∃ A : ℝ, A = c' (d, J) ∧ 0 ≤ A ∧ w147547 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : v185051 F) (X : Frame w687479 K) (s r N g n₀ n₁ : ℕ) (b : Fin s → w687479) (u : Fin r → Fin s → w687479) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (S : Finset (FinitePlace F)) (κ : FinitePlace F → v190655 g J), w566199 C X b N →
  w878740 F b u η → w236986 w687479 K = g → 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ v673867 n₀ n₁, ∀ j, C.v542217 F (e w j)) →
  v970510 F X b (v673867 n₀ n₁) e N B → (∀ l ∈ S, l N.factorial = 1 ∧ w308266 C X g l (κ l).ν (κ l).m) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    w199237 g n₀ n₁ c q (A * (B + ∑ l ∈ S, v558972 l + v341924 F + 1)) ∧ ∀ l ∈ S, l q = l (P.π l) ∧ ∀ v, w652623 v l → ∀ k,
      v692232 v X b n₀ n₁ (v481252 e (c k)) (up q) (κ l).ν u 0 (Real.log (v (up (P.π l / P.p l)))) ∧
        w739545 v X n₀ n₁ (v481252 e (c k)) (up q) (κ l).ν (κ l).m 0

def w799348 : Prop := ∃ c' : ℕ × ℕ × ℕ → ℝ, w733139 c' ∧
  ∀ d N₀ J : ℕ, ∃ A : ℝ, A = c' (d, N₀, J) ∧ 0 ≤ A ∧ w147547 fun F K _ _ _ _ _ _ C => finrank ℚ F ≤ d →
  ∀ (P : v185051 F) (X : Frame w687479 K) (s r g n₀ n₁ : ℕ) (b : Fin s → w687479) (u : Fin r → Fin s → w687479) (η B : ℝ)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F → ℝ), w566199 C X b N₀ → w878740 F b u η → w236986 w687479 K = g →
  2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → (∀ w ∈ v673867 n₀ n₁, ∀ j, C.v542217 F (e w j)) →
  v970510 F X b (v673867 n₀ n₁) e N₀ B → (∀ l, w179684 C X g l J (R l)) →
  ∃ (c : Fin g → ∀ w, Matrix (Fin (dim g w)) (Fin (dim g w)) F) (q : F),
    w199237 g n₀ n₁ c q (A * (B + ht b + v341924 F + 1)) ∧ ∀ (v : AbsoluteValue w687479 ℝ) (l : FinitePlace F) (t : ℝ),
      IsNonarchimedean v → 0 < t → (∀ a : F, v (up a) = l a ^ t) →
        (2 * g - 2) * v798554 v b u r ≤ t * (R l * v558972 l + (2 * g - 2) * (P.w444202 l - Real.log (l N₀.factorial))) ∨
        v (N₀.factorial : w687479) = 1 ∧ ∃ k, w024438 v X b n₀ n₁ (v481252 e (c k)) (up q) J u
          (t * (R l * v558972 l + (2 * g - 2) * (P.w444202 l - Real.log (l N₀.factorial))))

def w906515 : Prop := ∃ (c : ℕ × ℕ × ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ → ℝ), w733139 c ∧ w733139 c' ∧
  ∀ g d N₀ J : ℕ, 2 ≤ g → ∃ A : ℝ, A = c (g, d, N₀, J) ∧ 0 ≤ A ∧ ∀ m ≥ 2, ∃ A' : ℝ, A' = c' (g, d, N₀, J, m) ∧
   w147547 fun F K _ _ _ _ _ _ C =>
  w066914 fun E _ _ _ => ∀ (Y : Frame w687479 K) (n₀ n₁ s r : ℕ) (b : Fin s → w687479) (u : Fin r → Fin s → w687479)
  (e : ∀ w, Fin (dim g w) → K) (R : FinitePlace F →₀ ℝ) (f : Fin (dim g m) → K)
  (γ : InfinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E)
  (γ' : FinitePlace E → Matrix (Fin (dim g m)) (Fin (dim g m)) E) (A₀ η ε B : ℝ), w231743 F ≤ w231743 E → finrank ℚ F ≤ d →
  w236986 w687479 K = g → 2 ≤ n₀ → 2 ≤ n₁ → Odd n₁ → r ≤ s → 0 ≤ η → v721114 C g n₀ n₁ N₀ Y b e A₀ →
  w878740 F b u η → w972721 g n₀ n₁ N₀ J m Y b e u ε B → (∀ l, w179684 C Y g l J (R l)) →
  Submodule.span w687479 (.range f) = Y.R m 0 → v468383 C Y m f γ γ' → w907786 γ γ' / finrank ℚ E ≤
    m * (m - 1) / 2 * ((R.sum (fun l k => k * v558972 l) + (2 * g - 2) * v341924 F) / finrank ℚ F + A * η) + A' + B +
      ε * (η + A * (A₀ * (C.H + 1) + v341924 F + 1))

end
end v010040

section
open Module w902588 NumberField w848704 v010040 IsDedekindDomain
open scoped Classical

def w616450 : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ × w639696 → ℝ), w733139 c ∧ w733139 c₀ ∧ w733139 c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (n₀ n₁ N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ 2 ≤ n₀ ∧ 2 ≤ n₁ ∧ Odd n₁ ∧
  ∀ (F K : Type) [Field F] [NumberField F]
    [Algebra F w687479] [Field K] [Algebra w687479 K] [w030724 w687479 K] (C : w209440 F K n), w236986 w687479 K = g →
    ∃ (X : Frame w687479 K) (s : ℕ) (b : Fin s → w687479) (e : ∀ w, Fin (dim g w) → K) (V : ℝ),
      v721114 C g n₀ n₁ N₀ X b e A₀ ∧ w303889 X b g ((N₀ + 1) ^ 2) V ∧
      ∀ J, ∀ m ≥ 2, ∀ (r n' a : ℕ) (p : Fin n' → MvPolynomial (Fin s) ℤ) (u : Fin r → Fin s → w687479), (∀ j, w467944 (p j) ≤ a) →
        w678714 p b u → ∀ ε > 0,
        w972721 g n₀ n₁ N₀ J m X b e u ε (V + ε * (C.H + 1) + c' (g, n, J, m, a, v874003 ε))

def w569838 : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × ℕ × ℕ × ℕ × w639696 → ℝ), w733139 c ∧ w733139 c₀ ∧ w733139 c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ ∀ (J d m : ℕ) (ε : ℝ), 2 ≤ m → 0 < ε → 
  ∃ A : ℝ, A = c' (g, n, J, d, m, v874003 ε) ∧
  ∀ (F K : Type) [Field F] [NumberField F] [Algebra F w687479] [Field K] [Algebra w687479 K] [w030724 w687479 K]
    (C : w209440 F K n), finrank ℚ F ≤ d → w236986 w687479 K = g → ∃ (Y : Frame w687479 K) (s : ℕ) (b : Fin s → w687479) (V : ℝ),
      w566199 C Y b N₀ ∧ ht b ≤ A₀ * (C.H + 1) ∧ w303889 Y b g ((N₀ + 1) ^ 2) V ∧ w066914 fun E _ _ _ =>
        ∀ (R : FinitePlace F →₀ ℝ) (N : ℕ) (f : Fin N → K)
          (γ : InfinitePlace E → Matrix (Fin N) (Fin N) E) (γ' : FinitePlace E → Matrix (Fin N) (Fin N) E),
          w231743 F ≤ w231743 E → (∀ l, w179684 C Y g l J (R l)) →
          LinearIndependent w687479 f → Submodule.span w687479 (.range f) = Y.R m 0 → v468383 C Y m f γ γ' →
            w907786 γ γ' ≤ finrank ℚ E * (V + m * (m - 1) / 2 *
              ((R.sum (fun l k => k * v558972 l) + (2 * g - 2 + ε) * v341924 F) / finrank ℚ F + ε * C.H) + A)

def w672863 : Prop := ∃ c : ℕ × ℕ × ℕ × w639696 → ℝ, w733139 c ∧
  ∀ (g d m : ℕ) (ε : ℝ), 2 ≤ g → 2 ≤ m → 0 < ε → ∃ A : ℝ, A = c (g, d, m, v874003 ε) ∧ ∀ (F : Type) [Field F]
  [NumberField F] (C : w285463 F) (S : Finset (HeightOneSpectrum (𝓞 F))) (r : HeightOneSpectrum (𝓞 F) → ℝ),
  finrank ℚ F ≤ d → C.w236986 = g → C.w392824 S →
  (∀ l ∈ S, 2 * g - 2 ≤ r l ∨ ∃ s, w111095 C (l.valuation F).valuationSubring s ∧ w159855 g s ≤ r l) →
    v838020 C m - v838020 C 1 ≤ m * (m - 1) / 2 * (∑ l ∈ S, (r l + ε) * Real.log (Ideal.absNorm l.asIdeal) +
      (2 * g - 2 + ε) * Real.log |(discr F : ℝ)|) + A

def w901782 (p : ℕ → ∀ (F : Type) [Field F] [NumberField F], w285463 F → ℝ → ℝ → Prop) : Prop :=
  ∃ c : ℕ × ℕ × w639696 → ℝ, w733139 c ∧ ∀ (g d : ℕ) (ε : ℝ), 2 ≤ g → 0 < ε → ∃ A : ℝ, A = c (g, d, v874003 ε) ∧
    ∀ (F : Type) [Field F] [NumberField F] (C : w285463 F)
    (S : Finset (HeightOneSpectrum (𝓞 F))) (N : ℝ), finrank ℚ F ≤ d → C.w236986 = g → C.w392824 S →
    N = ∑ l ∈ S, Real.log (Ideal.absNorm l.asIdeal) + Real.log |(discr F : ℝ)| → p g F C N (ε * N + A)

def w186957 : Prop := w901782 fun g _ _ _ C _ e =>
  w262848 C ((2 * g + 1) / (g - 1) * (v838020 C 2 - v838020 C 1) + e) ∧
    4 * (g - 1) * v838020 C 1 ≤ g * (v838020 C 2 - v838020 C 1) + e

def w661913 : Prop := ∃ c : ℕ → ℕ, w733139 c ∧ ∀ g, v999155.w386538.w670288 g 7 17 (c g)

end

namespace w303889
open Module w902588 IntermediateField NumberField w848704 v010040 Polynomial
open w285463 (w588337 v624124 w486150 w338772)
open scoped Classical

def w219247 : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, w733139 c ∧
  ∀ N₀ N w, ∃ A : ℝ, A = c (N₀, N, w) ∧ w694177 N₀ N w fun _ _ _ X _ b => ∀ (v : AbsoluteValue w687479 ℝ), ∀ φ ∈ X.R w 0,
  w300491 v X b N w φ → ∀ i, 0 < i → i ≤ N₀ →
    (IsNonarchimedean v → v405338 v b (v159054 X ((φ * v809484 X b ^ w) ^ i)) (w * i) (v N.factorial ^ N) 1) ∧
      ((∀ j : ℕ, v j = j) → v405338 v b (v159054 X ((φ * v809484 X b ^ w) ^ i)) (w * i) 1 A)

def w791608 : Prop := ∃ c : ℕ × ℕ × ℕ → ℝ, w733139 c ∧
  ∀ N₀ N w, ∃ A : ℝ, A = c (N₀, N, w) ∧ w694177 N₀ N w fun K _ _ X _ b => ∀ (χ : K →+* ℂ) (r R : ℝ), ∀ φ ∈ X.R w 0,
  w300491 (fun a => ‖χ (algebraMap w687479 K a)‖) X b N w φ → w355524 (fun a => ‖χ (algebraMap w687479 K a)‖) b r R →
    ∃ i, ∀ ρ, ρ = ‖χ (X.x - algebraMap w687479 K (b i))‖ →
      0 < ρ ∧ ‖χ φ‖ * ρ ^ w ≤ A * min 1 (min (ρ / r) (R / ρ)) ^ (1 / N₀ : ℝ)

def w732184 : Prop := ∃ c' : w639696 → ℝ, w733139 c' ∧
  ∀ δ > (0 : ℝ), ∃ A : ℝ, A = c' (v874003 δ) ∧ ∀ (c : ℂ) (r R : ℝ), 0 < r → r ≤ R →
  ∫⁻ T : ℂ, ENNReal.ofReal (min (‖T - c‖ / r) (R / ‖T - c‖) ^ δ / ‖T - c‖ ^ 2) ≤ ENNReal.ofReal (A * (R / r) ^ δ)

def w804063 : Prop := ∃ c : ℕ × ℕ × ℕ × w639696 → ℝ, w733139 c ∧
  ∀ N₀ N w, ∀ δ > (0 : ℝ), ∃ A : ℝ, A = c (N₀, N, w, v874003 δ) ∧ w694177 N₀ N w fun K _ _ X _ b => ∀ (σ : w687479 →+* ℂ) (r R : ℝ),
  ∀ φ ∈ X.R w 0, w300491 (fun a => ‖σ a‖) X b N w φ → w355524 (fun a => ‖σ a‖) b r R → ∀ q : ℚ,
    |(q : ℝ)| * (A * (R / r) ^ δ) ≤ 1 → w588337 σ w ((q : w687479) • φ) X.x ≤ 1

def w103141 : Prop := ∃ c : ℕ → ℝ, w733139 c ∧
  ∀ N₀ : ℕ, ∃ A : ℝ, A = c N₀ ∧ w066914 fun E _ _ _ => ∀ s ≤ N₀, ∀ b : Fin s → E, Function.Injective b →
  ∃ r R : InfinitePlace E → ℝ, (∀ v, r v ≤ R v ∧ w355524 v b (r v) (R v)) ∧
    ∑ v, v.mult * Real.log (R v / r v) ≤ finrank ℚ E * (A * (ht (fun i => up (b i)) + 1))

def w142313 : Prop := ∃ c : ℕ × ℕ × ℕ × ℕ × w639696 → ℝ, w733139 c ∧
  ∀ N₀ N w r : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → ∃ A : ℝ, A = c (N₀, N, w, r, v874003 ε) ∧
  w147547 fun F K _ _ _ _ _ _ C => ∀ (X : Frame w687479 K) (s : ℕ) (b : Fin s → w687479) (f : Fin r → K),
  w566199 C X b N₀ → LinearIndependent w687479 f → Submodule.span w687479 (.range f) = X.R w 0 → ∃ Z : Finset w687479,
    w066914 fun E _ _ _ => w231743 F ≤ w231743 E → (∀ a ∈ Z, w231743 E a) → ∀ T : Ext E,
      ∃ (γ : InfinitePlace E → Matrix (Fin r) (Fin r) E) (γ' : _), w258546 {y | C.v542217 E y} X w f γ γ' ∧
        T.v333875 (fun v => -Real.log (w860467 v X b N w f)) ≤ w907786 γ γ' + finrank ℚ E * (ε * ht b + A)

def w703651 : Prop := ∃ c : ℕ × ℕ × w639696 → ℝ, w733139 c ∧
  ∀ N₀ g : ℕ, ∀ ε > (0 : ℝ), ∃ A : ℝ, A = c (N₀, g, v874003 ε) ∧ w562264 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : w209440 F K n)
  (X : Frame w687479 K) (s : ℕ) (b : Fin s → w687479) (V : ℝ), (∀ y, P.v542217 F y ↔ y ∈ Set.range j) → w566199 P X b N₀ →
    w893729.w303889 X b g ((N₀ + 1) ^ 2) V → ∀ h ∈ w483221 C 1, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end w303889

namespace w135607
open Module w902588 NumberField w848704 v010040

def w111760 : Prop := ∃ (c : ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ → ℝ) (c' : ℕ × ℕ × w639696 → ℝ), w733139 c ∧ w733139 c₀ ∧ w733139 c' ∧
  ∀ g n : ℕ, 2 ≤ g → ∃ (N₀ : ℕ) (A₀ : ℝ), N₀ = c (g, n) ∧ A₀ = c₀ (g, n) ∧ ∀ ε > (0 : ℝ), ∃ A : ℝ, A = c' (g, n, v874003 ε) ∧
   ∀ (F K : Type) [Field F]
  [NumberField F] [Algebra F w687479] [Field K] [Algebra w687479 K] [w030724 w687479 K] (C : w209440 F K n), w236986 w687479 K = g →
  ∃ (X : Frame w687479 K) (s : ℕ) (b : Fin s → w687479) (V₁ V₂ : ℝ) (Z : Finset w687479), w566199 C X b N₀ ∧
    ht b ≤ A₀ * (C.H + 1) ∧ w566519 X b (33 * N₀ ^ 2) 1 V₁ ∧ w566519 X b (33 * N₀ ^ 2) 2 V₂ ∧
    4 * (g - 1) * V₁ ≤ g * (V₂ - V₁) + ε * C.H + A ∧ w066914 fun E _ _ _ => ∀ (T : Ext E) (S : Finset (FinitePlace E))
      (y : FinitePlace E → ℝ), (∀ a ∈ Z, w231743 E a) → (∀ v ∈ S, v820467 g (T.fin v) X b (33 * N₀ ^ 2) (y v)) →
        (g - 1) * ∑ v ∈ S, y v ≤ finrank ℚ E * ((2 * g + 1) * (V₂ - V₁) + ε * C.H + A)

def w596535 : Prop := ∃ c : ℕ × ℕ → ℕ, w733139 c ∧
  ∀ g N₀ : ℕ, ∃ M : ℕ, M = c (g, N₀) ∧ M ≠ 0 ∧ w147547 fun _ K _ _ _ _ _ _ C => ∀ (X : Frame w687479 K) (s : ℕ)
  (b : Fin s → w687479) (v : AbsoluteValue w687479 ℝ) (y : ℝ), w566199 C X b N₀ → IsNonarchimedean v → w331452 g v X y →
    v820467 g v X b (33 * N₀ ^ 2) (y + Real.log (v M))

def w874374 : Prop := ∃ c : ℕ × ℕ × ℕ × ℕ × w639696 → ℝ, w733139 c ∧
  ∀ N₀ N w g : ℕ, ∀ ε > (0 : ℝ), w * N₀ ^ 2 + N₀ ≤ N → 0 < w → 2 ≤ g → ∃ A : ℝ, A = c (N₀, N, w, g, v874003 ε) ∧
  w303889.w562264 fun F K _ _ _ _ _ C j => ∀ (n : ℕ) (P : w209440 F K n) (X : Frame w687479 K) (s : ℕ) (b : Fin s → w687479)
    (V : ℝ), w236986 w687479 K = g → (∀ y, P.v542217 F y ↔ y ∈ Set.range j) → w566199 P X b N₀ → w566519 X b N w V →
      finrank ℚ F * (V + A) ∈ w483221 C w ∧ ∀ h ∈ w483221 C w, finrank ℚ F * V ≤ h + finrank ℚ F * (ε * ht b + A)

end w135607

namespace v999155
open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

def w079368 : Prop := ∃ (c : ℕ × ℕ × ℕ × ℕ → ℕ) (c₀ : ℕ × ℕ × ℕ × ℕ → ℝ), w733139 c ∧ w733139 c₀ ∧
  ∀ g n n₀ n₁ : ℕ, 2 ≤ g → 2 ≤ n₀ → 2 ≤ n₁ → ∃ (N : ℕ) (A : ℝ), N = c (g, n, n₀, n₁) ∧ A = c₀ (g, n, n₀, n₁) ∧ 0 ≤ A ∧
  w147547 n fun F K _ _ _ _ _ C => w236986 w687479 K = g → ∃ (L : ℕ) (X : Frame w687479 K) (s : ℕ) (b : Fin s → w687479)
    (e : ∀ w, Fin (dim g w) → K), v414455 g n₀ n₁ N L C.z X b e ∧ v721114 C g n₀ n₁ N X b e A

namespace w386538

def w752228 : Prop := ∃ c : ℕ × ℝ × w639696 → ℝ, w733139 c ∧
  ∀ (g n n₀ n₁ A N L₁ J m s n' : ℕ) (A₀ ε : ℝ) (p : Fin n' → MvPolynomial (Fin s) ℤ), 0 ≤ A₀ →
  w670288 g n₀ n₁ A → 2 ≤ m → 0 < ε → ∀ a : ℕ, (∀ j, w467944 (p j) ≤ a) →
  ∃ A₂ : ℝ, A₂ = c (g + n + n₀ + n₁ + A + N + L₁ + J + m + a, A₀, v874003 ε) ∧ w147547 n fun F K _ _ _ _ _ C => ∀ (L : ℕ) (X : Frame w687479 K)
    (b : Fin s → w687479) (e : ∀ w, Fin (dim g w) → K) (r : ℕ) (u : Fin r → Fin s → w687479) (f₁ : Fin g → K) Z V,
      v414455 g n₀ n₁ N L C.z X b e → (N + 1) ^ 2 ≤ L₁ → w418873 X b L₁ f₁ Z V → ht b ≤ A₀ * (C.H + 1) → w678714 p b u →
        w972721 g n₀ n₁ N J m X b e u ε (V + ε * (C.H + 1) + A₂)

end w386538
end v999155

end w439130.w893729

namespace w439130.w618655
open w893729 v010040 w902588

def w919319 : Prop := w110534 → w484930
def w356914 : Prop := w110534 → w611036
def w234913 : Prop := w379595
def w685757 : Prop := w110534 → w611036 → w758085
def w082374 : Prop := w110534 → w922262 → w758085 → w822426
def w235295 : Prop := ∀ G : ℕ → ℕ, Computable G → w771794.v834915 G → w694208
def w337396 : Prop := w694208 → w533043
def w763815 : Prop := w110534 → w611036 → w533043 → w756868
def w146576 : Prop := w756868 → w379595 → v010040.w067722 → w139211
def w056094 : Prop := Val.v602443 → v010040.w527779 → w440041 → w310070
def w257830 : Prop := w110534 → w727153 → w894451 → w310070 → w645258
def w885228 : Prop := w110534 → Val.v602443 → v010040.w527779 → w914608 → w386750 → w073941 → w484930 → w895228
def w386183 : Prop := w110534 → w922262 → w758085 → w895228 → w799348
def w132831 : Prop := w110534 → w922262 → v010040.w527779 → w295025 → w030496 → w822426 → w645258 →
  w799348 → w906515
def w489486 : Prop := w110534 → v010040.w527779 → w139211 → w906515 → w616450 → w569838
def w131863 : Prop := w303889.w486896 → w303889.w804063
def w759987 : Prop := w303889.w486896 → w303889.w804063 → w303889.w142313
def w584158 : Prop := w303889.w486896 → w303889.w142313 → w303889.w703651
def w931908 : Prop := w303889.w486896 → w303889.w537366 → w697256 → w303889.w703651 → w660504 →
  w569838 → w672863
def w724596 : Prop := w303889.w486896 → w135607.w596535
def w045460 : Prop := w303889.w486896 → v234420.v602443 → w310070 → w303889.w142313 → w135607.w874374
def w245076 : Prop := w303889.w486896 → w697256 → w135607.w092786 → w660504 → w135607.w111760 → w135607.w596535 → w135607.w874374 →
  w186957
def w801283 : Prop := Loc.v483322 → w661913
def w598309 : Prop := w661913 → v999155.v752461 → v999155.w079368 → v999155.w386538.w752228 → w616450
def w223725 : Prop := w002254 → w942832 → w672863 → w186957 → w374723 ∧ w233065 ∧ w979106

end w439130.w618655
