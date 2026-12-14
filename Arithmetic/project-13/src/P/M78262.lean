import P.M74285
import P.M40786

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w999802
open w357961 w357961.w080701 w903466
open w439130.w181769 (v080436 v594492 v066965 w485201 v739766)

def w462640 : Prop := ∀ {K : Type} [Field K] [CharZero K] {M : w322504.{0} K} {k m' R : ℕ}
    (z : ℕ → M.F) {r : ℝ},
  0 < k → 0 < m' → (∀ s, w904492.w327685 (z s) R) → (∀ s, w225675 (z s) = r) →
  ∃ (v : Fin k → ℕ) (E : w904492.v999155 M k), (∀ a, 1 ≤ v a ∧ v a ≤ k * m') ∧
    (∀ a, E.g a = w837720 K !![1, -(v a : ℤ); 0, 1]) ∧ (∀ a, E.z a = z (v a)) ∧ (∀ a, E.R a = R) ∧
    (𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • E.v565840.v892529 (((s : ℕ) + 1 : ℕ), 1)) ^ 2) ≤
      r ^ 2 - w225675 ((k : ℝ≥0)⁻¹ • E.v565840.v892529 (0, 1)) ^ 2 + 4 * r ^ 2 / k

section Defs
variable [K : v080436] {A : v746865} (d : v622112 A) (n a : ℕ)
def w226739 (s : Sc) : ℝ≥0 := (8 * n * v594492 s ^ (2 * a)).toNNReal
def w311880 (s : Sc) : ℝ := v066965 s + 2 / w226739 n a s
def w464261 (s : Sc) : ℝ := v594492 s ^ (2 * a + 2)
def v874003 (s : Sc) : ℝ := w485201 s ((4 * a + 4) * (n + 1) + 1)
def v918804 (s : Sc) : ℝ := v874003 n a s * s.lam / v594492 s
abbrev size (s : Sc) (i : ℕ) : ℕ := s.v115716 n 10 (3 * n + 51 - i)
structure v732368 (s : Sc) : Prop where
  order : 1 ≤ n
  accuracy : 1 ≤ a
  exponent : (12 * a + 12) * (n + 1) + 9 ≤ K.al
  ok : v080436.v364617 s
variable {n}
structure w302649 {s : Sc} (𝒮 : w439130.w181769.w889322 A n 10 s) where
  D : ∀ p, v873289 (𝒮 p).W
  low : ∀ p, w057328 (D p) (v066965 s) s.w900349
  high : ∀ p, w057328 (D p) (w311880 n a s) s.w900349
  link : ∀ p j, (𝒮 p).T.G j = ((low p).G j).up n
variable {a} {s : Sc} {𝒮 : w439130.w181769.w889322 A n 10 s} (T : w302649 a 𝒮)
structure v750023 (c : v887503 n (size n s)) (I : Finset v642603) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F)
    (R B ς e δ : ℝ) : Prop where
  rat : IsRat d u R B
  mem : ∀ i < n, c.name i ∈ I
  fix : ∀ p, v050344 (w886509 I) (uo p)
  good : w953472 ς fun p => dist (A.w420401 p.1 u) ((𝒮 p).v133105 (uo p)) ≤ e ∧ w652623 (T.low p) c I δ (uo p)
def v559251 (k j : ℕ) : Prop := ∃ y : ∀ p, w583508 (𝒮 p).W j, (∀ p, Eqv (y p)) ∧
  (w953472 (9 * w464261 a s ^ k * v874003 n a s) fun p =>
    w838105 (w464261 a s ^ k * √(v594492 s * v874003 n a s) * s.lam) (fun E => s.w900349 • (T.low p).G j E) (y p) ∧
    w838105 (w464261 a s ^ k * √(v594492 s * v874003 n a s) * s.lam) (y p)
            (fun E => s.w900349 • v645221 (T.high p) (j - k) j E) ∧
    ∀ E, w369767 E → w225675 (w962033 (y p E)) ≤ 2 * (w464261 a s ^ k * v874003 n a s * s.lam)) ∧
  ∀ V, w323743 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.v115716 n 10 (2 * n + 50 - k)) →
    ∃ u, IsRat d u (6 * w464261 a s ^ k * s.lam * v594492 s ^ 2) (3 * w464261 a s ^ k * s.lam ^ 255) ∧
      w439130.w181769.w076961 𝒮 (9 * w464261 a s ^ k * v874003 n a s) (w464261 a s ^ k * v874003 n a s * s.lam) u
          (fun p => (y p).up n) V
end Defs

def w826989 : Prop := ∀ [v080436] {n a : ℕ} {s : Sc} [w181769.w488775 (n : ℝ)] [w181769.w488775 ((10 : ℕ) : ℝ)],
    v732368 n a s →
  ∀ p : w353565 10 s.J, w626514 p.1 n s.w900349 (w938979 (w311880 n a s) s.w900349) (w999028 (w311880 n a s) s.w900349) (v594492 s) s.J ∧
    w080701.w478944 p.1 (v066965 s) s.w900349 ∧ w080701.w478944 p.1 (w311880 n a s) s.w900349 ∧ ((p.1 : ℕ) : ℝ) ^ n ≤
        s.v115716 n 10 1

def w794693 : Prop := ∀ [v080436] {n a : ℕ} {s : Sc} [w181769.w488775 (n : ℝ)] [w181769.w488775 ((10 : ℕ) : ℝ)],
    v732368 n a s →
  1 ≤ w226739 n a s ∧ 202 * (w226739 n a s : ℝ) ≤ w464261 a s ∧ v594492 s ^ 6 ≤ v874003 n a s ^ 3 * s.lam ∧
    w464261 a s ^ (n + 1) * √(v594492 s * v874003 n a s) = 1 ∧ n * (v489123 (w311880 n a s) - v489123 (v066965 s)) ≤
        w485201 s a ^ 2 / 4 ∧
    n * v489123 (w311880 n a s) ≤ 1 ∧ (∀ k, 2 * (s.v115716 n 10 k : ℝ) * s.J ^ 45 ≤ s.v115716 n 10 (k + 1)) ∧
    400 * n * Real.log (size n s 0) ≤ v594492 s ^ 2

def w282232 : Prop := ∀ [v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [w181769.w488775 (n : ℝ)] [w181769.w488775 ((10 : ℕ) : ℝ)] [w181769.w488775 C]
  {𝒮 : w439130.w181769.w889322 A n 10 s} (T : w302649 a 𝒮) {c : v887503 n (size n s)} {I : Finset v642603}
  {u : A.M.F}
  {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}, d.w339979 C → v732368 n a s →
      v750023 d T c I u uo R B ς e δ →
  R ≤ 2 * s.lam * v594492 s ^ 2 → B ≤ s.J → w225675 u ≤ 3 / 2 * s.lam * v594492 s → c.name n ∉ I → ∀ i : Fin n,
  ∃ (Ψ : ℝ) (u' : A.M.F) (w115439 : ∀ p, (𝒮 p).W.M.F),
    v750023 d T c (insert (c.name n) I) u' w115439 (R + 4) (B + s.lam ^ 4) (ς + 2 * s.w109547 3) (e + 5)
        (δ + 2) ∧
    w225675 u' ^ 2 ≤ w225675 u ^ 2 - Ψ + 23 * s.lam * v594492 s ^ 2 ∧
    w953472 (ς + 2 * s.w109547 3) fun p => dist ((c.box i).g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5

def w436789 : Prop := ∀ [v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [w181769.w488775 (n : ℝ)] [w181769.w488775 ((10 : ℕ) : ℝ)] [w181769.w488775 C]
  {𝒮 : w439130.w181769.w889322 A n 10 s} (T : w302649 a 𝒮), d.w339979 C → v732368 n a s →
  ∃ (c : v887503 n (size n s)) (I : Finset v642603) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    v750023 d T c I u uo (2 * s.lam * v594492 s ^ 2) (s.lam ^ 5) (v874003 n a s) (v918804 n a s) (v918804 n a s) ∧
        c.name n ∉ I ∧
    w953472 (v874003 n a s) fun p => ∀ i, dist ((c.box i).g p.1 • uo p) (uo p) ≤ 6 * v918804 n a s

def w950349 : Prop := ∀ [v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [w181769.w488775 (n : ℝ)] [w181769.w488775 ((10 : ℕ) : ℝ)] [w181769.w488775 C]
  {𝒮 : w439130.w181769.w889322 A n 10 s} {Δ : Type} {k j Q : ℕ} [NeZero Q] {Z : w131897 → Δ} {x : Δ → ZMod Q}
  {v : A.M.F} {R B ς e δ : ℝ} {b : ∀ p, (𝒮 p).W.M.F} {Y : ∀ p, w583508 (𝒮 p).W j}, d.w339979 C →
      v732368 n a s →
  1 ≤ k → k ≤ 2 * n + 50 → j ≤ n → Q ≤ size n s 0 → IsRat d v R B → R ≤ s.lam ^ 2 → B ≤ s.J →
  (∀ p, v214822 Z x (b p) j (2 * s.v115716 n 10 k) s.J) → (∀ p, w462865 Z x (b p) s.w900349 (Y p)) →
  (w953472 ς fun p => dist (A.w420401 p.1 v) ((𝒮 p).v133105 (b p)) ≤ e ∧
      w949109 Z x (b p) j (2 * s.v115716 n 10 k) s.J δ) →
  (w953472 (ς + 3 * s.w109547 1) fun p => ∀ E, w369767 E → w225675 (w962033 (Y p E)) ≤ e + δ + 5) ∧
  ∀ V, w323743 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.v115716 n 10 k) →
    ∃ u, IsRat d u (R + s.lam * v594492 s ^ 2 + 2) (B + s.lam ^ 138) ∧
      w439130.w181769.w076961 𝒮 (ς + 2 * s.w109547 1) (e + δ + 4) u (fun p => (Y p).up n) V

def w971726 : Prop := ∀ [v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [w181769.w488775 (n : ℝ)] [w181769.w488775 ((10 : ℕ) : ℝ)] [w181769.w488775 C]
  {𝒮 : w439130.w181769.w889322 A n 10 s} {k j : ℕ} (B : Box (s.v115716 n 10 k) (s.v115716 n 10 1)) {θ : ℝ≥0}
  {v v' : A.M.F} {R D ς e : ℝ} {y y₄ : ∀ p, w583508 (𝒮 p).W (j + 1)} {y' : ∀ p, w583508 (𝒮 p).W j},
      d.w339979 C →
  v732368 n a s → 2 ≤ k → k ≤ 2 * n + 50 → j < n → θ ≤ 2 * s.lam → IsRat d v R D →
      IsRat d v' R D →
  3 * R ≤ s.lam ^ 2 → 3 * D ≤ s.J → 30 ≤ e → (∀ p, Eqv (y p) ∧ Eqv (y' p)) →
      (∀ p, w122050 θ (y p) (y' p) (y₄ p)) →
  w439130.w181769.w076961 𝒮 ς e v (fun p => (y p).up n) (w136914 B.X) →
      w439130.w181769.w076961 𝒮 ς e v' (fun p => (y' p).up n) (w136914 B.Y) →
  ∃ (u : A.M.F) (b : ∀ p, (𝒮 p).W.M.F), IsRat d u (6 * R + 4 * s.lam * v594492 s ^ 2)
      (6 * D + 2 * s.lam ^ 255) ∧
    (∀ p, v050344 B.w864864 (b p)) ∧ w953472 (2 * ς + s.w109547 1) fun p =>
        dist (A.w420401 p.1 u) ((𝒮 p).v133105 (b p)) ≤ 7 * e ∧
      (∀ E E₂, w369767 (v908891 E E₂) → w225675 (w962033 (w480704 θ (y p) (y' p) E E₂)) ≤ 19 * e) ∧
      ∀ E : w131897 → ZMod ((p.1 : ℕ) ^ n), w369767 E → v780494 (fun ω => E ω ≠ w398963 _ (w136914 B.w864864) ω) ≤
          s.J⁻¹ ^ 4 / 2 →
        dist (b p) ((y₄ p).up n E) ≤ 12 * e

def w189056 : Prop := ∀ [v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [w181769.w488775 (n : ℝ)] [w181769.w488775 ((10 : ℕ) : ℝ)] [w181769.w488775 C]
  {𝒮 : w439130.w181769.w889322 A n 10 s} (T : w302649 a 𝒮), d.w339979 C → v732368 n a s →
  ∀ j ≤ n, v559251 d T 0 j

def w893764 : Prop := ∀ [v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [w181769.w488775 (n : ℝ)] [w181769.w488775 ((10 : ℕ) : ℝ)] [w181769.w488775 C]
  {𝒮 : w439130.w181769.w889322 A n 10 s} (T : w302649 a 𝒮), d.w339979 C → v732368 n a s →
  ∀ k j, k ≤ j → j < n → v559251 d T k (j + 1) → v559251 d T k j → v559251 d T (k + 1) (j + 1)

def w625417 : Prop := ∀ [v080436] {A : v746865} {d : v622112 A} {C : ℝ} {n a : ℕ} {s : Sc}
    [w181769.w488775 (n : ℝ)] [w181769.w488775 ((10 : ℕ) : ℝ)] [w181769.w488775 C]
  {𝒮 : w439130.w181769.w889322 A n 10 s} (T : w302649 a 𝒮), d.w339979 C → v732368 n a s →
  ∀ j ≤ n, v559251 d T j j → ∀ V : w131897 → ℤ, w323743 s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.v115716 n 10 (ex n j)) →
  ∃ y, IsRat d y (v594492 s + 1) (s.lam ^ 256) ∧
      w439130.w181769.w076961 𝒮 (w485201 s a) (w485201 s a) y (fun p => (𝒮 p).T.G j) V

end w439130.E.w999802
