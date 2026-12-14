module
public import P.M53298

@[expose] public section

noncomputable section
namespace w439130.V.w874488
open w351061 NumberField Height Real Module MvPolynomial

def w806722 (P : Pair) (b : Fin (P.M + 1)) (p : MvPolynomial (Fin (P.M + 1)) ℤ) : P.K :=
  aeval (fun i => P.x i / P.x b) p

structure v748001 (P : Pair) (m k : ℕ) {N : ℕ} (f : Fin N → P.K) where
  w497879 : ℕ
  w982453 : ℕ
  w667821 : Fin w497879 → Fin (P.M + 1)
  s : Fin w497879 → MvPolynomial (Fin (P.M + 1)) ℤ
  r : Fin w497879 → MvPolynomial (Fin (P.M + 1)) ℤ
  den : ℕ
  den_pos : 0 < den
  partition : ∀ b, ∑ t with w667821 t = b, w806722 P b (r t * s t) = den
  c : Fin w497879 → Fin N → Fin w982453 → MvPolynomial (Fin (P.M + 1)) ℤ
  u : Fin w497879 → Fin w982453 → Fin m → Fin P.n → P.K
  expand : ∀ t i, w806722 P (w667821 t) (s t) * (f i / P.x (w667821 t) ^ k) =
    ∑ a, w806722 P (w667821 t) (c t i a) * ∏ l, P.w965591 (u t a l)
  unit : ∀ t a l i, u t a l i ≠ 0 ∧ ∀ j, ∃ (n : ℕ) (p p' : MvPolynomial (Fin (P.M + 1)) ℤ),
    w806722 P (w667821 t) (s t * P.g j ^ n) * u t a l i = w806722 P (w667821 t) p ∧
    w806722 P (w667821 t) (s t * P.g j ^ n) * (u t a l i)⁻¹ = w806722 P (w667821 t) p'

def w370835 {F : Type} [Field F] [NumberField F] (w : FinitePlace F) : ℝ :=
  log (Ideal.absNorm w.maximalIdeal.asIdeal)

def w621167 (P : Pair) {F : Type} [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (w : FinitePlace F) : Prop :=
  ∀ j, ∃ b, w (aeval y (P.g j)) < w (y b) ^ P.deg j

structure w691286 {F B ι κ μ : Type} [Field F] [NumberField F] {m : ℕ} (k R : ℕ) (y : κ → F) (x : μ → F)
    (J : B → F) (U : B → ι → F) (w757149 : FinitePlace F → Prop) (w636813 : Fin m → InfinitePlace F → B)
    (w348315 : Fin m → FinitePlace F → B) : Prop where
  infinite : ∀ (w : InfinitePlace F) i, w (y i) ≤ R * (⨆ b, w (x b)) ^ k * ∏ l, w (J (w636813 l w))
  finite : ∀ (w : FinitePlace F) i, w (R : F) * w (y i) ≤ (⨆ b, w (x b)) ^ k * ∏ l, w (J (w348315 l w))
  unit : ∀ w : FinitePlace F, w (R : F) = 1 → ¬ w757149 w → ∀ l i, w (U (w348315 l w) i) = 1

def w276457 (P : Pair) {F : Type} [Field F] [CharZero F] (y : Fin (P.M + 1) → F) : Prop :=
  ∀ (e : ℕ) (p : MvPolynomial (Fin (P.M + 1)) ℚ), p.IsHomogeneous e → aeval P.x p = 0 → aeval y p = 0

def w203079 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K),
  (∀ i, P.w248041 m k (f i)) → Nonempty (v748001 P m k f)

def w311242 : Prop := ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), f ≠ 0 → v748001 P m k f →
  ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (G : Finset P.K), 0 < R ∧ (∀ a i, u a i ≠ 0) ∧
    (∀ a, P.w965591 (u a) ≠ 0) ∧ ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F), (∀ g ∈ G, g ∈ z.A) →
      (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.w965591 (u a)) ≠ 0) ∧ (∀ a i, z.val (u a i) ≠ 0) ∧
      (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
      ∃ (w636813 : Fin m → InfinitePlace F → Fin n) (w348315 : Fin m → FinitePlace F → Fin n),
        w691286 k R (fun i => z.val (f i)) (fun b => z.val (P.x b)) (fun a => z.val (P.w965591 (u a)))
          (fun a i => z.val (u a i)) (w621167 P fun b => z.val (P.x b)) w636813 w348315

def w739761 : Prop := ∀ (F B ι κ μ : Type) [Field F] [NumberField F] [Fintype B] [Fintype ι] [Fintype κ]
  [Fintype μ] (m k R : ℕ) (y : κ → F) (x : μ → F) (J : B → F) (U : B → ι → F) (w757149 : FinitePlace F → Prop)
  (w636813 : Fin m → InfinitePlace F → B) (w348315 : Fin m → FinitePlace F → B), 0 < R → y ≠ 0 → x ≠ 0 →
  (∀ a, J a ≠ 0) → (∀ a i, U a i ≠ 0) → {w | w757149 w}.Finite → w691286 k R y x J U w757149 w636813 w348315 →
  logHeight y ≤ k * logHeight x + ∑ l, w449595 J U (w636813 l) (w348315 l) + m * (∑ᶠ (w) (_ : w757149 w), w370835 w) +
    (m + 2) * finrank ℚ F * log R

def w919304 : Prop := ∀ (P : Pair) (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F),
  P.w372658 y = (∑ᶠ (w) (_ : w621167 P y w), w370835 w) / finrank ℚ F ∧ 0 ≤ P.w372658 y ∧
    ((∃ j, aeval y (P.g j) ≠ 0) → {w | w621167 P y w}.Finite)

def w004218 : Prop := ∀ (𝒟 : Set ℕ) (err : ℝ → ℝ → ℝ), w389554 𝒟 err →
  ∀ (P : Pair) (m k N : ℕ) (f : Fin N → P.K), (∀ i, P.w248041 m k (f i)) → f ≠ 0 → ∀ ε > (0 : ℝ),
    ∃ U : P.w743066 f, ∀ d ∈ 𝒟, ∃ C C' : ℝ, P.w983143 m k U d ε fun L => m * (err C L / d) + C'

def w481073 : Prop := w203079 → w311242 → w739761 → w919304 → w004218

def w908754 : Prop := w919304 → w004218 → w801586 ∧ w764226

def w684872 : Prop := ∃ (P : Pair) (f : Fin 2 → P.K), (∀ i, P.w248041 1 0 (f i)) ∧ ∀ U : P.w743066 f, ∃ B : ℝ,
  ∀ (d : ℕ) (ε : ℝ) (err : ℝ → ℝ), P.w983143 1 0 U d ε err →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d → ∀ x : F, x ≠ 0 → x ≠ 1 →
      ht x ≤ B ∨ (1 - ε) * ht x ≤ w647290 x + err (log |(discr F : ℝ)|)

def w728003 : Prop := w684872 → w445758

def w794844 : Prop := ∀ (P : Pair) (A : Subalgebra ℚ P.K) (hx : ∀ b, P.x b ∈ A), A.FG →
  ∃ (e : ℕ) (G : MvPolynomial (Fin (P.M + 1)) ℤ), G.IsHomogeneous e ∧ aeval P.x G ≠ 0 ∧
    ∀ (F : Type) [Field F] [CharZero F] (y : Fin (P.M + 1) → F), y 0 = 1 → w276457 P y → aeval y G ≠ 0 →
      ∃ φ : A →ₐ[ℚ] F, ∀ b, φ ⟨P.x b, hx b⟩ = y b

def w794233 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin n) K),
  3 ≤ n → 0 < N → F.IsHomogeneous N →
  (∀ x : Fin n → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) → Prime F

structure v827334 {K : Type} [Field K] (P : Pair) (F : MvPolynomial (Fin (P.n + 2)) K) where
  ι : K →+* P.K
  z : Fin (P.n + 2) → P.K
  z_zero : z 0 = 1
  e : Fin (P.M + 1) → Fin (P.n + 2)
  γ : Fin (P.M + 1) → K
  w265309 : e 0 = 0
  w734224 : ∀ b, P.x b = ι (γ b) * z (e b)
  w069986 : ∀ i, ∃ b, e b = i
  w509576 : ∀ b c, ι c ∈ P.w667821 b
  empty : ∀ j, P.g j = 1
  w630204 : ∀ (d : ℕ) (p : MvPolynomial (Fin (P.n + 2)) K), p.IsHomogeneous d → (eval₂ ι z p = 0 ↔ F ∣ p)
  dual : ∀ i j : Fin P.n, P.w107538 j (z i.succ.castSucc) = if i = j then 1 else 0

def w649720 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n N : ℕ) (F : MvPolynomial (Fin (n + 2)) K),
  2 ≤ N → F.IsHomogeneous N → Prime F → pderiv (Fin.last _) F ≠ 0 →
  ∃ (P : Pair) (h : n = P.n), Nonempty (v827334 P (rename (Fin.cast (congrArg (· + 2) h)) F))

def w230243 : Prop := ∀ (K : Type) [Field K] [NumberField K] (P : Pair) (N : ℕ)
  (F : MvPolynomial (Fin (P.n + 2)) K) (X : v827334 P F), P.n + 2 < N → F.IsHomogeneous N →
  (∀ x : Fin (P.n + 2) → AlgebraicClosure K, (∀ i, aeval x (pderiv i F) = 0) → x = 0) →
  ∀ i, P.w248041 1 0 (X.z i / eval₂ X.ι X.z (pderiv (Fin.last _) F))

def w714586 : Prop := w794844 → w794233 → w649720 → w230243 → w038804

theorem w364928 (cover : w203079) (w483221 : w311242) (sum : w739761) (count : w919304)
    (w382262 : w481073) (w498829 : w908754) : w801586 ∧ w764226 :=
  w498829 count (w382262 cover w483221 sum count)

theorem w131743 (pair : w684872) (glue : w728003) : w445758 := glue pair

theorem w573273 (points : w794844) (prime : w794233) (model : w649720)
    (residue : w230243) (glue : w714586) : w038804 := glue points prime model residue

end w439130.V.w874488
