import P.M54950
import P.M64596
import P.M73812
import P.M38895

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 w357961.w075803 NumberField w439130.E w439130.E.w541061
open w357961.w560388 (w689164 w816080)
open w357961.w560388.w779380 (w756867)

section Values
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] {dep : ι → ℕ} {p : ℕ} [Fact p.Prime] [NeZero p]
  {W : w080701.w630197 p} {n : ℕ} (ξ : w672285 W n) (Z : A → w131897 → ZMod (p ^ n)) (w : G.w536022 dep → A → v608917 p) (σ : ℝ)
def w130487 (x : G.v995607 dep (ι → v608917 p)) : W.M.Sub Unit :=
  (ξ Z (Matrix.of (G.v099498 dep x.y w)) (G.wt dep x.s x.t)).step (x.β * σ)
def w914613 (s : w816080) {V : Type} (y : V → ι → v608917 p) (x : w689164 (w667447 ι V)) : W.M.Sub Unit :=
  (x.v011456 fun a => G.w816080.S dep s (G.w984794 y a)).eval (w130487 ξ Z w σ)
def w640548 (s : w816080) : ℝ :=
  w919496.rel ((G.w816080.M dep s (V := ι → v608917 p)).eval (w130487 ξ Z w σ))
    ((G.w816080.v129527 dep s (V := ι → v608917 p)).eval (w130487 ξ Z w σ))
end Values

def w680903 (D : ℕ → ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ) (n k : ℕ), Nonempty ι → (∀ l, 0 < dep l ∧ dep l ≤ n) →
    Fintype.card ι ≤ k → n ≤ k → ∃ s : w816080, s.A ≤ D k ∧ s.ε ≤ 1 ∧ s.N ≤ 1 ∧ 1 ≤ D k * s.N ∧
    ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (ζ : w745122 W n) (ξ : w672285 W n) (σ : ℝ) (l : ℝ≥0)
      {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n)) (w : G.w536022 dep → A → v608917 p) {V : Type}
      (y : V → ι → v608917 p), w565755 ζ ξ (σ ^ 2) l → w369767 (fun ω α => Z α ω) → w012146 (Matrix.of w) → D k ≤ σ →
      σ ^ 3 ≤ p → 1 ≤ D k * w640548 ξ Z w σ s ∧ ∀ x x' : w689164 (w667447 ι V), x.v783589 (w667447.v364617 k) → x'.v783589 (w667447.v364617 k) →
        w756867 x + w756867 x' ≤ k →
        |w919496.rel (w914613 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x)
            (w914613 ξ Z w σ s (fun v l => (WittVector.frobenius)^[dep l - 1] (y v l)) x') -
          w640548 ξ Z w σ s * w957111 p dep (s.N * σ) y x x'| ≤ 1 / k * w640548 ξ Z w σ s

def w561528 (F : Type) [Field F] [NumberField F] (T : w673368) (s : w816080) (m Q : ℕ) (J : ℝ) : Prop :=
  ∀ M : 𝓞 F, M ≠ 0 → w370835 M ≤ m * J → ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ 2 * J ^ 10 ∧
    ∀ y e, w639301 T Q J q M y e →
    ∃ L : w182208 T s m (fun v l => w370835 (y v l) / J) (35 * m ^ 3) (1 / (1200 * (m : ℝ) ^ 6)),
      ∃ (p : ℕ) (_ : Fact p.Prime) (_ : NeZero p) (W : w080701.w630197 p) (ζ : w745122 W T.n) (ξ : w672285 W T.n) (σ : ℝ)
        (l : ℝ≥0) (τ : 𝓞 F →+* v608917 p) (A : Type) (_ : Fintype A) (_ : DecidableEq A) (Z : A → w131897 → ZMod (p ^ T.n))
        (w : G.w536022 T.dep → A → v608917 p), p ≠ q ∧ IsUnit (τ M) ∧ w565755 ζ ξ (σ ^ 2) l ∧ w369767 (fun ω α => Z α ω) ∧
        w012146 (Matrix.of w) ∧ (m : ℝ) ≤ σ ∧ σ ^ 3 ≤ p ∧
        ∀ y' : T.V → T.ι → v608917 p, (∀ v l, (q : v608917 p) ^ e v l * y' v l = τ (y v l)) →
          ∀ x ∈ w395860 T s, |w919496.val (x.eval L.val) -
            w919496.val ((x.map (G.v995607.map fun v : w300491 T => y' v.1)).eval (w130487 ξ Z w σ))| ≤
              w756867 x * (1 / (1200 * (m : ℝ) ^ 6))

def w271186 (P : ℕ → ℕ) : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (T : w673368) (s : w816080) (m : ℕ) (J : ℝ), v724991 T s m → w184612 T →
    v088870 (P m) F ≤ J → w561528 F T s m (P m) J

def w861263 : Prop := ∀ D P : ℕ → ℕ, w680903 D → w271186 P → w410218 (w815907 D P)

open Classical in
def w850268 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ), 0 < n → 0 < η → η < 1 / 4 →
    (∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) → (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → w080701.v579514 η l ≤ w080701.lo η l') → 7 ≤ p →
    ∃ 𝒥 : w080701.w090445 W n η Λ, (𝒥.w576916 ∧ w588280 𝒥) ∧ ∀ l : Λ, ∃ S : w080701.w379801 W n l η,
      E.w999802.w875686 S ∧ ∀ (j : Fin n) E, w369767 E →
        𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.v133105 (S.T.G (j + 1) E)

def w954521 : Prop :=
  ∀ {A : v746865} (d : v622112 A) (n : ℕ) (J t : ℝ) (𝔖 : Finset ℝ), 0 < n → 10 ^ 6 * ((w487940 2000 n : ℝ) + 1) ^ 3 ≤ t →
    t ^ (E.w969710.v533259 n * 530) ≤ J → 5 * (2 * Real.log J + 4) ^ n ≤ √t →
    (∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) → 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3 →
    ∃ S : w143928 d n, v037641 S (E.w969710.v533259 n) J t ∧ w524132 n (E.w969710.v533259 n) (E.w969710.v533259 n * 530) S.c₀ J t ∧
      S.sizes = 𝔖 ∧ S.c₀ = 2000 ∧
      ∃ ξ : ∀ P : Nat.Primes, w672285 (p := P) (A.res P) n, ∀ P ∈ S.W, w565755 (S.ζ' P) (ξ P) S.κ' S.lam

def w017983 : Prop := w850268 → w954521

end w439130.w906888
