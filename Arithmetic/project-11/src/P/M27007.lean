import P.M45421
import P.M16595
import P.M76479
import P.M82343

noncomputable section

namespace w403962.w003258

open _root_.w351061 NumberField Height MvPolynomial Module
open Fintype (card)

variable (G : ℕ → ℕ)

def _root_.w439130.V.w618655.w798481.w338281 : Prop :=
  ∀ (g : ℕ) (σ ν κ : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype κ]
    (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) (p q : κ → MvPolynomial (σ ⊕ ν) ℤ),
    card (σ ⊕ ν) + card κ ≤ g → (∀ i, w439130.V.w618655.v992012 g (ρ i)) →
    (∀ k, w439130.V.w618655.v992012 g (p k) ∧ w439130.V.w618655.v992012 g (q k)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F) (u : κ → F)
      (v' : σ → κ → F), w439130.V.w618655.v732650 ρ x v →
      (∀ k, aeval x (q k) ≠ 0 ∧ aeval x (q k) * u k = aeval x (p k)) →
      (∀ s k, aeval x (q k) * v' s k =
        ∑ l, v s l * (aeval x (pderiv l (p k)) - aeval x (pderiv l (q k)) * u k)) →
      w439130.V.w618655.w536890 (G g) (x ∘ .inl) ∨
      ∀ (a : InfinitePlace F → σ → κ) (b : FinitePlace F → σ → κ),
        (∀ w, w439130.V.w618655.w015344 u v' (a w) ≠ 0) → (∀ w, w439130.V.w618655.w015344 u v' (b w) ≠ 0) →
        w439130.V.w449595 (w439130.V.w618655.w015344 u v') (fun I s => u (I s)) a b ≤
          (1 / (g + 1) : ℝ) * ∑ l, logHeight₁ (x l) +
            G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.w439130.V.w618655.w798481.w044721 : Prop :=
  ∀ (S : v878938.System) (lead : S.B → S.σ), S.w892719 lead →
    ∀ (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F),
      S.w397901 x v → S.w029680 lead x →
      ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
        (∀ w, S.w933992 lead x v (a w) ≠ 0) ∧
        (∀ w, S.w933992 lead x v (b w) ≠ 0) ∧
        logHeight (S.w349835 v) ≤
          w439130.V.w449595 (S.w933992 lead x v) (S.w955828 lead x) a b +
          ∑ s, w313156.w485692 S.β x (S.β (.inl s)) + G (card (S.σ ⊕ S.ν)) * finrank ℚ F

def _root_.w439130.V.w618655.w798481.w768123 : Prop :=
  ∀ (S : v878938.System) (lead : S.B → S.σ) (g : ℕ), S.w892719 lead → card S.σ ≤ g →
    ∀ (F : Type) [Field F] (x : S.σ ⊕ S.ν → F), S.w029680 lead x →
      (w439130.V.w618655.w536890 g fun t : S.v810589 lead => x (.inl t)) → S.w536890 (G g) x

def w776612 : Prop :=
  ∀ (S : v878938.System) (lead : S.B → S.σ) (n : ℕ), S.w892719 lead → card (S.σ ⊕ S.ν) ≤ n →
    (∀ i, w313156.v721114 S.β n (S.ρ i)) → S.w074647 lead (1 / (n + 1)) (G n) fun d => G (n + d)

def _root_.w439130.V.w618655.w798481.w682428 : Prop :=
  ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
    card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ w439130.V.w618655.v992012 g (f k)) →
    (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
      ∃ (M R : ℕ) (a : ι → κ → MvPolynomial ι ℤ), 0 < R ∧ R ≤ G g ∧
        ∀ i, (∀ k, (a i k).IsHomogeneous M ∧ w439130.V.w618655.v992012 (G g) (a i k)) ∧
          ∑ k, a i k * f k = C (R : ℤ) * X i ^ (M + m)

def _root_.w439130.V.w618655.w798481.w788424 : Prop :=
  ∀ (g m : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (f : κ → MvPolynomial ι ℤ),
    card ι + card κ + m ≤ g → (∀ k, (f k).IsHomogeneous m ∧ w439130.V.w618655.v992012 g (f k)) →
    (∀ x : ι → AlgebraicClosure ℚ, (∀ k, aeval x (f k) = 0) → x = 0) →
      ∀ (F : Type) [Field F] [NumberField F] (x : ι → F),
        m * logHeight x ≤ logHeight (fun k => aeval x (f k)) + G g * finrank ℚ F

def _root_.w439130.V.w618655.w798481.w360299 (P : Pair) (T : Fin P.n → Fin (P.M + 1)) : Prop :=
  ∀ i j, P.w107538 j (P.x (T i)) = if i = j then 1 else 0

def _root_.w439130.V.w618655.w798481.w998252 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (B : Type) [Fintype B]
    (u : B → Fin P.n → P.K), w439130.V.w618655.w260337 g P T → w439130.V.w618655.w798481.w360299 P T →
    card B ≤ g → (∀ β i, w439130.V.w618655.w913216 g P.x (u β i)) → (∀ β, P.w965591 (u β) ≠ 0) →
    ∃ 𝒢 : Finset P.K, w439130.V.w618655.Field.w133511 (G g) (P.x ∘ T) 𝒢 ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : w439130.V.v294081 P.K F), (∀ f ∈ 𝒢, f ∈ z.A) →
        (w439130.V.w618655.w536890 (G g) fun i => z.val (P.x (T i))) ∨ ∀ a b,
          w439130.V.w449595 (fun β => z.val (P.w965591 (u β))) (fun β i => z.val (u β i)) a b ≤
            (1 / (g + 1) : ℝ) * logHeight (fun i => z.val (P.x i)) +
              G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w766850 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : w439130.V.w874488.v748001 P m k f), f ≠ 0 → w439130.V.w618655.w260337 g P T →
    w439130.V.w618655.w798481.w360299 P T → w439130.V.w618655.w855163 g 𝒞 →
    ∃ (n R : ℕ) (u : Fin n → Fin P.n → P.K) (𝒢 : Finset P.K), n + R ≤ G g ∧
      w439130.V.w618655.Field.w133511 (G g) (P.x ∘ T) 𝒢 ∧ (∀ i, f i ∈ 𝒢) ∧ 0 < R ∧
      (∀ a i, w439130.V.w618655.w913216 g P.x (u a i)) ∧
      (∀ a, P.w965591 (u a) ≠ 0) ∧
      ∀ (F : Type) [Field F] [NumberField F] (z : w439130.V.v294081 P.K F), (∀ y ∈ 𝒢, y ∈ z.A) →
        (fun i => z.val (f i)) ≠ 0 ∧ (∀ a, z.val (P.w965591 (u a)) ≠ 0) ∧
        (∀ a i, z.val (u a i) ≠ 0) ∧ (∃ j, aeval (fun b => z.val (P.x b)) (P.g j) ≠ 0) ∧
        ∃ (w636813 : Fin m → InfinitePlace F → Fin n) (w348315 : Fin m → FinitePlace F → Fin n),
          w439130.V.w874488.w691286 k R (fun i => z.val (f i)) (fun b => z.val (P.x b))
            (fun a => z.val (P.w965591 (u a))) (fun a i => z.val (u a i))
            (w439130.V.w874488.w621167 P fun b => z.val (P.x b)) w636813 w348315

def w207743 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (𝒞 : w439130.V.w874488.v748001 P m k f) (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
    w439130.V.w618655.w798481.w360299 P T → w439130.V.w618655.w260337 g P T → w439130.V.w618655.w855163 g 𝒞 →
    (∀ i, w439130.V.w618655.v992012 g (p i)) →
    (∀ i, q * f i = aeval P.x (p i)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w439130.V.w618655.w440010 P.x y →
      w439130.V.w618655.w536890 (G g) (y ∘ T) ∨
        logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.w372658 y +
          (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
            G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.w439130.V.w618655.w805659.w210951 : Prop :=
  ∀ (g : ℕ) (F τ : Type) [Field F] [NumberField F] [Fintype τ] (w : τ → F) (x : F)
    (R : Polynomial (MvPolynomial τ ℤ)), w439130.V.w618655.w596923 g R →
    (∃ k, aeval w (R.coeff k) ≠ 0) →
    R.eval₂ (aeval w).toRingHom x = 0 → ht x ≤ G g * (1 + ∑ l, ht (w l))

def _root_.w439130.V.w618655.w805659.w797880 : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (f : Fin (P.n + 1) → P.K),
    w439130.V.w618655.w260337 g P T → (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, w439130.V.w618655.w913216 g P.x (f i / f 0)) →
    ∃ (p : Fin (P.n + 1) → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K),
      (∀ i, w439130.V.w618655.v992012 (G g) (p i) ∧ q * f i = aeval P.x (p i)) ∧
      ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w439130.V.w618655.w440010 P.x y →
        w439130.V.w618655.w536890 (G g) (y ∘ T) ∨
          logHeight y ≤ G g * (finrank ℚ F + logHeight fun i => aeval y (p i))

def _root_.w439130.V.w618655.w805659.w602274 (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K)
    (𝒞 : w439130.V.w874488.v748001 P m 0 f), w439130.V.w618655.w260337 g P T → w439130.V.w618655.w855163 g 𝒞 →
    (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, w439130.V.w618655.w913216 g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w439130.V.w618655.w440010 P.x y →
      w439130.V.w618655.w536890 (e g) (y ∘ T) ∨
        logHeight y / finrank ℚ F ≤
          e g * P.w372658 y + C g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def _root_.w439130.V.w618655.w805659.w709527 (A e : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m : ℕ) (f : Fin (P.n + 1) → P.K)
    (𝒞 : w439130.V.w874488.v748001 P m 0 f), w439130.V.w618655.w260337 g P T → w439130.V.w618655.w855163 g 𝒞 →
    (AlgebraicIndependent ℚ fun i : Fin P.n => f i.succ / f 0) →
    (∀ i, w439130.V.w618655.w913216 g P.x (f i / f 0)) →
    ∀ (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F), w439130.V.w618655.w440010 P.x y →
      w439130.V.w618655.w536890 (e (g + finrank ℚ F)) (y ∘ T) ∨ logHeight y / finrank ℚ F ≤
        A g * (P.w372658 y + Real.log |(discr F : ℝ)| / finrank ℚ F) + e (g + finrank ℚ F)

end w403962.w003258
