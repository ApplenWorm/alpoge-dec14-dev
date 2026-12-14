import P.M72798
import P.M12990
import P.M76847
import P.M17190

noncomputable section

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder

namespace w439130.w705092.w303889
open w541206 w742786
open w772194 (v506607 w142498)

section
variable {g : ℕ} {A : Subalgebra ℂ ℂ⸨X⸩}

abbrev w107538 (y : ℂ⸨X⸩) : ℂ⸨X⸩ := LaurentSeries.derivative ℂ y

def w382262 (A : Subalgebra ℂ ℂ⸨X⸩) : Set ℂ⸨X⸩ := {ω | (∀ n < 0, ω.coeff n = 0) ∧ ∀ y ∈ A, (y * ω).coeff (-1) = 0}

def v585129 (C : w569116 ℂ g) (a : Fin g) : ℕ := Nat.nth (· ∈ C.w658876) a

def v066965 (C : w569116 ℂ g) (a : Fin g) : ℂ⸨X⸩ := HahnSeries.ofPowerSeries ℤ ℂ
  (PowerSeries.mk fun n => (if n + 1 = v585129 C a then 1 else 0) - (C.f (n + 1)).coeff (-(v585129 C a : ℤ)))

def v015178 (C C' : w569116 ℂ g) : ℂ := (Matrix.of fun a b => (v066965 C a).coeff (v585129 C' b - 1 : ℤ)).det

def w710721 (φ a : A) (D : ℂ[X]) (ω : ℂ⸨X⸩) : Prop := D ≠ 0 ∧ a.1 * w107538 φ.1 = (aeval φ D).1 * ω

def w075430 (φ a : A) (D : ℂ[X]) : ℝ≥0∞ := ∫⁻ T : ℂ, ∑' x : w715738 φ T, ‖x.1 a / D.eval T‖ₑ ^ 2

def w626629 (C : w569116 ℂ g) (H : Matrix (Fin g) (Fin g) ℂ) : Prop := H.PosDef ∧ ∀ (c : Fin g → ℂ) (φ a : C.ring)
  (D : ℂ[X]), φ.1.order < 0 → w710721 φ a D (∑ i, c i • v066965 C i) → w075430 φ a D = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re

end

def w527779 : Prop := ∀ (g : ℕ) (C : w569116 ℂ g), C.v225906 →
  (∀ a b, (v066965 C a).coeff (v585129 C b - 1 : ℤ) = if a = b then 1 else 0) ∧
  (∀ ω : ℂ⸨X⸩, ω ∈ w382262 C.ring ↔ ω = ∑ a, ω.coeff (v585129 C a - 1 : ℤ) • v066965 C a) ∧
  (∑ a, v585129 C a = ∑ i ∈ C.w658876, i ∧ StrictMono (v585129 C) ∧ range (v585129 C) = C.w658876) ∧
  ∀ (C' : w569116 ℂ g) (μ : ℂˣ) Φ, C.v463352 C' μ Φ → (∀ y, w107538 (Φ y) = Φ (w107538 y) * w107538 (Φ (HahnSeries.single 1 1))) ∧
    ∀ ω ∈ w382262 C.ring, Φ ω * w107538 (Φ (HahnSeries.single 1 1)) ∈ w382262 C'.ring

def w002128 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f y : A), w060579 A γ → 0 < k → w371391 k φ.1 →
  w371391 (k + 1) f.1 → ∃ Q : ℂ[X], (∀ T, (w715738 φ T).ncard = k → ∑ᶠ x ∈ w715738 φ T, x y = Q.eval T) ∧
    ∀ n : ℤ, (y.1 * w107538 φ.1 * φ.1 ^ (-n - 1)).coeff (-1) = if 0 ≤ n then -Q.coeff n.toNat else 0

def v610620 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f : A) (ω : ℂ⸨X⸩), w060579 A γ → 0 < k → w371391 k φ.1 →
  w371391 (k + 1) f.1 → ((∀ y ∈ A, (y * ω).coeff (-1) = 0) → (∀ D, w184541 k φ D → ∃ a, w710721 φ a D ω) ∧
    ∀ a D y, w710721 φ a D ω → ∃ Q : ℂ[X], Q.coeff 0 = -(y.1 * ω / φ.1).coeff (-1) ∧
      ∀ᶠ T in cofinite, ∑ᶠ x ∈ w715738 φ T, x y * x a = D.eval T * Q.eval T) ∧
  ∀ a D, w710721 φ a D ω → (∀ y, ∃ Q : ℂ[X], ∀ᶠ T in cofinite, ∑ᶠ x ∈ w715738 φ T, x y * x a = D.eval T * Q.eval T) →
    ∀ y ∈ A, (y * ω).coeff (-1) = 0

def v654409 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k n : ℕ) (φ a : A), w060579 A γ → 0 < k → w371391 k φ.1 → a ≠ 0 →
  a.1.order = -n → ∃ c > (0 : ℝ), ∃ R, ∀ x : A →ₐ[ℂ] ℂ, R < ‖x φ‖ → c * ‖x φ‖ ^ n ≤ ‖x a‖ ^ k ∧ c * ‖x a‖ ^ k ≤ ‖x φ‖ ^ n

def w875643 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ k : ℕ) (φ f a : A) (D : ℂ[X]) (ω : ℂ⸨X⸩), w060579 A γ → 0 < k →
  w371391 k φ.1 → w371391 (k + 1) f.1 → IsIntegrallyClosed A → w710721 φ a D ω → (w075430 φ a D < ⊤ ↔ ω ∈ w382262 A)

def v922250 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (γ : ℕ) (φ a φ' a' : A) (D D' : ℂ[X]) (ω : ℂ⸨X⸩), w060579 A γ →
  IsIntegrallyClosed A → φ.1.order < 0 → φ'.1.order < 0 → w710721 φ a D ω → w710721 φ' a' D' ω →
    w075430 φ a D = w075430 φ' a' D'

def w915377 : Prop := ∀ (g : ℕ) (C : w569116 ℂ g), C.v225906 → IsIntegrallyClosed C.ring → (∃ H, w626629 C H) ∧
  ∀ (C' : w569116 ℂ g) (μ : ℂˣ) Φ H H', C.v307400 → C'.v225906 → C.v463352 C' μ Φ → w626629 C H → w626629 C' H' →
    H.det.re * ‖v015178 C' C‖ ^ 2 = ‖(μ : ℂ)‖ ^ (2 * ∑ a, v585129 C a) * H'.det.re

def w304998 {g : ℕ} (C : ℂ → w569116 ℂ g) : Prop := ∃ r > (0 : ℝ),
  (∀ j w, DifferentiableOn ℂ (fun s => (C s).c j w) (ball 0 r)) ∧ ∀ s ∈ ball (0 : ℂ) r, (C s).w658876 = (C 0).w658876 ∧ (C s).v225906

def w708044 : Prop := ∀ (g : ℕ) (C : ℂ → w569116 ℂ g), 0 < g → w304998 C → ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝 (0 : ℂ),
  ∀ H, w626629 (C s) H → c ≤ H.det.re

def w074647 : Prop := ∀ (g : ℕ) (C C' : ℂ → w569116 ℂ g) (μ : ℂ → ℂˣ) (j w : ℕ), 0 < g → w304998 C' →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (C s).v225906 ∧ (C s).v307400 ∧ (C s).v645707 ∧ (C s).w658876 = (C 0).w658876 ∧
    ∃ Φ, (C s).v463352 (C' s) (μ s) Φ) → AnalyticAt ℂ (fun s => v015178 (C' s) (C 0)) 0 ∧ ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      v015178 (C' s) (C 0) ≠ 0 ∧ ‖(μ s * v015178 (C' s) (C 0)) ^ w * (C s).c j w‖ ≤ M

def w033629 : Prop := ∀ (g N : ℕ) (e : ℤ) (C C' : ℂ → w569116 ℂ g), 0 < g → w887255 C N e C' →
  (∀ s, (C s).v225906 ∧ (C s).v307400 ∧ (C s).v645707 ∧ (C s).w658876 = (C 0).w658876 ∧ IsIntegrallyClosed (C s).ring) →
  ∃ v ≥ (0 : ℝ), (∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C s).c j w‖ * ‖s‖ ^ (w * (e / N + v)) ≤ M) ∧
    ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ H, w626629 (C s) H →
      c * ‖s‖ ^ (2 * ((∑ a, v585129 (C 0) a : ℕ) * (e / N) - v)) ≤ H.det.re

section
variable {B Y : Type}

def w363010 (C : w166840 B 1) (T : w166840 Y 2) (q : Y → B) (x : B) : w166840 Y 1 :=
  ⟨{y ∈ T.Ω | q y = x}, fun y _ => T.p y 1, MvPolynomial.aeval ![MvPolynomial.C (C.p x 0), MvPolynomial.X 0] T.Δ⟩

def v440608 (F : w166840 Y 1) (N : ℕ) : w166840 (Fin N → Y) N :=
  ⟨{y | ∀ j, y j ∈ F.Ω}, fun y j => F.p (y j) 0, ∏ j, MvPolynomial.rename (fun _ => j) F.Δ⟩

def w683153 (C : w166840 B 1) (T : w166840 Y 2) (q : Y → B) (N : ℕ) : w166840 (B × (Fin N → Y)) (N + 1) :=
  ⟨{z | z.1 ∈ C.Ω ∧ ∀ j, z.2 j ∈ T.Ω ∧ q (z.2 j) = z.1}, fun z => Fin.cons (C.p z.1 0) fun j => T.p (z.2 j) 1,
    MvPolynomial.rename (fun _ => 0) C.Δ * ∏ j : Fin N, MvPolynomial.rename ![0, j.succ] T.Δ⟩

def v365672 {g l : ℕ} (F : (Fin (l * g) → Y) → ℂ) (y : Fin g → Y) : ℂ := ∑ σ : Fin l → Equiv.Perm (Fin g),
  (∏ m, (Equiv.Perm.sign (σ m) : ℂ)) * F fun j => y (σ (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2)

variable [TopologicalSpace B] [TopologicalSpace Y]

def w153010 {g : ℕ} (F : w166840 Y 1) (h : Fin g → Y → ℂ) (H : Matrix (Fin g) (Fin g) ℂ) : Prop := H.PosDef ∧
  (∀ i, F.w750543 (h i)) ∧ (∀ f ∈ F.v179057 0, ∃ c : Fin g → ℂ, ∀ y ∈ F.Ω, f y = ∑ i, c i * h i y) ∧
    ∀ c : Fin g → ℂ, F.v296260 (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re

def w686225 (C : w166840 B 1) (T : w166840 Y 2) (q : Y → B) : Prop := C.w169128 ∧ T.w169128 ∧ ContinuousOn q T.Ω ∧
  (∀ y ∈ T.Ω, q y ∈ C.Ω ∧ T.p y 0 = C.p (q y) 0) ∧ ∀ x ∈ C.Ω, (w363010 C T q x).Δ ≠ 0

end

def w045013 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] (U : w166840 X (n + 1)) (t : ℂ), U.w169128 →
  (U.slice (Pi.single 0 t)).Δ ≠ 0 → ∀ f ∈ (U.slice (Pi.single 0 t)).v179057 0,
    ∃ F ∈ U.v179057 fun x => 2 * Real.log (1 + ‖U.p x 0‖ ^ 2), EqOn F f (U.slice (Pi.single 0 t)).Ω

def w477278 : Prop := ∀ (N : ℕ) (B Y : Type) [TopologicalSpace B] [TopologicalSpace Y] (C : w166840 B 1)
  (T : w166840 Y 2) (q : Y → B), w686225 C T q → (w683153 C T q N).w169128 ∧
  (∀ G : B × (Fin N → Y) → ℝ≥0∞, ContinuousOn G (w683153 C T q N).Ω →
    (w683153 C T q N).v296260 G = C.v296260 fun x => (v440608 (w363010 C T q x) N).v296260 fun y => G (x, y)) ∧
  ∀ x ∈ C.Ω, (w363010 C T q x).w169128 ∧ (v440608 (w363010 C T q x) N).w169128 ∧
    ((w683153 C T q N).slice (Pi.single 0 (C.p x 0))).Δ ≠ 0 ∧
    (∀ F, (w683153 C T q N).w750543 F → (v440608 (w363010 C T q x) N).w750543 fun y => F (x, y)) ∧
    ∀ G : B × (Fin N → Y) → ℝ≥0∞, ContinuousOn G (w683153 C T q N).Ω →
      ((w683153 C T q N).slice (Pi.single 0 (C.p x 0))).v296260 G =
        ∑' x' : C.v288850 (C.p x), (v440608 (w363010 C T q x') N).v296260 fun y => G (x', y)

def v490110 : Prop := ∀ (g N : ℕ) (Y : Type) [TopologicalSpace Y] (F : w166840 Y 1) (h : Fin g → Y → ℂ), F.w169128 →
  w153010 F h 1 → (∀ d : (Fin N → Fin g) → ℂ, (v440608 F N).v296260 (fun y => ‖∑ I, d I * ∏ j, h (I j) (y j)‖ₑ ^ 2) =
    ENNReal.ofReal (w142498 d)) ∧ ∀ G, (v440608 F N).w750543 G → (v440608 F N).v296260 (fun y => ‖G y‖ₑ ^ 2) < ⊤ →
      ∃ d : (Fin N → Fin g) → ℂ, ∀ y ∈ (v440608 F N).Ω, G y = ∑ I, d I * ∏ j, h (I j) (y j)

def w273980 : Prop := ∀ (g l : ℕ) (Y : Type) [TopologicalSpace Y] (F : w166840 Y 1) (h : Fin g → Y → ℂ) H, F.w169128 →
  w153010 F h H → (∃ y : Fin g → Y, (∀ j, y j ∈ F.Ω) ∧ (Matrix.of fun i j => h i (y j)).det ≠ 0) ∧
  (v440608 F (l * g)).v296260 (fun y => ‖∏ j, h (finProdFinEquiv.symm j).2 (y j)‖ₑ ^ 2) < ⊤ ∧
  ∀ G, (v440608 F (l * g)).w750543 G → (v440608 F (l * g)).v296260 (fun y => ‖G y‖ₑ ^ 2) < ⊤ → ∃ ξ : ℂ,
    (∀ y : Fin g → Y, (∀ j, y j ∈ F.Ω) → v365672 G y = ξ * (Matrix.of fun i j => h i (y j)).det ^ l) ∧
      ENNReal.ofReal (‖ξ‖ ^ 2 * H.det.re ^ l) ≤ g.factorial ^ l * (v440608 F (l * g)).v296260 fun y => ‖G y‖ₑ ^ 2

def w990694 : Prop := ∀ (g l : ℕ) (B Y : Type) [TopologicalSpace B] [TopologicalSpace Y] (C : w166840 B 1)
  (T : w166840 Y 2) (q : Y → B) (h : Fin g → Y → ℂ) (H : B → Matrix (Fin g) (Fin g) ℂ), w686225 C T q →
  (∀ i, T.w750543 (h i)) → (∀ x ∈ C.Ω, w153010 (w363010 C T q x) h (H x)) → ∀ t, ∃ ξ, C.w750543 ξ ∧ (∀ x ∈ C.v288850 t, ξ x = 1) ∧
    C.v296260 (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * (H x).det.re ^ l / (1 + w142498 (C.p x)) ^ 2)) < ⊤

def v939668 : Prop := ∀ (B : Type) [TopologicalSpace B] (C : w166840 B 1) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ)
  (σ : Fin k → ℂ → B) (r : ℝ) (G : B → ℝ) (a : Fin k → ℝ), C.w169128 → C.w038698 β e σ r →
  (∀ i, ∃ c > (0 : ℝ), ∀ᶠ s in 𝓝[≠] (0 : ℂ), c * ‖s‖ ^ (2 * a i) ≤ G (σ i s)) → (∀ (l : ℕ) t, ∃ ξ, C.w750543 ξ ∧
    (∀ x ∈ C.v288850 t, ξ x = 1) ∧ C.v296260 (fun x => ENNReal.ofReal (‖ξ x‖ ^ 2 * G x ^ l / (1 + w142498 (C.p x)) ^ 2)) < ⊤) →
    0 ≤ ∑ i, a i

def w457547 : Prop := ∀ (g k : ℕ) (C : w569116 ℂ g) (φ f : C.ring) (a : Fin g → C.ring) (D : ℂ[X]) H (Y : Type)
  [TopologicalSpace Y] (F : w166840 Y 1) (x : Y → C.ring →ₐ[ℂ] ℂ) (h : Fin g → Y → ℂ), C.v225906 →
  IsIntegrallyClosed C.ring → 0 < k → w371391 k φ.1 → w371391 (k + 1) f.1 → (∀ i, w710721 φ (a i) D (v066965 C i)) →
  w626629 C H → F.w169128 → (∀ T, MvPolynomial.eval T F.Δ ≠ 0 → BijOn x (F.v288850 T) (w715738 φ (T 0))) →
  F.w418478 (fun y => x y f) → (∀ i, F.w750543 (h i) ∧ ∀ y ∈ F.Ω, h i y = x y (a i) / D.eval (F.p y 0)) → w153010 F h H

def w291194 : Prop := ∀ (g : ℕ) (B : Type) [TopologicalSpace B] (U : w166840 B 1) (C : B → w569116 ℂ g) (G : Finset ℕ),
  0 < g → U.w169128 → (∀ x, (C x).v225906 ∧ (C x).v645707 ∧ (C x).w658876 = G ∧ IsIntegrallyClosed (C x).ring) →
  (∀ j w, U.w418478 fun x => (C x).c j w) → ∃ (T : w166840 (B × ℂ × ℂ) 2) (h : Fin g → B × ℂ × ℂ → ℂ),
    w686225 U T Prod.fst ∧ (∀ i, T.w750543 (h i)) ∧ ∀ x ∈ U.Ω, ∀ H, w626629 (C x) H → w153010 (w363010 U T Prod.fst x) h H

def w294815 : Prop := ∀ (k d m : ℕ) (B : Type) [TopologicalSpace B] (U : w166840 B 1) (u : B → w209440 k d)
  (E : Fin (m + 1) → B → ℂ), 0 < k → U.w169128 → (∀ i, U.w418478 fun x => (u x).1 i) → (∀ i, U.w418478 (E i)) →
  (∀ x ∈ U.Ω, (∃ i, E i x ≠ 0) ∧ ∀ T : ℂ, ∑ i, E i x * T ^ (i : ℕ) ≠ 0 → ((u x).F T).Separable) →
  ∃ T : w166840 (B × ℂ × ℂ) 2, w686225 U T Prod.fst ∧ (∀ z, T.p z = ![U.p z.1 0, z.2.1]) ∧ (T.w418478 fun z => z.2.2) ∧
    (∀ f, U.w750543 f → T.w750543 fun z => f z.1) ∧ (∀ z ∈ T.Ω, ∑ i, E i z.1 * z.2.1 ^ (i : ℕ) ≠ 0) ∧
    T.Ω = {z | z.1 ∈ U.Ω ∧ MvPolynomial.eval (T.p z) T.Δ ≠ 0 ∧ ((u z.1).F z.2.1).IsRoot z.2.2}

def w913547 : Prop := ∀ (g : ℕ) (B : Type) [TopologicalSpace B] (U : w166840 B 1) (C : B → w569116 ℂ g) (G : Finset ℕ)
  (ψ : B → ℝ) (k : ℕ) (β : Fin k → Option ℂ) (e : Fin k → ℕ) (σ : Fin k → ℂ → B) (r : ℝ), U.w169128 →
  U.w038698 β e σ r → w035260 U C G ψ → ∃ b v : Fin k → ℝ, ∑ i, v i ≤ (∑ i ∈ G, i : ℕ) * ∑ i, b i ∧ ∀ i, 0 ≤ v i ∧
    w253765 (σ i) ψ (-b i) ∧ ∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ i s)).c j w‖ * ‖s‖ ^ (w * (b i + v i)) ≤ M

structure w900437 : Prop where
  w357698 : w742786.w325526
  w340082 : w742786.w223670
  w474180 : w742786.w443776
  w670793 : w742786.w042939
  lattice : w742786.v973028
  w832548 : w742786.w414254
  family : w742786.v861911
  w551642 : w742786.w396321
  w918602 : w742786.v125222
  w064923 : w742786.w735304
  w700253 : w541206.w857110
  root : w541206.v375591
  w814691 : w541206.w589792
  normalForm : w541206.v092584
  w793905 : w541206.w032881
  w019635 : v028199.w899838
  w085301 : v028199.w015050
  w772576 : v262492.w696459
  dual : v262492.Dual
  w454279 : w345582

def w777522 : Prop := w900437 → w527779

def w644445 : Prop := w900437 → w002128

def w644522 : Prop := w900437 → w002128 → v610620

def w412573 : Prop := w900437 → v654409

def w464345 : Prop := v602443 → w900437 → v610620 → v654409 → w875643

def w415990 : Prop := v602443 → w900437 → v922250

def w579643 : Prop := v602443 → w900437 → w527779 → v610620 → w875643 → v922250 → w915377

def w791834 : Prop := v602443 → w900437 → w527779 → v610620 → w708044

def w370997 : Prop := w900437 → w527779 → w074647

def w244841 : Prop := w915377 → w708044 → w074647 → w033629

def w156229 : Prop := v602443 → v938478 → w045013

def w009065 : Prop := v602443 → w477278

def w764208 : Prop := v602443 → v490110

def w508157 : Prop := v602443 → v490110 → w273980

def w797463 : Prop := v602443 → w045013 → w477278 → w273980 → w990694

def w206405 : Prop := v602443 → v939668

def w185006 : Prop := v602443 → w900437 → w527779 → w875643 → w457547

def w551783 : Prop := v602443 → w294815

def w490095 : Prop := v602443 → w900437 → w527779 → v610620 → w477278 → w457547 → w294815 → w291194

def w954935 : Prop := v602443 → w527779 → w915377 → w033629 → w990694 → v939668 → w291194 → w913547

def w606000 : Prop := v602443 → w900437 → w913547 → w801400

def w129365 : Prop := v602443 → w913547 → w778971

structure w836271 : Prop where
  w603025 : w777522
  w595405 : w644445
  w055158 : w644522
  w127987 : w412573
  w510995 : w464345
  w096544 : w415990
  w276170 : w579643
  w870754 : w791834
  w961821 : w370997
  w688126 : w244841
  w352516 : w156229
  w381626 : w009065
  tensor : w764208
  w865282 : w508157
  w113644 : w797463
  positive : w206405
  w054537 : w185006
  w290859 : w551783
  w901120 : w490095
  w481695 : w954935
  w016811 : w606000
  w488748 : w129365

theorem w836271.top (s : w836271) (l : v602443) (e : w900437) (x : v938478) :
    w801400 ∧ w778971 := by
  have w603025 := s.w603025 e
  have w595405 := s.w595405 e
  have w055158 := s.w055158 e w595405
  have w127987 := s.w127987 e
  have w510995 := s.w510995 l e w055158 w127987
  have w096544 := s.w096544 l e
  have w276170 := s.w276170 l e w603025 w055158 w510995 w096544
  have w870754 := s.w870754 l e w603025 w055158
  have w961821 := s.w961821 e w603025
  have w688126 := s.w688126 w276170 w870754 w961821
  have w352516 := s.w352516 l x
  have w381626 := s.w381626 l
  have tensor := s.tensor l
  have w865282 := s.w865282 l tensor
  have w113644 := s.w113644 l w352516 w381626 w865282
  have positive := s.positive l
  have w054537 := s.w054537 l e w603025 w510995
  have w290859 := s.w290859 l
  have w901120 := s.w901120 l e w603025 w055158 w381626 w054537 w290859
  have w481695 := s.w481695 l w603025 w276170 w688126 w113644 positive w901120
  have w016811 := s.w016811 l e w481695
  have w488748 := s.w488748 l w481695
  exact ⟨w016811, w488748⟩

end w439130.w705092.w303889
