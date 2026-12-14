module
public import P.M49046
public import P.M54094

@[expose] public section

noncomputable section
namespace w387988.w610544
open Finset NumberField IsDedekindDomain Height Module MvPolynomial w439130.V.w618655 w439130.V.w214750

def w289413 (G : ℕ → ℕ) : Prop := ∀ (g k : ℕ) (f : MvPolynomial (Fin 2) ℤ), 3 * k + 2 ≤ g → v992012 g f →
  ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K ≤ g → ∀ (s a : K) (t : Fin k → K), aeval ![s, a] f = 0 →
    aeval ![s, a] (pderiv 1 f) ≠ 0 → s ≠ 0 → a ≠ 0 → (∀ j, t j ≠ 0 ∧ t j ≠ 1 ∧ a * t j ≠ 1) →
      (w536890 (G g) fun o : Option (Fin k) => o.elim s t) ∨
        w472291 s a t (w006382 s a t / (g + 1) + Real.log |(discr K : ℝ)| + G g)

def w566519 (G : ℕ → ℕ) : Prop := ∀ (e k : ℕ) (K : Type) [Field K] [CharZero K] (U : Finset K), k + 1 ≤ e → G e ≤ #U →
  (∃ s ∈ U, ∃ t : Fin k → K, (∀ j, t j ∈ U) ∧ ¬ w536890 e fun o : Option (Fin k) => o.elim s t) ∧
  ∀ a : K, (∃ t : Fin k → K, (∀ j, t j ∈ U) ∧ ¬ w536890 e fun o : Option (Fin k) => o.elim a t) ∨
    ∃ f : MvPolynomial (Fin 2) ℤ, v992012 (G e) f ∧ ∀ s : K, aeval ![s, a] f = 0 ∧ aeval ![s, a] (pderiv 1 f) ≠ 0

def w513981 (G : ℕ → ℕ) : Prop := ∀ (e : ℕ) (σ : Type) [Fintype σ], Fintype.card σ ≤ e →
  ∃ T : Finset (MvPolynomial σ ℤ), #T ≤ G e ∧ ∀ f, v992012 e f → f ∈ T

def w339979 : Prop := ∀ (K : Type) [Field K] [NumberField K],
  (∀ x : K, x ≠ 0 → ∃ Q : Finset (HeightOneSpectrum (𝓞 K)), (∀ p, p ∈ Q ↔ p.valuation K x ≠ 1) ∧
    ∑ p ∈ Q, w370835 p ≤ 2 * logHeight₁ x) ∧
  ∀ (w199037 : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))), ∀ u ∈ (w313974 w199037 Q).Γ,
    logHeight₁ u ≤ (w313974 w199037 Q).size u

def w446560 : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ u : K,
  (∀ v : InfinitePlace K, v u = 1) → (∀ q : ℚ, u ≠ q) → Real.log |(discr K : ℝ)| ≤ 2 * logHeight₁ u + 2

def w077733 (G : ℕ → ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ (H : ℕ) (U : Finset K),
  (∀ u ∈ U, (∀ v : InfinitePlace K, v u = 1) ∧ logHeight₁ u ≤ H) → #U ≤ G H

def w131419 : Prop := ∀ (K : Type) [Field K] [NumberField K] (w199037 : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K)))
  (S : Finset (w313974 w199037 Q).P) (σ s : K) (k : ℕ) (u : Fin k → K) (E : ℝ), σ ≠ 0 → s ≠ 0 →
  (∀ j, u j ∈ (w313974 w199037 Q).Γ) → w472291 s (σ * w199037 σ) (fun j => u j / σ) E →
    ∑ j, (w313974 w199037 Q).w917848 S σ (u j) ≤
      E + ∑ p ∈ S, (w313974 w199037 Q).w p + 2 * (logHeight₁ σ + logHeight₁ (w199037 σ) + logHeight₁ s)

def w497116 : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 → ∀ (w199037 : K →+* K) (q : ℕ) (V : ℝ)
  (ι : Type) (τ : Finset ι) (z : ι → K) (σ : K), 1 ≤ q → 1 ≤ V → #τ ≤ q → σ = ∑ i ∈ τ, z i →
  (∀ i ∈ τ, z i * w199037 (z i) = 1 ∧ logHeight₁ (z i) ≤ 2 * V) → logHeight₁ σ ≤ 4 * q * V ∧
    logHeight₁ (w199037 σ) ≤ 4 * q * V ∧ logHeight₁ (σ * w199037 σ) ≤ 8 * q * V ∧ ∀ u : K, logHeight₁ u ≤ 2 * V →
      logHeight₁ (u / σ) ≤ 8 * q * V ∧ logHeight₁ (u / σ - 1) ≤ 8 * q * V ∧ logHeight₁ (u * w199037 σ - 1) ≤ 8 * q * V

def w449166 (G : ℕ → ℕ) : Prop := ∀ (K : Type) [Field K] [NumberField K], finrank ℚ K = 2 →
  ∀ (w199037 : K →+* K) (Q : Finset (HeightOneSpectrum (𝓞 K))) (q : ℕ), (w313974 w199037 Q).w133511 q (G q)

def w880574 (S : Finset (ℤ × ℤ)) : Prop := ∃ A B C D E F : ℚ, B ^ 2 < 4 * A * C ∧
  ∀ ξ ∈ S, A * ξ.1 ^ 2 + B * ξ.1 * ξ.2 + C * ξ.2 ^ 2 + D * ξ.1 + E * ξ.2 + F = 0

def w392033 : Prop := ∀ S, w254512 S → w880574 S

def w271448 : Prop := ∀ S, w880574 S → ∃ (K : Type) (_ : Field K) (_ : NumberField K), finrank ℚ K = 2 ∧
  ∃ (w199037 : K →+* K) (φ : ℤ × ℤ →+ K) (c : K), Function.Injective φ ∧
    ∀ ξ ∈ S, (φ ξ - c) * w199037 (φ ξ - c) = 1 ∧ ∀ v : InfinitePlace K, v (φ ξ - c) = 1

def v518328 : Prop := ∀ (K : Type) [AddCommGroup K] (φ : ℤ × ℤ →+ K) (c : K) (S : Finset (ℤ × ℤ)) (A : Finset K)
  (l : ℕ) (L : ℝ), Function.Injective φ → (∀ ξ ∈ S, φ ξ - c ∈ A ∧ -(φ ξ - c) ∈ A) → v475981 (2 * l) A L →
  ∀ b : ℤ × ℤ → ℝ, (∀ ξ, 0 ≤ b ξ) → w075430 l S b ≤ L * (∑ ξ ∈ S, b ξ ^ 2) ^ l

def w227007 : Prop := ∀ (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ), v902823 2 (w884134 S a) = ∑ ξ ∈ S, ‖a ξ‖ ^ 2 ∧
  ∀ l : ℕ, v902823 (2 * l) (w884134 S a) ≤ w075430 l S fun ξ => ‖a ξ‖

def w391677 : Prop := ∀ (f : ℝ → ℝ → ℂ) (S : Finset (ℤ × ℤ)), Continuous (Function.uncurry f) →
  (∀ x y, f (x + 1) y = f x y ∧ f x (y + 1) = f x y) → (∀ ξ ∉ S, w114677 f ξ = 0) →
    f = w884134 S (w114677 f)

def w650946 : Prop := ∀ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] → ∀ F : ℂ → ℂ, ContDiff ℝ 1 F →
  (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → ∀ v : ℂ,
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, fderiv ℝ F (x * ω₁ + y * ω₂) v = 0

open Laplacian in
def v803526 : Prop := ∀ ω₁ ω₂ : ℂ, LinearIndependent ℝ ![ω₁, ω₂] → ∀ (F : ℂ → ℂ) (e : ℂ), ContDiff ℝ 2 F →
  (∀ z, F (z + ω₁) = F z ∧ F (z + ω₂) = F z) → (∀ z, (Δ F) z = e * F z) →
    ∃ S, w254512 S ∧ ∀ ξ ∉ S, w114677 (fun x y => F (x * ω₁ + y * ω₂)) ξ = 0

def w662846 : Prop := w450958 → ∀ G, w291154 G G → w289413 G
def w088292 : Prop := w648276 → ∀ G, w767388 G → w513981 G^[5]
def w290679 : Prop := w648276 → w450958 → ∀ G, w767388 G → w513981 G^[5] → w566519 G^[9]
def w467279 : Prop := w648276 → ∀ G, w767388 G → w077733 G^[9]
def w391140 : Prop := w339979 → w131419
def w049003 : Prop := w648276 → w450958 → w339979 → w446560 → w131419 → w497116 →
  ∀ G, w767388 G → w289413 G → w566519 G^[9] → w077733 G^[9] → w449166 G^[50]
def w479165 : Prop := w648276 → w339979 → w392033 → w271448 → v518328 → w728443 →
  ∀ G, w767388 G → w449166 G^[50] → w763933 G^[90]
def w866437 : Prop := w227007 → ∀ K K' : ℕ → ℕ, (∀ l, K l < K' l) → w763933 K → w232923 K'
def w548679 : Prop := w650946 → v803526
def w908079 : Prop := w227007 → w391677 → v803526 → ∀ K, w232923 K → w129773 K

structure w836271 : Prop where
  w603025 : w527779
  w195320 : w925949
  square : v398232
  w968327 : w968281
  w102475 : w675371
  w004748 : w743711
  cover : v748001
  w867326 : w164579
  w922021 : w122520
  w523297 : w449316
  w919120 : w263866
  w169747 : w430885
  w045436 : w948294
  w399967 : w642028
  w112447 : w800586
  w868834 : w406203
  w392442 : w043738
  w188312 : w892177
  w849280 : w626514
  w139589 : w289137
  w423025 : w152138
  w140088 : w662846
  w762273 : w088292
  w863742 : w290679
  w872210 : w339979
  w981907 : w446560
  w855946 : w467279
  w675121 : w391140
  w746142 : w497116
  w881973 : w049003
  w184454 : w392033
  embed : w271448
  transfer : v518328
  w860251 : w479165
  w256728 : w227007
  w072733 : w866437
  w319702 : w391677
  w834956 : w650946
  w879238 : w548679
  w879400 : w908079

theorem w836271.v038025 (s : w836271) : w728443 :=
  have d := s.w968327 s.square
  s.w423025 s.w195320 (s.w139589 s.w603025 d (s.w004748 s.w102475) s.cover s.w867326 s.w849280
    (s.w188312 (s.w392442 s.w603025 d (s.w868834 (s.w045436 s.w919120 (s.w169747 s.w922021))
      (s.w399967 s.w603025) (s.w112447 s.w603025 d (s.w523297 s.w922021))))))

theorem w836271.w067306 (s : w836271) (w727006 : w648276) (sizes : w450958) {G : ℕ → ℕ} (h : w767388 G)
    (frames : w291154 G G) :
    w763933 (w126701 G) ∧ w232923 (w126701 G) ∧ w129773 (w126701 G) := by
  have w075430 := s.w860251 w727006 s.w872210 s.w184454 s.embed s.transfer s.v038025 G h
    (s.w881973 w727006 sizes s.w872210 s.w981907 (s.w675121 s.w872210) s.w746142 G h
      (s.w140088 sizes G frames) (s.w863742 w727006 sizes G h (s.w762273 w727006 G h))
      (s.w855946 w727006 G h))
  obtain ⟨lt, -, -, mono, -, -, -, -, le, -⟩ := w727006 G h
  have hlt : ∀ l, G^[90] l < w126701 G l := fun l =>
    calc G^[90] l < G^[91] l := by rw [Function.iterate_succ_apply' G 90]; exact lt _
      _ ≤ G^[99 ^ 1] l := mono _ _ _ _ (by norm_num) le_rfl
      _ ≤ w126701 G l := le 1 (by norm_num) l
  have moment := s.w072733 s.w256728 _ _ hlt w075430
  refine ⟨fun l S hS b hb => (w075430 l S hS b hb).trans ?_, moment,
    s.w879400 s.w256728 s.w319702 (s.w879238 s.w834956) _ moment⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hlt l).le) (by positivity)

end w387988.w610544
