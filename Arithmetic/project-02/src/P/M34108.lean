import P.M80082
import P.M08416
import P.M51186

open scoped BigOperators
noncomputable section
namespace w439130.Flat.v033979
open MvPolynomial NumberField v896959 w439130.w906888 Module IsDedekindDomain

section Defs
variable {F : Type} [Field F] [NumberField F]
def w563511 (v : HeightOneSpectrum (𝓞 F)) : ℕ := multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
structure v696127 (x : F) (θ : ℝ) (a b : 𝓞 F) : Prop where
  eq : x * ((a + b : 𝓞 F) : F) = a ∧ a * b * (a + b) ≠ 0
  mem : a ∈ w569765 F ∧ b ∈ w569765 F
  le : w168457 a ≤ θ ∧ w168457 b ≤ θ ∧ w168457 (a + b) ≤ θ ∧ w399445 2 F ≤ θ
  ge : ∀ v : InfinitePlace F, Real.exp (θ - 3) ≤ max (v a) (v b)
def w420708 {r : ℕ} (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) : w667447 r → 𝓞 F := Sum.elim ![a, b] fun x => t x.2
structure w813601 {r : ℕ} (f : v943885 r) (θ : ℝ) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) : Prop where
  flat : t 3 = 1 ∧ ∀ i, w780992 2 (t i) ∧ w168457 (t i) ≤ f.v668546 i * θ
  rel : aeval (w420708 a b t) f.v748800 = 0
  form : ∀ s, aeval (w420708 a b t) (f.v489398 s) ≠ 0 ∧ w168457 (aeval (w420708 a b t) (f.v489398 s)) ≤ f.w393435 s * θ
def w893233 {r : ℕ} (f : v943885 r) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (s : Fin 6) : ℝ :=
  v121985 v (aeval (w420708 a b t) (f.v489398 s))
def w570704 {r : ℕ} (f : v943885 r) (θ : ℝ) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) (v : InfinitePlace F) (s : Fin 6) : ℝ :=
  f.w393435 s * θ - Real.log (v ((aeval (w420708 a b t) (f.v489398 s) : 𝓞 F) : F))
end Defs
def w077896 {r : ℕ} (f : v943885 r) (m δ y : ℕ) : Prop := f.isLeft ∧ δ + 1 ≤ f.e * y ∧ y ≤ max m (δ + 1) ∧
  if f.shift then m = 0 ∧ f.e = δ + 1 ∧ f.k = 1 ∧ y = 1 else f.k * y ≤ m
def w630835 {r : ℕ} (f : v943885 r) (m δ y : ℕ) : ℕ := if f.shift then δ else max (f.e * y) (δ + 1 + m - f.k * y)

def v304901 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ∃ a b, v696127 x (w351061.ht x + w399445 2 F) a b
def w915604 : Prop := ∀ (r m δ : ℕ) (j : Fin 3), 2 ≤ r → ∃ (f : v943885 r) (y : ℕ), f.v761929 = j ∧ w077896 f m δ y ∧
  r * w630835 f m δ y ≤ r * min m 1 + (r + 2) * δ + m
def w041269 : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
  (c : HeightOneSpectrum (𝓞 F) → 𝓞 F) (e : HeightOneSpectrum (𝓞 F) → ℕ) (I : Ideal (𝓞 F)) (η : F) (ν : ℝ), I ≠ ⊥ →
  ∑ v ∈ S, e v * v296260 v + Real.log (Ideal.absNorm I) + ∑ v : InfinitePlace F, v.mult * Real.posLog (v η) ≤ finrank ℚ F * ν →
  ∃ z : 𝓞 F, z ≠ 0 ∧ (∀ v ∈ S, z - c v ∈ v.asIdeal ^ e v) ∧ (∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ I → z ∈ v.asIdeal ^ j) ∧
    ∀ v : InfinitePlace F, v z * max 1 (v η) ≤ 3 * w640820 F * Real.exp ν
def w365438 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (f : v943885 r)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (m y : HeightOneSpectrum (𝓞 F) → ℕ), v696127 x θ a b → f.isLeft →
  (∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ v121985 v (![a, b, a + b] f.v761929) = v121985 v (![b, a, a] f.v761929) + m v ∧
    w077896 f (m v) (w563511 v) (y v)) → ∃ t, w813601 f θ a b t ∧ ∀ v ∈ S,
    f.w827823 (w893233 f a b t v) (w893233 f a b t v 0 + w893233 f a b t v 1 - w630835 f (m v) (w563511 v) (y v)) ∧
    ∑ s, w893233 f a b t v s ≤ 6 * v121985 v (a * b * (a + b)) + 3 * w630835 f (m v) (w563511 v) (y v)
def w217262 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (j : Fin 3), 2 ≤ r →
  4 * r ≤ θ → v696127 x θ a b → ∃ t, w813601 (.inr j : v943885 r) θ a b t ∧ ∀ v : InfinitePlace F,
    (∀ i, v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
    let o := w570704 (.inr j : v943885 r) θ a b t v
    v943885.w827823 (.inr j : v943885 r) o (o 0 + o 1 - (o 0 / r + 6 * r)) ∧ o 1 ≤ 4 ∧ ∑ s, o s ≤ 3 * o 0 + 20 * r
def w043450 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (j : HeightOneSpectrum (𝓞 F) → Fin 3) (m : HeightOneSpectrum (𝓞 F) → ℕ)
  (j' : InfinitePlace F → Fin 3), v696127 x θ a b → (∀ v, v ∈ S ↔ a * b * (a + b) ∈ v.asIdeal) →
  (∀ v ∈ S, (∀ i, v121985 v (![a, b, a + b] i) ≤ v121985 v (![a, b, a + b] (j v))) ∧
    v121985 v (![a, b, a + b] (j v)) = v121985 v (![b, a, a] (j v)) + m v) →
  (∀ (v : InfinitePlace F) i, v ((![a, b, a + b] (j' v) : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
  let P := ∑ v : InfinitePlace F, v.mult * (θ - Real.log (v ((![a, b, a + b] (j' v) : 𝓞 F) : F)))
  finrank ℚ F * (θ - w351061.ht x - 4) ≤ ∑ v ∈ S, v121985 v (![b, a, a] (j v)) * v296260 v ∧
  finrank ℚ F * (3 * w351061.ht x - 8) ≤ ∑ v ∈ S, m v * v296260 v + P ∧
  ∑ v ∈ S, v121985 v (a * b * (a + b)) * v296260 v + P ≤ finrank ℚ F * (3 * θ) ∧
  ∑ v ∈ S, (min (m v) 1 : ℕ) * v296260 v ≤ finrank ℚ F * w351061.w647290 x ∧
  ∑ v ∈ S, w563511 v * v296260 v ≤ finrank ℚ F * w836812 F

def v440608 (r : ℕ) : ℕ := 10 ^ 5 * r
def w696125 (r : ℕ) : ℕ := (v440608 r * w807820 r + 1) ^ 6
def w041309 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ), 10 ≤ r →
  v696127 x θ a b → θ ≤ 500 * w351061.ht x → 40 * r ^ 2 ≤ w351061.ht x →
  w351061.w647290 x + (1 + 2 / r) * w836812 F ≤ (1 / 2 - 4 / r) * w351061.ht x →
  ∃ c : v748001 F 2 (w696125 r) (w667447 r) (v943885 r) (v943885 r) (Fin 6 → Fin (v440608 r * w807820 r + 1)),
    c.θ = θ ∧ (∀ i, c.z (.inl i) = ![a, b] i ∧ c.w (.inl i) = 1) ∧ ∀ (p : ℕ) [Fact p.Prime], w696125 r < p →
      ∀ (B A : Fin 3 → MvPolynomial (Fin 2) (w357961.w080701.w702044 p)) (P : w090445 p 2 (w667447 r)), (∀ v, w628215 (B v) (A v)) →
      (∀ f : v943885 r, v449027 (B f.v761929) (A f.v761929) (symbol p 2 f.v206528) (symbol p 2 f.snd) = P) → c.w779492 p (P ^ v440608 r)
def w484530 (t : ℕ) : ℕ := 30 * (t + 1)
def w185777 (C : ℕ → ℕ → ℕ) (t : ℕ) : ℕ := C (w696125 (w484530 t)) (w696125 (w484530 t)) + 40 * w484530 t ^ 2

def w769395 : Prop := w890842 → v304901
def w181458 : Prop := w362283 → w041269
def w988227 : Prop := w343613 → w699321 → w332718 → w041269 → w365438
def w686136 : Prop := w343613 → w699321 → w332718 → w890842 → w217262
def w274618 : Prop := w699321 → w332718 → w915604 → w365438 → w217262 → w043450 → w698235 →
  w189600 → w466060 → w041309
def w072243 : Prop := w098176 → v304901 → w041309 → w838412 → ∀ (E : ℕ) (C : ℕ → ℕ → ℕ), 2 ≤ E →
  (∀ a, 3 ≤ a → w516178 E 2 a (C a)) → w780692 (w185777 C) E

end w439130.Flat.v033979
