import P.M72587
import P.M34108
import P.M70210
import P.M84298

open scoped BigOperators
noncomputable section
namespace w439130.Flat.One
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 w439130.w906888 Module IsDedekindDomain
open w439130.w000119 w439130.w000119.v692232
open w357961.w080701 (w702044)

abbrev v943885 (r : ℕ) : Type := Fin 3 × Option (Fin (r ^ 2))
abbrev w667447 (r : ℕ) : Type := Fin 2 ⊕ v943885 r × Fin 3
def v485831 : Fin 3 → ℤ := ![0, 1, -1]
def v532100 {R : Type} [CommRing R] (j : Fin 3) (a b : R) : R := b - v485831 j * a
namespace v943885
variable {r : ℕ} (f : v943885 r)
def e : ℕ := f.2.elim r (· + 1)
def v668546 : Fin 3 → ℕ := f.2.elim ![1, 2, r + 1] fun _ => ![4, 8 * f.e + 9, 12 * f.e + 8]
def v748800 : MvPolynomial (w667447 r) ℤ :=
  X (.inr (f, 2)) * v532100 f.1 (X (.inl 0)) (X (.inl 1)) - X (.inr (f, 0)) ^ f.e * X (.inr (f, 1))
def w464261 (s l m : ℕ) : ℕ := w355979 m * ((f.e - 1) * l - s * f.e) - (f.e + m + 1)
end v943885
def v668546 (r : ℕ) : w667447 r → ℕ := Sum.elim (fun _ => 1) fun x => x.1.v668546 x.2
structure v696127 {F : Type} [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) : Prop where
  eq : 2 * x * b = (b - a : 𝓞 F) ∧ ∀ j, v532100 j a b ≠ 0
  mem : Δ ∣ a ∧ Δ ∣ b ∧ Δ ≠ 0 ∧ 32 * (w168457 Δ + Real.log (3 * w640820 F)) ≤ θ
  le : w168457 a ≤ θ ∧ ∀ j, w168457 (v532100 j a b) ≤ θ
  ge : ∀ v : InfinitePlace F, Real.exp (θ - 5) ≤ max (v a) (v b)
def w813601 {F : Type} [Field F] [NumberField F] {r : ℕ} (f : v943885 r) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (t : Fin 3 → 𝓞 F) :
    Prop := (∀ i, t i ≠ 0 ∧ Δ ∣ t i ∧ w168457 (t i) ≤ f.v668546 i * θ) ∧ t 2 * v532100 f.1 a b = t 0 ^ f.e * t 1

def w154991 : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (f : v943885 r) (P : v129527 (w702044 p) (w158898 2 (m + 1))), 1 ≤ r →
  4 * (r ^ 2 + 2) * w839360 s l m + 1 ≤ k → P ∈ w922033 p (w702044 p) m (fun j => (v485831 j : v608917 p)) (r ^ 2) l (w355979 m) s →
  w011663 p (m + 1) k v943885.v748800 (v668546 r) (X (.inr (f, 2)) ^ w839360 s l m)
    (fun _ : Unit => X (.inr (f, 0)) ^ f.w464261 s l m) (fun _ => f.w464261 s l m * f.v668546 0) Finset.univ
    (v258190 s l m + w839360 s l m * f.v668546 2)
    (ev (w702044 p) (w158898 2 (m + 1)) (fun i => w317477 p (fun _ : w667447 r => m + 1) (w702044 p) (.inl i)) P)
def v304901 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (ν : ℝ), x ≠ 0 → x ≠ 1 → Δ ≠ 0 →
  4 * (w168457 Δ + Real.log (3 * w640820 F)) ≤ ν → 8 * ν ≤ w351061.ht x → ∃ a b, v696127 x Δ (w351061.ht x + ν) a b ∧
    Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * (ν + 1)
def w365438 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (f : v943885 r)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (y : HeightOneSpectrum (𝓞 F) → ℕ), v696127 x Δ θ a b → f.2.isSome →
  (∀ v ∈ S, 0 < y v ∧ v121985 v Δ ≤ y v ∧ f.e * y v ≤ v121985 v (v532100 f.1 a b)) →
  ∃ t, w813601 f Δ θ a b t ∧ ∀ v ∈ S, v121985 v (t 0) = y v ∧ v121985 v (t 2) = v121985 v Δ
def w217262 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (j : Fin 3),
  2 ≤ r → 4 * r ≤ θ → v696127 x Δ θ a b → ∃ t, w813601 ((j, none) : v943885 r) Δ θ a b t ∧ ∀ v : InfinitePlace F,
    r * Real.log (v (t 0)) ≤ (r - 1) * θ + Real.log (v ((v532100 j a b : 𝓞 F) : F)) ∧ (r + 1) * θ - 2 * r ≤ Real.log (v (t 2))
def w043450 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F), v696127 x Δ θ a b →
  ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (j : HeightOneSpectrum (𝓞 F) → Fin 3) (j' : InfinitePlace F → Fin 3),
    let G := ∑ v ∈ S, v121985 v (v532100 (j v) a b) * v296260 v +
      ∑ v : InfinitePlace F, v.mult * (θ - Real.log (v ((v532100 (j' v) a b : 𝓞 F) : F)))
    finrank ℚ F * (3 * w351061.ht x - 20) ≤ G ∧ G ≤ finrank ℚ F * (3 * θ) ∧
    ∑ v ∈ S, v296260 v ≤ finrank ℚ F * w351061.w647290 x ∧ ∑ v ∈ S, v121985 v Δ * v296260 v ≤ finrank ℚ F * w168457 Δ

def w484530 (t : ℕ) : ℕ := w265872 3 t
def v563674 (t : ℕ) : ℕ := w246861 (w697493 3) 3 t
def order (t : ℕ) : ℕ := w671148 3 (v563674 t) + 1
def v655071 (t : ℕ) : ℕ := max (10 * w484530 t ^ 2) (order t)
def v838020 (t : ℕ) : ℕ :=
  20 * w484530 t ^ 2 * w839360 (w697493 3) (v563674 t) (w671148 3 (v563674 t)) + w634447 3 (v563674 t)
def v455516 (t : ℕ) : ℕ := w484530 t * (w484530 t ^ 2 + order t)
def w041309 : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (t : ℕ), x ≠ 0 → x ≠ 1 →
  v455516 t * w399445 (order t) F ≤ w351061.ht x → w351061.w647290 x ≤ (1 - 1 / (t + 1)) * w351061.ht x →
  ∃ c : v748001 F (order t) (v838020 t) (w667447 (w484530 t)) (v943885 (w484530 t)) (v943885 (w484530 t)) Unit,
    w351061.ht x ≤ c.θ ∧ c.w744949 .inl ∧ ∀ (p : ℕ) [Fact p.Prime], v838020 t < p →
      ∃ (h : MvPolynomial (Fin 2) (w702044 p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ v838020 t ∧
        w199037 p (fun _ : w667447 (w484530 t) => order t) (w702044 p) (rename .inl h) ∈
          Submodule.span (w702044 p) {P | c.w779492 p P} * w271546 p _ (w702044 p) 1 (v838020 t)
def w070576 (t : ℕ) : ℕ := 40 * order (t + 1) ^ 3 * v455516 (t + 1)

def w769395 : Prop := w890842 → v304901
def w988227 : Prop := v033979.w041269 → w365438
def w686136 : Prop := w890842 → w217262
def w274618 : Prop := w701375 → v304901 → w365438 → w217262 → w043450 → w154991 →
  w316428 3 (w697493 3) (w671148 3) (w634447 3) → w041309
def w476934 : Prop := w041309 → ∀ (E : ℕ → ℕ) (C : ℕ → ℕ → ℕ), (∀ t, 2 ≤ E t) →
  (∀ t, w953520 (E t) (order (t + 1)) (v655071 (t + 1)) (C t)) →
  w915987 w070576 (fun t => C t (v838020 (t + 1)) + w070576 t) E
def w874900 : Prop := ∀ t, w070576 t ≤ 2 ^ (2 ^ 13 * (t + 2))

end w439130.Flat.One
