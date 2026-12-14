import P.M02877
import P.M16871
import P.M12990

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w494574.w570755
open w541206 (w569116 w371391)
open w742786 (v294300 w060579 w475692 v359387 w715738 w486150 shift w531101 w505523)

def w996808 {g n k d : ℕ} (M : v296206 ℂ g n) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ) (u : w490443 k d n) : Prop :=
  (∀ φ f : M.ring, φ.1 = shift M.tow569116 k a → f.1 = shift M.tow569116 (k + 1) a' → w486150 φ f u.1) ∧
    ∀ i, u.2 i = (v080867 (M.val i) (shift M.tow569116 k a), v080867 (M.val i) (shift M.tow569116 (k + 1) a'))

def w926242 : Prop := ∀ k : ℕ, 0 < k → ∃ Θ : MvPolynomial (Option (v167553 k)) ℤ, ∀ (d : ℕ) (u : w209440 k d) (T : ℂ),
  MvPolynomial.aeval (fun o : Option (v167553 k) => o.elim T u.1) Θ ≠ 0 ↔ (u.F T).Separable

def w020006 : Prop := ∀ (g n k d : ℕ) (P : Type) (S : Subalgebra ℂ (P → ℂ)) (G : Finset ℕ) (M : P → v296206 ℂ g n)
  (a : P → Fin k → ℂ) (a' : P → Fin (k + 1) → ℂ), 0 < k → 2 * g ≤ k → d + 1 = 2 * g + k →
  (∀ p, (M p).v225906 ∧ (M p).w658876 = G) → (∀ q, (fun p => (M p).v493246 q) ∈ S) → (∀ j, (fun p => a p j) ∈ S) →
  (∀ j, (fun p => a' p j) ∈ S) → ∃ (u : P → w490443 k d n) (θ : S) (τ : Fin n → S), (∀ i, (fun p => (u p).1.1 i) ∈ S) ∧
    (∀ i, (fun p => (u p).1.2 i) ∈ S) ∧ (∀ i, (fun p => ((u p).2 i).1) ∈ S ∧ (fun p => ((u p).2 i).2) ∈ S) ∧ ∀ p,
      (∀ v, w996808 (M p) (a p) (a' p) v ↔ v = u p) ∧ (θ.1 p ≠ 0 ↔ (u p).w767388) ∧
      ∀ i, ((u p).1.F ((u p).2 i).1).IsRoot ((u p).2 i).2 ∧ ((τ i).1 p ≠ 0 ↔ ((u p).1.F ((u p).2 i).1).Separable)

def w758326 : Prop := ∀ (A : Subalgebra ℂ ℂ⸨X⸩) (k : ℕ) (φ : A) (b : Fin k → A), v359387 φ b → IsIntegrallyClosed A →
  (∀ l : List (A →ₐ[ℂ] ℂ), Module.rank ℂ (A ⧸ (l.map fun x => RingHom.ker x).prod) = l.length) ∧
    ∀ β, (w715738 φ β).ncard < k → ∃ x : A →ₐ[ℂ] ℂ, φ - algebraMap ℂ A β ∈ RingHom.ker x ^ 2

def w436538 : Prop := ∀ (g k : ℕ) (C : w569116 ℂ g) (x : C.ring →ₐ[ℂ] ℂ) (f : C.ring), C.v225906 →
  IsIntegrallyClosed C.ring → 2 * g + 6 ≤ k → w371391 (k + 1) f.1 →
    ∃ φ : C.ring, w371391 k φ.1 ∧ k ≤ (w715738 φ (x φ)).ncard ∧ InjOn (fun y => y f) (w715738 φ (x φ))

def w281528 : Prop := ∀ (g k : ℕ) (C : w569116 ℂ g), C.v225906 → 2 * g + 2 ≤ k →
  (∀ x x' : C.ring →ₐ[ℂ] ℂ, (∀ (j : Fin k) (y : C.ring), y.1 = C.f j → x y = x' y) → x = x') ∧
  ∀ (B : Subalgebra ℂ ℂ⸨X⸩) (Z : Set (C.ring →ₐ[ℂ] ℂ)), w475692 C.ring B → Z.Finite →
    ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (φ : C.ring), MvPolynomial.eval a Q ≠ 0 →
      φ.1 = shift C k a → InjOn (fun x => x φ) (w531101 C.ring B ∪ Z)

def w121229 : Prop := ∀ (g n k d : ℕ) (M : v296206 ℂ g n) (a' : Fin (k + 1) → ℂ), M.v225906 → 2 * g + 6 ≤ k →
  d + 1 = 2 * g + k → ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (u : w490443 k d n),
    MvPolynomial.eval a Q ≠ 0 → w996808 M a a' u → u.w206673 ∧ (u.v645707 ↔ M.w355524) ∧ (M.w355524 → u.w767388)

def w096778 : Prop := ∀ (g n k d : ℕ) (M : ℂ → v296206 ℂ g n), 0 < g → 2 * g + 2 ≤ k → d + 1 = 2 * g + k → (M 0).v225906 →
  ∃ Q ≠ (0 : MvPolynomial (Fin k) ℂ), ∀ (a : Fin k → ℂ) (u : ℂ → w490443 k d n), MvPolynomial.eval a Q ≠ 0 →
    w505523 (fun s => (M s).tow569116) a (fun s => (u s).1) → w996808 (M 0) a 0 (u 0) → w490443.w519440 u → (M 0).w839332

def v652689 : Prop := ∀ (k d n : ℕ) (κ : ℂˣ) (u : w490443 k d n), 0 < k → ((u.v563462 κ).v645707 ↔ u.v645707) ∧
  ((u.v563462 κ).w767388 ↔ u.w767388) ∧ ∀ (g : ℕ) (M M' : v296206 ℂ g n) Φ a a' b b', 2 * g ≤ k → M.v225906 → M'.v225906 →
    M.v463352 M' κ⁻¹ Φ → (M.w355524 ↔ M'.w355524) ∧ (Φ (shift M.tow569116 k a) = (κ : ℂ) ^ k • shift M'.tow569116 k b →
      Φ (shift M.tow569116 (k + 1) a') = (κ : ℂ) ^ (k + 1) • shift M'.tow569116 (k + 1) b' → w996808 M' b b' u →
        w996808 M a a' (u.v563462 κ))

def v088131 : Prop := ∀ (g n k d : ℕ) (M : ℂ → v296206 ℂ g n) (r : ℝ) (z w : Fin n → ℂ → ℂ), 0 < g → 0 < r →
  2 * g + 6 ≤ k → d + 1 = 2 * g + k → (∀ p, DifferentiableOn ℂ (fun s => (M s).v493246 p) (ball 0 r)) →
  (∀ s ∈ ball (0 : ℂ) r, (M s).w658876 = (M 0).w658876 ∧ (M s).v225906) → ¬ (M 0).w839332 →
  (∀ i, MeromorphicAt (z i) 0 ∧ MeromorphicAt (w i) 0) →
  (∀ᶠ s in 𝓝[≠] (0 : ℂ), (M s).w355524 ∧ Function.Injective fun i => w i s) → ∃ (a : Fin k → ℂ) (u : ℂ → w490443 k d n),
    AnalyticAt ℂ u 0 ∧ (u 0).w206673 ∧ ¬ w490443.w519440 u ∧ ((u 0).v645707 ↔ (M 0).w355524) ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ),
      w996808 (M s) a 0 (u s) ∧ (u s).w767388 ∧ ∀ i j, i ≠ j →
        (z i s - z j s) * (((u s).2 i).2 - ((u s).2 j).2) ≠ (w i s - w j s) * (((u s).2 i).1 - ((u s).2 j).1)

def w588000 : Prop := ∀ (g n k d N : ℕ) (e : ℤ) (M M' : ℂ → v296206 ℂ g n) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ)
  (y : ℂ → w490443 k d n), 0 < g → 2 * g + 6 ≤ k → d + 1 = 2 * g + k → w887255 M N e M' → ¬ (M' 0).w839332 →
  (∀ i, MeromorphicAt (fun s => ((y s).2 i).1) 0 ∧ MeromorphicAt (fun s => ((y s).2 i).2) 0) →
  (∀ s, (M s).v225906 ∧ w996808 (M s) a a' (y s) ∧ (y s).w767388 ∧ Function.Injective fun i => ((y s).2 i).2) →
    ∃ u, w490443.w887255 y N (-e) u ∧ ((u 0).v645707 ↔ (M' 0).w355524)

def w899387 : Prop := ∀ (g n k d : ℕ) (R : Type) [CommRing R] [IsDomain R] [CharZero R] [Countable R]
  (M : v296206 R g n), M.v225906 → M.v374654 → Function.Injective M.val → 2 * g + 6 ≤ k → d + 1 = 2 * g + k →
  ∃ (a : Fin k → ℤ) (a' : Fin (k + 1) → ℤ) (h : R), h ≠ 0 ∧ ∀ (ρ : R →+* ℂ) (u : w490443 k d n), ρ h ≠ 0 →
    w996808 (M.map ρ) (fun j => a j) (fun j => a' j) u → u.w767388 ∧ Function.Injective fun i => (u.2 i).2

structure w900437 : Prop where
  w357698 : w742786.w325526
  w340082 : w742786.w223670
  w474180 : w742786.w443776
  w670793 : w742786.w042939
  w547350 : w742786.w578074
  w551642 : w742786.w396321
  w049599 : w742786.w924271
  w064923 : w742786.w735304
  w173104 : w742786.w122613
  avoid : w742786.w615724
  w621419 : w742786.w553688
  w013419 : w742786.w498032
  w634955 : w541206.w304816
  points : w953830

def w861900 : Prop := w900437 → w926242 → w020006

def w264411 : Prop := w900437 → w758326 → w436538

def w878989 : Prop := w900437 → w281528

def w046471 : Prop := w900437 → w020006 → w436538 → w281528 → w121229

def w803851 : Prop := w900437 → w281528 → w096778

def w932736 : Prop := w900437 → v652689

def w635313 : Prop := w900437 → w020006 → w281528 → w121229 → w096778 → v088131

def w161555 : Prop := w900437 → w020006 → v652689 → v088131 → w588000

def w024539 : Prop := w900437 → w926242 → w020006 → w281528 → w121229 → w899387

def w530263 : Prop := v602443 → w345582 → w900437 → w020006 → w588000 → w899387 → w769090 → w752969

structure w836271 : Prop where
  w786741 : w926242
  w479348 : w758326
  w758248 : w861900
  w536524 : w264411
  w346957 : w878989
  w427548 : w046471
  w971650 : w803851
  transport : w932736
  central : w635313
  w361645 : w161555
  w446382 : w024539
  w047851 : w530263

theorem w836271.top (s : w836271) (l : v602443) (a : w345582) (e : w900437) (t : w769090) :
    w752969 := by
  have w758248 := s.w758248 e s.w786741
  have w536524 := s.w536524 e s.w479348
  have w346957 := s.w346957 e
  have w427548 := s.w427548 e w758248 w536524 w346957
  have w971650 := s.w971650 e w346957
  have transport := s.transport e
  have central := s.central e w758248 w346957 w427548 w971650
  have w361645 := s.w361645 e w758248 transport central
  have w446382 := s.w446382 e s.w786741 w758248 w346957 w427548
  have w047851 := s.w047851 l a e w758248 w361645 w446382 t
  exact w047851

end w439130.w705092.w494574.w570755
