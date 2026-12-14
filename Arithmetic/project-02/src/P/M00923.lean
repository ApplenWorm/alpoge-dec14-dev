module
public import P.M76093
public import P.M43401
public import P.M48614

@[expose] public section

noncomputable section
namespace w439130.w250134.w618655
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.V.w618655 w439130.V.w618655.v477383
open w439130.V.v801307 (w291650 w041269 w452771)
open w439130.w966260.v542217 (w007973 v483322)
open w439130.v896959 (w168457 w627752)
open Fintype (card)

def w398128 {ι : Type} (S : Set (MvPolynomial ι ℤ)) (D : MvPolynomial ι ℤ) (u : ι) (k : ℕ) (τ : ι → ℝ)
    (γ : ℝ) : Prop := ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : w300491 p ι (w080701.w702044 p), w090242 S D x₀ →
  ∃ P R : w007973 (w080701.w702044 p) 2 ι, P ∈ w271546 p _ _ τ γ ∧ P ∈ w271546 p _ _ 1 k ∧ R ∈ w271546 p _ _ 1 k ∧
    ev (w080701.w702044 p) _ x₀ P ≠ 0 ∧ ∀ x : w300491 p ι (w080701.w702044 p), w090242 S D x →
      ev (w080701.w702044 p) _ x P = (x u).coeff 0 ^ p * ev (w080701.w702044 p) _ x R

variable (G : ℕ → ℕ)

def w850299 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (𝒟 : v810778 ι) (u : ι) (g : ℕ), 𝒟.v686540 g →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ (J γ : ℝ) (x : ι → 𝓞 F) (τ : ι → ℝ),
    G g * w627752 F ≤ J → w922406 (Set.range 𝒟.rel) x → aeval x 𝒟.E ≠ 0 → (∀ l, w168457 (x l) ≤ τ l * J ∧ τ l ≤ g) → 0 ≤ γ →
    w398128 (Set.range 𝒟.rel) 𝒟.E u g τ γ → v023688 (Algebra.norm ℤ (x u)) < (finrank ℚ F * γ + 1 / g) * J

def w479090 : Prop := ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (S : Set (MvPolynomial (ι ⊕ ι') ℤ))
  (u : ι) (g : ℕ), card ι + card ι' ≤ g → w292010 g S →
  ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g → ∀ (J γ : ℝ) (x : ι → 𝓞 F) (t : ι' → F) (τ : ι → ℝ),
    G g * w627752 F ≤ J → w922406 S (Sum.elim (fun l => (x l : F)) t) → (∀ l, w168457 (x l) ≤ τ l * J ∧ τ l ≤ g) → 0 ≤ γ →
    w425203 (Ideal.span S) u g τ γ → v023688 (Algebra.norm ℤ (x u)) < (finrank ℚ F * γ + 1 / g) * J

def w436634 : Prop :=
  ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (S : Set (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι)
    (g : ℕ), card ι + card ζ + card φ ≤ g → w292010 g S → w129244 (Ideal.span S) z β g →
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ g →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), G g * w627752 F ≤ J → w922406 S t →
        (∀ f i, ht (t (z f i)) ≤ g * J) → (∀ f, t (β f) ≠ 0 ∧ ht (t (β f)) ≤ g * J) →
        (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, G g * Real.log (v (t (z (a v) i))) ≤ J) →
        g * w136331 (fun f => t (β f)) a b < J

def w181098 : Prop := w291650 → v483322 → w856342 → ∀ G G', Lift G G' → w247575 G →
  w709533 G → w180154 G → w933120 G → w903410 G → w850299 G'
def w662296 : Prop := w291650 → ∀ G G', Lift G G' → v717034 G → w815477 G →
  w850299 G → w479090 G'
def w118601 : Prop := w291650 → v483322 → ∀ G G', Lift G G' → w583528 G → w479090 G →
  w436634 G'
def w559130 : Prop := w291650 → ∀ G, w767388 G → w436634 G → w162056

structure w836271 : Prop where
  w727006 : w648276
  house : w291650
  w564485 : v483322
  w392772 : w041269
  denominator : w452771
  dual : w966260.Core.w198181
  wide : w791717
  specialize : w298177
  w171289 : w559380
  merge : w546717
  power : w883086
  extract : v692391
  root : w927302
  w112022 : w566634
  determinant : w222860
  w897123 : w502795
  transfer : w276543
  w312980 : w167558
  step : w841490
  w667821 : w916577
  w030589 : w882396
  projection : w036368
  components : w856342
  simple : w850287
  reduced : w096530
  w930249 : w752548
  retraction : w110458
  one : w221155
  zero : w788409
  normal : w970710
  kill : w827254
  algebra : w012601
  diagonal : w181098
  integral : w662296
  point : w118601

theorem w255452 (w727006 : w648276) {G : ℕ → ℕ} (hG : w767388 G) (i j : ℕ) :
    v383889 1 (w126701^[i] G) (w126701^[1 + j + i] G) ∧ Lift (w126701^[i] G) (w126701^[1 + j + i] G) := by
  have good : ∀ i, w767388 (w126701^[i] G) := fun i => by
    induction i with
    | zero => exact hG
    | succ i ih => rw [Function.iterate_succ_apply']; exact (w727006 _ ih).2.2.1
  have h : v383889 1 (w126701^[i] G) (w126701^[1 + j + i] G) := by
    rw [Function.iterate_add_apply]
    exact (w727006 _ (good i)).2.2.2.2.2.2.2.2.2.1 1 j
  exact ⟨h, ((w727006 _ (good i)).2.2.2.2.2.2.2.2.2.2 0 _ h).1⟩

theorem w798322 (s : w836271) {G : ℕ → ℕ} (hG : w767388 G) (w166170 : w333841 G) :
    w436634 (w126701^[7] G) := by
  have L := fun i j => (w255452 s.w727006 hG i j).2
  have J := fun i j => (w255452 s.w727006 hG i j).1
  have det := s.determinant s.power _ _ (L 0 0)
  have w831843 := s.w897123 _ _ (L 0 0)
  have w312980 := s.w312980 _ _ (L 0 0)
  have w488423 := fun j => s.w930249 _ _ (L 0 j)
  have form := s.normal s.components s.root s.simple s.reduced _ _ (L 2 0) (w488423 1)
    (s.one s.components _ _ (L 1 0) (w488423 0)) (s.zero s.components s.power _ _ (L 1 0) (w488423 0))
  have kill := s.kill s.components (s.retraction s.components) _ _ (L 3 0) (w488423 2) form
  have diag := s.diagonal s.house s.w564485 s.components _ _ (L 4 0) (s.wide _ _ (L 0 3) w166170)
    (s.specialize _ _ (L 0 3)) (w488423 3) kill (s.algebra s.w564485 s.components _ _ (L 0 3))
  have w667821 := s.w667821 s.extract _ _ (J 2 2) (s.transfer _ _ (L 1 0) det w831843) (s.step _ _ (L 1 0) det w831843 w312980)
  have proj := s.projection _ _ (J 2 2)
    (s.w030589 s.root _ _ (L 1 0) (s.w112022 s.power _ _ (L 0 0)) det w831843 w312980)
  exact s.point s.house s.w564485 _ _ (L 6 0)
    (s.merge s.w392772 s.denominator _ _ (L 1 4) (s.w171289 s.dual _ _ (L 0 0)).1)
    (s.integral s.house _ _ (L 5 0) proj w667821 diag)

end w439130.w250134.w618655
