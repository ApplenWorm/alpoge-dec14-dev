import P.M73269
import P.M47023

noncomputable section
open NumberField Module Polynomial MeasureTheory Height IntermediateField Filter
open scoped LaurentSeries ENNReal Real
namespace w439130.w705092.w113691
open w439130.w705092.Field w439130.w705092.w541206

section
variable {k K K' κ L M : Type} [Field k] [Field K] [Field K'] [Field κ] [Field L] [Algebra k K] [Algebra K K']
  [Algebra κ L] [AddCommGroup M] [Module K M]

def v691215 (n : ℕ) (f : K) (w : K') : Prop := w ^ n = algebraMap K K' f ∧ K⟮w⟯ = ⊤ ∧ finrank K K' = n

def w703637 (n : ℕ) (f : K) : Prop := ∀ (d : ℕ) (h : K), 0 < d → d < n → h ^ (2 * n) ≠ f ^ (2 * d)

variable (κ) in
def w487342 (w : AbsoluteValue k ℝ) {V : ValuationSubring K} (ρ : V →+* L) (φ : V) : Prop :=
  (∀ a, algebraMap k K a ∈ V ↔ w a ≤ 1) ∧ Function.Surjective ρ ∧
    ρ '' {f | f.1 ∈ (algebraMap k K).range} = (algebraMap κ L).range ∧ ρ φ ∉ (algebraMap κ L).range ∧
      finrank κ⟮ρ φ⟯ L = finrank k⟮φ.1⟯ K

def w541668 (i j : K →ₐ[k] k⸨X⸩) (h : K) : Prop := ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) →
  (∃ y ∈ P, (i y).order < 0) → (∃ y ∈ P, (j y).order < 0) → h ∈ P

def w239251 (i j : K →ₐ[k] k⸨X⸩) (e : ℕ) (f : K) : Prop := (∃ t, (i t).order = 1) ∧ (∃ t, (j t).order = 1) ∧
  0 < e ∧ (i f).order = e ∧ (j f).order = -e ∧ w541668 i j f ∧ w541668 i j f⁻¹

def w678714 (O : ValuationSubring K) (D : K → M) (s : Set K) (η : M) : Prop :=
  η ∈ AddSubgroup.closure {m | ∃ a ∈ O, ∃ u ∈ O, u ∈ Subfield.closure s ∧ m = a • D u}

def v738330 (t x y : K) : K := ((5 * t ^ 2 - 6 * t + 5) * x ^ 4 - (18 * t ^ 2 - 12 * t + 2) * x ^ 3 +
  (27 * t ^ 2 - 18 * t + 3) * x ^ 2 - (20 * t ^ 2 - 12 * t) * x + 6 * t ^ 2 - ((2 * t - 2) * x - 2 * t) * y) /
    ((t - 3) ^ 2 * x ^ 4)

def v248312 (n : ℕ) : ℤ[X] := (X - 3) ^ n + 1
end

def w144963 (P : ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K'], Prop) :
    Prop := ∀ (k K K' : Type) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'], P k K K'

def w229954 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K)
  (j : K →ₐ[k] k⸨X⸩), FiniteDimensional k⟮φ⟯ K → (∃ t, (j t).order = 1) → ∃ g, w782387 k K g

def w466856 : Prop := ∀ (K : Type) [Field K] (n : ℕ) (f : K), 0 < n → w703637 n f →
  ∃ (K' : Type) (_ : Field K') (_ : Algebra K K') (w : K'), v691215 n f w

def w604024 : Prop := w144963 fun k K K' _ _ _ _ _ _ => ∀ (n : ℕ) (f : K) (w : K') (j : K →ₐ[k] k⸨X⸩) (c : k),
  (n : k) ≠ 0 → v691215 n f w → c ≠ 0 → (j f).order = 0 → (j f).coeff 0 = c ^ n → ∃ j' : K' →ₐ[k] k⸨X⸩,
    (∀ y, j' (algebraMap K K' y) = j y) ∧ (j' w).order = 0 ∧ (j' w).coeff 0 = c

def w710782 : Prop := w144963 fun k K K' _ _ _ _ _ _ => ∀ (n : ℕ) (f φ : K) (w : K') (a : Fin n → K), (n : k) ≠ 0 →
  v691215 n f w → (IsIntegral (Algebra.adjoin k {algebraMap K K' φ}) (∑ i, a i • w ^ i.1) ↔
    ∀ i, IsIntegral (Algebra.adjoin k {φ}) (a i ^ n * f ^ i.1))

def w733325 : Prop := w699490 fun {k K} _ _ _ g j => ∀ i e f, w239251 i j e f → ∀ α : ℤ, ∀ᶠ β : ℤ in atTop,
  ∀ W : Submodule k K, (∀ h, h ∈ W ↔ h = 0 ∨ w541668 i j h ∧ -α ≤ (i h).order ∧ -β ≤ (j h).order) →
    FiniteDimensional k W ∧ (finrank k W : ℤ) + g = α + β + 1

def w973889 : Prop := w144963 fun k K K' _ _ _ _ _ _ => ∀ (g g' n e : ℕ) (f : K) (w : K') (i j : K →ₐ[k] k⸨X⸩),
  PerfectField k → (n : k) ≠ 0 → w782387 k K g → w239251 i j e f → v691215 n f w → w782387 k K' g' →
    g' + n.gcd e = n * g + 1

def w994326 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (G : ℤ[X]) (N : ℤ)
  (x y : K) (w : FinitePlace F), (∀ (κ : Type) [Field κ], (N : κ) ≠ 0 → (2 : κ) ≠ 0 ∧
    (G.map (Int.castRingHom κ)).Separable ∧ 0 < (G.map (Int.castRingHom κ)).natDegree) → w N = 1 →
  w160444 (G.map (Int.castRingHom F)) x y → ∃ (V : ValuationSubring K) (κ L : Type) (_ : Field κ) (_ : Field L)
    (_ : Algebra κ L) (ρ : V →+* L) (hx : x ∈ V) (hy : y ∈ V), Finite κ ∧ (N : κ) ≠ 0 ∧ w487342 κ w.1 ρ ⟨x, hx⟩ ∧
      w160444 (G.map (Int.castRingHom κ)) (ρ ⟨x, hx⟩) (ρ ⟨y, hy⟩)

def w963565 : Prop := w144963 fun k K K' _ _ _ _ _ _ => w144963 fun κ L L' _ _ _ _ _ _ =>
  ∀ (v : AbsoluteValue k ℝ) (V : ValuationSubring K) (ρ : V →+* L) (φ f : V) (g n : ℕ) (w : K') (w' : L'), 0 < n →
    w487342 κ v ρ φ → v691215 n f.1 w → v691215 n (ρ f) w' → w782387 κ L' g → w130293 K' g v

def w865998 : Prop := w699490 fun {k K} _ _ _ _ j => ∀ η : k⸨X⸩, (∀ O : ValuationSubring K,
  (∀ a, algebraMap k K a ∈ O) → η ∈ AddSubgroup.closure {m | ∃ a ∈ O, ∃ u ∈ O,
    m = j a * LaurentSeries.derivative k (j u)}) → w183589 1 (w801563 j) η

def w289418 : Prop := ∀ (L : Type) [Field L] (D : Derivation ℤ L L) (O : ValuationSubring L) (s : Set L) (η : L),
  w678714 O D s η → ∃ u ∈ Subfield.closure s, O.valuation η ≤ O.valuation (D u / u)

def w731326 : Prop := ∀ (Φ Ψ : ℂ[X][X]) (h : ℂ → ℝ≥0∞), (∀ i, Ψ.coeff i = derivative (Φ.coeff i)) → Measurable h →
  ∫⁻ T, ∑' z : {z | Φ.evalEval z T = 0 ∧ (derivative Φ).evalEval z T ≠ 0 ∧ Ψ.evalEval z T ≠ 0},
    h z * ‖(derivative Φ).evalEval z.1 T / Ψ.evalEval z.1 T‖ₑ ^ 2 ≤ Φ.natDegree * ∫⁻ z, h z

def w174342 : Prop := ∀ (k K : Type) [Field k] [Field K] [Algebra k K] (g : ℕ) (G p : k[X]) (x y : K) (a b : k)
  (j : K →ₐ[k] k⸨X⸩) (σ : k →+* ℂ), w782387 k K g → w115927 j x y a b → y ^ 2 = aeval x G →
    finrank k⟮x⟯ K ^ 2 * v296260 (p.map σ) (G.map σ) ≤ 1 → w681354 1 (w801563 j) (j (aeval x p / y)) σ

def w145061 : Prop := (∀ (c : ℂ) (p G : ℂ[X]), c ≠ 0 → v296260 (C c * p) G = ‖c‖ₑ ^ 2 * v296260 p G) ∧
  ∀ G : ℂ[X], G.Separable → 3 ≤ G.natDegree → v296260 1 G < ⊤

def w266270 : Prop := ∀ (F : Type) [Field F] [NumberField F] (A : Subalgebra F F⸨X⸩) (η : InfinitePlace F → F⸨X⸩)
  (θ θ' : F⸨X⸩) (b c : F) (R : ℕ) (h : ℝ), b ≠ 0 → R ≠ 0 →
  (∀ v, w183589 1 A (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → w681354 1 A (η v) σ) →
  w183589 1 A θ → w183589 1 A θ' → θ.coeff 0 = R / b → θ'.coeff 0 = R * c / b →
  (∀ v : FinitePlace F, (v c < 1 → w947869 1 A θ v.1) ∧ w947869 1 A θ' v.1) → w630947 1 (v973109 A F) h →
    logHeight₁ c - finrank ℚ F * Real.log R +
      ∑ v : InfinitePlace F, v.mult * (Real.log (v ((η v).coeff 0 * b)) - log⁺ (v c)) ≤ h

def w376600 : Prop := w905337 fun {k K} _ _ _ _ x y => ∀ j a b, w115927 j x y a b → ∀ P : ValuationSubring K,
  (∀ c, algebraMap k K c ∈ P) → P.valuation (x - algebraMap k K a) < 1 → P.valuation (y - algebraMap k K b) < 1 →
    ∀ z ∈ P, 0 ≤ (j z).order

def w986194 : Prop := ∀ (κ K : Type) [Field κ] [Field K] [Algebra κ K] (t : κ) (x y : K),
  6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 → w160444 (v220501 t) x y →
    (∃ i j : K →ₐ[κ] κ⸨X⸩, w239251 i j 4 (v738330 (algebraMap κ K t) x y) ∧
      ∀ h, w096939 j h → (j h).order ≠ -1 ∧ (j h).order ≠ -2) ∧ ∃ q : K →ₐ[κ] κ⸨X⸩, (∃ s, (q s).order = 1) ∧
        (q (v738330 (algebraMap κ K t) x y)).order = 0 ∧ (q (v738330 (algebraMap κ K t) x y)).coeff 0 = 1

def w190338 : Prop := w144963 fun κ K K' _ _ _ _ _ _ => ∀ (n : ℕ) (t : κ) (x y : K), PerfectField κ →
  (n : κ) ≠ 0 → 6 * (t * (t + 1) * (3 * t - 1) * (t - 3)) ≠ 0 → w160444 (v220501 t) x y →
    w703637 n (v738330 (algebraMap κ K t) x y) ∧
      ∀ w : K', v691215 n (v738330 (algebraMap κ K t) x y) w → w782387 κ K' (2 * n + 1 - n.gcd 4)

def w822408 : Prop := ∀ (n t : ℕ) (a : ℚ), 0 < n → 13 ≤ t → a = (3 * t ^ 2 + 6 * t - 1) / (4 * (t ^ 2 - 1)) →
  ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (x y : K) (j : K →ₐ[ℚ] ℚ⸨X⸩) (b : ℚ), y ^ 2 = aeval x (v220501 (t : ℤ)) ∧
    w115927 j x y a b ∧ finrank ℚ⟮x⟯ K = 2 * n ∧ w782387 ℚ K (2 * n + 1 - n.gcd 4) ∧ ∀ w : FinitePlace ℚ,
      w (6 * n * (t * (t + 1) * (3 * t - 1) * (t - 3))) = 1 → w130293 K (2 * n + 1 - n.gcd 4) w.1

def w994383 : Prop := ∀ n : ℕ, 0 < n → ∃ N : ℤ, N ≠ 0 ∧ ∀ (κ : Type) [Field κ], (N : κ) ≠ 0 →
  (10 : κ) ≠ 0 ∧ (((X ^ 3 - 2) * v248312 n).map (Int.castRingHom κ)).Separable

def w305969 : Prop := w144963 fun κ K K' _ _ _ _ _ _ => ∀ (G H : κ[X]) (x y : K), PerfectField κ → (2 : κ) ≠ 0 →
  (G * H).Separable → G.natDegree = 3 → 0 < H.natDegree → w160444 G x y → w703637 2 (aeval x H) ∧
    ∀ (w : K') g, v691215 2 (aeval x H) w → w782387 κ K' g → g = H.natDegree + 1

def w550558 : Prop := ∀ n : ℕ, 0 < n → ∃ R : ℕ, R ≠ 0 ∧ ∀ (L M : Type) [Field L] [AddCommGroup M] [Module L M]
  (D : Derivation ℤ L M) (O : ValuationSubring L) (x y w : L), y * w ≠ 0 → y ^ 2 = x ^ 3 - 2 →
    w ^ 2 = aeval x (v248312 n) → w678714 O D {x, y, w} ((R / y) • D x) ∧ w678714 O D {x, y, w} ((R / (y * w)) • D x)

def w142914 : Prop := ∀ n : ℕ, 0 < n → ∃ N : ℤ, N ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F] (a b c : F), b ≠ 0 →
  c ≠ 0 → b ^ 2 = a ^ 3 - 2 → c ^ 2 = aeval a (v248312 n) → ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (x y w : K)
    (j : K →ₐ[F] F⸨X⸩), y ^ 2 = x ^ 3 - 2 ∧ w ^ 2 = aeval x (v248312 n) ∧ w115927 j x y a b ∧ w115927 j x w a c ∧
      finrank F⟮x⟯ K = 4 ∧ w782387 F K (n + 1) ∧ ∀ v : FinitePlace F, v N = 1 → w130293 K (n + 1) v.1

def w337819 : Prop := ∀ (n r : ℕ) (α β B : ℝ), 0 < n → w308967 (n + 1) r α β B → ∃ s : ℝ,
  ∀ (F : Type) [Field F] [NumberField F] (a b c : F), finrank ℚ F ≤ r → b ≠ 0 → c ≠ 0 → b ^ 2 = a ^ 3 - 2 →
    c ^ 2 = aeval a (v248312 n) → logHeight₁ c ≤ β * Real.log |(NumberField.discr F : ℝ)| + s

structure w625153 : Prop extends w900437 where
  slope : w084354.v494048
  w379324 : w084354.w817281
  w520818 : w450903
  normal : v645707
  w187014 : w500197
  reverse : v529054
  w452614 : w306959
  leibniz : v728262
  radical : v717320
  w621108 : w681072
  w787435 : w271827
  w208255 : w659497
  w360184 : w868653
  w297097 : w272473
  w032481 : w841506
  w226420 : w766927
  w970774 : w419744
  w414086 : w279138
  w979788 : w400415
  w015170 : w751009

def w584875 : Prop := w625153 → w229954
def w674862 : Prop := w625153 → w733325
def w137232 : Prop := w625153 → w710782 → w733325 → w973889
def w137502 : Prop := w625153 → w994326
def w169707 : Prop := w625153 → w865998
def w297907 : Prop := w625153 → w731326
def w619607 : Prop := w625153 → w731326 → w174342
def w531949 : Prop := w625153 → w266270
def w301173 : Prop := w625153 → w376600 → w986194
def w876191 : Prop := w625153 → w376600
def w416464 : Prop := w625153 → w229954 → w604024 → w973889 → w986194 → w190338
def w166276 : Prop :=
  w625153 → w466856 → w604024 → w994326 → w963565 → w190338 → w822408
def w671102 : Prop := w625153 → w865998 → w174342 → w145061 → w266270 → w822408 → w809471
def w229707 : Prop := w625153 → w710782 → w305969
def w004798 : Prop := w625153 → w994383 → w550558
def w282838 : Prop :=
  w625153 → w229954 → w466856 → w604024 → w994326 → w963565 → w994383 → w305969 → w142914
def w687739 : Prop :=
  w625153 → w865998 → w289418 → w174342 → w145061 → w266270 → w994383 → w550558 → w142914 → w337819
def w352496 : Prop := w625153 → w337819 → w999670

theorem w686276 (b : w625153) (gen : w584875) (w031574 : w466856) (w488423 : w604024) (par : w710782)
    (two : w674862) (w976250 : w137232) (hyp : w137502) (red : w963565) (loc : w169707)
    (log : w289418) (w286610 : w297907) (w882408 : w619607) (law : w145061) (w676138 : w531949) (div : w301173)
    (w211884 : w416464) (cof : w166276) (one : w671102) (w267368 : w994383) (w118777 : w229707)
    (w563201 : w004798) (w690221 : w282838) (w955014 : w687739) (fin : w352496)
    (w620783 : w876191) : w809471 ∧ w999670 :=
  ⟨one b (loc b) (w882408 b (w286610 b)) law (w676138 b)
      (cof b w031574 w488423 (hyp b) red (w211884 b (gen b) w488423 (w976250 b par (two b)) (div b (w620783 b)))),
    fin b (w955014 b (loc b) log (w882408 b (w286610 b)) law (w676138 b) w267368 (w563201 b w267368)
      (w690221 b (gen b) w031574 w488423 (hyp b) red w267368 (w118777 b par)))⟩

end w439130.w705092.w113691
