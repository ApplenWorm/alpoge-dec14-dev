import P.M12801
import P.M81933
import P.M54040

namespace w439130.w078010

theorem w657195 (chain : w196196) (mono : w520516) (w820266 : w867281)
    (change : w137077) (weight : w597423) (degree : w239954)
    (w208618 : w879969)
    (w329651 : w903564) (w713816 : w768940) (top : w229084) (w046266 : w788373)
    (w316019 : w024490) (w464261 : w841490) (inverse : w316414)
    (w691511 : w938478)
    (shift : w145178) (step : w676377) (w400053 : w356390) (w842031 : w412773) :
    w120000 := by
  intro span linear w960936 normal w667821 w907641 G hG
  have inv := inverse span
  exact w842031 chain span weight w329651 w713816 degree
    (step span w960936 weight (top span normal mono weight w713816)
      (w464261 span linear w960936 w907641 weight (w046266 span w667821 w208618 weight)
        (w316019 span linear change))
      (w691511 span linear change inv))
    (shift span linear w820266 weight inv) G (w400053 span degree G hG)

end w439130.w078010

namespace w439130.w078010
open NumberField Matrix

theorem w595193 (hD : w231041) (hF : w042033)
    (hE : w430172) (hI : w614174) (hM : w816170)
    (hA : w808638) (hP : w665439) : w980005 := by
  intro hB F ι _ _ _ _ s V Φ S hV hΦ
  have hst : w437033 V Φ S := ⟨hV, hΦ⟩
  obtain ⟨C, hC⟩ := hE (hF hD) F ι s V Φ S hst
  have hpos : ∀ k, 0 < w109674 V (fun i => C i k) := fun k =>
    (hI F ι s V _).2 hV fun h => hC.1 (Matrix.det_eq_zero_of_column_eq_zero k fun i =>
      congrFun h i)
  refine ⟨C, fun k => Real.log (w109674 V (fun i => C i k)), hC.1, ?_, ?_, ?_, ?_⟩
  · intro a b hab
    exact Real.log_le_log (hpos a) (hM F ι s V Φ C hC hab)
  · intro l k
    refine ⟨fun w => ?_, fun w => ?_⟩
    · have h := (hC.2 k).1 w l
      rw [← Matrix.mul_assoc]
      exact h
    · rw [Real.exp_log (hpos k)]
      exact (hI F ι s V (fun i => C i k)).1 w l
  · intro k
    rw [Real.log_le_iff_le_exp (hpos k)]
    exact hA hB F ι s V Φ S hst C hC k
  · intro j T o o' h₁ h₂
    exact hP F ι s V Φ S hst C hC j T o o' h₁ h₂

end w439130.w078010

noncomputable section
namespace w439130.w078010
open MvPolynomial NumberField Module w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.V.w618655 v896959 w439130.w906888 w439130.w906888.w487073 w439130.v274497
open w439130.One (lead w255620)
open w439130.V.w214750.v126221 (subst)
open w351061 (ht)
open Fintype (card)

section Defs
variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]

def w587613 {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) : Matrix ι (Fin s) F :=
  fun l a => V a l / x l

def w633279 (κ : v088177 ι) (u : F) : Matrix ι ι F :=
  if κ.kind = 1 then (Matrix.updateCol (1 : Matrix ι ι F) κ.i₀ fun l => (κ.e l : F) / u)⁻¹
  else 1

def w311890 (x : ι → F) (Φ : FinitePlace F → Matrix ι ι F) (S : Finset (FinitePlace F)) :
    Prop :=
  ∀ w, (Φ w).det ≠ 0 ∧ (∀ i l, w (Φ w i l) ≤ 1) ∧ (w ∉ S → Φ w = 1) ∧
    ∀ v : ι → F, (∀ l, w ((Φ w).mulVec (fun l => v l / x l) l) ≤ 1) → w868657 w x v

def w846055 {s : ℕ} (x : ι → F) (V : Matrix (Fin s) ι F) (Φ : FinitePlace F → Matrix ι ι F)
    (ν : Matrix ι (Fin s) F) (L : Fin s → ℝ) : Prop :=
  (∃ C : Matrix (Fin s) (Fin s) F, C.det ≠ 0 ∧ ν = w587613 x V * C) ∧ Monotone L ∧
  (∀ l a, (∀ w : FinitePlace F, w ((Φ w * ν) l a) ≤ 1) ∧
    ∀ w : InfinitePlace F, w (ν l a) ≤ Real.exp (L a)) ∧
  (∀ a, L a ≤ ∑ l, ∑ b, ht (w587613 x V l b) + 2 * w697787 F) ∧
  ∀ (j : Fin (s + 1)) (T : Finset (FinitePlace F)) (o : FinitePlace F → ℝ)
    (o' : InfinitePlace F → ℝ), (∀ w ∈ T, ∀ τ, w (lead (Φ w * ν) τ j) ≤ Real.exp (o w)) →
    (∀ (w : InfinitePlace F) τ, w (lead ν τ j) ≤ Real.exp (o' w)) →
    finrank ℚ F * ∑ k : Fin s with k.val < j.val, L k ≤
      ∑ w ∈ T, o w + ∑ w : InfinitePlace F, w.mult * o' w +
        finrank ℚ F * (2 * (card ι + 1) ^ 2 * w697787 F)

def w620987 (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (w568087 : InfinitePlace F → v088177 ι)
    (κ₁ : FinitePlace F → v088177 ι) (S : Finset (FinitePlace F)) : Prop :=
  (∀ a, u a ≠ 0 ∧ ht (u a) ≤ (6 * K + 1) * J) ∧
  (∀ w, (w568087 w).w225876 W ∧ (w568087 w).real = true ∧ (w568087 w).kind = 2 ∧ w (u true) ≤ 1 ∧
    ∀ l, w (x l * u true ^ (-(w568087 w).e l)) ≤ 1 ∧ w (u true ^ ((w568087 w).e l + 1) / x l) ≤ 1) ∧
  (∀ w, (κ₁ w).w225876 W ∧ (κ₁ w).real = false ∧ (w ∉ S → (κ₁ w).kind = 0) ∧
    w (u false) ≤ 1 ∧
    (∀ l, w (x l * u false ^ (-(κ₁ w).e l)) ≤ 1 ∧
      w (u false ^ ((κ₁ w).e l + if (κ₁ w).kind = 2 then 1 else 0) / x l) ≤ 1) ∧
    ((κ₁ w).kind = 1 → order w (u false) = 1 ∧ w ((κ₁ w).e (κ₁ w).i₀) = 1)) ∧
  -(∑ w : InfinitePlace F, w.mult * (w568087 w).v798554 D W * Real.log (w (u true)) +
    ∑ w ∈ S, (κ₁ w).v798554 D W * Real.log (w (u false))) ≤
    (D + 1) * -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) +
      finrank ℚ F * (10 * (K + 1) ^ 2 * J)
end Defs

def w319058 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s r g : ℕ)
  (𝓛 : v963597 (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A, 𝓛.v074912 g → s + r ≤ g →
  w588642 𝓛 c x V A → ∀ a l, w913216 ((g + 1) ^ 3) (Sum.elim c x) (V a l)

def w735159 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (w568087 : InfinitePlace F → v088177 ι)
  (κ₁ : FinitePlace F → v088177 ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  w620987 K D W x J u w568087 κ₁ S → w311890 x (fun w => w633279 (κ₁ w) (u false)) S

def w738231 : Prop := ∀ (F : Type) [Field F] [NumberField F] (k s r : ℕ)
  (x : Fin s ⊕ Fin r → F) (V : Matrix (Fin s) (Fin s ⊕ Fin r) F)
  (Φ : FinitePlace F → Matrix (Fin s ⊕ Fin r) (Fin s ⊕ Fin r) F) (S : Finset (FinitePlace F))
  (J : ℝ), 0 < k → (∀ l, x l ≠ 0) → (∀ i j, V i (.inl j) = if i = j then 1 else 0) →
  w311890 x Φ S → ¬ w282082 x V (J / k) →
  ∃ ν L, w846055 x V Φ ν L ∧ ∀ a, J / k < L a

def w790334 : Prop := ∀ s r K W : ℕ, 0 < s → s + r ≤ K → (K + 1) ^ K ≤ W →
  ∃ (φ : Type) (_ : Fintype φ) (κ : φ → v088177 (Fin s ⊕ Fin r))
    (τ : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)),
    card φ ≤ (W + 2) ^ (4 * K) ∧ (∀ f, (κ f).w225876 W) ∧
      ∀ κ' : v088177 (Fin s ⊕ Fin r), κ'.w225876 W → ∀ τ', ∃ f, κ f = κ' ∧ τ f = τ'

def w897478 : Prop := ∀ (F : Type) [Field F] [NumberField F] (K W g : ℕ) (γ : Type)
  [Fintype γ] (c : γ → F) (J : ℝ), K ≤ W → W ≤ g →
  (v538031 0 2 g : ℝ) * (v319926 c + w697787 F) ≤ J →
  (100 * (K + 1) * (W + 1) ^ 2 : ℕ) * w697787 F ≤ J

def w460806 (G : ℕ → ℕ) : Prop := ∀ (F : Type) [Field F] [NumberField F]
  (K k s r D W T θ y g : ℕ) (𝓛 : v963597 (Fin s) r) (c : 𝓛.γ → F) (x : Fin s ⊕ Fin r → F) V A
  (J : ℝ) (u : Bool → F) (w568087 : InfinitePlace F → v088177 (Fin s ⊕ Fin r))
  (κ₁ : FinitePlace F → v088177 (Fin s ⊕ Fin r)) (S : Finset (FinitePlace F))
  (ν : Matrix (Fin s ⊕ Fin r) (Fin s) F) (L : Fin s → ℝ),
  0 < k → 0 < s → s + r ≤ K → D + 1 ≤ T → T ≤ W → (K + 1) ^ K ≤ W → r * T + 3 ≤ θ + y →
  20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) ≤ T → W ≤ g →
  𝓛.v074912 g → w588642 𝓛 c x V A → G g * (v319926 c + w697787 F) ≤ J → ∑ l, ht (x l) ≤ K * J →
  ¬ w282082 x V (J / k) → (∀ a l, w913216 ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
  w620987 K D W x J u w568087 κ₁ S → w846055 x V (fun w => w633279 (κ₁ w) (u false)) ν L →
  (∀ a, J / k < L a) →
  ∃ (φ : Type) (_ : Fintype φ) (P : w308973 s r φ), card φ ≤ (W + 2) ^ (4 * K) ∧
    P.w626514 W T θ (G g) ∧ ∀ e : ℕ, ∃ (z : v295377 s r φ F) (a : InfinitePlace F → φ)
      (b : FinitePlace F → φ), z.x = x ∧ P.w077896 z D W T e (G g) ∧ P.v502187 z (· ≠ 0) ∧
      P.v960255 z (ht · ≤ G g * J) ∧ (∀ i, v064536 (fun i => subst c (𝓛.ρ i)) z i = 0) ∧
      (∀ j (w : InfinitePlace F) i, w (P.v493246 z j (a w) i) ≤ 1) ∧
      (∀ j (w : FinitePlace F) i, w (P.v493246 z j (b w) i) ≤ 1) ∧
      ∀ j, (∀ j' : Fin (s + 1), j = some j' → P.j₁ ≤ j'.val) →
        finrank ℚ F * J ≤ w136331 (z.β j) a b

def w067652 : Prop := w705294 → w738231
def w511836 : Prop := w575420 → w897478
def w324050 : Prop := w575420 → w450958 → w332159 (v538031 0 1) → w255620 →
  v628191 → w790334 → w460806 (v538031 0 2)

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 v896959
open w439130.w906888 w439130.v274497
open w439130.One (w255620)
open w351061 (ht)
open Fintype (card)

def w199031 : Prop := ∀ (F : Type) [Field F] [NumberField F] (s : ℕ) (x : Fin s ⊕ Fin 0 → F)
  (V : Matrix (Fin s) (Fin s ⊕ Fin 0) F) (X : ℝ), 0 < s → 0 ≤ X → (∀ l, x l ≠ 0) →
  (∀ i j, V i (.inl j) = if i = j then 1 else 0) → w282082 x V X

def w982268 : Prop := w575420 → w053831 → w332159 (v538031 0 1) →
  ∀ (F : Type) [Field F] [NumberField F] (k s r g : ℕ) (𝓛 : v963597 (Fin s) r) (c : 𝓛.γ → F)
    (x : Fin s ⊕ Fin r → F) V A (J : ℝ), 0 < k → 0 < s → k ≤ g → s + r ≤ g → w588642 𝓛 c x V A →
    (∀ a l, w913216 ((g + 1) ^ 3) (Sum.elim c x) (V a l)) →
    (v538031 0 2 g : ℝ) * (v319926 c + w697787 F) ≤ J → ¬ w282082 x V (J / k) →
    ∃ l, J ≤ v538031 0 2 g * ht (x l)

def w014904 : Prop := ∀ (F ι φ : Type) [Field F] [NumberField F] [Fintype ι] [DecidableEq ι]
  (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (w568087 : InfinitePlace F → v088177 ι)
  (κ₁ : FinitePlace F → v088177 ι) (S : Finset (FinitePlace F)) (sh : φ → v088177 ι)
  (a : InfinitePlace F → φ) (b : FinitePlace F → φ) (l₁ : ι) (e t : ℕ), (∀ l, x l ≠ 0) →
  w620987 K D W x J u w568087 κ₁ S → (∀ w, sh (a w) = w568087 w) → (∀ w, sh (b w) = κ₁ w) →
  finrank ℚ F * t * ht (x l₁) ≤
    w136331 (fun f => x l₁ ^ (if 0 ≤ (sh f).e l₁ then e + t else e)) a b

def w361406 : Prop := ∀ (F ι : Type) [Field F] [NumberField F] [Fintype ι]
  [DecidableEq ι] (K D W : ℕ) (x : ι → F) (J : ℝ) (u : Bool → F) (w568087 : InfinitePlace F → v088177 ι)
  (κ₁ : FinitePlace F → v088177 ι) (S : Finset (FinitePlace F)), (∀ l, x l ≠ 0) →
  w620987 K D W x J u w568087 κ₁ S →
  -(∑ w ∈ S with (κ₁ w).kind = 1, Real.log (w (u false))) ≤ 2 * finrank ℚ F * ∑ l, ht (x l)

def w057685 : Prop := w575420 → w450958 → w053831 →
  w332159 (v538031 0 1) → w255620 → v628191 → w790334 → w460806 (v538031 0 2)

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open NumberField w439130.V.v817492 w439130.v274497
open w439130.One (w255620)

theorem w561290 (hq : w319058) (hf : w735159)
    (hm : w067652) (hc : w790334) (hs : w511836) (hp : w057685) :
    w973124 := by
  intro hF hB hBD hQ hP hLK hM hD F _ _ K k s r D W T θ y g 𝓛 c x V A J hk hs0 hK w432260 w602375 hKW
    hθ hT w948687 hL w552858 w513829 hx w401429
  have hx0 := w552858.ne_zero
  have : Nonempty (Fin s ⊕ Fin r) := ⟨.inl ⟨0, hs0⟩⟩
  have w507384 : K ≤ W := le_trans (Nat.lt_pow_self (by omega : 1 < K + 1)).le hKW
  obtain ⟨u, w568087, κ₁, S, hk'⟩ := hLK F (Fin s ⊕ Fin r) K D W x J (by simpa using hK) (by omega)
    (by omega) hx0 (hs hF F K W g 𝓛.γ c J w507384 w948687 w513829) hx
  have hΦ := hf F _ K D W x J u w568087 κ₁ S hx0 hk'
  obtain ⟨ν, L, hν, hL'⟩ := hm hM F k s r x V _ S J hk hx0 w552858.dual hΦ w401429
  exact hp hF hB hBD hQ hP hD hc F K k s r D W T θ y g 𝓛 c x V A J u w568087 κ₁ S ν L hk hs0 hK w432260
    w602375 hKW hθ hT w948687 hL w552858 w513829 hx w401429 (hq F s r g 𝓛 c x V A hL (by omega) w552858) hk' hν hL'

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial NumberField Module w439130.V w439130.V.v817492 w439130.V.w618655 v896959
open w439130.w906888 w439130.v274497
open w439130.One (lead v015178)
open w351061 (ht)
open Fintype (card)

structure w329416 (F : Type) [Field F] [NumberField F] (s r : ℕ) where
  K : ℕ
  D : ℕ
  W : ℕ
  T : ℕ
  y : ℕ
  t : ℕ
  J : ℝ
  x : Fin s ⊕ Fin r → F
  ν : Matrix (Fin s ⊕ Fin r) (Fin s) F
  L : Fin s → ℝ
  u : Bool → F
  w568087 : InfinitePlace F → v088177 (Fin s ⊕ Fin r)
  κ₁ : FinitePlace F → v088177 (Fin s ⊕ Fin r)

structure w486665 (s r : ℕ) (φ : Type) where
  π : ℕ → Fin (s + r) → Fin s ⊕ Fin r
  l₁ : Fin s ⊕ Fin r
  shape : φ → v088177 (Fin s ⊕ Fin r)
  order : φ → Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)
  cls : v088177 (Fin s ⊕ Fin r) → (Fin (s + 1) → (Fin (s + r) ≃ Fin s ⊕ Fin r)) → φ

namespace w329416
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : w329416 F s r)

def v563462 : ℕ := ⌈Real.exp (d.J / (10 * d.K * d.T))⌉₊

def w220600 : ℝ := Real.log d.v563462

def size (j : ℕ) (k : Fin (s + r)) : ℕ :=
  if h : (k : ℕ) < j ∧ (k : ℕ) < s then
    ⌈(max (d.L ⟨k, h.2⟩) 0 + ((s + r) ^ 2 : ℕ) * Real.log 2) / d.w220600⌉₊
  else ⌈((s + r) ^ 2 : ℕ) * Real.log 2 / d.w220600⌉₊

def w316019 (j : ℕ) : ℕ :=
  if s ≤ j then d.y else
    w316019 (j + 1) + (2 * w316019 (j + 1) + 1) * (j + 2) + 1 + 11 * (d.K + 1)
termination_by s - j

def first : ℕ := max 1 (Finset.univ.filter fun k : Fin s => d.L k < 2 * d.K * d.J).card

def w250392 (j : ℕ) : ℕ := if h : 0 < s + r then d.size j ⟨0, h⟩ else 0

def w894474 (j : ℕ) : ℕ := if h : j - 1 < s + r then d.size j ⟨j - 1, h⟩ else 0

def v440608 (j : ℕ) : ℕ :=
  if j = d.first then
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + (d.w316019 j + 3) * d.w250392 j -
      d.T * d.w250392 j
  else
    d.T * ∑ i, d.size j i + Finset.univ.sup (d.size j) + d.w316019 j * d.w894474 j -
      d.w316019 (j - 1) * d.w894474 j

end w329416

namespace w329416
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : w329416 F s r) {φ : Type}

def v761929 (π : Fin (s + r) → Fin s ⊕ Fin r) (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  fun l k => if h : (k : ℕ) < j ∧ (k : ℕ) < s then d.ν l ⟨k, h.2⟩ else if l = π k then 1 else 0

def w885375 (b : Bool) : F := if b then ((d.v563462 : ℕ) : F)⁻¹ else 1

def w326119 (ch : w486665 s r φ) (κ : v088177 (Fin s ⊕ Fin r)) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F :=
  w633279 κ (d.u κ.real) * d.v761929 (ch.π j) j *
    Matrix.diagonal fun k => d.w885375 κ.real ^ d.size j k
end w329416

section Factors
variable {F ι : Type} [Field F] {n : ℕ}

def v409455 (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) (Y : Matrix ι (Fin n) F)
    (B : Matrix (Fin n) (Fin n) F) : Prop :=
  M = Y * B ∧ (∀ i k, k < i → B i k = 0) ∧ (∀ i, B i i * lead M τ i.castSucc = lead M τ i.succ) ∧
    (∀ l i, w913216 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (Y l i)) ∧
    (∀ i k, w913216 ((n + 1) ^ 2) (fun q : ι × Fin n => M q.1 q.2) (B i k)) ∧
    ∀ w : AbsoluteValue F ℝ, (∀ i l, w (One.v015178 M τ i l) ≤ w (lead M τ i.succ)) → ∀ c : ℝ,
      ((2 : ℝ) ^ n ^ 2 ≤ c ∨ 1 ≤ c ∧ IsNonarchimedean w) → (∀ l i, w (Y l i) ≤ 1) ∧
      (∀ k (X : ℝ), (∀ l, w (M l k) ≤ X) → ∀ i, w (B i k) ≤ c * X) ∧
      ∀ τ' j, w (lead M τ' j) ≤ c * w (lead M τ j)

open Classical in
def v259879 (M : Matrix ι (Fin n) F) (τ : Fin n ≃ ι) :
    Matrix ι (Fin n) F × Matrix (Fin n) (Fin n) F :=
  if ∀ i, lead M τ i ≠ 0 then Classical.epsilon fun p => v409455 M τ p.1 p.2 else (M, 1)

def w399883 {s r : ℕ} (w : AbsoluteValue F ℝ) (M : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F) :
    Fin (s + r) ≃ Fin s ⊕ Fin r :=
  @Classical.epsilon _ ⟨finSumFinEquiv.symm⟩ fun τ =>
    (∀ i, lead M τ i ≠ 0) ∧ ∀ i l, w (One.v015178 M τ i l) ≤ w (lead M τ i.succ)
end Factors

namespace w329416
variable {F : Type} [Field F] [NumberField F] {s r : ℕ} (d : w329416 F s r) {φ : Type}

def w748518 (ch : w486665 s r φ) (f : φ) (j : ℕ) :
    Matrix (Fin s ⊕ Fin r) (Fin (s + r)) F × Matrix (Fin (s + r)) (Fin (s + r)) F :=
  v259879 (d.w326119 ch (ch.shape f) j) (ch.order f (Fin.ofNat _ j))

def w758493 (ch : w486665 s r φ) : w308973 s r φ :=
  ⟨d.first, ch.π, d.size, d.w316019, d.v440608, ch.shape, ch.l₁⟩

def v157218 (ch : w486665 s r φ) (e : ℕ) : v295377 s r φ F where
  x := d.x
  ν := d.ν
  u := d.u
  v := d.w885375
  u' f l := d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l)
  t f l := d.u (ch.shape f).real ^ (if (ch.shape f).kind = 2 then 1 else 0) /
    (d.x l * d.u (ch.shape f).real ^ (-(ch.shape f).e l))
  y j f q := match q.1 with
    | some l => if (ch.shape f).kind = 1 ∧ l = (ch.shape f).i₀ then 0
        else (d.w748518 ch f j).1 l q.2
    | none => if (ch.shape f).kind = 1 then (d.w748518 ch f j).1 (ch.shape f).i₀ q.2 else 0
  b j f q := (d.w748518 ch f j).2 q.1 q.2
  β o f := match o with
    | none => d.x ch.l₁ ^ (if 0 ≤ (ch.shape f).e ch.l₁ then e + d.t else e)
    | some j => (∏ l, d.x l) ^ d.D *
        (∏ i : Fin (s + r) with j.val ≤ i.val, (d.w748518 ch f j).2 i i) ^
          (d.T - 2 * d.w316019 j - 1) /
        (d.u (ch.shape f).real ^ (ch.shape f).v798554 d.D d.W *
          d.w885375 (ch.shape f).real ^ d.v440608 j)

def w546580 (ch : w486665 s r φ) (w : InfinitePlace F) : φ :=
  ch.cls (d.w568087 w) fun j => w399883 w.1 (d.w326119 ch (d.w568087 w) j)

def w074855 (ch : w486665 s r φ) (w : FinitePlace F) : φ :=
  ch.cls (d.κ₁ w) fun j => w399883 w.1 (d.w326119 ch (d.κ₁ w) j)
end w329416
end w439130.w078010

end
