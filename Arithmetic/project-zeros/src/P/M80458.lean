module

public import P.M22798
public import P.M97387
public import P.M45971

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300
open w357961 w357961.w080701 w903466 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w156205 {w : v690086.w178017 L} {sc : w816080} {c : ℕ} {B : ℝ} (ℛ : v476373 w sc c B) (g : w566519) :
    Set (w.W.M.F × w.W.M.F) :=
  {y | ∃ (m q : ℕ) (_ : NeZero q) (a a' : w354910 L) (X : w131897 → w778835 w.D q), 1 ≤ m ∧ m ≤ sc.n ∧
    w354910.w662836 g m a ∧ w354910.w662836 g m a' ∧ w668408 w sc m q ∧ w369767 X ∧ y = (ℛ.w293067 a q X, ℛ.w293067 a' q X)}

structure w541013 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] where
  w : v690086.w178017 L
  sc : w816080
  B : ℝ
  w229224 : ℕ
  ℛ : v476373 w sc w229224 B
  Z : ℝ
  w472339 : 100 ≤ Z
  w490487 : w.w809109 ^ 10 ≤ Z
  w941426 : Z ≤ sc.n
  w717163 : Real.log sc.lo ≤ Real.sqrt Z
  w003863 : Real.log sc.Y ≤ Real.sqrt Z
  p : v921748 L
  w982104 : 5 ≤ (p.1.P : ℕ)
  pow_le : ((p.1.P : ℕ) : ℝ) ^ Fintype.card w.D ≤ Z
  w196953 : L ≃ₐ[ℚ] L
  frob : ∀ a : 𝓞 L, p.1.ι (w196953 • a) = p.1.ι a ^ (p.1.P : ℕ)
  g : w566519
  w654594 : w.w451918 w229224 sc g
  w989337 : g.β * sc.T ≤ B
  w755441 : (g.K : ℝ) ≤ Z
  w419725 : Real.exp (g.K * g.η) ≤ Z
  N₁ : ℕ
  m₁ : ℕ
  w646443 : ℕ
  w477225 : 2 ≤ N₁
  w132638 : 1 ≤ m₁
  w940696 : m₁ ≤ w646443
  w530073 : (N₁ : ℝ) * g.η ≤ 1 / 50
  w484530 : (N₁ : ℝ) * m₁ * g.η = Real.log (p.1.P : ℕ)
  w749008 : g.K = N₁ * w646443
  υ : ℕ
  w512968 : sc.lo ^ 2 ≤ ((p.1.P : ℕ) : ℝ) ^ υ
  w059964 : ((p.1.P : ℕ) : ℝ) ^ υ ≤ (p.1.P : ℕ) * sc.lo ^ 2
  cp : v916385 w.toExt
  S : w379801 w.tov166225 cp p
  γ : ℝ
  w104467 : 0 < γ
  indep : Indep S (w156205 ℛ g) (g.β * Z).toNNReal sc.T γ

namespace w541013
variable (E : w541013 L)

abbrev P : ℕ := (E.p.1.P : ℕ)

def v364617 (c : ℕ) : Prop := c ≤ E.w229224 ∧ E.Z ^ c ≤ E.sc.T ∧ E.γ ≤ (E.sc.T ^ c)⁻¹

theorem v364617.mono {E : w541013 L} {c c' : ℕ} (hc : c' ≤ c) (h : E.v364617 c) : E.v364617 c' := by
  obtain ⟨h1, h2, h3⟩ := h
  have w512847 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have hT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  refine ⟨le_trans hc h1, le_trans (pow_le_pow_right₀ w512847 hc) h2, le_trans h3 ?_⟩
  exact inv_anti₀ (pow_pos (lt_of_lt_of_le one_pos hT) _) (pow_le_pow_right₀ hT hc)

def A : ℝ≥0 := (E.g.β * E.Z).toNNReal

def Υ : ℕ := E.P ^ E.υ

instance w460335 : NeZero E.Υ := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def top : ℕ := E.P ^ ⌈E.Z ^ 5⌉₊

instance w278884 : NeZero E.top := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def v886155 (m r q : ℕ) : Prop :=
  E.sc.Y ^ m * (E.Υ : ℝ) ^ 2 ≤ q ∧ E.P ^ r * E.Υ ^ 2 ≤ q ∧ (q * E.Υ ≤ E.top ∨ q = E.top)

def v163401 (r : ℕ) {q : ℕ} (X : w131897 → w778835 E.w.D q) : w131897 → w778835 E.w.D (E.P ^ r) :=
  fun o => w909024 (E.w.v072991 1) (E.P ^ r) (E.w.w623945 1 X o)

abbrev v153280 (a : w354910 L) (q : ℕ) [NeZero q] (X : w131897 → w778835 E.w.D q) : E.S.R.F := E.S.v040221 (E.ℛ.w293067 a q X)

def w328791 (m r : ℕ) (δ : ℝ) (a : w354910 L) : Prop :=
  ∀ (q q' : ℕ) [NeZero q] [NeZero q'] (X : w131897 → w778835 E.w.D q) (X' : w131897 → w778835 E.w.D q'),
    E.v886155 m r q → E.v886155 m r q' → w369767 X → w369767 X' →
    v780494 (fun o => E.v163401 r X o ≠ E.v163401 r X' o) ≤ E.sc.τ / 8 → dist (E.v153280 a q X) (E.v153280 a q' X') ≤ δ

def w430760 (r : ℕ) : ℕ := E.P ^ (⌈E.Z ^ 5⌉₊ - r)

instance w883880 (r : ℕ) : NeZero (E.w430760 r) := ⟨pow_ne_zero _ E.p.1.P.prop.ne_zero⟩

def w815037 (r : ℕ) (X : w131897 → w778835 E.w.D E.top) (H : w131897 → w778835 E.w.D (E.w430760 r)) : w131897 → w778835 E.w.D E.top :=
  fun o j => (((E.v163401 r X o j).val + E.P ^ r * (H o j).val : ℕ) : ZMod E.top)

def w947723 {q q' : ℕ} (X : w131897 → w778835 E.w.D q) (Y : w131897 → w778835 E.w.D q') : w131897 → w778835 E.w.D q :=
  fun ω j => X ω j + (((Y ω j).val : ℕ) : ZMod q)

def w302592 (r : ℕ) {q q'' : ℕ} (Y : w131897 → w778835 E.w.D q) (H : w131897 → w778835 E.w.D q'') (N : ℕ) : w131897 → w778835 E.w.D N :=
  fun ω j => (((E.v163401 r Y ω j).val + E.P ^ r * (H ω j).val : ℕ) : ZMod N)

def w267190 (m r : ℕ) (δ : ℝ) (a : w354910 L) : Prop :=
  E.v886155 m r E.top → ∀ (X : w131897 → w778835 E.w.D E.top) (H : w131897 → w778835 E.w.D (E.w430760 r)),
    w369767 (fun o => (X o, H o)) → dist (E.v153280 a E.top X) (E.v153280 a E.top (E.w815037 r X H)) ≤ δ

def v205952 (j : ℕ) : Finset ℕ := Finset.Ico (j * E.N₁) ((j + 1) * E.N₁ - 1)

def w317654 (j : ℕ) : Set ℝ := ⋃ t ∈ E.v205952 j, E.g.w158275 t

def w368455 (j : ℕ) : ℝ := E.g.β * Real.exp (j * E.N₁ * E.g.η)

def w348346 : ℝ := ((E.N₁ : ℝ) - 1) * E.g.η

def w889942 (x : (L ≃ₐ[ℚ] L) × ℕ) : (L ≃ₐ[ℚ] L) × ℕ :=
  (E.w196953⁻¹ ^ ((E.w646443 - 1 - x.2) / E.m₁) * x.1, x.2 + (E.w646443 - 1 - x.2) / E.m₁ * E.m₁)

abbrev w263970 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℕ

def v500975 (f : w263970 L) : w354910 L := fun τ k μ =>
  ∑ j ∈ Finset.range E.w646443, if k < f τ j then (E.w317654 j).indicator 1 μ else 0

abbrev w556548 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] : Type := (L ≃ₐ[ℚ] L) → ℕ → ℕ → ℝ≥0

def w740982 (v : w556548 L) : w354910 L := fun τ k μ =>
  ∑ j ∈ Finset.range E.w646443, v τ j k * (E.w317654 j).indicator 1 μ

open Classical in
def v524605 (m r : ℕ) (F : ℕ → w263970 L) : Prop :=
  F 0 = 0 ∧ (∀ i < r, ∃ τ j, j < E.w646443 ∧
      F (i + 1) = Function.update (F i) τ (Function.update (F i τ) j (F i τ j + 1))) ∧
    ∀ i ≤ r, ∀ τ j, F i τ j ≤ m

def v887503 (m r : ℕ) (f : w263970 L) : Prop := ∃ F : ℕ → w263970 L, E.v524605 m r F ∧ F r = f

def v333875 (f : w263970 L) : ℕ := ∑ τ, ∑ j ∈ Finset.range E.w646443, f τ j

def w431501 (f f' : w263970 L) : Prop :=
  ∀ x y : (L ≃ₐ[ℚ] L) × ℕ, x.2 < E.w646443 → y.2 < E.w646443 → f x.1 x.2 ≠ 0 → f' y.1 y.2 ≠ 0 → E.w889942 x ≠ E.w889942 y

open Classical in
def v908082 : Finset ((L ≃ₐ[ℚ] L) × ℕ) := (Finset.univ ×ˢ Finset.range E.w646443).image E.w889942

open Classical in
def w454603 (f : w263970 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : ℕ :=
  ∑ x ∈ (Finset.univ ×ˢ Finset.range E.w646443).filter (fun x => E.w889942 x = V), f x.1 x.2

open Classical in
def w336639 (v : w556548 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : w556548 L :=
  fun τ j k => if E.w889942 (τ, j) = V then v τ j k else 0

def w818103 (μ : Type) [DecidableEq μ] : Matrix (Option μ) (Option μ) ℤ :=
  fun i j => if i = j ∨ (i ≠ none ∧ j = none) then 1 else 0

def w943211 {ι : Type} [Fintype ι] (G : Matrix ι ι ℤ) (r : ℕ) {q : ι → ℕ} (X : ∀ i, w131897 → w778835 E.w.D (q i)) :
    ι → w131897 → w778835 E.w.D (E.P ^ r) :=
  fun i ω => ∑ j, G i j • E.v163401 r (X j) ω

def w323743 (m : ℕ) (a : w354910 L) (q : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ E.sc.n ∧ (m : ℝ) ≤ E.Z ∧ w354910.w662836 E.g m a ∧ w668408 E.w E.sc m q

def v970510 (z : E.w.W.M.F) : Prop := v721114 E.w.toExt E.sc.T z ∧ w682062 E.w.toExt E.sc.T (E.sc.T ^ 2)⁻¹ z

def w295295 {ν : Type} [Fintype ν] [DecidableEq ν] {q : ν → ℕ} [∀ i, NeZero (q i)]
    (X : ∀ i, w131897 → w778835 E.w.D (q i)) : Prop :=
  w369767 (fun o i => X i o)

def w158919 {ν : Type} [Fintype ν] (a : ν → w354910 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, w131897 → w778835 E.w.D (q i)) : E.w.W.M.F :=
  w381257 Finset.univ fun i => E.ℛ.w293067 (a i) (q i) (X i)

def w039934 {ι : Type} [Fintype ι] (F F' : ℕ → w263970 L) (t : ι → ℕ × ℕ) (q : ι → ℕ) [∀ i, NeZero (q i)]
    (X : ∀ i, w131897 → w778835 E.w.D (q i)) : ℝ :=
  w530770 (E.S.v040221 (E.w158919 (fun z => E.v500975 (F (t z).1)) q X)) (E.S.v040221 (E.w158919 (fun z => E.v500975 (F' (t z).2)) q X))

end w541013

end w920300
