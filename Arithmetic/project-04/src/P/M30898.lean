module
public import P.M21140
public import P.M25134
public import P.M28577

@[expose] public section

noncomputable section
namespace w439130.v875870.w604267
open w351061 AlgebraicGeometry NumberField Module IsLocalRing w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328
open w439130.V.w052580 w667230

def w651519 : Prop := ∀ (K M ι : Type) [Field K] [CharZero K] [Field M] [CharZero M] [Algebra K M] [Finite ι] (n : ℕ)
  (τ : Fin n → K) (R : Subalgebra ℚ M) (D : ι → Derivation ℚ M M) (H ρ : M), IsTranscendenceBasis ℚ τ →
  (⊤ : IntermediateField ℚ K).FG → Algebra.IsAlgebraic K M → (∀ x : M, IsAlgebraic R x) → R.FG →
  (∀ j, ∀ r ∈ R, IsIntegral R (D j r)) → H ∈ R → H ≠ 0 → (∀ j, IsIntegral R (D j H / H)) → IsIntegral R (H * ρ) →
  ¬ IsIntegral R ρ → ∃ O : ValuationSubring M, w556954 ℚ n (O.comap (algebraMap K M)) ∧ (∀ r ∈ R, r ∈ O) ∧ ρ ∉ O ∧
    ∀ j (x : K), D j (algebraMap K M x) / algebraMap K M x ∈ O

def w313304 : Prop := ∀ (K M : Type) [Field K] [CharZero K] [Field M] [CharZero M] [Algebra K M] (n : ℕ)
  (O : ValuationSubring M), Algebra.IsAlgebraic K M → w556954 ℚ n O → w556954 ℚ n (O.comap (algebraMap K M))

def w090592 : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [CharZero K] [Algebra k K] (n : ℕ)
  (O : ValuationSubring K), w556954 ℚ n O → w556954 k n O

def w682922 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (U : V.X.affineOpens) (s n : ℕ)
  (t : Fin s → V.K) (τ : Fin V.dim → V.K) (w107538 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K : V.v211053)
  (φ κ : V.K) (Y W : V.X.IdealSheafData) (c : ℚ≥0) (h j : Fin n → V.K), (∃ x, x ∈ U.1) → w462873 U t →
  (∀ a b, w107538 b (τ a) = if a = b then 1 else 0) → K.w943873 (φ • v633096 τ) → K.w660656 U κ →
  w959603 Y c W → w085055 Y U h → w085055 W U j → (∃ i, h i ≠ 0) ∧ (∃ l, j l ≠ 0) ∧ ∀ l, j l ≠ 0 →
    ∀ O : ValuationSubring V.K, w556954 ℚ V.dim O → w032380 O t → ∃ (u : Fin V.dim → V.K) (i : Fin n),
      1 ≤ O.valuation ((κ / (φ * j l)) ^ c.den * h i ^ c.num * (Matrix.of fun a b => w107538 b (u a) / u a).det ^ c.den)

def w463130 : Prop := ∀ (k : Type) [Field k] (V : w667230 k) (Y : V.X.IdealSheafData),
  (Y ≠ ⊥ → Y.support ≠ ⊤) ∧ ∀ U : V.X.affineOpens, ∃ (n : ℕ) (h : ℕ → V.K), (∀ i ≥ n, h i = 0) ∧
    ∀ m ≥ n, w085055 Y U fun i : Fin m => h i

def w128115 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (Y : V.X.IdealSheafData)
  (l : V.w793149) (U : V.X.affineOpens) (n : ℕ) (h : Fin n → V.K) (s : ℕ) (t : Fin s → V.K), w722998 Y l →
  w085055 Y U h → w462873 U t → ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
    (P : V.v294081 F) (w : w877358 F), P.pt ∈ U.1 → P.pt ∉ Y.support → (∀ j, w.norm (P.v080867 (t j)) ≤ w.bound N) →
      |l F P w + Real.log (⨆ i, w.norm (P.v080867 (h i)))| ≤ Real.log (w.bound N')

def w884543 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (Y : V.X.IdealSheafData),
  ∃ l, w722998 Y l

def w955953 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (Y : V.X.IdealSheafData),
  w628910 Y → w950519 Y 1

def w212865 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (Y : V.X.IdealSheafData)
  (r : ℕ), (∀ x ∈ Y.support, IsClosed ({x} : Set V.X) → ∃ z : Fin (r + 1) → V.X.presheaf.stalk x,
    w184522 z ∧ ∀ i, algebraMap _ V.K (z i) ∈ w943580 Y x) → w950519 Y (r + 1 : ℕ)

variable (G : ℕ → ℕ)

def w140078 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s n e : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), w260337 g P T → w798481.w360299 P T → e ≤ g → (∀ j, w854558 g (P.x ∘ T) (t j)) →
  (∀ i, w854558 g (P.x ∘ T) (b i)) → (∃ i, b i ≠ 0) → (∀ O : ValuationSubring P.K, w556954 ℚ P.n O →
    w032380 O t → ∃ u i, 1 ≤ O.valuation (b i * P.w965591 u ^ e)) →
  ∀ O : ValuationSubring P.K, w032380 O t → ∃ u i, (∀ l, w854558 (G g) (P.x ∘ T) (u l)) ∧ P.w965591 u ≠ 0 ∧
    1 ≤ O.valuation (b i * P.w965591 u ^ e)

def w676429 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s n e : ℕ) (t : Fin s → P.K)
  (b : Fin n → P.K), w260337 g P T → w798481.w360299 P T → s ≤ g → n ≤ g → e ≤ g →
  (∀ j, w854558 g (P.x ∘ T) (t j)) → (∀ i, w854558 g (P.x ∘ T) (b i)) → (∃ i, b i ≠ 0) →
  (∀ O : ValuationSubring P.K, w556954 ℚ P.n O → w032380 O t →
    ∃ u i, 1 ≤ O.valuation (b i * P.w965591 u ^ e)) →
  ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F) (w : w877358 F), w845992 (G g) (P.x ∘ T) z →
    (∀ j, w.norm (z.val (t j)) ≤ w.bound (v038148 g)) → ∃ u i, (∀ l, w854558 (G g) (P.x ∘ T) (u l)) ∧
      P.w965591 u ≠ 0 ∧
        1 ≤ w.bound (v038148 (G g)) * (w.norm (z.val (b i)) * w.norm (z.val (P.w965591 u)) ^ e)

def w631147 : Prop := w850248.w657585 → w329409.w918775 → w313304 → w651519
def w276642 : Prop := w825710 → w893318 → w179014 → w090592 → w682922
def w230808 : Prop := w110534 → w558349 → w859459 → w128115
def w713173 : Prop := w850248.w248227 → w850248.w469660 → w651519 → ∀ G G', Lift G G' →
  v074912.v602443 G → w242247 G → w281902 G → w329409.w363371 G → w140078 G'
def w779998 : Prop := w110534 → ∀ G G', Lift G G' → v074912.v602443 G → w242247 G → w819699 G →
  w140078 G → w676429 G'
def w753611 : Prop := w110534 → w945519 → w893318 → w179014 → w127531 → w682922 →
  ∀ G G', Lift G G' → v074912.v602443 G → w895891 G → w096485 G → w676429 G → w460461 G →
    w071911 G → (w805800 G → w532780 G') ∧ (w854806 G → w765875 G')
def w539281 : Prop := w110534 → w572412 → w725322 → w945519 → w893318 → w179014 →
  w558349 → v875870.w128115 → w064737 → w463130 → w128115 → ∀ G₀, w096485 G₀ →
    ∀ G, (w532780 G → w856990) ∧ (w765875 G → w893283)
def w864754 : Prop := w110534 → w686008 → w856990 → w458635
def w123210 : Prop := w110534 → w572412 → w558349 → w463130 → w884543
def w587750 : Prop := w698456 → w999169 → w686008 → w893318 →
  w921072 → w955953
def w440298 : Prop := w558865 → w851153 → w686008 → w914881 →
  w486553 → w562526 → w893318 → w463130 → w212865

end w439130.v875870.w604267
