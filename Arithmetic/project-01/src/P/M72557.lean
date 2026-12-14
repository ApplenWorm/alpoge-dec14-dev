module
public import P.M88090
public import P.M69096
public import P.M77983

@[expose] public section

noncomputable section
namespace w439130.v875870
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328 w439130.V.w052580 w667230

def w110534 : Prop := ∀ (F : Type) [Field F] [NumberField F],
  (∀ (w : w877358 F) (x y : F), w.norm (x * y) = w.norm x * w.norm y ∧ w.norm x⁻¹ = (w.norm x)⁻¹ ∧ 0 ≤ w.norm x ∧
    (w.norm x = 0 ↔ x = 0) ∧ w.norm (x + y) ≤ w.bound 2 * max (w.norm x) (w.norm y)) ∧
  (∀ (w : w877358 F) (N N' : ℕ+), 1 ≤ w.bound N ∧ w.bound (N * N') = w.bound N * w.bound N' ∧ 0 ≤ w.w370835 ∧
    (w.bound N ≠ 1 → w.w370835 ≤ Real.log (w.bound N))) ∧
  (∀ x : F, x ≠ 0 → {w : w877358 F | w.norm x ≠ 1}.Finite ∧ ∑ᶠ w : w877358 F, Real.log (w.norm x) = 0) ∧
  (∀ N : ℕ+, ∑ᶠ w : w877358 F, Real.log (w.bound N) = 2 * finrank ℚ F * Real.log (N : ℕ)) ∧
  ∀ (ι : Type) [Fintype ι] (x : ι → F), x ≠ 0 → logHeight x = ∑ᶠ w : w877358 F, Real.log (⨆ i, w.norm (x i))

open Classical in
def w625083 {F ι : Type} [Field F] [NumberField F] (w : w877358 F) (u : ι → F) : ℝ :=
  if ∃ i, w.norm (u i) ≠ 1 then w.w370835 else 0

def w849446 {K ι : Type} [Field K] [CharZero K] {n : ℕ} (g : ℕ) (τ : Fin n → K) (w107538 : Fin n → Derivation ℚ K K)
    (t : ι → K) (b : K) : Prop := ∀ O : ValuationSubring K, w032380 O t →
  ∃ u : Fin n → K, (∀ i, w854558 g τ (u i)) ∧ 1 ≤ O.valuation (b * (Matrix.of fun i j => w107538 j (u i) / u i).det)

def w493314 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)),
  w260337 g P T → w798481.w360299 P T → ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F),
    w845992 (e g (finrank ℚ F)) (P.x ∘ T) z → w536890 (e g (finrank ℚ F)) (z.val ∘ P.x ∘ T) ∨
    ∀ ℓ : w877358 F → ℝ, ℓ.support.Finite → (∀ w : w877358 F, ∃ u : Fin P.n → P.K, (∀ i, w854558 g (P.x ∘ T) (u i)) ∧
      P.w965591 u ≠ 0 ∧ ℓ w ≤ Real.log (w.norm (z.val (P.w965591 u))) - w625083 w (z.val ∘ u) +
        Real.log (w.bound (v038148 g))) →
      ∑ᶠ w, ℓ w ≤ 1 / (g + 1) * logHeight (z.val ∘ P.x) + err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def w805800 : Prop := w493314 (w300917 G) fun g d L => L + G (g + d)
def w854806 : Prop := w493314 (fun g _ => G g) fun g d L => G (g + d) * (1 + L)

def w819699 : Prop := ∀ (E : w198150) (g : ℕ) (α β : Type) [Fintype α] [Fintype β] (a : α → E.K) (b : β → E.K),
  E.w889322 g a → E.w889322 g b → (∀ O : ValuationSubring E.K, w032380 O a → ∃ j, 1 ≤ O.valuation (b j)) →
  ∀ (F : Type) [Field F] [NumberField F] (z : v294081 E.K F) (w : w877358 F), w845992 (G g) E.y z →
    (∀ i, w.norm (z.val (a i)) ≤ w.bound (v038148 g)) → ∃ j, 1 ≤ w.bound (v038148 (G g)) * w.norm (z.val (b j))

def w780227 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s : ℕ) (t : Fin s → P.K) (b : P.K),
  w260337 g P T → w798481.w360299 P T → s ≤ g → (∀ j, w854558 g (P.x ∘ T) (t j)) → w854558 g (P.x ∘ T) b →
  w849446 g (P.x ∘ T) P.w107538 t b → ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F) (w : w877358 F),
    w845992 (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ w.bound (v038148 g)) →
      ∃ u : Fin P.n → P.K, (∀ i, w854558 g (P.x ∘ T) (u i)) ∧ P.w965591 u ≠ 0 ∧ -Real.log (w.norm (z.val b)) ≤
        Real.log (w.norm (z.val (P.w965591 u))) + Real.log (w.bound (v038148 (G g)))

def w460461 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (s : ℕ) (t : Fin s → P.K) (b : P.K),
  w260337 g P T → w798481.w360299 P T → s ≤ g → (∀ j, w854558 g (P.x ∘ T) (t j)) → w854558 g (P.x ∘ T) b →
  (∀ O : ValuationSubring P.K, w032380 O t → ∃ I : Fin P.n → Fin s, 1 ≤ O.valuation (b * v511422 P.w107538 (t ∘ I))) →
  ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F) (w : w877358 F),
    w845992 (G g) (P.x ∘ T) z → (∀ j, w.norm (z.val (t j)) ≤ w.bound (v038148 g)) →
      ∃ u : Fin P.n → P.K, (∀ i, w854558 (G g) (P.x ∘ T) (u i)) ∧ P.w965591 u ≠ 0 ∧ -Real.log (w.norm (z.val b)) ≤
        Real.log (w.norm (z.val (P.w965591 u))) - w625083 w (z.val ∘ u) + Real.log (w.bound (v038148 (G g)))

def w071911 : Prop := ∀ (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (q s m : ℕ) (t : Fin q → Fin s → P.K)
  (a : Fin q → P.K) (σ : Fin (P.n + 1) → P.K), w260337 g P T → s ≤ g → 0 < m → m ≤ g →
  (∀ i j, w854558 g (P.x ∘ T) (t i j)) → (∀ i, a i ≠ 0 ∧ w854558 g (P.x ∘ T) (a i)) →
  (∀ l, w854558 g (P.x ∘ T) (σ l)) → σ 0 ≠ 0 → (AlgebraicIndependent ℚ fun l : Fin P.n => σ l.succ / σ 0) →
  (∀ i (O : ValuationSubring P.K), w032380 O (t i) → ∀ l, σ l * a i ^ m ∈ O) →
  ∀ (F : Type) [Field F] [NumberField F] (z : v294081 P.K F), w845992 (G g) (P.x ∘ T) z →
    w536890 (G g) (z.val ∘ P.x ∘ T) ∨ ∀ c : w877358 F → Fin q,
      (∀ (w : w877358 F) j, w.norm (z.val (t (c w) j)) ≤ w.bound (v038148 g)) → logHeight (z.val ∘ P.x) ≤
        G g * ((∑ᶠ w : w877358 F, -Real.log (w.norm (z.val (a (c w))))) + finrank ℚ F * G g)

def w895891 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (q s : ℕ) (𝒜 : V.v420879 q s)
  (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), P.pt ∈ (𝒜.U 0).1 → ∃ z : v294081 V.K F,
    z.val = P.v080867 ∧ ∀ g, 𝒜.v074912 g → w536890 (G g) (P.v080867 ∘ 𝒜.τ) ∨ w845992 g 𝒜.τ z

def w668134 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : w667230 k) (q s : ℕ) (𝒜 : V.v420879 q s)
  (w107538 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K)) (K D : V.v211053) (φ κ h : V.K) (i : Fin (q + 1)), 𝒜.v074912 g →
  (∀ a b, w107538 b (𝒜.τ a) = if a = b then 1 else 0) → (∃ x, x ∈ (𝒜.U i).1) → K.w943873 (φ • v633096 𝒜.τ) →
  K.w660656 (𝒜.U i) κ → D.w417471 → 𝒜.w148481 g D i h → w849446 (G g) 𝒜.τ w107538 (𝒜.t i) (κ / φ * h)

def w945519 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (τ : Fin V.dim → V.K),
  AlgebraicIndependent ℚ τ → (∀ f, ∃ g, w854558 g τ f) ∧
    ∃ w107538 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K), ∀ a b, w107538 b (τ a) = if a = b then 1 else 0

def w182755 : Prop := w110534 → ∀ G G', Lift G G' → v074912.v602443 G → w249398 G → w819699 G'
def w293026 : Prop := w110534 → ∀ G G', Lift G G' → v074912.v602443 G → w242247 G →
  (v879065.w363823 G → w805800 G') ∧ (w798481.w998252 G → w854806 G')
def w037203 : Prop := w110534 → ∀ G G', Lift G G' → v074912.v602443 G → w242247 G → w819699 G → w780227 G'
def w911961 : Prop := w110534 → ∀ G G', Lift G G' → v074912.v602443 G → w819699 G → w460461 G'
def w474686 : Prop := w110534 → ∀ G G', Lift G G' → v074912.v602443 G → w819699 G → w805659.w797880 G →
  w071911 G'
def w783363 : Prop := ∀ G G', Lift G G' → v074912.v602443 G → w895891 G'
def w961165 : Prop := w921072 → w893318 → w179014 →
  ∀ G G', v383889 1 G G' → v074912.v602443 G → w668134 G'
def w310896 : Prop := w893318 → w281955 → w850248.w248227 → w945519
def w378137 : Prop := w110534 → w478902 → ∀ G G', Lift G G' → v074912.v602443 G → w819699 G →
  w895891 G → w096485 G'
def w753611 : Prop := w110534 → w945519 → w893318 → w179014 → w127531 →
  ∀ G G', Lift G G' → v074912.v602443 G → w895891 G → w096485 G → w668134 G → w780227 G →
    w460461 G → w071911 G →
      (w805800 G → w413179 G') ∧ (w854806 G → w935896 G')

end w439130.v875870
