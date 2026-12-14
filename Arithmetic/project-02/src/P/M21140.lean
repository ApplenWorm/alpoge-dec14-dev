module
public import P.M88090
public import P.M56807

@[expose] public section

namespace w439130.v875870.w604267
def w704379 : ℕ → ℕ := V.w618655.w126701^[3] V.w214750.w888625
def w958404 : ℕ → ℕ := V.w618655.w126701^[3] V.w214750.w958404
end w439130.v875870.w604267

noncomputable section
namespace w439130.v875870.w604267
open AlgebraicGeometry NumberField Module IsLocalRing TopologicalSpace w439130.V.w618655 w439130.V.w052580 w667230

section Defs
variable {k : Type} [Field k] {V : w667230 k} (Y : V.X.IdealSheafData)

def w943580 (x : V.X) : Set V.K :=
  {f | ∃ (U : V.X.affineOpens) (hx : x ∈ U.1), ∃ a ∈ Y.ideal U, algebraMap _ V.K (V.X.presheaf.germ U.1 x hx a) = f}

def w085055 (U : V.X.affineOpens) {n : ℕ} (h : Fin n → V.K) : Prop :=
  ∀ x ∈ U.1, ∀ f, f ∈ w943580 Y x ↔ ∃ c : Fin n → V.K, (∀ i, w078076 x (c i)) ∧ f = ∑ i, c i * h i

def w722998 (l : V.w793149) : Prop :=
  ∀ x : V.X, ∃ (U : V.X.affineOpens) (n : ℕ) (h : Fin n → V.K) (s : ℕ) (t : Fin s → V.K), x ∈ U.1 ∧
    w085055 Y U h ∧ w462873 U t ∧ ∀ N, ∃ N', ∀ (F : Type) [Field F] [NumberField F] [Algebra k F]
      (P : V.v294081 F) (w : w877358 F), P.pt ∈ U.1 → P.pt ∉ Y.support → (∀ j, w.norm (P.v080867 (t j)) ≤ w.bound N) →
        |l F P w + Real.log (⨆ i, w.norm (P.v080867 (h i)))| ≤ Real.log (w.bound N')

def w959603 (c : ℚ≥0) (W : V.X.IdealSheafData) : Prop := Y ≠ ⊥ ∧ W ≠ ⊥ ∧
  ∀ (x : V.X) (O : ValuationSubring V.K), w556954 k V.dim O → (∀ f, w078076 x f → f ∈ O) →
  (∀ a ∈ maximalIdeal (V.X.presheaf.stalk x), O.valuation (algebraMap _ V.K a) < 1) →
  ∀ η, w303648 x η → ∀ j ∈ w943580 W x, ∃ (u : Fin V.dim → V.K) (g : V.K), ∃ h ∈ w943580 Y x, h ≠ 0 ∧
    η = (g / ∏ i, u i) • v633096 u ∧ (j * g) ^ c.den / h ^ c.num ∈ O

def w950519 (c : ℚ≥0) : Prop := w959603 Y c ⊤
end Defs

def w856990 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (K A : V.v211053) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.w487496 → A.w898903 → (∀ i, w959603 (Y i) (c i) (W i)) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (w988597 w053395 : V.w793149) (w369714 w271016 : Fin p → V.w793149), K.w722998 w988597 →
    A.w722998 w053395 → (∀ i, w722998 (Y i) (w369714 i)) → (∀ i, w722998 (W i) (w271016 i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.v294081 F, P.pt ∉ Z →
    ∀ (T : Finset (w877358 F)) (j : T → Fin p),
      w988597.v319926 P + (∑ w : T, ((c (j w) : ℝ) * w369714 (j w) F P w - w271016 (j w) F P w - w.1.w370835)) / finrank k F ≤
        w810027 k F + ε * w053395.v319926 P + C

def w893283 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (K A : V.v211053) (p : ℕ) (Y W : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.w487496 → A.w898903 → (∀ i, w959603 (Y i) (c i) (W i)) → ∀ ε : ℝ, 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (w988597 w053395 : V.w793149) (w369714 w271016 : Fin p → V.w793149), K.w722998 w988597 →
    A.w722998 w053395 → (∀ i, w722998 (Y i) (w369714 i)) → (∀ i, w722998 (W i) (w271016 i)) → ∀ r : ℕ,
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.v294081 F, P.pt ∉ Z →
    ∀ (T : Finset (w877358 F)) (j : T → Fin p),
      w988597.v319926 P + (∑ w : T, ((c (j w) : ℝ) * w369714 (j w) F P w - w271016 (j w) F P w - w.1.w370835)) / finrank k F ≤
        ε * w053395.v319926 P + C * (1 + Real.log |(discr F : ℝ)|)

def w458635 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (V : w667230 k) (K A : V.v211053) (p : ℕ) (Y : Fin p → V.X.IdealSheafData)
    (c : Fin p → ℚ≥0), K.w487496 → A.w898903 → (∀ i, w950519 (Y i) (c i)) → ∀ (r : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : Closeds V.X, Z ≠ ⊤ ∧ ∀ (w988597 w053395 : V.w793149) (w369714 : Fin p → V.w793149),
    K.w722998 w988597 → A.w722998 w053395 → (∀ i, w722998 (Y i) (w369714 i)) →
  ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] [Algebra k F], finrank k F ≤ r → ∀ P : V.v294081 F, P.pt ∉ Z →
    ∀ (T : Finset (w877358 F)) (j : T → Fin p),
      w988597.v319926 P + (∑ w : T, ((c (j w) : ℝ) * w369714 (j w) F P w - w.1.w370835)) / finrank k F ≤
        w810027 k F + ε * w053395.v319926 P + C

def w253412 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : w667230 k) (q s : ℕ) (𝒜 : V.v420879 q s) (K A : V.v211053)
    (φ : V.K) (κ a : Fin (q + 1) → V.K) (m : ℕ) (σ : Fin (V.dim + 1) → V.K), 𝒜.v074912 g →
    K.w943873 (φ • v633096 𝒜.τ) → w854558 g 𝒜.τ φ → (∀ i, 𝒜.w148481 g K i (κ i)) →
    A.w206788 m σ → m ≤ g → (∀ l, w854558 g 𝒜.τ (σ l)) → (∀ i, 𝒜.w148481 g A i (a i)) →
  ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), (∀ i, P.pt ∈ (𝒜.U i).1) →
    w536890 (e g (finrank ℚ F)) (P.v080867 ∘ 𝒜.τ) ∨
    ∀ (b : w877358 F → Fin (q + 1)) (T : Finset (w877358 F)) (Y W : T → V.X.IdealSheafData) (c : T → ℚ≥0)
      (h j : T → Fin g → V.K), (∀ w, 𝒜.w912014 P w (b w)) → (∀ w, w959603 (Y w) (c w) (W w) ∧
        (c w).num + (c w).den ≤ g ∧ w085055 (Y w) (𝒜.U (b w)) (h w) ∧ w085055 (W w) (𝒜.U (b w)) (j w) ∧
        ∀ i, w854558 g 𝒜.τ (h w i) ∧ w854558 g 𝒜.τ (j w i)) →
      (∑ᶠ w : w877358 F, -Real.log (w.norm (P.v080867 (κ (b w))))) +
          ∑ w : T, (-(c w : ℝ) * Real.log (⨆ i, w.1.norm (P.v080867 (h w i))) +
            Real.log (⨆ i, w.1.norm (P.v080867 (j w i))) - w.1.w370835) ≤
        1 / (g + 1) * (∑ᶠ w : w877358 F, -Real.log (w.norm (P.v080867 (a (b w))))) +
          err g (finrank ℚ F) (Real.log |(discr F : ℝ)|)

variable (G : ℕ → ℕ)

def w532780 : Prop := w253412 (w300917 G) fun g d L => L + G (g + d)
def w765875 : Prop := w253412 (fun g _ => G g) fun g d L => G (g + d) * (1 + L)

def w451509 : Prop := (Computable w704379 ∧ w532780 w704379) ∧
  Computable w958404 ∧ w765875 w958404

end w439130.v875870.w604267
