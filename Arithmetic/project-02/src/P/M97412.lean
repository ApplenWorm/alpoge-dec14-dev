module
public import P.M82565
public import P.M22139
public import P.M68380

@[expose] public section

namespace w439130.V.w052580
def w472581 : ℕ → ℕ := w618655.w126701 w056610.w093235
def w091914 : ℕ → ℕ := w618655.w126701 w056610.w685127
end w439130.V.w052580

noncomputable section
namespace w439130.V.w052580
open AlgebraicGeometry NumberField Module MvPolynomial w439130.V.w618655 w596018

section Defs
variable {k : Type} [Field k] [NumberField k] {V : w596018 k} {D : V.X.IdealSheafData}

def w215446 (D : V.X.IdealSheafData) {t : ℕ} (u : Fin t → V.K) : Prop :=
  ∀ x : V.X, ∃ (y : Fin V.dim → V.X.presheaf.stalk x) (J : Finset (Fin V.dim)) (U : V.X.affineOpens) (hx : x ∈ U.1)
    (h : Γ(V.X, U.1)), (∀ a : V.X.presheaf.stalk x, ∃ c : Fin V.dim → V.X.presheaf.stalk x,
      KaehlerDifferential.D k V.K (algebraMap _ V.K a) =
        ∑ i, algebraMap _ V.K (c i) • KaehlerDifferential.D k V.K (algebraMap _ V.K (y i))) ∧
      D.ideal U = Ideal.span {h} ∧ Associated (V.X.presheaf.germ U.1 x hx h) (∏ i ∈ J, y i) ∧
      ∀ i ∈ J, algebraMap _ V.K (y i) ∈ Set.range u

def w667799 {M : ℕ} (i : Fin (M + 1)) : Fin (2 * M + 1 + 1) := ⟨2 * i, by omega⟩

def w921137 (g : ℕ) (d : V.w001041 D) (T : Fin V.dim → Fin (V.M + 1)) {N : ℕ}
    (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) : Prop :=
  w260337 g d.v399641 (fun l => w667799 (T l)) ∧ N ≤ g ∧
    (∃ t ≤ g, ∃ u : Fin t → V.K, (∀ l, w913216 g (V.w335257 d.θ) (u l)) ∧ w215446 D u) ∧
    ∀ i, ∃ f : V.K, w913216 g (V.w335257 d.θ) f ∧ ω i = f • exteriorPower.ιMulti V.K V.dim
      fun l => KaehlerDifferential.D k V.K (V.coord (T l) / V.coord 0)
end Defs

def w969618 (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : w596018 k) (D : V.X.IdealSheafData)
    (d : V.w001041 D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ) (ω : Fin (N + 1) → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    (∀ i, V.w670745 D a (ω i)) → a ≤ g → w921137 g d T ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (P : V.v294081 F), P.pt ∉ D.support →
      ∀ (y : Fin (V.M + 1) → F) (z : Fin (N + 1) → F), w223183 P V.coord y → w223183 P ω z → y 0 ≠ 0 →
        (w536890 (e g (finrank k F)) fun l => y (T l) / y 0) ∨
          Height.logHeight z / finrank k F ≤ V.w371612 D y +
            (a + 1 / (g + 1) : ℝ) * (Height.logHeight y / finrank k F) +
            err g (finrank k F) (Real.log |(discr F : ℝ)|) (Real.log |(discr k : ℝ)|)

variable (G : ℕ → ℕ)

def w600043 : Prop := w969618 (w300917 G) fun g r L L₀ => L / r - L₀ + G (g + r)
def w583380 : Prop := w969618 (fun g _ => G g) fun g r L _ => G (g + r) * (1 + L)

def w634834 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : 𝓞 k), θ ≠ 0 →
  IntermediateField.adjoin ℚ {(θ : k)} = ⊤ → (w536890 g fun _ : Unit => (θ : k)) →
    finrank ℚ k ≤ g ∧ |discr k| ≤ G g ∧ Height.logHeight₁ (θ : k) ≤ G g ∧
      ∃ R : ℕ, 0 < R ∧ R ≤ G g ∧ θ ∣ R ∧ ∀ c : 𝓞 k, R * c ∈ Algebra.adjoin ℤ {θ}
def w926538 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : w596018 k)
  (D : V.X.IdealSheafData) (d : V.w001041 D), (w536890 g fun _ : Unit => (d.θ : k)) →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (y : Fin (V.M + 1) → F),
      (∃ (H : MvPolynomial (Fin (V.M + 1)) (𝓞 k)) (e : ℕ), H.IsHomogeneous e ∧
        V.w936987 D H ∧ aeval y (H.map (algebraMap (𝓞 k) k)) ≠ 0) → y ≠ 0 →
      (finrank ℚ k : ℝ) * d.v399641.w372658 (w741981 V.M d.θ y) ≤ V.w371612 D y + G g ∧
        Height.logHeight (w741981 V.M d.θ y) ≤ Height.logHeight y + G g * finrank k F
def w162634 : Prop := ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (V : w596018 k)
  (D : V.X.IdealSheafData) (d : V.w001041 D) (T : Fin V.dim → Fin (V.M + 1)) (a N : ℕ)
  (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]) (E : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] V.K), w721826 d.w107538 E →
    (∀ i, V.w670745 D a (ω i)) → w921137 g d T ω →
      w056610.w461013 (g + 2 * (g + 1) ^ 2) d.v399641 1 a fun i => E (ω i)
def w353236 : Prop := ∀ (k : Type) [Field k] [NumberField k] (V : w596018 k)
  (D : V.X.IdealSheafData), w628910 D → ∀ (N : ℕ) (ω : Fin N → ⋀[V.K]^V.dim Ω[V.K⁄k]),
    ∃ (g : ℕ) (d : V.w001041 D) (T : Fin V.dim → Fin (V.M + 1)), w921137 g d T ω

def w362557 : Prop := ∀ G G', Lift G G' → w634834 G'
def w331302 : Prop := ∀ G G', Lift G G' → w634834 G → w926538 G'
def w174938 : Prop := w813242 → w486553 → w162634
def w074897 : Prop := w179014 → w223250 → w961652 → w162634 →
  ∀ G G', Lift G G' → v074912.v602443 G → w634834 G → w926538 G →
    (w056610.w622430 G → w600043 G') ∧ (w056610.w386600 G → w583380 G')
def w087309 : Prop := w246217 → w840435 → w641662 → w360520 →
  w890880 → w353236
def w419899 : Prop := w353236 → ∀ G, w600043 G → w316916

def w045188 : Prop := (Computable w472581 ∧ w600043 w472581) ∧
  Computable w091914 ∧ w583380 w091914

end w439130.V.w052580
