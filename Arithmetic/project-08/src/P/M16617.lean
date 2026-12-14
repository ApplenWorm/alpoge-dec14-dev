import P.M84763
import P.M27534

noncomputable section

open NumberField Height Module Polynomial

namespace w439130.w705092.v746865

def w905247 {R K : Type} [CommRing R] [Field K] [Algebra R K] (f : R[X]) {d : ℕ} (α : Fin d → K) : Prop :=
  f.map (algebraMap R K) = C (algebraMap R K f.leadingCoeff) * ∏ i, (X - C (α i))

def v225305 {K : Type} [Field K] {d : ℕ} (w : AbsoluteValue K ℝ) (α : Fin d → K) : ℝ :=
  ⨆ p : Fin d × Fin d, w (α p.1 - α p.2)

def v834982 {F : Type} (L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
    (S : Set (FinitePlace F)) : Set (FinitePlace L) :=
  {v | ∃ w ∈ S, v.maximalIdeal.asIdeal.under (𝓞 F) = w.maximalIdeal.asIdeal}

def w056826 : Prop := ∀ (R K : Type) [CommRing R] [Field K] [CharZero K] [Algebra R K] [FaithfulSMul R K]
  (f : R[X]) (d : ℕ) (α : Fin d → K), f ≠ 0 → w905247 f α → f.natDegree = d ∧ algebraMap R K f.discr =
    algebraMap R K f.leadingCoeff ^ (2 * d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, (α i - α j) ^ 2

def w958632 : Prop := ∀ (F E ι : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [Finite ι] (x : ι → F), logHeight (algebraMap F E ∘ x) = finrank F E * logHeight x

def w920195 : Prop :=
  (∀ (F : Type) [Field F] [NumberField F] (S T : Set (FinitePlace F)),
    0 ≤ w563039 S ∧ (T.Finite → S ⊆ T → w563039 S ≤ w563039 T)) ∧
  (∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (y : Fin d → F), Function.Injective y → (w079489 y).Finite) ∧
  (∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L],
    v834982 L (Set.univ : Set (FinitePlace F)) = Set.univ ∧ (∀ S : Set (FinitePlace F), S.Finite → (v834982 L S).Finite) ∧
    ∀ (w : FinitePlace F) (v : FinitePlace L), v ∈ v834982 L {w} → ∀ x : F,
      (v (algebraMap F L x) ≤ 1 ↔ w x ≤ 1) ∧ (v (algebraMap F L x) = 1 ↔ w x = 1)) ∧
  ∀ m : ℤ, m ≠ 0 → {w : FinitePlace ℚ | w m < 1}.Finite ∧ w563039 {w : FinitePlace ℚ | w m < 1} = Real.log (w570589 m)

def w754696 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] (S : Set (FinitePlace F)), S.Finite →
  (∀ w ∉ S, Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal) →
    Real.log |(NumberField.discr L : ℝ)| + w563039 (v834982 L S) ≤
      finrank F L * (Real.log |(NumberField.discr F : ℝ)| + w563039 S) + finrank ℚ L * Real.log (finrank F L)

def w728011 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (d : ℕ)
  (f : F[X]) (α : Fin d → L), f ≠ 0 → w905247 f α → Function.Injective α → {w | ¬ w966096 f w}.Finite ∧
    ∀ w, w966096 f w → ∃ a b : F, a ≠ 0 ∧ ∀ v ∈ v834982 L {w}, ∀ i, v ((α i - algebraMap F L b) / algebraMap F L a) ≤ 1 ∧
      ∀ j, i ≠ j → v ((α i - α j) / algebraMap F L a) = 1

def w522663 : Prop := ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [IsGalois F L] (d : ℕ) (β : Fin d → L) (w : FinitePlace F), IntermediateField.adjoin F (Set.range β) = ⊤ →
  (∀ (σ : L ≃ₐ[F] L) i, σ (β i) ∈ Set.range β) →
  (∀ v ∈ v834982 L {w}, ∀ i, v (β i) ≤ 1 ∧ ∀ j, i ≠ j → v (β i - β j) = 1) →
    Algebra.IsUnramifiedIn (𝓞 L) w.maximalIdeal.asIdeal

def w571829 : Prop := ∀ (K : Type) [Field K] [CharZero K] (w : AbsoluteValue K ℝ) (f : ℤ[X]) (d : ℕ) (α : Fin d → K),
  IsNonarchimedean w → 2 ≤ d → f ≠ 0 → w905247 f α →
    w f.discr ≤ v225305 w α ^ (d * (d - 1)) ∧ w f.discr ≤ (w f.leadingCoeff * v225305 w α) ^ 2 ∧
      ∀ l : ℕ, l.Prime → w l < 1 → w (d * f.leadingCoeff) = 1 → v225305 w α < 1 → w f.discr ≤ w l ^ (d - 1)

def w286349 : Prop := ∀ d : ℕ, ∀ ε > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ (f : ℤ[X]) (N : ℕ) (q : ℚ), f.natDegree = d →
  f.discr ≠ 0 → 0 < N → q ≠ 0 → (∀ (K : Type) [Field K] [NumberField K] (α : Fin d → K) (w : FinitePlace K),
    w905247 f α → w (q : K) ≤ v225305 w.1 α ^ N) → ∀ α ∈ f.rootSet ℂ, ∀ β ∈ f.rootSet ℂ,
      ‖α - β‖ ≤ B * w570589 (f.leadingCoeff * f.discr) ^ (1 + ε) * |(q : ℝ)| ^ (N : ℝ)⁻¹

def w064238 : Prop :=
  (∀ m : ℤ, 1 ≤ w570589 m ∧ (m ≠ 0 → w570589 m ≤ |(m : ℝ)|) ∧ ∀ m' : ℤ, w570589 (m * m') ≤ w570589 m * w570589 m') ∧
  ∀ d : ℕ, ∃ c ≥ (1 : ℝ), ∀ f : ℤ[X], f ≠ 0 → f.natDegree = d → 1 ≤ size f ∧ (∀ i, |(f.coeff i : ℝ)| ≤ size f) ∧
    |(f.discr : ℝ)| ≤ c * size f ^ (2 * d - 2) ∧ (∀ α ∈ f.rootSet ℂ, ‖α‖ ≤ c * size f) ∧
    (∀ α : Fin d → ℂ, w905247 f α → |(f.leadingCoeff : ℝ)| * ∏ i, max 1 ‖α i‖ ≤ c * size f) ∧
    ∀ x y : ℤ, |(MvPolynomial.eval ![x, y] (f.homogenize d) : ℝ)| ≤ c * size f * max |(x : ℝ)| |(y : ℝ)| ^ d

def v572444 : Prop := ∀ (f : ℤ[X]) (d : ℕ) (x y V : ℤ) (α : Fin d → ℂ), f.natDegree = d → w905247 f α → IsCoprime x y →
  V = MvPolynomial.eval ![x, y] (f.homogenize d) → V ≠ 0 → (V : ℂ) = f.leadingCoeff * ∏ i, (x - α i * y) ∧
    ∃ (g : ℤ[X]) (β : Fin d → ℂ), g.natDegree = d ∧ g.leadingCoeff = V ∧ g.discr = f.discr ∧
      (∀ i, β i ∈ g.rootSet ℂ) ∧ ∀ i j, β i - β j = (α i - α j) / ((x - α i * y) * (x - α j * y))

def w891903 : Prop := ∀ d : ℕ, 2 ≤ d → ∃ c ≥ (0 : ℝ), ∀ (α : Fin d → ℂ) (x y : ℂ), (∀ i, x - α i * y ≠ 0) → ∃ a b,
  max ‖x‖ ‖y‖ ^ (d - 2) * ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ ≤ c * (∏ i, max 1 ‖α i‖) ^ (d - 2) *
    (∏ i, ‖x - α i * y‖) * ‖(α a - α b) / ((x - α a * y) * (x - α b * y))‖

def w065918 : Prop := ∀ d : ℕ, ∃ c ≥ (1 : ℝ), ∀ (G : MvPolynomial (Fin 2) ℤ) (L : ℝ), G.IsHomogeneous d →
  Squarefree (MvPolynomial.map (Int.castRingHom ℚ) G) → (∀ s, |(G.coeff s : ℝ)| ≤ L) →
    ∃ (f : ℤ[X]) (t : ℕ), t ≤ d ∧ f ≠ 0 ∧ f.natDegree = d ∧ f.discr ≠ 0 ∧ size f ≤ c * L ∧
      ∀ x y : ℤ, MvPolynomial.eval ![x, y - t * x] (f.homogenize d) = MvPolynomial.eval ![x, y] G

def w356923 : Prop := w611278.w467637 → w920195 → w754696
def w148084 : Prop := w056826 → w920195 → w728011
def w023126 : Prop := w958632 → w920195 → w754696 → w728011 → w522663 → v819083 →
  v501818
def w145351 : Prop := w920195 → v819083 → v244741
def w912824 : Prop := w056826 → w571829
def w798573 : Prop := w056826 → w920195 → v501818 → w286349
def w482730 : Prop := w056826 → w064238
def w126034 : Prop := w056826 → w064238 → w571829 → w286349 → w940242
def w893754 : Prop := w064238 → w940242 → w626297
def w782898 : Prop := w056826 → v572444
def w563788 : Prop := w064238 → v572444 → w940242 → v447140
def w164787 : Prop := w056826 → w064238 → v572444 → w891903 → w940242 → w367007
def w416202 : Prop := w056826 → w065918
def w625066 : Prop := w064238 → w065918 → w367007 → w794947

def w042809 : Prop := v501818 ∧ v244741 ∧ w940242 ∧ w626297 ∧ v447140 ∧ w367007 ∧ w794947

theorem w525456 (w023846 : w611278.w467637) (discr : w056826) (ext : w958632)
    (w903181 : w920195) (w771921 : w356923) (good : w148084) (w420304 : w522663)
    (divisors : w023126) (integers : w145351) (loc : w912824) (complex : w798573) (size : w482730)
    (w650253 : w126034) (monic : w893754) (transform : w782898) (w273796 : w563788) (w803124 : w891903)
    (w113556 : w164787) (w381272 : w416202) (w314168 : w625066) (points : v819083) : w042809 :=
  have hd := divisors ext w903181 (w771921 w023846 w903181) (good discr w903181) w420304 points
  have hs := size discr
  have hw := w650253 discr hs (loc discr) (complex discr w903181 hd)
  have ht := w113556 discr hs (transform discr) w803124 hw
  ⟨hd, integers w903181 points, hw, monic hs hw, w273796 hs (transform discr) hw, ht, w314168 hs (w381272 discr) ht⟩

end w439130.w705092.v746865
