import P.M76739

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def w310750 (p : ∀ (L Ω K F : Type) [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra Ω F] [Algebra F K], Ω → Prop) : Prop :=
  w429653 fun L Ω K _ _ _ _ _ t _ => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K]
    [w030724 Ω F], p L Ω K F t

def w042895 : Prop := w505218 fun L Ω K _ _ _ _ _ t x B => B (v892529 K t) (v892529 K t) = 0 ∧
  (∀ D, ∃ q : ℚ, B (v892529 K t) D = q) ∧ B (v892529 K t) (v510590 K ({1, x} : Finset K)) = 1 ∧ w618655 L Ω (v892529 K t) ∧
  ∀ D, w618655 L Ω D → 0 ≤ B (v892529 K t) D

def w342707 : Prop := w310750 fun L Ω K F _ _ _ _ _ _ _ _ t => ∀ (P : w877358 Ω F) (b : w267866 L t),
  ∃ V : ValuationSubring K, w974681 b.1 V ∧ ∀ a : F, algebraMap F K a ∈ V ↔ P.v494659 0 a ∧ b.1 (P.val a) ≤ 1

def v349236 : Prop := w843312 fun L Ω K F _ _ _ _ _ _ _ _ t y B =>
  ∃ (E : v445937 K → v211053 Ω F) (l : v445937 K → w877358 Ω F → w267866 L t → ℝ≥0), Loc y B E l

def w820043 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F] (E : v211053 Ω F)
  (Z : Finset (w877358 Ω F)), ∃ ev : F →ₗ[Ω] Z → Ω, (∀ a ∈ w169090 Ω E, ∀ P : Z, ev a P = P.1.val (a * P.1.v901826 ^ E P)) ∧
    w169090 Ω E ⊓ LinearMap.ker ev = w169090 Ω (E - ∑ P ∈ Z, Finsupp.single P 1) ∧
    (2 * (w236986 Ω F : ℤ) + Z.card ≤ E.v957260 → (w169090 Ω E).map ev = ⊤) ∧
    (E - ∑ P ∈ Z, Finsupp.single P 1 : v211053 Ω F).v957260 = E.v957260 - Z.card

def w533583 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F],
  (∀ S : Finset F, w534867 S → (∀ s ∈ S, s ∈ w169090 Ω (w269440 Ω S)) ∧ 0 ≤ (w269440 Ω S).v957260 ∧ ∀ P : w877358 Ω F,
    w269440 Ω S P = -low (fun s : S => (s : F)) P ∧ ∃ s ∈ S, s ≠ 0 ∧ P.v121985 s = -w269440 Ω S P) ∧
  (∀ (a : F) (E : v211053 Ω F), a ≠ 0 → ∀ φ, a * φ ∈ w169090 Ω (E - v964276 Ω a) ↔ φ ∈ w169090 Ω E) ∧
  ∀ u : F, w345138 Ω [u] → {c : Ω | ∃ P : w877358 Ω F, 2 ≤ P.v121985 (u - algebraMap Ω F c)}.Finite ∧
    0 < (w269440 Ω {1, u}).v957260

def w767388 : Prop := w310750 fun L Ω _ F _ _ _ _ _ _ _ _ t => ∀ S : Finset F, w534867 S → 0 < (w269440 Ω S).v957260 →
  ∀ Q : Finset (S → L), 0 ∉ Q → ∃ (l : S → L) (a : F) (Z : Finset (w877358 Ω F)), (∀ z ∈ Q, l ⬝ᵥ z ≠ 0) ∧
    a = ∑ s : S, w220534 Ω (l s) * (s : F) ∧ v468098 L S a Z ∧ ∀ b : w267866 L t, ∃ P : w877358 Ω F,
      b.1 (P.val (a * P.v901826 ^ w269440 Ω S P)) = v807956 (fun s : S => (s : F)) P b.1

def v287062 : Prop := w843312 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : v445937 K → w877358 Ω F → w267866 L t → ℝ≥0),
  Loc y B E l → ∀ S : Finset F, w534867 S → 0 < (w269440 Ω S).v957260 → ∀ (J : Type) [Fintype J] (R : J → Finset F),
    (∀ j, w534867 (R j)) → ∃ a Z, v468098 L S a Z ∧ ∀ α : J →₀ ℕ, v580090 Ω y B (mono (fun j => v510590 K (R j)) α) (v510590 K S) =
      -∑ P ∈ Z, v463997 fun b => w553964 (l (v510590 K (∏ j, R j ^ α j)) P b)

def w334822 : Prop := w843312 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : v445937 K → w877358 Ω F → w267866 L t → ℝ≥0),
  Loc y B E l → ∀ N (u : F), v010796 L t y B N → w345138 Ω [u] → {c : L | ¬∃ Z : Finset (w877358 Ω F),
    v468098 L {1, u} (u - w220534 Ω c) Z ∧ (∀ P ∈ Z, P.v121985 (u - w220534 Ω c) = 1 ∧ w269440 Ω {1, u} P = 0 ∧
      ∀ b, l (v510590 K {1, u}) P b = 1) ∧ -∑ P ∈ Z, v463997 (fun b => w553964 (l N P b)) ≤ v580090 Ω y B N (v510590 K {1, u})}.Finite

def w964388 : Prop := w843312 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : v445937 K → w877358 Ω F → w267866 L t → ℝ≥0),
  Loc y B E l → ∀ N, v010796 L t y B N → (finrank Ω (w169090 Ω (E N)) : ℝ) = v153280 t y B N ∧
    ∀ (ν : w267866 L t → F → ℝ≥0) U, v061018 (v532100 F N) ν U → U ≤ w169090 Ω (E N) ∧
      ∀ b, ∀ a ∈ U, ∀ P : w877358 Ω F, b.1 (P.val (a * P.v901826 ^ E N P)) ≤ l N P b * ν b a

def v494048 : Prop := w843312 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ N (u : F), v010796 L t y B N → w345138 Ω [u] → ∃ C : ℝ,
  ∀ (j : ℕ) (ν : w267866 L t → F → ℝ≥0) U, v061018 (v532100 F (N + (j : ℚ) • v510590 K {1, u})) ν U →
    (finrank Ω U : ℝ) = v153280 t y B (N + (j : ℚ) • v510590 K {1, u}) → w180682 ν U ≤ j * v580090 Ω y B N (v510590 K {1, u}) + C

def w414203 : Prop := w843312 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : v445937 K → w877358 Ω F → w267866 L t → ℝ≥0),
  Loc y B E l → ∀ (S₀ S : Finset F) a Z, w386538 Ω S₀ S → v468098 L S a Z → ∃ C : ℝ, ∀ (R : Finset F) N N', w534867 R →
    v010796 L t y B N → w694117 L Ω N' (N + v510590 K S) → w694117 L Ω N' (v510590 K S₀ + v510590 K R) →
    ∀ (ν ν' : w267866 L t → F → ℝ≥0) U U', v061018 (v532100 F N) ν U → (finrank Ω U : ℝ) = v153280 t y B N →
      v061018 (v532100 F N') ν' U' → (∀ φ ∈ U, a * φ ∈ U' ∧ ∀ b, ν' b (a * φ) ≤ ν b φ) →
      w165908 ν' U' (S₀ * R : Finset F) → (finrank Ω U' : ℝ) = v153280 t y B N' ∧
        w180682 ν U - ∑ P ∈ Z, v463997 (fun b => w553964 (l (v510590 K R) P b)) - C ≤ w180682 ν' U'

def w078010 : Prop := w843312 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] (S₀ : Finset F) (S : J → Finset F),
  (∀ j, w386538 Ω S₀ (S j)) → ∃ C : ℝ, ∀ j, ∃ (l : S j → L) (a : F), a = ∑ s : S j, w220534 Ω (l s) * (s : F) ∧
    ∀ α β : J →₀ ℕ, β = α + Finsupp.single j 1 → ∀ (ν ν' : w267866 L t → F → ℝ≥0) U U',
      v061018 (v532100 F (w499190 K S₀ S α)) ν U → (finrank Ω U : ℝ) = v153280 t y B (w499190 K S₀ S α) →
      v061018 (v532100 F (w499190 K S₀ S β)) ν' U' → (∀ φ ∈ U, a * φ ∈ U' ∧ ∀ b, ν' b (a * φ) ≤ ν b φ) →
      w165908 ν' U' (v347419 S₀ S β) → (finrank Ω U' : ℝ) = v153280 t y B (w499190 K S₀ S β) ∧
        w180682 ν U - v580090 Ω y B (w499190 K S₀ S α) (w499190 K S₀ S α) / 2 - C ≤
          w180682 ν' U' - v580090 Ω y B (w499190 K S₀ S β) (w499190 K S₀ S β) / 2

def w239062 : Prop := w843312 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] [Nonempty J] (S₀ : Finset F)
  (S : J → Finset F), (∀ j, w386538 Ω S₀ (S j)) → ∃ C : ℝ, ∀ (α : J →₀ ℕ) (ν : w267866 L t → F → ℝ≥0) U,
    v061018 (v532100 F (w499190 K S₀ S α)) ν U → w165908 ν U (v347419 S₀ S α) → (finrank Ω U : ℝ) = v153280 t y B (w499190 K S₀ S α) ∧
      v580090 Ω y B (w499190 K S₀ S α) (w499190 K S₀ S α) / 2 - C * (∑ j, (α j : ℝ) + 1) ≤ w180682 ν U

def w656071 : Prop := w843312 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (Y ι : Type) [AddCommGroup Y] [Module Ω Y] [Fintype ι]
  [LinearOrder ι] (Λ : ValuationSubring K → Set Y) (p : ι → Y →ₗ[Ω] F) N (ν : w267866 L t → Y → ℝ≥0) U,
  v897839 L Λ p N → v061018 Λ ν U → ∃ (ν' : ι → w267866 L t → F → ℝ≥0) (U' : ι → Submodule Ω F),
    finrank Ω U = ∑ i, finrank Ω (U' i) ∧ w180682 ν U = ∑ i, w180682 (ν' i) (U' i) ∧
    (∀ i, v061018 (v532100 F (N i)) (ν' i) (U' i) ∧
      ∀ φ ∈ U, (∀ j, i < j → p j φ = 0) → p i φ ∈ U' i ∧ ∀ b, ν' i b (p i φ) ≤ ν b φ) ∧
    ((∀ i, v010796 L t y B (N i)) → (finrank Ω U : ℝ) ≤ ∑ i, v153280 t y B (N i) ∧
      ((finrank Ω U : ℝ) = ∑ i, v153280 t y B (N i) → ∀ i, (finrank Ω (U' i) : ℝ) = v153280 t y B (N i)))

def w569353 (q : ℕ → Prop) : Prop := w843312 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (Y ι : Type) [AddCommGroup Y]
  [Module Ω Y] [Module F Y] [IsScalarTower Ω F Y] [Fintype ι] (Λ : v445937 K → ValuationSubring K → Set Y)
  (N : ι → v445937 K), v001272 L Ω F Λ N → ∀ (l : List F) D (a : ℝ), q l.length → w345138 Ω l →
    (∀ i, v010796 L t y B (N i + D)) → v753664 L t y B (Λ (D + w709880 K l)) (fun i => N i + (D + w709880 K l)) a →
      v753664 L t y B (Λ D) (fun i => N i + D) (a + l.length)

def v946474 : Prop := w569353 (· = 1)

def w839397 : Prop := w569353 fun _ => True

def w667687 : Prop := w843312 fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] [Nonempty J] (S₀ : Finset F)
  (S R : J → Finset F), (∀ j, w386538 Ω S₀ (S j) ∧ w386538 Ω S₀ (R j) ∧
    ∃ l : List F, w345138 Ω l ∧ w694117 L Ω (w709880 K l) (v510590 K (S j) + v510590 K (R j))) →
  ∃ C : ℝ, ∀ (α : J →₀ ℕ) (ν : w267866 L t → F → ℝ≥0) U, v061018 (v532100 F (w499190 K S₀ S α)) ν U →
    (finrank Ω U : ℝ) = v153280 t y B (w499190 K S₀ S α) →
      w180682 ν U ≤ v580090 Ω y B (w499190 K S₀ S α) (w499190 K S₀ S α) / 2 + C * (∑ j, (α j : ℝ) + 1)

def w910468 : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [w030724 Ω F] (J : Type) [Fintype J]
  (S : J → Finset F), (∀ j, w534867 (S j) ∧ 0 < (w269440 Ω (S j)).v957260) → ∃ S₀, ∀ j, w386538 Ω S₀ (S j)

def w205143 : Prop := w310750 fun L Ω K F _ _ _ _ _ _ _ _ _ => w234578 L Ω K fun _ _ _ _ _ o G e M =>
  ∀ m I, v001272 L Ω F (v762676 F G e m I) (fun α : I => mono M α) ∧ ∀ D, v556251 Ω (v762676 F G e m I D) ∧ letI := w891159 o I
    v897839 L (v762676 F G e m I D) (fun α : I => (lcoeff F α.1).restrictScalars Ω) fun α => mono M α + D

def v595967 : Prop := w310750 fun L Ω K F _ _ _ _ _ _ _ _ _ => w234578 L Ω K fun _ σ _ _ _ o G e M =>
  ∀ E (H : σ → Finset (σ →₀ F)), w638417 L Ω o G e M E H → ∀ S₀ : Finset F, w534867 S₀ → ∀ m I, w795810 o m I → ∀ α ∈ I,
    ∀ s ∈ v347419 S₀ (fun i => (H i).image (· i)) α, ∃ φ : MvPolynomial σ F,
      (∀ V, Over L Ω V → φ ∈ v762676 F G e m I (v510590 K S₀ + (m : ℚ) • E) V) ∧ (∀ β, α ≺[o] β → φ.coeff β = 0) ∧ φ.coeff α = s

def Top : Prop := w843312 fun L Ω K F _ _ _ _ _ _ _ _ t y B => w234578 L Ω K fun _ σ _ _ _ o G e M => Nonempty σ →
  ∀ E (H : σ → Finset (σ →₀ F)), w638417 L Ω o G e M E H → ∀ S₀, (∀ i, w386538 Ω S₀ ((H i).image (· i))) → ∃ C : ℝ,
    ∀ m I, w795810 o m I → v753664 L t y B (v762676 F G e m I (v510590 K S₀ + (m : ℚ) • E))
      (fun α : I => mono M α + (v510590 K S₀ + (m : ℚ) • E)) (C * (m + 1) * I.card)

def Lift : Prop := w505218 fun L Ω K _ _ _ _ _ t _ B => w234578 L Ω K fun _ σ _ _ _ o G e M => ∀ o' M',
  v887503 L Ω o' G e M' → ∀ X, ∃ (l : List K) (H H' : σ → Finset (σ →₀ K)), w345138 Ω l ∧
    w638417 L Ω o G e M (X + w709880 K l) H ∧ w638417 L Ω o' G e M' (X + w709880 K l) H' ∧
    ∀ i, 0 < B (v892529 K t) (M i + (X + w709880 K l)) ∧ 0 < B (v892529 K t) (M' i + (X + w709880 K l))

def w933261 : Prop := w505218 fun L Ω K _ _ _ _ _ _ x _ => w234578 L Ω K fun _ σ _ _ _ o G e M => ∀ o' M',
  v887503 L Ω o' G e M' → ∀ X, ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K) (_ : IsScalarTower Ω F K)
    (_ : w030724 Ω F) (y : F) (l : List F) (H H' : σ → Finset (σ →₀ F)), algebraMap F K y = x ∧
    w345138 Ω l ∧ w638417 L Ω o G e M (X + w709880 K l) H ∧ w638417 L Ω o' G e M' (X + w709880 K l) H' ∧
    ∀ i, 0 < (w269440 Ω ((H i).image (· i))).v957260 ∧ 0 < (w269440 Ω ((H' i).image (· i))).v957260

def v768034 : Prop := w505218 fun L Ω K _ _ _ _ _ t _ B => w234578 L Ω K fun _ σ _ _ _ o G e M => Nonempty σ →
  ∀ X, ∃ C : ℝ, ∀ m I, w795810 o m I → (∀ α ∈ I, C ≤ B (v892529 K t) (mono (fun i => M i + X) α)) →
    C * (m + 1) * I.card < ∑ α ∈ I, B (mono (fun i => M i + X) α) (mono (fun i => M i + X) α) →
      ∃ φ, φ ≠ 0 ∧ ∀ V, Over L Ω V → v735472 G e m ((m : ℚ) • X) V φ

def v687229 : Prop := w505218 fun L Ω K _ _ _ _ _ _ _ B => w234578 L Ω K fun _ σ _ _ _ _ G e M => Nonempty σ →
  ∀ o' M', v887503 L Ω o' G e M' → ∃ (E D : v445937 K) (C : ℝ), ∀ (m : ℕ) (I : Finset (σ →₀ ℕ)),
    (∀ α, α ∈ I ↔ ∑ i, α i = m) → ∑ α ∈ I, B (mono (fun i => M i + E) α + D) (mono (fun i => M i + E) α + D) ≤
      ∑ α ∈ I, B (mono (fun i => M' i + E) α + D) (mono (fun i => M' i + E) α + D) + C * (m + 1) * I.card

def v905648 : Prop := w505218 fun L Ω K _ _ _ _ _ _ _ B => w234578 L Ω K fun _ _ _ _ _ _ G e M => ∀ o' M',
  v887503 L Ω o' G e M' → ∑ i, B (M i) (M i) ≤ ∑ i, B (M' i) (M' i)

def w675147 : Prop := Base → v748001 → w533583 → w042895
def w306221 : Prop := Base → w342707
def w035431 : Prop := Base → w630451 → w533583 → w342707 → v349236
def w212788 : Prop := Base → w820043
def w619768 : Prop := Base → w533583
def w873087 : Prop := Base → w615724 → w533583 → w767388
def w988212 : Prop := Base → w533583 → w342707 → w767388 → v287062
def w147169 : Prop := Base → w533583 → w334822
def w791722 : Prop := Base → w630451 → w964388
def w695735 : Prop := Base → w370243 → w820043 → w533583 → v349236 → w334822 → w964388 → v494048
def w867497 : Prop := Base → w370243 → w820043 → w533583 → w964388 → w414203
def w564004 : Prop := Base → w533583 → v349236 → v287062 → w414203 → w078010
def w563436 : Prop := Base → v100803 → w533583 → v349236 → w964388 → w078010 → w239062
def w706700 : Prop := Base → w630451 → v279338 → v349236 → w964388 → w656071
def w287023 : Prop := w042895 → w906029 → w656071 → v494048 → v946474
def w454302 : Prop := w042895 → v946474 → w839397
def w227909 : Prop := Base → v850939 → w533583 → v349236 → w078010 → w839397 → v494048 → w667687
def w980227 : Prop := Base → w533583 → w910468
def w511556 : Prop := w969463 → w205143
def w242235 : Prop := v595967
def w439796 : Prop := Base → v100803 → w205143 → v595967 → w656071 → w239062 → Top
def w506178 : Prop := w042895 → w353862 → v265048 → Sub → Lift
def w717391 : Prop := Base → v748001 → Lift → w933261
def w184368 : Prop := Base → v678957 → w353862 → w933261 → w910468 → w205143 → Top → w839397 → v768034
def w748449 : Prop :=
  Base → w353862 → w533583 → v349236 → w933261 → w910468 → w205143 → Top → w656071 → w667687 → v687229
def w825088 : Prop := w725573 → v778745 → v687229 → v905648

end w439130.w893729.w657597
