import P.M73250

noncomputable section

namespace w439130.w893729.Inter

open Module w902588 IntermediateField
open scoped NNReal Classical Matrix

set_option linter.unusedVariables false

section w731238

variable {L Ω F ι κ : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype κ]

def v665085 (Φ : Finset F) (s : ι → F) : Prop := s ≠ 0 ∧ ∀ i j, s i / s j ∈ Φ

def w096292 {S : w753444 L} (M : w289150 Ω F S) (s : ι → F) (β : S.w931005) : F :=
  Classical.epsilon fun g => g ≠ 0 ∧ g ∈ Set.range s ∧ ∀ j, s j / g ∈ M.v129527 β

variable (Ω) in
def w095070 (s : ι → F) (σ : F) : v211053 Ω F := v964276 Ω σ + w574403 Ω s

variable (L) in
def w767388 (t : Ω) (Φ : Finset F) (s : ι → F) (σ : F) : Prop := σ ≠ 0 ∧ σ ∈ w169090 Ω (w574403 Ω s) ∧ ∀ b : w267866 L t,
  ∃ (S : w753444 L) (M : w289150 Ω F S) (r : ℝ≥0), w690427 b.1 M ∧ w077896 M Φ ∧
    ∀ i, M.v i σ = r * Finset.univ.sup fun e => M.v i (s e)

variable (L) in
def v952775 (t : Ω) (s' : κ → F) (s : ι → F) (σ : F) : ℝ := (w095070 Ω s σ).sum (fun P k => k * v818239 L s' t P) +
  w525959 (fun b : w267866 L t => w162444 s 1 b.1) σ * (w574403 Ω s').v957260

variable (Ω) in
def w493449 (s : ι → F) (l : ι → L) : F := ∑ i, w220534 Ω (l i) * s i

section
variable {S : w753444 L} (M : w289150 Ω F S) (b : Valuation Ω ℝ≥0)

def w748775 (β : S.w931005) (f f' : F) : ℝ := (∑ᶠ (x) (_ : M.Over x β), x.v121985 f * w553964 (b (x.val f'))) -
  w553964 (M.v β.1 f') * M.v276258 Ω β f - if β ∈ S.v259673 then w553964 (M.v (S.w224517 β).1 f') * M.v276258 Ω (S.w224517 β) f else 0

def v629579 (G G' : S.w931005 → F) (σ σ' : F) : ℝ :=
  (v964276 Ω σ + w157548 M G).sum (fun x k => k * w553964 (b (x.val (σ' / G' (M.sp x))))) +
    ∑ i, w553964 (M.v i σ / w422934 M G i) * w246623 M G' i

end

structure Sub (Ω : Type) {K : Type} [Field Ω] [Field K] [Algebra Ω K] (x : K) where
  F : Type
  [field : Field F]
  [alg : Algebra Ω F]
  [w053979 : Algebra F K]
  [w719260 : IsScalarTower Ω F K]
  [w482450 : w030724 Ω F]
  y : F
  hy : algebraMap F K y = x

attribute [instance] Sub.field Sub.alg Sub.w053979 Sub.w719260 Sub.w482450

variable {K : Type} [Field K] [Algebra Ω K]

variable (L) in
def w538079 (t : Ω) (x : K) (T' T : Finset K) (r : ℝ) : Prop := ∀ (C : Sub Ω x) (ι κ : Type) [Fintype ι] [Fintype κ]
  (s : ι → C.F) (s' : κ → C.F) (Φ : Finset C.F) (σ : C.F), Finset.univ.image (algebraMap C.F K ∘ s) = T →
  Finset.univ.image (algebraMap C.F K ∘ s') = T' → v665085 Φ s → v665085 Φ s' → w767388 L t Φ s σ →
    finrank Ω⟮C.y⟯ C.F * r = v952775 L t s' s σ

variable (L) in
def w232148 (t : Ω) (x : K) (B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ) : Prop :=
  ∀ T' T : w911996 K, w538079 L t x T'.1 T.1 (B (Finsupp.single T' 1) (Finsupp.single T 1))

end w731238

def w424612 (p : ∀ (L Ω F ι : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι],
    Ω → (ι → F) → Prop) : Prop :=
  w357362 fun L Ω F _ _ _ _ _ t => ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → p L Ω F ι t s

def w889322 : Prop := w424612 fun L Ω F ι _ _ _ _ _ _ t s => (∀ P : w877358 Ω F, w574403 Ω s P = -low s P ∧
    (∀ i, P.v494659 (low s P) (s i)) ∧ (∃ i, s i ≠ 0 ∧ P.v121985 (s i) = low s P) ∧ (∀ b : w267866 L t, v807956 s P b.1 ≠ 0) ∧
    v114827 (fun b : w267866 L t => w553964 (v807956 s P b.1)) ∧ 0 ≤ v818239 L s t P) ∧ 0 ≤ (w574403 Ω s).v957260 ∧
  (∀ l : ι → L, w493449 Ω s l ∈ w169090 Ω (w574403 Ω s)) ∧
  (∀ σ, σ ≠ 0 → (w095070 Ω s σ).v957260 = (w574403 Ω s).v957260 ∧ (σ ∈ w169090 Ω (w574403 Ω s) ↔ 0 ≤ w095070 Ω s σ)) ∧
  ∀ (κ : Type) [Fintype κ] (s' : κ → F), Set.range s' = Set.range s → w574403 Ω s' = w574403 Ω s ∧
    v818239 L s' t = v818239 L s t ∧ (∀ n (b : Valuation Ω ℝ≥0), w162444 s' n b = w162444 s n b) ∧
    ∀ Φ, (v665085 Φ s → v665085 Φ s') ∧ ∀ σ, w767388 L t Φ s σ → w767388 L t Φ s' σ

def w951072 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (ι : Type) [Fintype ι] (s : ι → F) Φ,
  v665085 Φ s → w077896 M Φ → w076709 M (w096292 M s) ∧ w157548 M (w096292 M s) = w574403 Ω s ∧
    (∀ β, w096292 M s β ∈ Set.range s ∧ ∀ j, s j / w096292 M s β ∈ M.v129527 β) ∧
    (∀ i, 0 ≤ w246623 M (w096292 M s) i ∧ w422934 M (w096292 M s) i = Finset.univ.sup fun e => M.v i (s e)) ∧
    ∀ x, v807956 s x b = b (x.val (w096292 M s (M.sp x) / x.v901826 ^ low s x))

def w309367 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ (ι : Type) [Fintype ι] (s : ι → F) Φ,
  v665085 Φ s → w077896 M Φ → ∀ n : ℕ, ∀ φ ∈ w169090 Ω (n • w574403 Ω s), w162444 s n b φ = w901410 M (w096292 M s ^ (n : ℤ)) φ ∧
    (φ ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ b c = w162444 s n b φ ∧ ∀ V, w165908 b V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n))

def w842704 : Prop := w424612 fun L Ω F ι _ _ _ _ _ _ t s => ∀ b : w267866 L t,
  (∀ l : ι → L, w162444 s 1 b.1 (w493449 Ω s l) ≤ 1) ∧ ∀ n : ℕ, v885827 b.1 (w162444 s n b.1) (w169090 Ω (n • w574403 Ω s)) ∧
    ∀ φ ∈ w169090 Ω (n • w574403 Ω s),
    (φ ≠ 0 → ∃ c : Ω, c ≠ 0 ∧ b.1 c = w162444 s n b.1 φ ∧ ∀ V, w165908 b.1 V → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n)) ∧
    (∀ x : w877358 Ω F, b.1 (x.val (φ / x.v901826 ^ (n * low s x))) ≤ w162444 s n b.1 φ * v807956 s x b.1 ^ n) ∧
    ∀ Φ σ, v665085 Φ s → w767388 L t Φ s σ → w162444 s (n + 1) b.1 (σ * φ) = w162444 s 1 b.1 σ * w162444 s n b.1 φ

def v469580 : Prop := w424612 fun L Ω F ι _ _ _ _ _ _ t s => ∀ n : ℕ,
  w092911 (fun b : w267866 L t => w162444 s n b.1) (w169090 Ω (n • w574403 Ω s))

def v719381 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ β f f', f ≠ 0 → f' ≠ 0 →
  (∀ x, M.Over x β → x.v121985 f = 0 ∨ x.v121985 f' = 0) → w748775 M b β f f' = w748775 M b β f' f

def w507089 : Prop := w491454 fun L Ω F _ _ _ _ _ _ X b S M => ∀ G G' σ σ', w076709 M G → w076709 M G' → σ ≠ 0 → σ' ≠ 0 →
  (∀ x, (v964276 Ω σ + w157548 M G) x = 0 ∨ (v964276 Ω σ' + w157548 M G') x = 0) → v629579 M b G G' σ σ' = v629579 M b G' G σ' σ

def w436113 (p : ∀ (L Ω F ι J : Type) [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [Fintype ι] [Fintype J]
    (κ : J → Type) [∀ j, Fintype (κ j)] (t : Ω) (s : ι → F) (σ : F) (s' : ∀ j, κ j → F) (m : J → ℤ) (φ : F)
    (E : v211053 Ω F) (c : w267866 L t → Ω), Prop) : Prop :=
  w424612 fun L Ω F ι _ _ _ _ _ _ t s => ∀ (J : Type) [Fintype J] (κ : J → Type) [∀ j, Fintype (κ j)]
    (s' : ∀ j, κ j → F) (m : J → ℤ) (φ σ : F) (Φ : Finset F) (E : v211053 Ω F) (c : w267866 L t → Ω),
    v665085 Φ s → (∀ j, v665085 Φ (s' j)) → w767388 L t Φ s σ → φ ≠ 0 → E = v964276 Ω φ + ∑ j, m j • w574403 Ω (s' j) →
    (∀ x, E x = 0 ∨ w095070 Ω s σ x = 0) → (∀ b, c b ≠ 0 ∧ ∀ V, w165908 b.1 V → ∀ a : ∀ j, κ j,
      (∀ j, s' j (a j) ≠ 0 ∧ ∀ e, s' j e / s' j (a j) ∈ V) → (c b)⁻¹ • φ / ∏ j, s' j (a j) ^ m j ∈ V) →
      p L Ω F ι J κ t s σ s' m φ E c

def w800636 : Prop := w436113 fun L Ω F ι J _ _ _ _ _ _ _ κ _ t s σ s' m φ E c => 0 ≤ E ∧ ∀ b : w267866 L t,
  E.sum (fun x k => k * (w553964 (b.1 (x.val (σ / x.v901826 ^ x.v121985 σ))) - w553964 (v807956 s x b.1))) +
      w553964 (b.1 (c b)) * (w574403 Ω s).v957260 ≤
    (w095070 Ω s σ).sum (fun x k => k * (w553964 (b.1 (x.val (φ / x.v901826 ^ x.v121985 φ))) - ∑ j, m j * w553964 (v807956 (s' j) x b.1))) +
      w553964 (w162444 s 1 b.1 σ) * ∑ j, m j * (w574403 Ω (s' j)).v957260

def v690086 : Prop := w436113 fun L Ω F ι J _ _ _ _ _ _ _ κ _ t s σ s' m φ E c => v114827 (fun b => w553964 (b.1 (c b))) →
  0 ≤ E ∧ E.sum (fun x k => k * v818239 L s t x) + v463997 (fun b => w553964 (b.1 (c b))) * (w574403 Ω s).v957260 ≤
    ∑ j, m j * v952775 L t (s' j) s σ

def w147839 : Prop := ∀ (L ι : Type) [Field L] [Infinite L] [Fintype ι] (Z : Finset (ι → L)), 0 ∉ Z →
  ∃ l : ι → L, ∀ z ∈ Z, l ⬝ᵥ z ≠ 0

def w206673 : Prop := w424612 fun L Ω F ι _ _ _ _ _ _ t s => ∀ (Φ : Finset F) (Y : Finset (w877358 Ω F)), v665085 Φ s →
  ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → w767388 L t Φ s (w493449 Ω s l) ∧
    ∀ y ∈ Y, w095070 Ω s (w493449 Ω s l) y = 0

def v354052 : Prop := w424612 fun L Ω F ι _ _ _ _ _ _ t s => ∀ Z : Finset (ι → L), 0 ∉ Z →
  ∃ l, (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) ∧ w493449 Ω s l ≠ 0 ∧ ∀ y, w095070 Ω s (w493449 Ω s l) y ≤ 1

def Indep : Prop := w424612 fun L Ω F ι _ _ _ _ _ _ t s => ∀ (κ : Type) [Fintype κ] (s' : κ → F) Φ Φ' σ σ',
  v665085 Φ s → v665085 Φ s' → v665085 Φ' s → v665085 Φ' s' → w767388 L t Φ s σ →
    (w767388 L t Φ' s' σ' → v952775 L t s' s σ = v952775 L t s s' σ') ∧ (w767388 L t Φ' s σ' → v952775 L t s' s σ = v952775 L t s' s σ')

def w445606 : Prop := w424612 fun L Ω F ι _ _ _ _ _ _ t s => ∀ (n : ℕ) (Y : Finset (w877358 Ω F)),
  w180682 (fun b : w267866 L t => w162444 s n b.1) (w169090 Ω (n • w574403 Ω s)) ≤ n * ∑ y ∈ Y, v818239 L s t y +
    w180682 (fun b : w267866 L t => w162444 s n b.1) (w169090 Ω (n • w574403 Ω s - ∑ y ∈ Y, Finsupp.single y 1))

def v262492 : Prop := w424612 fun L Ω F ι _ _ _ _ _ _ t s => ∀ Φ σ, v665085 Φ s → w767388 L t Φ s σ → 0 < (w574403 Ω s).v957260 →
  ∃ c : ℝ, ∀ n : ℕ, w180682 (fun b : w267866 L t => w162444 s n b.1) (w169090 Ω (n • w574403 Ω s)) ≤
    n ^ 2 / 2 * v952775 L t s s σ + c * (n + 1)

def w702376 : Prop := ∀ (F K : Type) [Field F] [Field K] (j : F →+* K) (V : ValuationSubring F),
  ∃ V' : ValuationSubring K, ∀ a, j a ∈ V' ↔ a ∈ V

def v651840 : Prop := w357362 fun L Ω F _ _ _ _ _ t => ∀ (F' : Type) [Field F'] [Algebra Ω F'] [w030724 Ω F']
  (j : F →ₐ[Ω] F') (y : F), Transcendental Ω y → ∃ d : ℕ, 0 < d ∧ finrank Ω⟮j y⟯ F' = d * finrank Ω⟮y⟯ F ∧
    ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → (∀ Q, ∃ P, v818239 L (j ∘ s) t Q = v818239 L s t P) ∧
      ∀ (κ : Type) [Fintype κ] (s' : κ → F) σ, s' ≠ 0 → σ ≠ 0 →
        v952775 L t (j ∘ s') (j ∘ s) (j σ) = d * v952775 L t s' s σ

def v850939 : Prop := ∀ (Ω K : Type) [Field Ω] [Field K] [Algebra Ω K] (x : K), v696127 Ω x → Nonempty (Sub Ω x) ∧
  (∀ C : Sub Ω x, Transcendental Ω C.y ∧ 0 < finrank Ω⟮C.y⟯ C.F) ∧ ∀ (C₁ C₂ : Sub Ω x) (T : Finset K),
    ∃ (C : Sub Ω x) (j₁ : C₁.F →ₐ[Ω] C.F) (j₂ : C₂.F →ₐ[Ω] C.F), (∀ a ∈ T, ∃ a', algebraMap C.F K a' = a) ∧
      (∀ a, algebraMap C.F K (j₁ a) = algebraMap C₁.F K a) ∧ ∀ a, algebraMap C.F K (j₂ a) = algebraMap C₂.F K a

def v010040 : Prop := w429653 fun L Ω K _ _ _ _ _ t x => ∀ T' T : w911996 K, ∃ r, w538079 L t x T'.1 T.1 r

def w501939 : Prop := w429653 fun L Ω K _ _ _ _ _ t x => ∀ D : v445937 K, w618655 L Ω D → ∃ (n : ℕ) (m : w911996 K → ℤ) (φ : K),
  0 < n ∧ (∀ T, (m T : ℚ) = n * D T) ∧ φ ≠ 0 ∧ ∀ V, Over L Ω V → ∀ a : D.support → K,
    (∀ T, a T ∈ T.1.1 ∧ a T ≠ 0 ∧ ∀ e ∈ T.1.1, e / a T ∈ V) → φ / ∏ T, a T ^ m T ∈ V

def w505218 (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (x : K),
    (v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ) → Prop) : Prop :=
  w429653 fun L Ω K _ _ _ _ _ t x => ∀ B, w232148 L t x B → p L Ω K t x B

def w621146 : Prop := w505218 fun L Ω K _ _ _ _ _ t x B => ∀ D D', B D D' = B D' D

def w823364 : Prop := w505218 fun L Ω K _ _ _ _ _ t x B => ∀ (C : Sub Ω x) (ι : Type) [Fintype ι] (s : ι → C.F),
  s ≠ 0 → finrank Ω⟮C.y⟯ C.F * B (v892529 K t) (v500975 (algebraMap C.F K ∘ s)) = (w574403 Ω s).v957260

def w365997 : Prop := w505218 fun L Ω K _ _ _ _ _ t x B => ∀ (C : Sub Ω x) (ι : Type) [Fintype ι] (s : ι → C.F),
  s ≠ 0 → ∀ a : ℝ, (∀ P, a ≤ v818239 L s t P) → ∀ D, w618655 L Ω D → a * B (v892529 K t) D ≤ B (v500975 (algebraMap C.F K ∘ s)) D

def w728443 : Prop := w505218 fun L Ω K _ _ _ _ _ t x B => w706670 L t x B

def w984768 : Prop := w032377 → w889322
def w589729 : Prop := w032377 → w606030 → w889322 → w951072
def w079899 : Prop := w032377 → w606030 → w951072 → w309367
def w447408 : Prop := w032377 → w606030 → w889322 → w951072 → w309367 → w842704
def w297903 : Prop := w032377 → w606030 → w951072 → w309367 → w842704 → v469580
def w336304 : Prop := w032377 → v719381
def w153843 : Prop := w032377 → w606030 → v719381 → w507089
def w200967 : Prop := w032377 → w606030 → w889322 → w951072 → w309367 → w507089 → w800636
def w219740 : Prop := w032377 → w889322 → v469580 → w800636 → v690086
def w289284 : Prop := w147839
def w310076 : Prop := w032377 → w606030 → w889322 → w951072 → w206673
def w345641 : Prop := w032377 → w889322 → w147839 → w206673 → v354052
def w827898 : Prop := w032377 → w889322 → w842704 → v469580 → v690086 → w147839 → w206673 → Indep
def w031544 : Prop := w032377 → w889322 → w842704 → v469580 → w445606
def w942697 : Prop := w032377 → w889322 → w842704 → v469580 → w206673 → v354052 → Indep → w445606 → v262492
def w665586 : Prop := w702376
def w623913 : Prop := w032377 → w889322 → w702376 → v651840
def w145673 : Prop := w032377 → v850939
def w717297 : Prop := w889322 → w147839 → w206673 → Indep → v651840 → v850939 → v010040
def w946329 : Prop := w501939
def w287995 : Prop := w147839 → w206673 → Indep → v850939 → w621146
def w041510 : Prop := w032377 → w606030 → w889322 → w147839 → w206673 → w823364
def w042305 : Prop := w032377 → w606030 → w889322 → v690086 → w147839 → w206673 → w702376 → v651840 → v850939 → w501939 → w621146 →
  w823364 → w365997
def w152138 : Prop := w032377 → w889322 → v469580 → w147839 → w206673 → v262492 → v850939 → w621146 → w823364 → w365997 → w728443

end w439130.w893729.Inter
