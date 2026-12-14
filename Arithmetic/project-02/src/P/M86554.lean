import P.M36065
import P.M28235
import P.M87277
import P.M06217
import P.M45603

noncomputable section

namespace w439130.w893729

open Module w902588 IntermediateField
open scoped NNReal Classical

structure w032377 : Prop where
  w482450 : w325526
  w246212 : w900823
  model : w792033
  form : w527779
  w290733 : w740959
  w974236 : w984841.w559294
  tree : w984841.w491059
  conn : v381901
  nodal : w290191
  w050415 : w014104
  insert : w281130.v407974
  refined : w281130.w495297
  family : w418154
  w614348 : w277282
  pairing : v436139
  w030228 : w723051
  w566341 : w961780
  w439052 : w975497
  positivity : v204334
  height : Height.w154285
  sign : Height.v798806
  loc : w454377
  connect : w984841.v102728
  approx : w984841.v090508
  w702554 : w984841.w387482
  w533053 : w984841.w488121
  w202365 : w984841.w526010
  w899458 : w984841.w742858
  w349476 : w984841.w591194
  w117481 : w984841.w583696
  w052758 : w984841.w629063
  w426119 : w984841.w787180
  w616948 : w880667.w208598
  w517536 : w880667.w218277
  w078112 : w880667.w203220
  w077591 : Height.w726479
  w268020 : Height.w290107
  w495968 : Height.w921148
  w633478 : v581810.w186646
  w765535 : v581810.w174967
  w042454 : w566830
  w906404 : w984841.w194210
  w128978 : w984841.w682758

def w911996 (K : Type) [Field K] : Type := {S : Finset K // ∃ s ∈ S, s ≠ 0}

abbrev v445937 (K : Type) [Field K] : Type := w911996 K →₀ ℚ

variable {L Ω K F : Type} [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K] [Algebra Ω F]

def v500975 {ι : Type} [Fintype ι] (s : ι → K) : v445937 K :=
  if h : ∃ a ∈ Finset.univ.image s, a ≠ 0 then Finsupp.single ⟨_, h⟩ 1 else 0

def v893965 (D : v445937 K) (V : ValuationSubring K) (u : K) : Prop := ∃ (n : ℕ) (m : w911996 K →₀ ℤ), 0 < n ∧
  (∀ S, (m S : ℚ) = n * D S) ∧ V.valuation u ^ n = m.prod fun S k => S.1.sup V.valuation ^ k

variable (L Ω) in
def Over (V : ValuationSubring K) : Prop := ∀ c : L, w220534 Ω c ∈ V

variable (L Ω) in
def w618655 (D : v445937 K) : Prop := ∃ s : K, s ≠ 0 ∧ ∀ V, Over L Ω V → ∀ u, v893965 D V u → s / u ∈ V

variable (K) in
def v892529 (t : Ω) : v445937 K := v500975 ![1, algebraMap Ω K t]

section w569116

variable {ι : Type} [Fintype ι] (s : ι → F)

def low (P : w877358 Ω F) : ℤ := sInf {n | ∃ i, s i ≠ 0 ∧ P.v121985 (s i) = n}

variable (Ω) in
def w574403 : v211053 Ω F := .v588356 fun P => -low s P

def v807956 (P : w877358 Ω F) (b : Valuation Ω ℝ≥0) : ℝ≥0 := Finset.univ.sup fun i => b (P.val (s i / P.v901826 ^ low s P))

variable (L) in
def v818239 (t : Ω) (P : w877358 Ω F) : ℝ := -v463997 fun b : w267866 L t => w553964 (v807956 s P b.1)

def w162444 (n : ℕ) (b : Valuation Ω ℝ≥0) (φ : F) : ℝ≥0 := sInf {r | ∃ c : Ω, c ≠ 0 ∧ b c = r ∧
  ∀ V : ValuationSubring F, (∀ a, b a ≤ 1 → algebraMap Ω F a ∈ V) → ∃ i, ∃ a ∈ V, φ = c • (a * s i ^ n)}

end w569116

variable (L) (t : Ω) (x : K) (B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ)

structure w721538 [Algebra F K] (y : F) {ι : Type} [Fintype ι] (s : ι → F) : Prop where
  fibre : finrank Ω⟮y⟯ F * B (v892529 K t) (v500975 (algebraMap F K ∘ s)) = (w574403 Ω s).v957260
  w688782 : ∀ (κ : Type) [Fintype κ] (s' : κ → F), s' ≠ 0 → ∃ Z : Finset (ι → L), 0 ∉ Z ∧ ∀ l : ι → L,
    (∀ z ∈ Z, l ⬝ᵥ z ≠ 0) → ∀ σ, σ = ∑ i, w220534 Ω (l i) * s i → σ ≠ 0 ∧
      v114827 (fun b : w267866 L t => w553964 (w162444 s 1 b.1 σ)) ∧
      finrank Ω⟮y⟯ F * B (v500975 (algebraMap F K ∘ s')) (v500975 (algebraMap F K ∘ s)) =
        (v964276 Ω σ + w574403 Ω s).sum (fun P k => k * v818239 L s' t P) +
          w525959 (fun b : w267866 L t => w162444 s 1 b.1) σ * (w574403 Ω s').v957260
  w446660 : ∀ a : ℝ, (∀ P, a ≤ v818239 L s t P) → ∀ D, w618655 L Ω D → a * B (v892529 K t) D ≤ B (v500975 (algebraMap F K ∘ s)) D
  volume : 0 < (w574403 Ω s).v957260 → ∃ c : ℝ, ∀ n : ℕ, w092911 (fun b : w267866 L t => w162444 s n b.1) (w169090 Ω (n • w574403 Ω s)) ∧
    w180682 (fun b : w267866 L t => w162444 s n b.1) (w169090 Ω (n • w574403 Ω s)) ≤
      n ^ 2 / 2 * (finrank Ω⟮y⟯ F * B (v500975 (algebraMap F K ∘ s)) (v500975 (algebraMap F K ∘ s))) + c * (n + 1)

structure w706670 : Prop where
  symm : ∀ D D', B D D' = B D' D
  w301740 : ∀ (S : w911996 K) D, w618655 L Ω D → 0 ≤ B (Finsupp.single S 1) D
  w482450 : ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K] [w030724 Ω F] (y : F),
    algebraMap F K y = x → ∀ (ι : Type) [Fintype ι] (s : ι → F), s ≠ 0 → w721538 L t B y s

section Bundle

variable {W : Type} [AddCommGroup W] [Module K W] {ρ : ℕ} (G : Finset W) (e : Basis (Fin ρ) K W)

def w502884 (V : ValuationSubring K) : Submodule V W := Submodule.span V (G : Set W)

def w813283 (V : ValuationSubring K) (i : Fin ρ) (u : K) : Prop :=
  ∃ w ∈ w502884 G V, (∀ j, i < j → e.repr w j = 0) ∧ e.repr w i = u

variable (Ω)

def w652623 (M : Fin ρ → v445937 K) : Prop := ∀ V, Over L Ω V → ∀ i u, v893965 (M i) V u → w813283 G e V i u

def w175802 (M : Fin ρ → v445937 K) : Prop :=
  w652623 L Ω G e M ∧ ∀ V, Over L Ω V → ∀ i u u', v893965 (M i) V u → w813283 G e V i u' → u' / u ∈ V

variable {Ω}

def v820467 (D : v445937 K) : Prop := ∀ w : W, w ≠ 0 → ∀ m : ℕ, 0 < m → ∀ s : K, s ≠ 0 → ¬∀ V, Over L Ω V → ∃ c u : K,
  c ≠ 0 ∧ v893965 D V u ∧ (u / c) • w ∈ w502884 G V ∧ s * c ^ m ∈ V ∧ s * c ^ m * algebraMap Ω K t ∈ V ∧ s * c ^ m * x ∈ V

end Bundle

def w429653 (p : ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K], Ω → K → Prop) :
    Prop := ∀ (L Ω K : Type) [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] (t : Ω) (x : K),
  v696127 L t → v696127 Ω x → p L Ω K t x

def w527474 : Prop := w429653 fun L _ K _ _ _ _ _ t x => ∃ B : v445937 K →ₗ[ℚ] v445937 K →ₗ[ℚ] ℝ, w706670 L t x B

def w324180 : Prop := w429653 fun L Ω K _ _ _ _ _ _ _ => ∀ (W : Type) [AddCommGroup W] [Module K W] (ρ : ℕ)
  (G : Finset W) (e : Basis (Fin ρ) K W), Submodule.span K (G : Set W) = ⊤ → ∃ M, w175802 L Ω G e M

def w904736 : Prop := w429653 fun L Ω K _ _ _ _ _ t x => ∀ B, w706670 L t x B → ∀ (W : Type) [AddCommGroup W]
  [Module K W] (ρ : ℕ) (G : Finset W) (e e' : Basis (Fin ρ) K W) (M M' : Fin ρ → v445937 K) (D H : v445937 K),
  w175802 L Ω G e M → w652623 L Ω G e' M' → (∀ i, 0 ≤ B H (M' i - D)) → (∀ E, w618655 L Ω E → 0 ≤ B H E) → 0 < B H H →
  v820467 L t x G D → 3 * (∑ i, B (M i - D) (M i - D)) * B H H ≤ B H (∑ i, (M i - D)) ^ 2

end w439130.w893729
