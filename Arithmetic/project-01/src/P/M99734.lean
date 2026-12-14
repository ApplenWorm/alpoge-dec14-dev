import P.M79670
import P.M75734
import P.M91512
import P.M68290

noncomputable section

open MvPolynomial NumberField IsDedekindDomain Module w341306 w341306.w618655 w675311.E w675311.B w675311.C w675311.K.v893965

namespace w675311.L

def w562733 : Prop := w686899 fun σ c => ∀ (N n d k T p : ℕ) (K J : Type) [Field K] [NumberField K] [Fintype J] (φ : K →+* ℂ)
  (G : J → v288669 N K) (y : Fin T → K) (τ : Fin p → K) (B : ℝ), N + n + k + p ≤ σ → 1 ≤ B → w369230 n d G →
  w478210 n k (w910061 φ G) (φ ∘ y) (φ ∘ τ) → (∀ a, Height.logHeight₁ (τ a) ≤ B) →
    w575156 n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * B) (v609327 (gen G))

def w031295 : Prop := w686899 fun σ c => ∀ (N n d s M : ℕ) (K : Type) [Field K] [NumberField K] (G : Fin (s + 1) → v288669 N K),
  N + d + s ≤ σ → 0 < M → w887255 n d 0 0 (v609327 (gen G)) → w369230 n d G → (w932892 M fun O => w206144 (N - (n + 1)) O G) →
    w575156 n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * (1 + Real.log M + Real.log |(discr K : ℝ)|)) (v609327 (gen G))

def w249766 (Q : ∀ (_c _N _n _d : ℕ) (K : Type) [Field K] [NumberField K] (_ : Finset (HeightOneSpectrum (𝓞 K))), Prop) :
    Prop := w686899 fun σ c => ∀ (N n d : ℕ) (K : Type) [Field K] [NumberField K] S, N + d ≤ σ → Q c N n d K S

def w601043 : Prop := w249766 fun c N n d K _ _ S => ∀ I : Ideal (v288669 N K), w785506.v407544 n d S I →
  w575156 n ((2 * finrank ℚ K) ^ c) ((2 * finrank ℚ K) ^ c * w341306.w063834.v966035 S) I

def w498208 : Prop := w249766 fun c N n d K _ _ S => ∃ T : Finset (Ideal (v288669 N K)),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ c * w341306.w063834.v966035 S) ∧ ∀ I, w785506.v407544 n d S I →
    ∃ J ∈ T, w785506.v407544 n d S J ∧ w785506.v405209 (AlgebraicClosure K) I J

def w409427 : Prop := w249766 fun c N n d K _ _ S => ∀ (I : Ideal (v288669 N K)) (R : Type) [Field R]
  [Algebra (AlgebraicClosure K) R] (x : Fin N → R), w785506.v407544 n d S I →
  w785506.w199692 (I.map (map (algebraMap K (AlgebraicClosure K)))) x → ENat.card (R ≃ₐ[AlgebraicClosure K] R) ≤ c

def w457338 : Prop := ∀ (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L] [IsGalois K L] (M : ℕ),
  0 < M → (∀ O : ValuationSubring L, (M : L)⁻¹ ∈ O → ∀ σ : L ≃ₐ[K] L, w827422 O σ → σ = 1) →
    (discr L).natAbs ≤ (discr K).natAbs ^ finrank K L * (finrank K L * M) ^ finrank ℚ L

def w994244 : Prop := w686899 fun σ c => ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  (M : ℕ), 0 < M → ∃ T : Finset (IntermediateField K Ω),
    (T.card : ℝ) ≤ (2 * M * |(discr K : ℝ)|) ^ (2 * finrank ℚ K) ^ c ∧
      ∀ L : IntermediateField K Ω, Module.rank K L ≤ σ → (∀ y ∈ L, w581013 {(M : K)⁻¹} y) → L ∈ T

def w026782 : Prop := w249766 fun c N n d K _ _ S => ∃ T : Finset (Ideal (v288669 N K)),
  (T.card : ℝ) ≤ Real.exp ((2 * finrank ℚ K) ^ c * w341306.w063834.v966035 S) ∧ ∀ I, w785506.v407544 n d S I →
    ∃ J ∈ T, w785506.v405209 K I J

structure w364609 : Prop where
  w699102 : w725441 → w562733
  w108424 : w725441 → w885549 → w356168 → w181619 → w562733 → w217398 → w429736 v505362 → w031295
  w626159 : w725441 → w031295 → w295982 → w601043
  w695078 : w725441 → w601043 → w498208
  w166689 : w725441 → w409427
  w318482 : w725441 → w457338
  w687636 : w725441 → w457338 → w994244
  countP : w725441 → w498208 → w409427 → w994244 → w463117 → w026782
  w225906 : w725441 → w601043 → w026782 → F.w818322 → G.w655487 → G.w873875 → G.w310076 → G.w147839 → w300371.w206673

theorem w286931 (o : w725441) (f : w202431) (c : w858958) (q : w364609) (w302158 : E.v587365) (fb : w557887) (w589363 : K.w446166)
    (w249014 : w579518) (ch : w181619) : F.w818322 → G.w655487 → G.w873875 → G.w310076 → G.w147839 → w300371.w206673 :=
  have ga := c.gauge o
  have sz := q.w626159 o (q.w108424 o (c.w002549 o ga (c.w663125 o)) (c.w844190 o) ch (q.w699102 o) (c.w269352 o)
    (w302158 _ (w590779 f (c.w502118 f) (c.w157744 f)) (all o fb (c.w370895 o ga) (c.w844190 o) w589363 w249014 (c.w960577 o) (c.w269352 o))))
    (c.w911928 o)
  q.w225906 o sz (q.countP o (q.w695078 o sz) (q.w166689 o) (q.w687636 o (q.w318482 o)) (c.w500150 o))

end w675311.L
