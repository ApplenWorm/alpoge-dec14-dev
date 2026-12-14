module
public import P.M51577
public import P.M49943

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466

def w721853 (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : ℝ≥0 := min t (x - j * t)

theorem w450163 (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : min (w721853 (2 * θ) j x) θ = w721853 θ (2 * j) x := by
  unfold w721853
  apply NNReal.eq
  have := θ.2
  have := x.2
  simp only [NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul,
    Nat.cast_ofNat]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith

theorem w494830 (θ : ℝ≥0) (j : ℕ) (x : ℝ≥0) : w721853 (2 * θ) j x - θ = w721853 θ (2 * j + 1) x := by
  unfold w721853
  apply NNReal.eq
  have := θ.2
  have := x.2
  simp only [NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, NNReal.coe_add, NNReal.coe_one]
  simp only [min_def, max_def]
  split_ifs <;> nlinarith

theorem w466941 {Θ : ℝ} (hΘ : 0 < Θ) (h β : ℕ) (x : ℝ≥0) :
    ((2 : ℝ) ^ h / Θ).toNNReal * w721853 (Θ.toNNReal / 2 ^ h) β x =
      min 1 (Real.toNNReal ((2 : ℝ) ^ h * x / Θ - β)) := by
  unfold w721853
  apply NNReal.eq
  simp only [NNReal.coe_mul, NNReal.coe_min, NNReal.coe_sub_def, NNReal.coe_div, NNReal.coe_pow, NNReal.coe_ofNat,
    NNReal.coe_natCast, NNReal.coe_one, Real.coe_toNNReal']
  have h2 : (0 : ℝ) < 2 ^ h := by positivity
  rw [max_eq_left hΘ.le, max_eq_left (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ),
    mul_min_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ),
    mul_max_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 2 ^ h / Θ)]
  congr 1
  · field_simp
  · congr 1
    · field_simp
    · simp

theorem w336322 (t : ℝ≥0) (j : ℕ) (x : ℝ≥0) : w721853 t j x ≤ t := min_le_left _ _

theorem w008836 (t : ℝ≥0) (j : ℕ) : Monotone (w721853 t j) := fun _ _ hxy =>
  min_le_min le_rfl (tsub_le_tsub_right hxy _)

theorem w504460 (t : ℝ≥0) (j : ℕ) : w721853 t j 0 = 0 := by simp [w721853]

theorem w117644 (t : ℝ≥0) (j : ℕ) : Measurable (w721853 t j) := by
  unfold w721853
  exact (measurable_const.min ((continuous_id.sub continuous_const).measurable))

theorem w849085.comp {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) {g : ℝ≥0 → ℝ≥0} (hg : Monotone g)
    (hgm : Measurable g) (hg0 : g 0 = 0) : w849085 n fun m μ => g (a m μ) := by
  obtain ⟨hm, ⟨B, hB⟩, w554030, hz⟩ := ha
  refine ⟨fun m => hgm.comp (hm m), ⟨g B, fun m μ => hg (hB m μ)⟩, fun m μ => hg (w554030 m μ), fun m hm' => ?_⟩
  funext μ
  simp [hz m hm', hg0]

theorem w849085.v655243 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (θ : ℝ≥0) :
    w849085 n fun m μ => min (a m μ) θ :=
  ha.comp (g := fun x => min x θ) (fun _ _ h => min_le_min h le_rfl) (measurable_id.min measurable_const)
    (by simp)

theorem w849085.v749812 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (θ : ℝ≥0) :
    w849085 n fun m μ => a m μ - θ :=
  ha.comp (g := fun x => x - θ) (fun _ _ h => tsub_le_tsub_right h _)
    ((continuous_id.sub continuous_const).measurable) (by simp)

theorem w849085.w721853 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (t : ℝ≥0) (j : ℕ) :
    w849085 n fun m μ => w721853 t j (a m μ) :=
  ha.comp (w008836 t j) (w117644 t j) (w504460 t j)

theorem w849085.v305283 {n : ℕ} {a : ℕ → ℝ → ℝ≥0} (ha : w849085 n a) (c : ℝ≥0) :
    w849085 n fun m μ => c * a m μ :=
  ha.comp (g := fun x => c * x) (fun _ _ h => by dsimp only; gcongr) (measurable_const.mul measurable_id)
    (by simp)

section w851305
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem w178017.v753664.w423103 {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ} {a b : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B e : ℝ} (h : w.v753664 ω S n a q B e) (hab : ∀ P ∈ ω.S, a P = b P) :
    w.v753664 ω S n b q B e := by
  intro X hX
  obtain ⟨y, f, hy, w029106, hfe, hf⟩ := h X hX
  refine ⟨y, f, hy, w029106, hfe, fun P hP E hE => ?_⟩
  rw [← hab P hP]
  exact hf P hP E hE

theorem w178017.v753664.mono {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q : σ → ℕ} [∀ α, NeZero (q α)] {B B' e e' : ℝ} (h : w.v753664 ω S n a q B e) (hB : B ≤ B') (he : e ≤ e') :
    w.v753664 ω S n a q B' e' := by
  intro X hX
  obtain ⟨y, f, hy, w029106, hfe, hf⟩ := h X hX
  exact ⟨y, f, ⟨hy.fin, hy.mean, hy.range, hy.ht.trans hB⟩, w029106, hfe.trans he, hf⟩

theorem w178017.v753664.w472422 {w : w178017} {ω : v052466} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {B e : ℝ} (h : w.v753664 ω S n a q B e) (hq : q = q') :
    w.v753664 ω S n a q' B e := by
  subst hq
  exact h

end w851305

end w883580
