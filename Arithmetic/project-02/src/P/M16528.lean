import P.M45309
import P.M24923

noncomputable section

namespace w439130.w705092.w303889

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open w541206 w742786
open w772194 (v506607 w142498)
open w541206 w742786
open w772194 (v506607 w142498)

namespace w209518

theorem v490586 {x : ℂ⸨X⸩} {n : ℤ} (hx : ∀ m < n, x.coeff m = 0) (hn : x.coeff n ≠ 0) :
    x.order = n := by
  have h0 : x ≠ 0 := HahnSeries.ne_zero_of_coeff_ne_zero hn
  refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero hn) (not_lt.1 fun h => ?_)
  have := HahnSeries.leadingCoeff_ne_zero.2 h0
  rw [HahnSeries.leadingCoeff_eq, hx _ h] at this
  exact this rfl

theorem w075229 {x y : ℂ⸨X⸩} {n n' : ℤ} {a b : ℂ} (hx : ∀ m < n, x.coeff m = 0)
    (hxn : x.coeff n = a) (ha : a ≠ 0) (hy : ∀ m < n', y.coeff m = 0) (w286368 : y.coeff n' = b)
    (hb : b ≠ 0) : (∀ m < n + n', (x * y).coeff m = 0) ∧ (x * y).coeff (n + n') = a * b := by
  have w148394 := v490586 hx (hxn ▸ ha)
  have w981868 := v490586 hy (w286368 ▸ hb)
  have hl : x.leadingCoeff * y.leadingCoeff = a * b := by
    rw [HahnSeries.leadingCoeff_eq, HahnSeries.leadingCoeff_eq, w148394, w981868, hxn, w286368]
  have hxy := HahnSeries.order_mul_of_ne_zero (x := x) (y := y)
    (by rw [hl]; exact mul_ne_zero ha hb)
  refine ⟨fun m hm => HahnSeries.coeff_eq_zero_of_lt_order (by rw [hxy, w148394, w981868]; exact hm), ?_⟩
  rw [← w148394, ← w981868, HahnSeries.coeff_mul_order_add_order, hl]

theorem w794362 {φ : ℂ⸨X⸩} {k : ℕ} (h : w541206.w371391 k φ) (m : ℕ) :
    (∀ n < -(k * m : ℤ), (φ ^ m).coeff n = 0) ∧ (φ ^ m).coeff (-(k * m : ℤ)) = 1 := by
  induction m with
  | zero =>
    refine ⟨fun n hn => ?_, by simp⟩
    rw [pow_zero, HahnSeries.coeff_one]
    split_ifs <;> first | omega | rfl
  | succ m ih =>
    have := w075229 ih.1 ih.2 one_ne_zero h.2 h.1 one_ne_zero
    rw [pow_succ]
    have e : -(k * m : ℤ) + -(k : ℤ) = -(k * (m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [e, one_mul] at this
    exact this

theorem w965216 (r : ℂ) (y : ℂ⸨X⸩) (n : ℤ) :
    (algebraMap ℂ ℂ⸨X⸩ r * y).coeff n = r * y.coeff n := by
  simp [HahnSeries.algebraMap_apply']

theorem w765690 {φ : ℂ⸨X⸩} {k : ℕ} (h : w541206.w371391 k φ) (hk : 0 < k) {D : ℂ[X]}
    (hD : D ≠ 0) : aeval φ D ≠ 0 := by
  intro h0
  have hc := congrArg (fun y : ℂ⸨X⸩ => y.coeff (-(k * D.natDegree : ℤ))) h0
  simp only [aeval_eq_sum_range, HahnSeries.coeff_sum, Algebra.smul_def, w965216,
    HahnSeries.coeff_zero] at hc
  rw [Finset.sum_eq_single D.natDegree] at hc
  · rw [(w794362 h _).2, mul_one] at hc
    exact hD (Polynomial.leadingCoeff_eq_zero.1 hc)
  · intro i hi w713276
    have hlt : i < D.natDegree := by
      have := Finset.mem_range.1 hi; omega
    have : (k : ℤ) * i < k * D.natDegree :=
      mul_lt_mul_of_pos_left (by exact_mod_cast hlt) (by exact_mod_cast hk)
    rw [(w794362 h i).1 (-(k * D.natDegree : ℤ)) (by omega), mul_zero]
  · intro hn; exact absurd (Finset.mem_range.2 (Nat.lt_succ_self _)) hn

theorem w925729 {φ : ℂ⸨X⸩} {k : ℕ} (h : w541206.w371391 k φ) : φ.order = -(k : ℤ) :=
  v490586 h.2 (by rw [h.1]; exact one_ne_zero)


theorem w422257 {g : ℕ} {C : w569116 ℂ g} (hV : C.v225906) (hX : C.v307400) (a : Fin g)
    (hp : 1 ≤ v585129 C a) (w328243 : v585129 C a ∈ C.w658876) :
    (∀ m < (v585129 C a : ℤ) - 1, (v066965 C a).coeff m = 0) ∧ (v066965 C a).coeff ((v585129 C a : ℤ) - 1) = 1 := by
  refine ⟨fun m hm => ?_, ?_⟩
  · unfold v066965
    rw [PowerSeries.coeff_coe]
    split_ifs with h0
    · rfl
    rw [PowerSeries.coeff_mk]
    have hn : m.natAbs + 1 < v585129 C a := by omega
    have hc := hX (m.natAbs + 1) (((m.natAbs + 1 : ℕ) : ℤ) - v585129 C a) (by omega)
    simp only [w569116.c] at hc
    rw [show ((m.natAbs + 1 : ℕ) : ℤ) - v585129 C a - ((m.natAbs + 1 : ℕ) : ℤ) = -(v585129 C a : ℤ) by ring]
      at hc
    rw [hc, if_neg (by omega), sub_zero]
  · unfold v066965
    rw [PowerSeries.coeff_coe, if_neg (by omega), PowerSeries.coeff_mk]
    have e : ((v585129 C a : ℤ) - 1).natAbs + 1 = v585129 C a := by omega
    rw [e, hV.zero _ w328243, if_pos rfl, HahnSeries.coeff_zero, sub_zero]

theorem w316263 {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : w541206.w575226 μ Φ) {y : ℂ⸨X⸩} {n : ℤ}
    (hy : ∀ m < n, y.coeff m = 0) (w286368 : y.coeff n = 1) :
    (∀ m < n, (Φ y * w107538 (Φ (HahnSeries.single 1 1))).coeff m = 0) ∧
      (Φ y * w107538 (Φ (HahnSeries.single 1 1))).coeff n = ((μ ^ (n + 1) : ℂˣ) : ℂ) := by
  obtain ⟨h1, h2⟩ := hch n y hy
  have hs : ∀ m < (1 : ℤ), (HahnSeries.single (1 : ℤ) (1 : ℂ)).coeff m = 0 := fun m hm => by
    rw [HahnSeries.coeff_single_of_ne (by omega)]
  obtain ⟨h3, h4⟩ := hch 1 _ hs
  have hd : ∀ m < (0 : ℤ), (w107538 (Φ (HahnSeries.single 1 1))).coeff m = 0 := fun m hm => by
    simp only [w107538, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, Nat.cast_one]
    rw [h3 (m + 1) (by omega), smul_zero]
  have w579870 : (w107538 (Φ (HahnSeries.single 1 1))).coeff 0 = ((μ ^ (1 : ℤ) : ℂˣ) : ℂ) := by
    simp only [w107538, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff, zero_add,
      Nat.cast_one]
    rw [h4, HahnSeries.coeff_single_same, mul_one]
    simp
  have := w075229 h1 (by rw [h2, w286368, mul_one]) (Units.ne_zero _) hd w579870 (Units.ne_zero _)
  rw [add_zero] at this
  refine ⟨this.1, ?_⟩
  rw [this.2, ← Units.val_mul, ← zpow_add]

theorem w593885 {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : w541206.w575226 μ Φ) {y : ℂ⸨X⸩} {k : ℕ}
    (hy : w541206.w371391 k y) : (Φ y).order = -(k : ℤ) := by
  obtain ⟨h1, h2⟩ := hch _ y hy.2
  exact v490586 h1 (by rw [h2, hy.1, mul_one]; exact Units.ne_zero _)

theorem w455305 (a b : ℂ) : star a * b = (1 / 4 : ℂ) * ∑ k ∈ Finset.range 4,
    Complex.I ^ k * ((‖Complex.I ^ k * a + b‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Complex.sq_norm]
  apply Complex.ext <;>
    simp [Complex.normSq_apply, pow_succ] <;> ring

def w321856 {g : ℕ} (i j : Fin g) (k : ℕ) : Fin g → ℂ := Pi.single i (Complex.I ^ k) + Pi.single j 1

theorem w716581 {g : ℕ} (i j : Fin g) (k : ℕ) (w : Fin g → ℂ) :
    ∑ l, w321856 i j k l * w l = Complex.I ^ k * w i + w j := by
  simp [w321856, add_mul, Finset.sum_add_distrib, Pi.single_apply]

open MeasureTheory in
theorem w575525 {g : ℕ} {Y : Type} [MeasurableSpace Y] (μ : Measure Y) (w : Y → Fin g → ℂ)
    (hm : ∀ i, Measurable fun z => w z i)
    (hfin : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ < ⊤)
    (hpos : ∀ c : Fin g → ℂ, c ≠ 0 → 0 < ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ) :
    ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧ ∀ c : Fin g → ℂ,
      ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re := by
  have hmeas : ∀ c : Fin g → ℂ, Measurable fun z => ∑ i, c i * w z i := fun c =>
    Finset.measurable_sum _ fun i _ => (hm i).const_mul _
  have hint : ∀ c : Fin g → ℂ, Integrable (fun z => ‖∑ i, c i * w z i‖ ^ 2) μ := by
    intro c
    refine (integrable_toReal_of_lintegral_ne_top ((hmeas c).enorm.pow_const 2).aemeasurable
      (hfin c).ne).congr (ae_of_all _ fun z => ?_)
    simp [ENNReal.toReal_pow]
  have w728137 : ∀ i j, Integrable (fun z => star (w z i) * w z j) μ := by
    intro i j
    have e : (fun z => star (w z i) * w z j) = fun z => (1 / 4 : ℂ) * ∑ k ∈ Finset.range 4,
        Complex.I ^ k * ((‖∑ l, w321856 i j k l * w z l‖ ^ 2 : ℝ) : ℂ) := by
      funext z; simp only [w716581]; exact w455305 _ _
    rw [e]
    exact (integrable_finsetSum _ fun k _ => ((hint (w321856 i j k)).ofReal).const_mul _).const_mul _
  let H : Matrix (Fin g) (Fin g) ℂ := fun i j => ∫ z, star (w z i) * w z j ∂μ
  have key : ∀ c : Fin g → ℂ,
      star c ⬝ᵥ H.mulVec c = ∫ z, ((‖∑ i, c i * w z i‖ ^ 2 : ℝ) : ℂ) ∂μ := by
    intro c
    have e1 : ∀ z, ((‖∑ i, c i * w z i‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, star (c i) * (star (w z i) * w z j) * c j := by
      intro z
      rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [map_mul, Complex.star_def]
      ring
    simp_rw [e1]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((w728137 i j).const_mul _).mul_const _]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => ((w728137 i j).const_mul _).mul_const _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_mul_const, integral_const_mul]
    simp only [Pi.star_apply, H]
    ring
  have w795422 : ∀ c : Fin g → ℂ,
      star c ⬝ᵥ H.mulVec c = ((∫ z, ‖∑ i, c i * w z i‖ ^ 2 ∂μ : ℝ) : ℂ) := by
    intro c; rw [key]; exact integral_complex_ofReal
  have w745081 : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ =
      ENNReal.ofReal (∫ z, ‖∑ i, c i * w z i‖ ^ 2 ∂μ) := by
    intro c
    rw [ofReal_integral_eq_lintegral_ofReal (hint c) (ae_of_all _ fun z => by positivity)]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine ⟨H, Matrix.posDef_iff_dotProduct_mulVec.2 ⟨?_, fun c hc => ?_⟩, fun c => ?_⟩
  · ext i j
    show star (H j i) = H i j
    simp only [H, Complex.star_def]
    rw [← integral_conj]
    congr 1; funext z
    simp [mul_comm]
  · rw [w795422, Complex.zero_lt_real]
    have := hpos c hc
    rw [w745081] at this
    exact ENNReal.ofReal_pos.1 this
  · rw [w795422, Complex.ofReal_re, w745081]

theorem w958884 (r : ℂ) (y : ℂ⸨X⸩) : algebraMap ℂ ℂ⸨X⸩ r * y = r • y := by
  ext n
  rw [HahnSeries.coeff_smul]
  simp [HahnSeries.algebraMap_apply']

open w742786 in
theorem w853128 {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ f : A} {u : w209440 k 0}
    {Δ : MvPolynomial (Fin 1) ℂ} {x : ℂ × ℂ → A →ₐ[ℂ] ℂ}
    (hsep : ∀ᶠ T in cofinite, (u.F T).Separable)
    (hbij : ∀ T, (u.F T).Separable →
      BijOn (fun x : A →ₐ[ℂ] ℂ => x f) (w715738 φ T) ((u.F T).rootSet ℂ))
    (hx : ∀ z ∈ u.w482450 univ, x z φ = z.1 ∧ x z f = z.2) (y : A) (D : ℂ[X]) :
    w075430 φ y D = (w349048 u Δ).v296260 (fun z => ‖x z y / D.eval z.1‖ₑ ^ 2) := by
  unfold w075430 w166840.v296260
  refine Eq.trans ?_ (((volume_preserving_funUnique (Fin 1) ℂ).symm).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) _)
  have hae : ∀ᵐ T : ℂ, (u.F T).Separable := by
    rw [ae_iff]
    exact (Filter.eventually_cofinite.1 hsep).measure_zero _
  refine lintegral_congr_ae ?_
  filter_upwards [hae] with T hs
  have hξ : (MeasurableEquiv.funUnique (Fin 1) ℂ).symm T = fun _ => T := by
    funext i
    rw [MeasurableEquiv.funUnique_symm_apply, Subsingleton.elim i default]
    rfl
  rw [hξ]
  have hmem : ∀ z : (w349048 u Δ).v288850 (fun _ => T), z.1 ∈ u.w482450 univ ∧ z.1.1 = T := by
    intro z
    obtain ⟨h1, h2⟩ := z.2
    exact ⟨h1, congrFun h2 0⟩
  let e : (w349048 u Δ).v288850 (fun _ => T) → w715738 φ T := fun z =>
    ⟨x z.1, by simp only [w715738, Set.mem_ofPred_eq]; rw [(hx _ (hmem z).1).1, (hmem z).2]⟩
  have hinj : Function.Injective e := by
    intro z z' h
    have h' : x z.1 = x z'.1 := congrArg Subtype.val h
    apply Subtype.ext
    have a1 := hx _ (hmem z).1
    have a2 := hx _ (hmem z').1
    refine Prod.ext ?_ ?_
    · rw [← a1.1, ← a2.1, h']
    · rw [← a1.2, ← a2.2, h']
  have hsurj : Function.Surjective e := by
    intro w
    have hr := (hbij T hs).mapsTo w.2
    have w432456 : (u.F T).IsRoot (w.1 f) := by
      rw [Polynomial.mem_rootSet] at hr
      simpa using hr.2
    have hz : ((T, w.1 f) : ℂ × ℂ) ∈ u.w482450 univ := ⟨trivial, hs, w432456⟩
    have hf : ((T, w.1 f) : ℂ × ℂ) ∈ (w349048 u Δ).v288850 (fun _ => T) := ⟨hz, rfl⟩
    refine ⟨⟨_, hf⟩, Subtype.ext ?_⟩
    have h3 := hx _ hz
    have hp : x (T, w.1 f) ∈ w715738 φ T := by
      simp only [w715738, Set.mem_ofPred_eq]; exact h3.1
    exact (hbij T hs).injOn hp w.2 h3.2
  rw [← (Equiv.ofBijective e ⟨hinj, hsurj⟩).tsum_eq]
  refine tsum_congr fun z => ?_
  rw [(hmem z).2]
  rfl

theorem w370779 (hL : v602443) (hE : w900437) (hF : w527779) (hD : v610620) (hFE : w875643)
    {g : ℕ} (C : w569116 ℂ g) (hV : C.v225906) (hI : IsIntegrallyClosed C.ring) :
    ∃ (φ : C.ring) (D : ℂ[X]) (a : Fin g → C.ring), φ.1.order < 0 ∧
      (∀ c : Fin g → ℂ, w710721 φ (∑ i, c i • a i) D (∑ i, c i • v066965 C i)) ∧
      ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧ ∀ c : Fin g → ℂ,
        w075430 φ (∑ i, c i • a i) D = ENNReal.ofReal (star c ⬝ᵥ H.mulVec c).re := by
  have w686387 := hE.w357698 g ℂ C hV
  have hmem : ∀ j ≥ 2 * g, C.f j ∈ C.ring ∧ w541206.w371391 j (C.f j) := fun j hj =>
    (w686387.2.2.2.1 j hj (C.f j)).2 ⟨0, by simp [w742786.shift]⟩
  have hk : 0 < 2 * g + 1 := by omega
  let φ : C.ring := ⟨C.f (2 * g + 1), (hmem _ (by omega)).1⟩
  let f : C.ring := ⟨C.f (2 * g + 1 + 1), (hmem _ (by omega)).1⟩
  have w584886 : w541206.w371391 (2 * g + 1) φ.1 := (hmem _ (by omega)).2
  have hfm : w541206.w371391 (2 * g + 1 + 1) f.1 := (hmem _ (by omega)).2
  have w473837 := hE.w340082.1 g C hV
  obtain ⟨-, ⟨c0, hc0, -⟩, -, w423081⟩ := hE.w474180 C.ring g (2 * g + 1) φ f w473837 hk w584886 hfm
  let u : w209440 (2 * g + 1) 0 := (c0, fun i => i.elim0)
  obtain ⟨hsep, w601808⟩ := w423081 0 u hc0
  obtain ⟨Δ, x, w217862, -, hx, w579418, w245098⟩ :=
    hE.w918602 C.ring g (2 * g + 1) 0 φ f u w473837 hk w584886 hfm hc0 hI
  obtain ⟨⟨D, ⟨w866059, w296089⟩, -⟩, -⟩ := hE.w670793 C.ring g (2 * g + 1) φ f w473837 hk w584886 hfm
  obtain ⟨hδ, w354342, -⟩ := hF g C hV
  have hcoeff : ∀ (c : Fin g → ℂ) b, (∑ i, c i • v066965 C i).coeff (v585129 C b - 1 : ℤ) = c b := by
    intro c b
    rw [HahnSeries.coeff_sum]
    simp only [HahnSeries.coeff_smul, hδ, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have w694793 : ∀ c : Fin g → ℂ, ∑ i, c i • v066965 C i ∈ w382262 C.ring := fun c =>
    (w354342 _).2 (by simp only [hcoeff])
  have w161531 : ∀ i, ∃ a, w710721 φ a D (v066965 C i) := by
    intro i
    have hi : v066965 C i ∈ w382262 C.ring := (w354342 _).2 (by simp [hδ])
    exact ((hD C.ring g (2 * g + 1) φ f (v066965 C i) w473837 hk w584886 hfm).1 hi.2).1 D w296089
  choose a ha using w161531
  have hrep : ∀ c : Fin g → ℂ, w710721 φ (∑ i, c i • a i) D (∑ i, c i • v066965 C i) := by
    intro c
    refine ⟨w866059.ne_zero, ?_⟩
    simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul]
    simp only [Algebra.smul_def, w958884, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [← w958884]
    rw [mul_assoc, (ha i).2]
    ring
  have w800729 := hL.w793227 1 (ℂ × ℂ) (w742786.w349048 u Δ) w217862
  have hcont : ∀ y : C.ring, ContinuousOn (fun z => x z y) (w742786.w349048 u Δ).Ω := fun y =>
    w800729.2.2.2.2.2.1 _ ((w245098 _).1 ⟨y, fun z _ => rfl⟩).1.1
  let _ : MeasurableSpace (w742786.w349048 u Δ).Ω := borel _
  have : BorelSpace (w742786.w349048 u Δ).Ω := ⟨rfl⟩
  obtain ⟨μ, -, w714569, w749115⟩ := (hL.mass 1 (ℂ × ℂ) (w742786.w349048 u Δ) w217862).1.2.2.2
  have w554065 : ∀ y : C.ring,
      Measurable fun z : (w742786.w349048 u Δ).Ω => x z.1 y / D.eval z.1.1 := by
    intro y
    have h1 : Continuous fun z : (w742786.w349048 u Δ).Ω => x z.1 y := (hcont y).domRestrict
    have h2 : Continuous fun z : (w742786.w349048 u Δ).Ω => D.eval z.1.1 :=
      (Polynomial.continuous D).comp (continuous_fst.comp continuous_subtype_val)
    simp only [div_eq_mul_inv]
    exact h1.measurable.mul h2.measurable.inv
  let w : (w742786.w349048 u Δ).Ω → Fin g → ℂ := fun z i => x z.1 (a i) / D.eval z.1.1
  have w841737 : ∀ c : Fin g → ℂ,
      w075430 φ (∑ i, c i • a i) D = ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ := by
    intro c
    rw [w853128 hsep (fun T hT => (w601808 T).2.2 hT) hx,
      (w749115 _ ((w554065 _).enorm.pow_const 2)).2]
    refine lintegral_congr fun z => ?_
    simp only [w, map_sum, map_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
  have hfin : ∀ c : Fin g → ℂ, ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ < ⊤ := fun c => by
    rw [← w841737]
    exact (hFE C.ring g (2 * g + 1) φ f _ D _ w473837 hk w584886 hfm hI (hrep c)).2 (w694793 c)
  have hpos : ∀ c : Fin g → ℂ, c ≠ 0 → 0 < ∫⁻ z, ‖∑ i, c i * w z i‖ₑ ^ 2 ∂μ := by
    intro c hc
    obtain ⟨b, hb⟩ := Function.ne_iff.1 hc
    have hω : ∑ i, c i • v066965 C i ≠ 0 := fun h0 =>
      hb (by rw [← hcoeff c b, h0, HahnSeries.coeff_zero]; rfl)
    have hA : aeval φ.1 D ≠ 0 := w765690 w584886 hk w866059.ne_zero
    have ha0 : ((∑ i, c i • a i : C.ring) : ℂ⸨X⸩) ≠ 0 := by
      intro h0
      have h3 := (hrep c).2
      rw [h0, zero_mul, Polynomial.aeval_subalgebra_coe] at h3
      exact mul_ne_zero hA hω h3.symm
    let w580876 : C.ring := (∑ i, c i • a i) * aeval φ D
    have w315725 : w580876 ≠ 0 := fun h0 => by
      have h4 : (w580876 : ℂ⸨X⸩) = 0 := by rw [h0]; rfl
      simp only [w580876, Subalgebra.coe_mul, Polynomial.aeval_subalgebra_coe] at h4
      exact mul_ne_zero ha0 hA h4
    obtain ⟨z0, w333658, w399279⟩ : ∃ z ∈ u.w482450 univ, x z w580876 ≠ 0 := by
      by_contra w713276
      push Not at w713276
      exact w315725 (w579418 _ w713276)
    have := w714569
    let W : Set (w742786.w349048 u Δ).Ω := {z | x z.1 w580876 ≠ 0}
    have w909655 : IsOpen W := isOpen_ne_fun (hcont w580876).domRestrict continuous_const
    have w041106 : W.Nonempty := ⟨⟨z0, w333658⟩, w399279⟩
    have w598214 : W ⊆ Function.support fun z => ‖∑ i, c i * w z i‖ₑ ^ 2 := by
      intro z hz
      have hsplit : x z.1 w580876 = x z.1 (∑ i, c i • a i) * D.eval z.1.1 := by
        simp only [w580876]
        rw [map_mul, ← Polynomial.aeval_algHom_apply, (hx _ z.2).1, Polynomial.coe_aeval_eq_eval]
      have hw : ∑ i, c i * w z i = x z.1 (∑ i, c i • a i) / D.eval z.1.1 := by
        simp only [w, map_sum, map_smul, smul_eq_mul, Finset.sum_div, mul_div_assoc]
      have hz' : x z.1 w580876 ≠ 0 := hz
      rw [hsplit] at hz'
      obtain ⟨h1, h2⟩ := mul_ne_zero_iff.1 hz'
      simp only [Function.mem_support, hw]
      exact pow_ne_zero _ (enorm_ne_zero.2 (div_ne_zero h1 h2))
    rw [lintegral_pos_iff_support ((Finset.measurable_sum _ fun i _ =>
      (w554065 (a i)).const_mul _).enorm.pow_const 2)]
    exact lt_of_lt_of_le (w909655.measure_pos μ w041106) (measure_mono w598214)
  obtain ⟨H, hH, w815617⟩ := w575525 μ w (fun i => w554065 (a i)) hfin hpos
  refine ⟨φ, D, a, ?_, hrep, H, hH, fun c => (w841737 c).trans (w815617 c)⟩
  rw [w925729 w584886]
  omega

theorem w603339 {g : ℕ} {A B : Matrix (Fin g) (Fin g) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : ∀ c : Fin g → ℂ, (star c ⬝ᵥ A.mulVec c).re = (star c ⬝ᵥ B.mulVec c).re) : A = B := by
  rw [← sub_eq_zero]
  have w807147 : (A - B).IsHermitian := hA.sub hB
  have h0 : ∀ c : Fin g → ℂ, (star c ⬝ᵥ (A - B).mulVec c).re = 0 := fun c => by
    simp only [Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re, h c, sub_self]
  have hq : ∀ (i j : Fin g) (α : ℂ), i ≠ j →
      star (Pi.single i 1 + Pi.single j α : Fin g → ℂ) ⬝ᵥ
          (A - B).mulVec (Pi.single i 1 + Pi.single j α)
        = (A - B) i i + (A - B) i j * α + star α * (A - B) j i + star α * (A - B) j j * α := by
    intro i j α hij
    have hs : ∀ (l : Fin g) (b : ℂ), star (Pi.single l b : Fin g → ℂ) = Pi.single l (star b) := by
      intro l b; funext x; simp only [Pi.star_apply, Pi.single_apply]; split_ifs <;> simp
    rw [star_add, hs, hs, star_one]
    simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.single_apply, mul_add,
      add_mul, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
      one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring
  have hd : ∀ i : Fin g, (A - B) i i = 0 := by
    intro i
    have h1 := h0 (Pi.single i 1)
    have h2 : star (Pi.single i 1 : Fin g → ℂ) ⬝ᵥ (A - B).mulVec (Pi.single i 1) = (A - B) i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [h2] at h1
    have h3 := w807147.apply i i
    apply Complex.ext h1
    have := congrArg Complex.im h3
    simp only [Complex.star_def, Complex.conj_im] at this
    simp only [Complex.zero_im]; linarith
  ext i j
  by_cases hij : i = j
  · subst hij; simpa using hd i
  have e1 := h0 (Pi.single i 1 + Pi.single j 1)
  have e2 := h0 (Pi.single i 1 + Pi.single j Complex.I)
  rw [hq i j _ hij] at e1 e2
  have h3 := w807147.apply i j
  rw [hd i, hd j] at e1 e2
  rw [← h3] at e1 e2
  simp only [Complex.star_def, star_one, Complex.conj_I] at e1 e2
  have hz : (A - B) j i = 0 := by
    apply Complex.ext
    · simp at e1
      simp only [Matrix.sub_apply, Complex.sub_re, Complex.zero_re]; linarith
    · simp at e2
      simp only [Matrix.sub_apply, Complex.sub_im, Complex.zero_im]; linarith
  rw [← h3, hz, star_zero]
  rfl

theorem w312003 {A A' : Subalgebra ℂ ℂ⸨X⸩} (e : A ≃ₐ[ℂ] A') (φ a : A) (D : ℂ[X]) :
    w075430 (e φ) (e a) D = w075430 φ a D := by
  unfold w075430
  congr 1; funext T
  let q : w742786.w715738 (e φ) T ≃ w742786.w715738 φ T :=
    { toFun := fun x => ⟨(x.1).comp e.toAlgHom, by simpa [w742786.w715738] using x.2⟩
      invFun := fun x => ⟨(x.1).comp e.symm.toAlgHom, by simpa [w742786.w715738] using x.2⟩
      left_inv := fun x => by ext y; simp
      right_inv := fun x => by ext y; simp }
  exact Eq.trans (tsum_congr fun x => rfl)
    (q.tsum_eq (fun x : w742786.w715738 φ T => ‖x.1 a / D.eval T‖ₑ ^ 2))

theorem w316058 {μ : ℂˣ} {Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩} (hch : w541206.w575226 μ Φ) {y : ℂ⸨X⸩}
    (hy : y ≠ 0) : (Φ y).order = y.order := by
  obtain ⟨h1, h2⟩ := hch y.order y (fun m hm => HahnSeries.coeff_eq_zero_of_lt_order hm)
  refine v490586 h1 ?_
  rw [h2]
  refine mul_ne_zero (Units.ne_zero _) ?_
  have := HahnSeries.leadingCoeff_ne_zero.2 hy
  rwa [HahnSeries.leadingCoeff_eq] at this

theorem w834392 (hL : v602443) (hE : w900437) (hF : w527779) (hD : v610620) (hFE : w875643)
    {g : ℕ} (C : w569116 ℂ g) (hV : C.v225906) (hI : IsIntegrallyClosed C.ring) (C' : w569116 ℂ g)
    (μ : ℂˣ) (Φ : ℂ⸨X⸩ ≃ₐ[ℂ] ℂ⸨X⸩) (H H' : Matrix (Fin g) (Fin g) ℂ) (hX : C.v307400)
    (hV' : C'.v225906) (w668883 : C.v463352 C' μ Φ) (hG : w626629 C H) (hG' : w626629 C' H') :
    H.det.re * ‖v015178 C' C‖ ^ 2 = ‖(μ : ℂ)‖ ^ (2 * ∑ a, v585129 C a) * H'.det.re := by
  obtain ⟨φ, D, a, w472461, hrep, -, -, -⟩ := w370779 hL hE hF hD hFE C hV hI
  obtain ⟨hδ, w354342, ⟨-, hmono, hrange⟩, hiso⟩ := hF g C hV
  obtain ⟨-, w100907, -, -⟩ := hF g C' hV'
  obtain ⟨w197245, hfo⟩ := hiso C' μ Φ w668883
  let e : C.ring ≃ₐ[ℂ] C'.ring :=
    (Φ.subalgebraMap C.ring).trans (Subalgebra.equivOfEq _ _ w668883.2)
  have he : ∀ y : C.ring, (e y : ℂ⸨X⸩) = Φ y := fun y => rfl
  have w985724 : ∀ i, v066965 C i ∈ w382262 C.ring := fun i => (w354342 _).2 (by simp [hδ])
  let M : Matrix (Fin g) (Fin g) ℂ := fun b i =>
    (Φ (v066965 C i) * w107538 (Φ (HahnSeries.single 1 1))).coeff (v585129 C' b - 1 : ℤ)
  have w328653 : ∀ i, Φ (v066965 C i) * w107538 (Φ (HahnSeries.single 1 1)) = ∑ b, M b i • v066965 C' b :=
    fun i => (w100907 _).1 (hfo _ (w985724 i))
  have w489992 : ∀ c : Fin g → ℂ, Φ (∑ i, c i • v066965 C i) * w107538 (Φ (HahnSeries.single 1 1)) =
      ∑ b, (M.mulVec c) b • v066965 C' b := by
    intro c
    simp only [← w958884, map_sum, map_mul, AlgEquiv.commutes, Finset.sum_mul, Matrix.mulVec,
      dotProduct]
    simp only [mul_assoc, w328653, ← w958884, Finset.mul_sum, map_sum, map_mul, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hnn : ∀ (K : Matrix (Fin g) (Fin g) ℂ), K.PosDef → ∀ c : Fin g → ℂ,
      0 ≤ (star c ⬝ᵥ K.mulVec c).re := fun K hK c => by
    have h := hK.posSemidef.dotProduct_mulVec_nonneg c
    simpa using (Complex.le_def.1 h).1
  have hq : ∀ c : Fin g → ℂ, (star c ⬝ᵥ H.mulVec c).re =
      (star c ⬝ᵥ (M.conjTranspose * H' * M).mulVec c).re := by
    intro c
    have h1 := hG.2 c φ (∑ i, c i • a i) D w472461 (hrep c)
    have w534835 : w710721 (e φ) (e (∑ i, c i • a i)) D (∑ b, (M.mulVec c) b • v066965 C' b) := by
      refine ⟨(hrep c).1, ?_⟩
      rw [← w489992, he, he, w197245, ← mul_assoc, ← map_mul, (hrep c).2, map_mul,
        Polynomial.aeval_subalgebra_coe, Polynomial.aeval_subalgebra_coe, he,
        Polynomial.aeval_algHom_apply]
      ring
    have w018247 : (φ : ℂ⸨X⸩) ≠ 0 := fun h0 => by
      rw [h0, HahnSeries.order_zero] at w472461; exact lt_irrefl _ w472461
    have w955860 : (e φ : ℂ⸨X⸩).order < 0 := by rw [he, w316058 w668883.1 w018247]; exact w472461
    have h2 := hG'.2 (M.mulVec c) (e φ) (e (∑ i, c i • a i)) D w955860 w534835
    rw [w312003, h1] at h2
    rw [(ENNReal.ofReal_eq_ofReal_iff (hnn H hG.1 c) (hnn H' hG'.1 _)).1 h2]
    congr 1
    simp only [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hHK : H = M.conjTranspose * H' * M :=
    w603339 hG.1.1 (Matrix.isHermitian_conjTranspose_mul_mul M hG'.1.1) hq
  have w986481 : ∀ i, 1 ≤ v585129 C i ∧ v585129 C i ∈ C.w658876 := fun i => by
    have hm' : v585129 C i ∈ (C.w658876 : Set ℕ) := by rw [← hrange]; exact ⟨i, rfl⟩
    have hm : v585129 C i ∈ C.w658876 := hm'
    exact ⟨(hV.range _ hm).1, hm⟩
  have hlead : ∀ i, (∀ m < (v585129 C i : ℤ) - 1,
      (Φ (v066965 C i) * w107538 (Φ (HahnSeries.single 1 1))).coeff m = 0) ∧
      (Φ (v066965 C i) * w107538 (Φ (HahnSeries.single 1 1))).coeff ((v585129 C i : ℤ) - 1) =
        ((μ ^ ((v585129 C i : ℤ) - 1 + 1) : ℂˣ) : ℂ) := fun i =>
    w316263 w668883.1 (w422257 hV hX i (w986481 i).1 (w986481 i).2).1
      (w422257 hV hX i (w986481 i).1 (w986481 i).2).2
  let P : Matrix (Fin g) (Fin g) ℂ := fun r b => (v066965 C' b).coeff (v585129 C r - 1 : ℤ)
  let N : Matrix (Fin g) (Fin g) ℂ := fun r i =>
    (Φ (v066965 C i) * w107538 (Φ (HahnSeries.single 1 1))).coeff (v585129 C r - 1 : ℤ)
  have w551916 : P * M = N := by
    ext r i
    rw [Matrix.mul_apply]
    have := congrArg (fun y : ℂ⸨X⸩ => y.coeff (v585129 C r - 1 : ℤ)) (w328653 i)
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at this
    rw [show N r i = _ from this]
    exact Finset.sum_congr rfl fun b _ => mul_comm (P r b) (M b i)
  have w870936 : N.det = (μ : ℂ) ^ (∑ a, v585129 C a) := by
    rw [Matrix.det_of_isLowerTriangular N (fun r i hri => ?_)]
    · rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [N]
      rw [(hlead i).2, sub_add_cancel, zpow_natCast, Units.val_pow_eq_pow_val]
    · simp only [N]
      have : v585129 C r < v585129 C i := hmono hri
      exact (hlead i).1 _ (by omega)
  have w346771 : v015178 C' C = P.det := by
    rw [v015178, ← Matrix.det_transpose]
    rfl
  have w557112 : H.det = star M.det * H'.det * M.det := by
    rw [hHK, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose]
  have hnorm : ‖v015178 C' C‖ * ‖M.det‖ = ‖(μ : ℂ)‖ ^ (∑ a, v585129 C a) := by
    rw [w346771, ← norm_mul, ← Matrix.det_mul, w551916, w870936, norm_pow]
  have w795422 : H.det.re = ‖M.det‖ ^ 2 * H'.det.re := by
    rw [w557112, show star M.det * H'.det * M.det = star M.det * M.det * H'.det by ring,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rw [w795422, pow_mul', ← hnorm]
  ring

end w209518

theorem w209518 : w579643 := by
  intro hL hE hF hD hFE hInv g C hV hI
  refine ⟨?_, fun C' μ Φ H H' hX hV' w668883 hG hG' =>
    w209518.w834392 hL hE hF hD hFE C hV hI C' μ Φ H H' hX hV' w668883 hG hG'⟩
  obtain ⟨φ, D, a, w472461, hrep, H, hH, w841737⟩ := w209518.w370779 hL hE hF hD hFE C hV hI
  refine ⟨H, hH, fun c φ' a' D' hφ' hr => ?_⟩
  rw [← w841737 c]
  exact hInv C.ring g φ' a' φ (∑ i, c i • a i) D' D _ (hE.w340082.1 g C hV) hI hφ' w472461 hr (hrep c)

end w439130.w705092.w303889
