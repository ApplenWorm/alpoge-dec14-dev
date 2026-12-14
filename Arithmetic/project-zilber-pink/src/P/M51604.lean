module

public import P.M39175
public import P.M33533
public import P.M39027
public import P.M58529
public import P.M50897
public import P.M79849
public import P.M63911
public import P.M50149

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory Filter Topology w977985

private def w074746 {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun s t => Fin.cases (h s z) (fun j => fderiv ℂ (h s) z (Pi.single j 1)) t

private theorem w931613 {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ)
    (q : (Fin g → ℂ) → ℂ) (z : Fin g → ℂ) (hh : ∀ s, DifferentiableAt ℂ (h s) z)
    (hq : DifferentiableAt ℂ q z) (w190203 : q z ≠ 0) :
    (w074746 (fun s w => h s w / q w) z).det =
      (w074746 h z).det / q z ^ (g + 1) := by
  classical
  set U : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ := Matrix.of fun a t =>
    if a = t then 1 else if a = 0 then
      Fin.cases (0 : ℂ) (fun j => -fderiv ℂ q z (Pi.single j 1) / q z) t else 0 with hU
  have w313056 : U.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular]
    · simp [hU]
    · intro a t w630299
      have w713276 : a ≠ t := fun h => lt_irrefl _ (h ▸ w630299)
      have ha0 : a ≠ 0 := by
        rintro rfl
        exact Fin.not_lt_zero _ w630299
      simp [hU, w713276, ha0]
  have hderiv : ∀ s (v : Fin g → ℂ), fderiv ℂ (fun w => h s w / q w) z v =
      fderiv ℂ (h s) z v / q z - h s z * fderiv ℂ q z v / q z ^ 2 := by
    intro s v
    have hinv := (hasFDerivAt_inv w190203).comp z hq.hasFDerivAt
    have hm := (hh s).hasFDerivAt.mul hinv
    have w990265 : (fun w => h s w / q w) = fun w => h s w * ((fun x => x⁻¹) ∘ q) w := by
      funext w; simp [div_eq_mul_inv]
    rw [w990265, show (fun w => h s w * ((fun x => x⁻¹) ∘ q) w) = h s * ((fun x => x⁻¹) ∘ q) from rfl,
      hm.fderiv]
    simp [ContinuousLinearMap.comp_apply]
    field_simp
    ring
  have w841431 : w074746 (fun s w => h s w / q w) z =
      (q z)⁻¹ • (w074746 h z * U) := by
    ext s t
    refine Fin.cases ?_ (fun j => ?_) t
    · simp [w074746, Matrix.mul_apply, hU, div_eq_mul_inv, mul_comm]
    · simp only [w074746, Matrix.of_apply, Fin.cases_succ, Matrix.smul_apply,
        Matrix.mul_apply, hderiv, smul_eq_mul]
      rw [Fin.sum_univ_succ]
      simp [hU, Fin.succ_ne_zero, (Fin.succ_ne_zero j).symm, Fin.succ_inj]
      field_simp
      ring
  rw [w841431, Matrix.det_smul, Matrix.det_mul, w313056, Fintype.card_fin, mul_one, inv_pow,
    eq_div_iff (pow_ne_zero _ w190203), mul_comm, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ w190203),
    one_mul]

private theorem w113820 {g M : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (e : Fin (g + 1) → w935068 g M) :
    w938599 M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) =
      (w074746 (fun s w => w304546 M τ w (e s)) z).det := by
  rw [← Matrix.det_reindex_self (_root_.finSuccEquiv g) (w074746 _ z), w938599]
  congr 1
  ext s t
  cases s <;> cases t <;> simp [w074746, Matrix.reindex_apply]

private theorem w738956 {g : ℕ} (h : Fin (g + 1) → (Fin g → ℂ) → ℂ)
    (z : Fin g → ℂ) :
    (w074746 h z).det = ∑ k : Fin (g + 1), (-1) ^ (k : ℕ) * h k z *
      (Matrix.of fun j l : Fin g => fderiv ℂ (h (k.succAbove j)) z (Pi.single l 1)).det := by
  rw [w074746, Matrix.det_succ_column_zero]
  rfl

private theorem w956471 {g : ℕ} {L K : Type} [Field L] [NumberField L] [Field K]
    [Algebra L K] (m : w219925 L K g) : m.w876779 L K ≠ 0 := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap L K).injective
  have : Algebra.IsAlgebraic (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K :=
    m.isTranscendenceBasis.isAlgebraic_field
  have : CharZero (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) :=
    charZero_of_injective_algebraMap (algebraMap L _).injective
  have hsep : Algebra.IsSeparable
      (IntermediateField.adjoin L (Set.range fun j => (m.coord j : K))) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨hli, w217862⟩ := w313423 w037032
    w770619 L K g (fun j => (m.coord j : K)) ⟨m.isTranscendenceBasis, hsep⟩
  have hb := w150362.w552800 (Module.Basis.mk hli w217862.ge)
  rw [Module.Basis.coe_mk] at hb
  have hc : (m.coeff : K) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  simp only [w219925.w876779, Algebra.algebraMap_self, RingHom.id_apply]
  exact smul_ne_zero hc hb

theorem w770243 : w432419 := by
  intro g M hM τ hτ L _ _ i y κ hθ hκ F _ _ ρ hρ m₀ w912463 b e V hyb hW
  have w115381 := w329383 w459582 w578327
  have hS : w192698 i τ ρ := ⟨hρ, fun c =>
    differentiableOn_univ.1 (w459582 g M τ hτ c).differentiableOn,
    fun Q hQ => w115381 g M τ hτ L i Q hQ⟩
  have hdiff : ∀ c, Differentiable ℂ fun z => w304546 M τ z c := hS.differentiable
  set c₀ := w450659 (g := g) hM with hc₀
  set r : Fin (g + 1) → w508860 hM ρ := fun j => w944897 hM ρ (e j) with hr
  set w524161 : Fin (g + 1) → w508860 hM ρ :=
    fun k => algebraMap L (w508860 hM ρ) ((-1 : L) ^ (k : ℕ)) with w114894
  have w158503 := fun k : Fin (g + 1) => w130501 w459582 w115381 g M hM τ hτ
    L i F ρ hρ m₀ (fun j => r (k.succAbove j))
  choose J w513829 w635618 using w158503
  have hω : (∑ k, w524161 k * r k * J k) = V * algebraMap L (w508860 hM ρ) (y b ^ 2) := by
    apply smul_left_injective (w508860 hM ρ) (w956471 m₀)
    show (∑ k, w524161 k * r k * J k) • m₀.w876779 L _ =
      (V * algebraMap L (w508860 hM ρ) (y b ^ 2)) • m₀.w876779 L _
    rw [mul_smul, ← hW, w439020, Finset.sum_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [w513829 k, smul_smul]
    simp [w114894, hr]
  have w965683 : ρ (X c₀) ≠ 0 := by
    intro h0
    obtain ⟨z, hz⟩ := w982218 g M τ hτ c₀
    have h1 := w318223 hρ h0 z
    simp [w477323, w029429] at h1
    exact hz h1
  have w502249 : ∀ c, ∀ᶠ z in w725946 g, ∀ᶠ w in 𝓝 z,
      w304546 M τ w c₀ ≠ 0 ∧
        w912755 i τ (w944897 hM ρ c) w = w304546 M τ w c / w304546 M τ w c₀ := by
    intro c
    have h1 := w300931 hS w965683 (P := X c) (k := ((w944897 hM ρ c : _) : F)) rfl
    filter_upwards [w882264 h1] with z hz
    filter_upwards [hz] with w hw
    simpa [w477323, w029429] using hw
  have w758102 : ∀ k, ∀ᶠ z in w725946 g, w912755 i τ (w524161 k) z = (-1) ^ (k : ℕ) := by
    intro k
    filter_upwards [w784208 (hM := hM) hS ((-1 : L) ^ (k : ℕ))] with z hz
    rw [w114894]
    simpa using hz
  have hopen : ∀ᶠ z in w725946 g,
      (∀ k, ∀ᶠ w in 𝓝 z, w304546 M τ w c₀ ≠ 0 ∧
        w912755 i τ (r k) w = w304546 M τ w (e k) / w304546 M τ w c₀) ∧
      (∀ k, w912755 i τ (w524161 k) z = (-1) ^ (k : ℕ)) ∧
      (∀ k, w912755 i τ (w524161 k * r k * J k) z =
        w912755 i τ (w524161 k * r k) z * w912755 i τ (J k) z) ∧
      (∀ k, w912755 i τ (w524161 k * r k) z = w912755 i τ (w524161 k) z * w912755 i τ (r k) z) ∧
      w912755 i τ (∑ k, w524161 k * r k * J k) z = ∑ k, w912755 i τ (w524161 k * r k * J k) z ∧
      w912755 i τ (V * algebraMap L (w508860 hM ρ) (y b ^ 2)) z =
        w912755 i τ V z * w912755 i τ (algebraMap L (w508860 hM ρ) (y b ^ 2)) z ∧
      w912755 i τ (algebraMap L (w508860 hM ρ) (y b ^ 2)) z = i (y b ^ 2) := by
    refine (eventually_all.2 fun k => w502249 (e k)).and ((eventually_all.2 w758102).and
      ((eventually_all.2 fun k => w518967 hS (w524161 k * r k) (J k)).and
      ((eventually_all.2 fun k => w518967 hS (w524161 k) (r k)).and
      ((w462716 hS Finset.univ fun k => w524161 k * r k * J k).and
      ((w518967 hS V _).and (w784208 hS _))))))
  filter_upwards [w290909 hopen, w912463, ae_all_iff.2 w635618] with z hz w441784 w276914
  obtain ⟨w505982, w240261, hm1, w304552, hsum, w108657, hya⟩ := hz
  have w950787 := fun k => (w505982 k).self_of_nhds
  have w190203 : w304546 M τ z c₀ ≠ 0 := (w950787 0).1
  have w197245 : ∀ k (v : Fin g → ℂ), fderiv ℂ (w912755 i τ (r k)) z v =
      fderiv ℂ (fun w => w304546 M τ w (e k) / w304546 M τ w c₀) z v := by
    intro k v
    rw [Filter.EventuallyEq.fderiv_eq ((w505982 k).mono fun w hw => hw.2)]
  have w036682 : w912755 i τ V z * i (y b) ^ 2 * (κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) =
      w938599 M τ z (fun s => Option.elim s (e 0) fun j => e j.succ) /
        w304546 M τ z c₀ ^ (g + 1) := by
    rw [w113820, ← w931613 _ _ z (fun s => hdiff _ z) (hdiff _ z) w190203,
      w738956, ← w441784, ← map_pow, ← hya, ← w108657, ← hω, hsum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hm1, w304552, w240261, (w950787 k).2, mul_assoc, w276914 k]
    congr 1
    congr 1
    ext j l
    simp only [Matrix.of_apply]
    exact w197245 _ _
  have hb : w667951 M τ b = κ * i (y b) := by
    simpa using congrFun hθ b
  have hi : i (y b) ≠ 0 := (map_ne_zero i).2 hyb
  have w409795 : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  show w912755 i τ V z = _
  rw [w127550, hb, div_div, eq_div_iff (by
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ w409795) (pow_ne_zero _ (mul_ne_zero hκ hi)))
      (pow_ne_zero _ w190203))]
  rw [eq_div_iff (pow_ne_zero _ w190203)] at w036682
  linear_combination w036682

end w439130.w611278
