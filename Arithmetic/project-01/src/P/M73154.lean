import Mathlib
import P.M88794

set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

variable {g : ℕ}

private def w826435 (J : v460876 g ℝ) : v460876 g ℝ →ₗ[ℝ] v460876 g ℝ :=
  (1 / 2 : ℝ) • (LinearMap.id + LinearMap.mulLeft ℝ J ∘ₗ LinearMap.mulRight ℝ J)

private lemma w398956 (J a : v460876 g ℝ) :
    w826435 J a = (1 / 2 : ℝ) • (a + J * a * J) := by
  simp [w826435, mul_assoc]

private lemma w236544 {J : v460876 g ℝ} {L : Submodule ℝ (v460876 g ℝ)} (w513829 : J * J = -1)
    (hN : v645707 J L) {a : v460876 g ℝ} (ha : a ∈ L) : w826435 J a ∈ L := by
  have hc := hN _ (hN a ha)
  have h1 : J * J * a = -a := by rw [w513829, neg_one_mul]
  have h2 : a * J * J = -a := by rw [mul_assoc, w513829, mul_neg_one]
  have key : w826435 J a = (-(1 / 4 : ℝ)) • (J * (J * a - a * J) - (J * a - a * J) * J) := by
    rw [w398956]
    simp only [mul_sub, sub_mul, ← mul_assoc, h1, h2]
    module
  rw [key]
  exact L.smul_mem _ hc

private lemma w877123 {J : v460876 g ℝ} (w513829 : J * J = -1) (a : v460876 g ℝ) :
    w826435 J a ∈ pp J := by
  have h3 : J * a * J * J = -(J * a) := by rw [mul_assoc, w513829, mul_neg_one]
  have h4 : J * (J * a * J) = -(a * J) := by
    rw [← mul_assoc, ← mul_assoc, w513829, neg_one_mul, neg_mul]
  simp only [pp, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulRight_apply,
    LinearMap.mulLeft_apply, w398956, Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add,
    h3, h4]
  module

private lemma w539800 {J a : v460876 g ℝ} (w513829 : J * J = -1) (ha : a ∈ pp J) :
    w826435 J a = a := by
  have ha' : a * J + J * a = 0 := by simpa [pp] using ha
  have h : J * a * J = a := by
    rw [mul_assoc, eq_neg_of_add_eq_zero_left ha', mul_neg, ← mul_assoc, w513829, neg_one_mul, neg_neg]
  rw [w398956, h]
  module

private lemma w849195 {J : v460876 g ℝ} {L : Submodule ℝ (v460876 g ℝ)} (w513829 : J * J = -1)
    (hN : v645707 J L) :
    (Module.finrank ℝ ↥(L ⊓ pp J) : ℝ) =
      LinearMap.trace ℝ L ((w826435 J).restrict fun _ ha => w236544 w513829 hN ha) := by
  have hp : LinearMap.IsProj ((L ⊓ pp J).comap L.subtype)
      ((w826435 J).restrict fun _ ha => w236544 w513829 hN ha) :=
    { map_mem := fun x => ⟨w236544 w513829 hN x.2, w877123 w513829 x⟩
      map_id := fun x hx => Subtype.ext (w539800 w513829 hx.2) }
  rw [hp.trace, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq]

private lemma w862082 {J : v460876 g ℝ} {L : Submodule ℝ (v460876 g ℝ)} (π : v460876 g ℝ →ₗ[ℝ] L)
    (hπ : ∀ a : L, π a = a) (hL : ∀ a ∈ L, w826435 J a ∈ L) :
    LinearMap.trace ℝ L ((w826435 J).restrict hL) =
      ∑ i, (Module.finBasis ℝ L).coord i (π (w826435 J (Module.finBasis ℝ L i))) := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (Module.finBasis ℝ L), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply, ← hπ ((w826435 J).restrict hL _)]
  rfl

theorem w578123 : w495294 := by
  intro g X _ s J L hs w380577 w513829 x hx y hy
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl L
  let π := Submodule.projectionOnto L q hq
  have hπ : ∀ a : L, π a = a := fun a => Submodule.projectionOnto_apply_left hq a
  let b := Module.finBasis ℝ L
  let f : X → ℝ := fun z => ∑ i, ((b.coord i).comp π) (w826435 (J z) (b i))
  have hf : ContinuousOn f s := by
    refine continuousOn_finsetSum _ fun i _ => ?_
    refine (LinearMap.continuous_of_finiteDimensional ((b.coord i).comp π)).comp_continuousOn ?_
    simp only [w398956]
    exact ((continuous_const.add ((continuous_id.matrix_mul continuous_const).matrix_mul
      continuous_id)).const_smul (1 / 2 : ℝ)).comp_continuousOn w380577
  have key : ∀ z ∈ s, (Module.finrank ℝ ↥(L ⊓ pp (J z)) : ℝ) = f z := fun z hz => by
    rw [w849195 (w513829 z hz).1 (w513829 z hz).2, w862082 π hπ]
    rfl
  have hc : ContinuousOn (fun z => Module.finrank ℝ ↥(L ⊓ pp (J z))) s := by
    rw [Nat.isClosedEmbedding_coe_real.isInducing.continuousOn_iff]
    exact hf.congr fun z hz => key z hz
  exact hs.constant hc hx hy

end w810138.w468798
