module
public import P.M33301

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial w439130.V w387988.w897473

namespace w151659

variable {k F K' : Type} [Field k] [Field F] [Field K'] [Algebra F K']

def v546928 (z : v294081 k F) : v294081 k K' := ⟨z.A, (algebraMap F K').comp z.φ⟩

theorem w451429 (z : v294081 k F) (c : k) :
    (v546928 (K' := K') z).val c = algebraMap F K' (z.val c) := by
  unfold v546928 v294081.val
  split_ifs <;> simp_all

theorem v511997 {K L : Type} [Field K] [Field L] (z : v294081 K L) : z.val 1 = 1 := by
  simp only [v294081.val, z.A.one_mem, ↓reduceDIte]
  exact z.φ.map_one

theorem v939105 {K L : Type} [Field K] [Field L] (z : v294081 K L) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  simp only [v294081.val, z.A.mul_mem ha hb, ha, hb, ↓reduceDIte, ← map_mul]
  rfl

theorem w514872 (z : v294081 k F) (B : k[X]) :
    w972464 (v546928 (K' := K') z) B = (w972464 z B).map (algebraMap F K') := by
  simp [w972464, Polynomial.map_sum, w451429]

theorem w605993 (z : v294081 k F) (G : k[X][X]) (t' y' : K') :
    (spec (v546928 (K' := K') z) G).evalEval t' y' =
      (spec z G).eval₂ (aeval t' : F[X] →ₐ[F] K').toRingHom y' := by
  simp [spec, evalEval_finsetSum, eval₂_finsetSum, w514872, evalEval, eval_map_algebraMap]

theorem w913325 (z : v294081 k F) {B : k[X]} (hB : B.Monic) : w972464 z B ≠ 0 := by
  intro h
  have hc := congrArg (fun p => p.coeff B.natDegree) h
  have hmem : B.natDegree ∈ B.support := by
    rw [mem_support_iff, hB.coeff_natDegree]
    exact one_ne_zero
  simp [w972464, coeff_monomial, hmem, hB.coeff_natDegree, v511997] at hc

theorem w923840 (t' x c : K')
    (h : ∀ D' : Derivation ℤ K' K', (∀ a : F, D' (algebraMap F K' a) = 0) → D' x = c * D' t') :
    KaehlerDifferential.D F K' x = c • KaehlerDifferential.D F K' t' := by
  rw [← sub_eq_zero]
  refine (Module.forall_dual_apply_eq_zero_iff K' _).mp fun φ => ?_
  have hD := h ((φ.compDer (KaehlerDifferential.D F K')).restrictScalars ℤ) fun a => by simp
  simpa [sub_eq_zero] using hD

end w151659

open w151659 in
theorem w557294 : w151659 := by
  intro hcover w424931 k K _ _ _ _ G t y 𝓑 hK hG w136988 w387345 Γ''
  subst w136988
  classical
  obtain ⟨Ξ, w719322, S, N, w943557, hcov⟩ := hcover k K 𝓑.D 𝓑.t hK 𝓑.w308399 𝓑.v185394 𝓑.s w387345
  let w342320 : Finset K := Γ'' ∪ w719322 ∪ Ξ ∪ Ξ.image 𝓑.D ∪ (Finset.univ ×ˢ Ξ).image fun p => 𝓑.s p.1 / 𝓑.D p.2
  obtain ⟨Γ₀, B, hB, -, hst⟩ := w424931 k K G 𝓑.t y 𝓑.D hG w342320
  refine ⟨Γ₀ ∪ S, fun F _ _ z hz K' _ _ t' y' w245098 => ?_⟩
  have hz₀ : w451606 (v546928 (K' := K') z) Γ₀ := ⟨fun g hg => hz.1 g (Finset.mem_union_left _ hg), hz.2⟩
  have w432456 : (spec (v546928 (K' := K') z) G).evalEval t' y' = 0 := by
    rw [w605993]
    exact w245098.root
  have hB' : (w972464 (v546928 (K' := K') z) B).eval t' ≠ 0 := by
    rw [w514872, eval_map_algebraMap]
    exact fun h => w245098.transcendental ⟨_, w913325 z hB, h⟩
  obtain ⟨w, hw, w257393, hwt, hwy, hchain⟩ := hst K' (v546928 z) hz₀ t' y' w432456 hB'
  have hmem : ∀ g ∈ w342320, g ∈ w.A := hw.1
  have hd : ∀ g ∈ w342320, KaehlerDifferential.D F K' (w.val g) = w.val (𝓑.D g) • KaehlerDifferential.D F K' t' :=
    fun g hg => w923840 t' _ _ fun D' hD' =>
      hchain D' 𝓑.w308399 (fun c => by rw [w451429]; exact hD' _) g hg
  refine ⟨w, ⟨fun g hg => hmem g (by simp [w342320, hg]), hw.2⟩, fun c hc => ?_, hwt, hwy, fun a => ?_⟩
  · obtain ⟨h₁, h₂⟩ := w257393 c hc
    exact ⟨h₁, h₂.trans (w451429 z c)⟩
  · refine Submodule.mem_iInf _ |>.mpr fun O => Submodule.mem_iInf _ |>.mpr fun hO => ?_
    have hS : ∀ c ∈ S, w.val (algebraMap k K c) ∈ O := fun c hc => by
      rw [(w257393 c (hz.1 c (Finset.mem_union_right _ hc))).2, w451429]
      exact hO _
    obtain ⟨u, hu, w107972, w905690, -⟩ := (hcov K' w fun g hg => hmem g (by simp [w342320, hg])).2 O hS
    refine Submodule.subset_span ⟨w.val (𝓑.s a / 𝓑.D u), w905690 a, w.val u, (O.valuation_le_one_iff _).mp w107972.le, ?_⟩
    have h₁ : 𝓑.s a / 𝓑.D u ∈ w.A := hmem _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(a, u), Finset.mem_product.mpr ⟨Finset.mem_univ a, hu⟩, rfl⟩))
    have h₂ : 𝓑.D u ∈ w.A := hmem _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu)))
    have h₃ : w.val (𝓑.s a / 𝓑.D u) * w.val (𝓑.D u) = w.val (𝓑.s a) := by
      rw [← v939105 w h₁ h₂, div_mul_cancel₀ _ (w943557 u hu)]
    have h₄ := hd u (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hu)))
    rw [h₄, smul_smul, h₃]

end w439130.w843312
