module
public import P.M13269
public import P.M48273

@[expose] public section

noncomputable section
namespace w439130.V.w121505
open MvPolynomial Matrix
open Fintype (card)

namespace w399214

section Values
variable {K F : Type} [Field K] [Field F] (z : w439130.V.v294081 K F)

theorem w557432 {y : K} (h : y ∈ z.A) : z.val y = z.φ ⟨y, h⟩ := by
  simp [w439130.V.v294081.val, h]

theorem v767216 : z.val 0 = 0 := by
  rw [w557432 z (zero_mem z.A)]
  exact map_zero z.φ

theorem v854966 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [w557432 z (add_mem hx hy), w557432 z hx, w557432 z hy]
  exact map_add z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem v939105 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [w557432 z (mul_mem hx hy), w557432 z hx, w557432 z hy]
  exact map_mul z.φ ⟨x, hx⟩ ⟨y, hy⟩

theorem v082918 {σ : Type} (s : Finset σ) (g : σ → K) (h : ∀ i, g i ∈ z.A) :
    z.val (∑ i ∈ s, g i) = ∑ i ∈ s, z.val (g i) := by
  induction s using Finset.cons_induction with
  | empty => simp [v767216]
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, v854966 z (h i) (sum_mem fun j _ => h j), ih]

theorem w958761 {σ : Type} (Y : σ → K) (hY : ∀ o, Y o ∈ z.A) (P : MvPolynomial σ ℤ) :
    aeval Y P ∈ z.A ∧ z.val (aeval Y P) = aeval (z.val ∘ Y) P := by
  induction P using MvPolynomial.induction_on with
  | C n =>
    have hn : (n : K) ∈ z.A := intCast_mem z.A n
    refine ⟨by simp [hn], ?_⟩
    have : (⟨(n : K), hn⟩ : z.A) = (n : z.A) := Subtype.ext (by simp)
    simp [w557432 z hn, this]
  | add p q hp hq =>
    rw [map_add, map_add, v854966 z hp.1 hq.1, hp.2, hq.2]
    exact ⟨add_mem hp.1 hq.1, rfl⟩
  | mul_X p o hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X, v939105 z hp.1 (hY o), hp.2]
    exact ⟨mul_mem hp.1 (hY o), rfl⟩

end Values

theorem v201910 {K σ : Type} [Field K] [CharZero K] [Fintype σ] [DecidableEq σ] (d : Derivation ℚ K K)
    (Y : σ → K) (P : MvPolynomial σ ℤ) : d (aeval Y P) = ∑ o, aeval Y (pderiv o P) * d (Y o) := by
  induction P using MvPolynomial.induction_on with
  | C n => simp
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p o hp =>
    rw [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, smul_eq_mul, Finset.mul_sum]
    simp only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X, apply_ite (aeval Y),
      map_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
    rw [add_comm]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun x _ => by ring) rfl

theorem w705692 (𝒢 : Germ ℚ) (w354342 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i)
    (d : Derivation ℚ 𝒢.K 𝒢.K) (y : 𝒢.K) : d y = ∑ i, d (𝒢.T i) * 𝒢.D i y := by
  conv_lhs => rw [w354342 d]
  simp

theorem v317138 (𝒢 : Germ ℚ) (w354342 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ i, d (𝒢.T i) • 𝒢.D i)
    (hD : LinearIndependent 𝒢.K 𝒢.D) {μ : Type} [Fintype μ] (w : μ → Derivation ℚ 𝒢.K 𝒢.K)
    (hw : LinearIndependent 𝒢.K w) (hcard : card μ = 𝒢.s) : Submodule.span 𝒢.K (Set.range w) = ⊤ := by
  let w044916 : Module.Basis (Fin 𝒢.s) 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Basis.mk hD fun d _ => by
    rw [w354342 d]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have : Module.Finite 𝒢.K (Derivation ℚ 𝒢.K 𝒢.K) := Module.Finite.of_basis w044916
  exact Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hw, Module.finrank_eq_card_basis w044916, Fintype.card_fin, hcard])

end w399214

open w399214 in
theorem w180992 : w399214 := by
  intro w064394 _ w531083 𝒢 a X L ι κ β _ _ _ _ f v u hR hU hB w573381 w908846
  have w333706 := w064394 ℚ 𝒢 a X L
  have w354342 := w333706.2.2.1
  have w924256 : LinearIndependent 𝒢.K 𝒢.D := (w333706.2.1 hR.2.2.1).1.1
  have hmem : ∀ b l, u b (f l) ∈ 𝒢.z.A := fun b l =>
    (w333706.2.2.2.2.2.1 (f l) (u b) hR (hU.2 l).1 fun i => hB.1.2 (Sum.inr b) i).1
  have hrank : (𝒢.w581994 u f)ᵀ.rank = card β := by
    rw [rank_transpose, rank_eq_finrank_span_row, finrank_span_eq_card w908846]
  obtain ⟨I, hI⟩ := v468098.w232116.w995011.w101943 _ hrank
  have hInj := v468098.w232116.w995011.w296970 _ I hI
  have w557112 : (Matrix.of fun b c => 𝒢.w581994 u f b (I c)).det ≠ 0 := by
    have : (Matrix.of fun b c => 𝒢.w581994 u f b (I c)) = ((𝒢.w581994 u f)ᵀ.submatrix I id)ᵀ := rfl
    rwa [this, det_transpose]
  let w961900 : Matrix β β 𝒢.z.A := Matrix.of fun b c => ⟨u b (f (I c)), hmem b (I c)⟩
  let w167885 : Matrix β β 𝒢.K := Matrix.of fun b c => u b (f (I c))
  have w315479 : w167885.det ≠ 0 := by
    intro h0
    have h1 : 𝒢.z.A.subtype w961900.det = w167885.det := by rw [RingHom.map_det]; rfl
    have h2 : w961900.det = 0 := Subtype.ext (by simpa using h1.trans h0)
    apply w557112
    have h3 : 𝒢.z.φ w961900.det = (Matrix.of fun b c => 𝒢.w581994 u f b (I c)).det := by
      rw [RingHom.map_det]
      congr 1
      ext b c
      simp [w961900, Germ.w581994, w557432 _ (hmem b (I c))]
    rw [← h3, h2, map_zero]
  have hAI : AlgebraicIndependent ℚ (f ∘ I) := by
    refine (w531083 ℚ 𝒢 β (f ∘ I)).1.mpr (Fintype.linearIndependent_iff.mpr fun g hg => ?_)
    have hgi : ∀ i, ∑ c, g c * 𝒢.D i (f (I c)) = 0 := fun i => by
      simpa using congrFun hg i
    have hMg : w167885 *ᵥ g = 0 := by
      funext b
      calc (w167885 *ᵥ g) b = ∑ c, (∑ i, u b (𝒢.T i) * 𝒢.D i (f (I c))) * g c :=
            Finset.sum_congr rfl fun c _ => by rw [← w705692 𝒢 w354342 (u b) (f (I c))]; rfl
        _ = ∑ i, u b (𝒢.T i) * ∑ c, g c * 𝒢.D i (f (I c)) := by
            simp only [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => by ring
        _ = 0 := by simp [hgi]
    exact congrFun (eq_zero_of_mulVec_eq_zero w315479 hMg)
  have w225853 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ c, d (f (I c)) = 0) → ∀ l, d (f l) = 0 := by
    intro d hd l
    have htop := v317138 𝒢 w354342 w924256 (Sum.elim v u) hB.1.1 (by rw [Fintype.card_sum, hB.2])
    obtain ⟨w, hw⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).mp (htop ▸ Submodule.mem_top : d ∈ _)
    rw [Fintype.sum_sum_type] at hw
    have happ : ∀ y, (∀ k, v k y = 0) → d y = ∑ b, w (Sum.inr b) * u b y := fun y hy => by
      rw [← hw]
      simp [hy]
    have hw0 : (fun b => w (Sum.inr b)) = 0 := eq_zero_of_vecMul_eq_zero w315479 (by
      funext c
      rw [Pi.zero_apply, ← hd c, happ _ fun k => w573381 k (I c)]
      rfl)
    rw [happ _ fun k => w573381 k l]
    simp [congrFun hw0]
  choose P hP using fun l => (w531083 ℚ 𝒢 β (f ∘ I)).2 a X L (f l) hR hAI (fun c => (hU.2 (I c)).1) (hU.2 l).1
    fun d hd => w225853 d hd l
  refine ⟨I, P, hInj, w557112, hAI, fun l => ?_⟩
  obtain ⟨Y, w850221⟩ : ∃ Y : Option β → 𝒢.K, Y = fun o => o.elim (f l) (f ∘ I) := ⟨_, rfl⟩
  have w515559 : Y none = f l := by rw [w850221]; rfl
  have w502759 : ∀ c, Y (some c) = f (I c) := fun c => by rw [w850221]; rfl
  have hY : ∀ o, Y o ∈ 𝒢.z.A := fun o => by
    cases o with
    | none => rw [w515559]; exact (hU.2 l).1.1
    | some c => rw [w502759]; exact (hU.2 (I c)).1.1
  have w082042 : (fun o : Option β => o.elim ((𝒢.z.val ∘ f) l) ((𝒢.z.val ∘ f) ∘ I)) = 𝒢.z.val ∘ Y := by
    rw [w850221]
    funext o
    cases o <;> rfl
  obtain ⟨hS, h0, hd⟩ := hP l
  rw [← w850221] at h0
  rw [w082042]
  refine ⟨hS, ?_, by rw [w850221]; exact hd, fun b => ?_⟩
  · rw [← (w958761 𝒢.z Y hY (P l)).2, h0, v767216]
  · have hc := v201910 (u b) Y (P l)
    rw [h0, map_zero, Fintype.sum_option, w515559] at hc
    simp only [w502759] at hc
    have hm : ∀ o, aeval Y (pderiv o (P l)) ∈ 𝒢.z.A := fun o => (w958761 𝒢.z Y hY _).1
    have hv' := congrArg 𝒢.z.val hc
    rw [v767216, v854966 _ (mul_mem (hm _) (hmem b l)) (sum_mem fun c _ => mul_mem (hm _) (hmem b (I c))),
      v939105 _ (hm _) (hmem b l), v082918 _ _ _ fun c => mul_mem (hm _) (hmem b (I c))] at hv'
    simp only [v939105 _ (hm _) (hmem _ _), (w958761 𝒢.z Y hY _).2] at hv'
    exact hv'.symm

end w439130.V.w121505
