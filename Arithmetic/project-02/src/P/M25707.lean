import P.M70914
import P.M13587

namespace w439130.w902588.v878938

open Module TensorProduct
open scoped NNReal Classical

private theorem w347257 (cl : w325526) (hD : w229904) {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]
    (Y : Frame k F) (R : w877358 k F) {t : F} (ht : Y.D t = 1) (h : R.v121985 t ≠ 0) : Y.K R = R.v121985 t - 1 := by
  have hz := R.w768506 cl.w477299
  obtain ⟨h0, hK⟩ := Y.w992032 cl.w041664 cl.w348956 cl.w302471 cl.w381394 R hz
  have := (((hD k F Y R _ hz).1 0 _ (w004236 ((Y.D R.v901826)⁻¹ • Y.D))).2.2 (by simp [h0])
    (by simp [h0, R.v976526 cl.w633397]) t h).2
  rw [hK, ← R.w926864 cl.w633397 h0, ← this]
  simp [ht]

private theorem v243971 (cl : w325526) {k F E : Type} [Field k] [Field F] [Algebra k F] [w030724 k F] [Field E]
    [Algebra k E] [w030724 k E] {x : F} (hx : ∀ c, x ≠ algebraMap k F c) (i : F →ₐ[k] E) (w : w877358 k E) :
    ∃ y : w877358 k F, (∀ f, w.v494659 0 (i f) ↔ y.v494659 0 f) ∧ ∀ f, y.v494659 1 f → w.v494659 1 (i f) := by
  have w713276 : w.R.comap i.toRingHom ≠ ⊤ := fun h => by
    have all : ∀ f, w.v494659 0 (i f) := fun f =>
      (cl.w130204 k E w _).1 (ValuationSubring.mem_comap.1 (h ▸ ValuationSubring.mem_top f))
    have h0 : i (x - algebraMap k F (w.val (i x))) ≠ 0 := (map_ne_zero i).2 (sub_ne_zero.2 (hx _))
    have h1 := w.w424189 cl (all x)
    have h2 := all (x - algebraMap k F (w.val (i x)))⁻¹
    rw [← i.commutes, ← map_sub, w.w428718 h0] at h1
    rw [map_inv₀, w.w428718 (inv_ne_zero h0), w.w926864 cl.w633397 h0] at h2
    omega
  let y : w877358 k F := ⟨_, fun c => ValuationSubring.mem_comap.2 (by simpa using w.w329091 c), w713276⟩
  have up : ∀ f, w.v494659 0 (i f) ↔ y.v494659 0 f := fun f => by
    rw [← cl.w130204, ← cl.w130204]
    rfl
  refine ⟨y, up, fun f hf => ?_⟩
  by_cases h0 : f = 0
  · exact Or.inl (by simp [h0])
  have h1 : i f ≠ 0 := by simpa using h0
  have := (up f⁻¹).not
  rw [map_inv₀, w.w428718 (inv_ne_zero h1), y.w428718 (inv_ne_zero h0), w.w926864 cl.w633397 h1,
    y.w926864 cl.w633397 h0] at this
  rw [y.w428718 h0] at hf
  exact Or.inr (by omega)

theorem w919559 : w054957 := by
  intro cl hD k F _ _ _ _ X E _ _ _ i θ w713276
  have hx : ∀ c, X.x ≠ algebraMap k F c := fun c h => by
    have := X.hD
    rw [h] at this
    simp at this
  have hx' : ∀ c, θ X.x ≠ algebraMap k E c := fun c h => hx c (θ.injective (h.trans (θ.commutes c).symm))
  obtain ⟨f, hf⟩ := DFunLike.ne_iff.1 w713276
  have w029106 : i f ≠ 0 := by
    rw [map_ne_zero]
    rintro rfl
    simp at hf
  obtain ⟨D, hD1⟩ := cl.w348956 k E _ hx'
  let Y : Frame k E := ⟨θ X.x, D, hD1⟩
  have := cl.w807625 k E
  obtain ⟨w, hw⟩ := ((Y.K.support.finite_toSet.union (cl.w907986 k E _ (by simpa using hx' 0 : θ X.x ≠ 0))).union
    ((cl.w907986 k E _ w029106).union (cl.w907986 k E _ (sub_ne_zero.2 hf)))).exists_notMem
  simp only [Set.mem_union, Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_setOf_eq, not_or, not_not] at hw
  obtain ⟨⟨w247127, w187560⟩, w850106, w392929⟩ := hw
  obtain ⟨y, w253539, w223984⟩ := v243971 cl hx i w
  obtain ⟨y', w346272, w481983⟩ := v243971 cl hx θ w
  refine ⟨y, fun d a a' ⟨hl, hp, hreg⟩ hi hθ => ?_⟩
  have w315725 : y' ≠ y := by
    rintro rfl
    have h := y'.w424189 cl ((w253539 f).1 (Or.inr w850106.ge))
    have := w.w305260 cl.w633397 cl.w252861 (w223984 _ h) (w481983 _ h)
    simp only [map_sub, AlgHom.commutes, sub_sub_sub_cancel_right, w.w428718 (sub_ne_zero.2 hf)] at this
    omega
  have hl' : w076961 d a' := fun c => by rw [← i.commutes, hi, hl c, i.commutes]
  have h1 := (w.w428718 (sub_ne_zero.2 (hx' _))).1 (w.w424189 cl (Or.inr w187560.ge))
  have h2 := w347257 cl hD Y w (t := θ X.x - algebraMap k E (w.val (θ X.x))) (by simp [Y, hD1]) (by omega)
  have h3 : y'.v494659 0 (a X.x) := ((hD k F X y' _ (y'.w768506 cl.w477299)).1 d a hl).2.1 (hreg y' w315725) _
    ((w346272 _).1 (Or.inr w187560.ge))
  have h4 := ((hD k E Y w (θ X.x - algebraMap k E (w.val (θ X.x))) (by omega)).1 d a' hl').2.1 (by
    rw [map_sub, hθ, hl']
    exact w.w305260 cl.w633397 cl.w252861 ((w346272 _).2 h3) (w.w133803 cl.w041664 _)) (i y.v901826)
    ((w253539 _).2 (Or.inr (by rw [y.w768506 cl.w477299]; norm_num)))
  rw [hi, w253539] at h4
  rcases h4 with h | h
  · rw [h, y.v511322] at hp
    omega
  · omega

end w439130.w902588.v878938
