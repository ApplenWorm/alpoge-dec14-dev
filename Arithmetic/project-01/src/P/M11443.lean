import P.M06462
import P.M97962
import P.M97660
import P.M79121
import P.M74934
import P.M12958
import P.M18569
import P.M29018
import P.M13168
import P.M94952
import P.M39338
import P.M53693
import P.M10951
import P.M19504
import P.M16361

open w217432 v790910 w239205.T w242173.K w123946 w892023 Matrix Filter Topology CategoryTheory AlgebraicGeometry
noncomputable section
namespace w357067.w664428

variable {K F M M' : w870640} {A : w589644 K} {B : w589644 F} {e : w340002 →+* ℂ} {ε : ℚ → w340002} {g g' : ℕ}
  {Ω : Matrix (Fin g) (Fin g) ℂ} {Ω' : Matrix (Fin g') (Fin g') ℂ} {j : V (Fin g) →+ w632472 A e}
  {j' : V (Fin g') →+ w632472 B e} {X : Ab M e ε (Fin g)} {Y : Ab M' e ε (Fin g')}
  {π : w811617 (Fin g) →+ v790910.w207321 A} {π' : w811617 (Fin g') →+ v790910.w207321 B}

theorem w269095.v957874 (h : w269095 A X π) (h' : w269095 B Y π') {φ : v790910.w207321 A →+ v790910.w207321 B} (k : w921563 φ) :
    ∃ ψ : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g'), w270328 X.Ω Y.Ω ψ ∧ ∀ a, φ (π a) = π' (ψ a) := by
  obtain ⟨j, ⟨rfl, sg, -, U, t, u, N, hu, -, hj⟩, hπ⟩ := h.w464246
  obtain ⟨j', ⟨rfl, w432980, ⟨k', -⟩, U', t', u', N', hu', w314287, hj'⟩, hπ'⟩ := h'.w464246
  obtain ⟨-, m, m0, hm⟩ := h.ker
  obtain ⟨J, w513829⟩ := w409063.w783021 k ⟨U, t, fun σ => w053720 _ _ _ _ _ σ _ hu⟩
    ⟨U', t', fun σ => w053720 _ _ _ _ _ σ _ hu'⟩
  replace w513829 := w513829 e _ _ rfl rfl u u' hu hu'
  obtain ⟨P, hP⟩ := w432980.w867373
  let T := N'⁻¹ * J.map e * N
  have key : ∀ a, j' (P.symm (T *ᵥ w443008 X.Ω (v382633 a))) = w300491.map B e rfl (φ (π a)) := fun a => by
    rw [hj', ← hP, P.apply_symm_apply, mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv _ (Ne.isUnit w314287), Matrix.one_mul, ← mulVec_mulVec, ← w513829, ← hj, ← hπ]
    exact w588463.v249376 k rfl rfl _
  choose f hf using fun a => show ∃ b, v382633 b = P.symm (T *ᵥ w443008 X.Ω (v382633 a)) by
    obtain ⟨n, n0, hn⟩ := w663529.w876982 a
    refine w084821 (mul_ne_zero m0 n0) (k' ?_)
    rw [AddMonoidHom.mem_ker, map_nsmul, key, ← map_nsmul, ← map_nsmul, ← map_nsmul, mul_smul,
      hm _ hn, map_zero, map_zero]
  refine ⟨(AddMonoidHom.mk' f fun a b => w663529.w055114 ?_).toRatLinearMap, ⟨T, fun a => ?_⟩,
    fun a => w350878 B e rfl ?_⟩
  · obtain ⟨P₀, hP₀⟩ := sg.w867373
    simp only [w715514, hf, ← hP₀, map_add, mulVec_add]
  · change w443008 _ (v382633 (f a)) = _
    rw [hf, ← hP, P.apply_symm_apply]
  · change _ = w300491.map B e rfl (π' (f a))
    rw [hπ', hf, key]

theorem w046219 {φ : v790910.w207321 A →+ v790910.w207321 B} (k : w921563 φ)
    (z : ∀ P, IsOfFinAddOrder P → φ P = 0) : φ = 0 := by
  have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
  let e : w340002 →+* ℂ := (IsAlgClosed.lift : w340002 →ₐ[ℚ] ℂ).toRingHom
  obtain ⟨a⟩ := w674088 K A
  obtain ⟨b⟩ := w674088 F B
  obtain ⟨u, hu⟩ := a.exp (e.comp (algebraMap K w340002))
  obtain ⟨v, w573381⟩ := b.exp (e.comp (algebraMap F w340002))
  obtain ⟨J, w513829⟩ := w409063.w783021 k a b
  replace w513829 := w513829 e _ _ rfl rfl u v hu w573381
  have d := (w413205 _ _ _ _ _ _ w573381).1
  have l := w409063.w325211 (w413205 _ _ _ _ _ _ hu).2 (u' := v)
    (inf_principal_eq_bot.1 (discreteTopology_subtype_iff.1 d 0 v.ker.zero_mem))
    (L := (J.map e).mulVecLin) fun x q => by
      obtain ⟨m, m₀, q⟩ := q.exists_nsmul_eq_zero
      obtain ⟨P, hP⟩ := w996960 (w491231 w123946.v490912) rfl m₀.ne' q
      rw [mulVecLin_apply, ← w513829, ← hP, w588463.v249376, z P, map_zero]
      refine isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨m, m₀, w350878 A e rfl ?_⟩
      rw [map_nsmul, hP, q, map_zero]
  refine AddMonoidHom.ext fun P => w350878 B e rfl ?_
  obtain ⟨x, hx⟩ := hu.surj (w300491.map A e rfl P)
  rw [← w588463.v249376 k rfl rfl, ← hx, w513829, ← mulVecLin_apply, l]
  simp

end w357067.w664428

end
