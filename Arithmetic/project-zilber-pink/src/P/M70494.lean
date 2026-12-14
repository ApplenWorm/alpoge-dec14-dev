module
public import P.M73159
public import P.M02695
public import P.M88228
public import P.M50779
public import P.M78089
public import P.M66684

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

namespace w320649


theorem w464003 {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β) :
    w223589 ℚ f * w223589 ℚ f.symm = 1 := by
  ext k k'
  simp only [Matrix.mul_apply, w223589, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single (f.symm k')]
  · simp [eq_comm]
  · intro i _ hi
    have : f.symm k' ≠ i := fun e => hi e.symm
    simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
  · simp

section w799124
variable {L : Type} [Field L] [Algebra ℚ L] {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℚ L)
  {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem w461983 : v675756 b (w996693 L (Sum.inl : κ → κ ⊕ κ')) =
    w996693 ℚ (Sum.inl : κ × D → κ × D ⊕ κ' × D) * w223589 ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inl (k, a))]
  · rcases j with j | j
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [v675756, w996693, w223589, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [v675756, w996693, w223589, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [v675756, w996693, w223589, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [v675756, w996693, w223589, Finsupp.single_apply]
    · simp [v675756, w996693, w223589]
  · intro x _ hx
    simp [w996693, hx]
  · simp

theorem w106901 : v675756 b (w996693 L (Sum.inr : κ' → κ ⊕ κ')) =
    w996693 ℚ (Sum.inr : κ' × D → κ × D ⊕ κ' × D) * w223589 ℚ (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, a))]
  · rcases j with j | j
    · simp [v675756, w996693, w223589]
    · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
        first
          | simp [v675756, w996693, w223589, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [v675756, w996693, w223589, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [v675756, w996693, w223589, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [v675756, w996693, w223589, Finsupp.single_apply]
  · intro x _ hx
    simp [w996693, hx]
  · simp

end w799124

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w207173 (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S : h.W.M.Sub κ) (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') (S.w530411 S') =
      v746865.v639631 (Equiv.sumProdDistrib κ κ' h.D).symm (v746865.w550236 (h.e κ S) (h.e κ' S')) := by
  dsimp only [v746865.v639631, v746865.w550236]
  rw [v747052.Sub.w922803 (s := w223589 ℚ (Equiv.sumProdDistrib κ κ' h.D))
      (by simpa using w464003 (Equiv.sumProdDistrib κ κ' h.D).symm)
      (w464003 (Equiv.sumProdDistrib κ κ' h.D)),
    v747052.Sub.w747032, v747052.Sub.w747032, map_inf, h.w578560, h.w578560, v747052.Sub.v584414, v747052.Sub.v915491,
    v747052.Sub.v915491, w461983, w106901]


theorem w208731 {D : Type} [Fintype D] [DecidableEq D] (ω : Module.Basis D ℤ (𝓞 L)) {ι κ : Type} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (t : Matrix κ ι (𝓞 L)) :
    v675756 ω (w982506.v388986 t) =
      (w982506.v388986 (v675756 ω t)).submatrix id (Equiv.sumProdDistrib ι κ D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j
  · simp [v675756, w982506.v388986]
  · rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
      first
        | simp [v675756, w982506.v388986, Matrix.one_apply, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
        | simp [v675756, w982506.v388986, Matrix.one_apply, Finsupp.single_apply, hk, Ne.symm hk]
        | simp [v675756, w982506.v388986, Matrix.one_apply, Finsupp.single_apply, hc, Ne.symm hc]
        | simp [v675756, w982506.v388986, Matrix.one_apply, Finsupp.single_apply]

theorem w220088 (h : Ext L) {κ κ' : Type} [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']
    (S' : h.W.M.Sub κ') :
    h.e (κ ⊕ κ') ((⊤ : h.W.M.Sub κ).w530411 S') =
      v746865.v639631 (Equiv.sumProdDistrib κ κ' h.D).symm (v746865.w550236 ⊤ (h.e κ' S')) := by
  rw [w207173, map_top]

end w320649

end w883580.Field
