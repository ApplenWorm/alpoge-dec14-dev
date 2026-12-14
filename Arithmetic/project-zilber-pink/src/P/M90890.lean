module
public import P.M73159
public import P.M02695
public import P.M88228
public import P.M50779
public import P.M78089

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

namespace w685703

theorem w958139 {R : Type} [CommRing R] {M : v747052.{0} R} {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : M.Sub ι) : (A.w530411 B).map (Matrix.fromCols (1 : Matrix ι ι R) 1) = A ⊔ B := by
  rw [w145762.w416296, v747052.Sub.v732127, v747052.Sub.v708928, v747052.Sub.v708928, Matrix.fromCols_mul_fromRows,
    Matrix.fromCols_mul_fromRows]
  simp

theorem w021551 {𝔽 O : Type} [Field 𝔽] [CommRing O] [Algebra O 𝔽] {κ : Type} [DecidableEq κ] :
    (toF (tov129527 (O := O) (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) : Matrix κ (κ ⊕ κ) 𝔽) =
      Matrix.fromCols (1 : Matrix κ κ 𝔽) 1 := by
  ext i j
  rcases j with j | j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem w302537 {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : w322504.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓) {κ : Type} [Fintype κ]
    [DecidableEq κ] (S S' : M.Sub κ) :
    B.w640768 S S' = B.v918804 (tov129527 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.w530411 S') := by
  unfold v640539.w640768 v640539.v918804 v640539.v847465
  rw [w021551, w958139, B.w789482, B.iso_map, OrderIso.apply_symm_apply,
    w958139]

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

theorem w618653 {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
    (ω : Module.Basis D ℤ (𝓞 L)) {κ : Type} [Fintype κ] [DecidableEq κ] :
    v675756 ω (tov129527 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1) : Matrix κ (κ ⊕ κ) (𝓞 L)) =
      (Matrix.fromCols (1 : Matrix (κ × D) (κ × D) ℤ) 1).submatrix id (Equiv.sumProdDistrib κ κ D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j <;> rcases eq_or_ne j k with rfl | hk <;> rcases eq_or_ne c a with rfl | hc <;>
    first
          | simp [v675756, Matrix.one_apply, Finsupp.single_apply, hk, hc, Ne.symm hk, Ne.symm hc]
          | simp [v675756, Matrix.one_apply, Finsupp.single_apply, hk, Ne.symm hk]
          | simp [v675756, Matrix.one_apply, Finsupp.single_apply, hc, Ne.symm hc]
          | simp [v675756, Matrix.one_apply, Finsupp.single_apply]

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

theorem w246110 {O K : Type} [CommRing O] [CommRing K] (ι : O →+* K) {κ : Type} [DecidableEq κ] :
    ((tov129527 (O := O) (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)).map ι : Matrix κ (κ ⊕ κ) K) =
      Matrix.fromCols (1 : Matrix κ κ K) 1 := by
  ext i j
  rcases j with j | j <;> by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

theorem w653412 (h : v166225 L) {κ : Type} [Fintype κ] [DecidableEq κ] (S S' : h.W.M.Sub κ)
    (hS : h.W.v968609 S) (hS' : h.W.v968609 S') (p : v921748 L) : (h.w683382 p).w640768 S S' ≠ ∞ := by
  classical
  have hX : h.A.v968609 (v746865.w550236 (h.e κ S) (h.e κ S')) := v746865.w999643 (h.w918207 S hS) (h.w918207 S' hS')
  have hfin : h.A.w752167 (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
      (v746865.w550236 (h.e κ S) (h.e κ S')) ≠ ∞ := h.deg.summable _ _ hX
  have hA : h.A.w546686 p.1.P (v675756 h.ω (tov129527 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)))
      (h.e (κ ⊕ κ) (S.w530411 S')) =
        h.A.w546686 p.1.P (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
          (v746865.w550236 (h.e κ S) (h.e κ S')) := by
    rw [w207173, w618653]
    exact v746865.w018713 p.1.P (Equiv.sumProdDistrib κ κ h.D).symm (Equiv.refl _) _ _
  have hle := h.w981906 p.1.P {p} (fun q hq => by rw [Finset.mem_singleton.1 hq])
    (tov129527 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.w530411 S')
  rw [Finset.sum_singleton, hA] at hle
  rw [w302537]
  exact ne_top_of_le_ne_top (v746865.w892656 p.1.P hfin) hle

end w685703
end w883580.Field
