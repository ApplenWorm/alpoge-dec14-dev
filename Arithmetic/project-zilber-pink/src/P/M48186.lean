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

namespace w610975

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

variable (h : v166225 L) {κ : Type} [Fintype κ] [DecidableEq κ]

theorem w979523 (S S' : h.W.M.Sub κ) (hS : h.W.v968609 S) (hS' : h.W.v968609 S') (s : Finset (v921748 L)) :
    ∑ p ∈ s, h.w866283 p * ((h.w683382 p).w640768 S S').toReal ≤
      (∑' ℓ : Nat.Primes, Real.log ℓ * h.A.w640768 ℓ (h.e κ S) (h.e κ S')) / Fintype.card h.D := by
  classical
  have hd : (0 : ℝ) ≤ Fintype.card h.D := Nat.cast_nonneg _
  have hX : h.A.v968609 (v746865.w550236 (h.e κ S) (h.e κ S')) := v746865.w999643 (h.w918207 S hS) (h.w918207 S' hS')
  have hfin : h.A.w752167 (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
      (v746865.w550236 (h.e κ S) (h.e κ S')) ≠ ∞ := h.deg.summable _ _ hX
  have hA : ∀ ℓ : Nat.Primes, h.A.w546686 ℓ (v675756 h.ω (tov129527 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)))
      (h.e (κ ⊕ κ) (S.w530411 S')) =
        h.A.w546686 ℓ (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1) (v746865.w550236 (h.e κ S) (h.e κ S')) := by
    intro ℓ
    rw [w207173, w618653]
    exact v746865.w018713 ℓ (Equiv.sumProdDistrib κ κ h.D).symm (Equiv.refl _) _ _
  have hsup : ∀ ℓ : Nat.Primes, h.A.w640768 ℓ (h.e κ S) (h.e κ S') =
      (h.A.w546686 ℓ (Matrix.fromCols (1 : Matrix (κ × h.D) (κ × h.D) ℤ) 1)
        (v746865.w550236 (h.e κ S) (h.e κ S'))).toReal := by
    intro ℓ
    rw [v746865.w241798, v746865.w868590]
  have w423081 : ∀ P : Nat.Primes, ∑ p ∈ s with p.1.P = P, ((h.w683382 p).w640768 S S').toReal ≤
      h.A.w640768 P (h.e κ S) (h.e κ S') := by
    intro P
    have hle := h.w981906 P (s.filter fun p => p.1.P = P) (fun p hp => (Finset.mem_filter.1 hp).2)
      (tov129527 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1)) (S.w530411 S')
    rw [hA] at hle
    have w713276 := v746865.w892656 P hfin
    simp only [w302537]
    rw [hsup, ← ENNReal.toReal_sum]
    · exact ENNReal.toReal_mono w713276 hle
    · intro p hp
      exact ne_top_of_le_ne_top (ne_top_of_le_ne_top w713276 hle)
        (Finset.single_le_sum (f := fun p => (h.w683382 p).v918804 (tov129527 (Matrix.fromCols (1 : Matrix κ κ ℤ) 1))
          (S.w530411 S')) (fun _ _ => zero_le) hp)
  have hnn : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * h.A.w640768 ℓ (h.e κ S) (h.e κ S') := fun ℓ =>
    mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)) ENNReal.toReal_nonneg
  have hsum : Summable fun ℓ : Nat.Primes => Real.log ℓ * h.A.w640768 ℓ (h.e κ S) (h.e κ S') := by
    simpa only [v746865.w241798] using v746865.w337974 hfin
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : v921748 L => p.1.P) (t := s.image fun p => p.1.P)
    (fun p hp => Finset.mem_image_of_mem _ hp)]
  calc _ = ∑ P ∈ s.image (fun p : v921748 L => p.1.P),
        Real.log P / Fintype.card h.D * ∑ p ∈ s with p.1.P = P, ((h.w683382 p).w640768 S S').toReal := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Ext.w866283, show Real.log ((p.1.P : ℕ) : ℝ) = Real.log ((P : ℕ) : ℝ) by rw [(Finset.mem_filter.1 hp).2]]
    _ ≤ ∑ P ∈ s.image (fun p : v921748 L => p.1.P),
        Real.log P / Fintype.card h.D * h.A.w640768 P (h.e κ S) (h.e κ S') :=
        Finset.sum_le_sum fun P _ => mul_le_mul_of_nonneg_left (w423081 P)
          (div_nonneg (Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)) hd)
    _ = (∑ P ∈ s.image (fun p : v921748 L => p.1.P), Real.log P * h.A.w640768 P (h.e κ S) (h.e κ S')) /
        Fintype.card h.D := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun P _ => by ring
    _ ≤ _ := div_le_div_of_nonneg_right (hsum.sum_le_tsum _ fun ℓ _ => hnn ℓ) hd

end w610975
end w883580.Field
