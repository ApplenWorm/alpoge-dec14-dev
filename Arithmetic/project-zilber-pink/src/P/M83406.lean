module
public import P.M08997
public import P.M02695
public import P.M66684
public import P.M44989
public import P.M50779
public import P.M78089
public import P.M68111
public import P.M72056
public import P.M48186

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace w883580.Field
open w357961

section Cut
variable {R O : Type} [CommRing R] [CommRing O] [Module R O] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D R O) (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem w077691 : v675756 b ((w179921 κ κ').map (Int.castRingHom O)) =
    ((w179921 (κ × D) (κ' × D)).map (Int.castRingHom R)).submatrix id (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j
  · by_cases hk : j = k <;> by_cases hc : c = a <;> simp [v675756, w179921, hk, hc, Finsupp.single_apply]
  · simp [v675756, w179921]

theorem w633514 : v675756 b ((w179921 κ κ').map (Int.castRingHom O)) =
    (w179921 (κ × D) (κ' × D)).map (Int.castRingHom R) * w223589 R (Equiv.sumProdDistrib κ κ' D) := by
  rw [w077691]
  ext x y
  simp [Matrix.mul_apply, w223589]

theorem w143047 : v675756 b ((w788089 κ κ').map (Int.castRingHom O)) =
    w223589 R (Equiv.sumProdDistrib κ κ' D).symm * (w788089 (κ × D) (κ' × D)).map (Int.castRingHom R) := by
  ext ⟨j, a⟩ ⟨k, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, c))]
  · rcases j with j | j
    · simp [v675756, w788089, w223589]
    · by_cases hk : j = k <;> by_cases hc : c = a <;>
        simp [v675756, w788089, w223589, hk, hc, Finsupp.single_apply, @eq_comm _ k]
  · intro m _ hm
    simp [w788089, hm]
  · simp

end Cut

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem w962403 : (0 : ℝ) < Fintype.card h.D := by
  haveI : Nonempty h.D := h.b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem w553850 (n : ℕ) :
    w894435 (n * Fintype.card h.D) = Fintype.card h.D * (w894435 n + n * Real.log (Fintype.card h.D)) := by
  have hd := h.w962403
  unfold w894435
  push_cast
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show (2 : ℝ) * (n * Fintype.card h.D) = (2 * n) * Fintype.card h.D by ring,
      Real.log_mul (by positivity) hd.ne']
    ring

theorem w176718 {m n : Type} (t : Matrix m n (𝓞 L)) : v675756 h.b (toF t) = w837720 ℚ (v675756 h.ω t) :=
  w671212 h.ω h.b h.b_eq t

theorem w243672 (U : h.A.M.Sub κ) (hU : h.A.v968609 U) : h.w445346 (h.ext κ U) = h.deg.deg U := by
  have hd := h.w962403
  unfold w445346
  rw [h.w196184, h.deg.w195057 (fun _ => hU), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem w415814 : h.w445346 (⊤ : h.W.M.Sub κ) = 0 := by
  unfold w445346
  rw [map_top, h.deg.w379882, zero_div]

theorem w896942 : h.w445346 (⊥ : h.W.M.Sub κ) = 0 := by
  unfold w445346
  rw [map_bot, h.deg.w978364, zero_div]

theorem w488049 (U : κ → h.W.M.Sub Unit) (hU : ∀ j, h.W.v968609 (U j)) :
    h.w445346 (w904492.w264436 U) = ∑ j, h.w445346 (U j) :=
  w222217.w488049 h U hU

theorem w759444 (S : h.W.M.Sub (κ ⊕ κ')) (hS : h.W.v968609 S) :
    h.w445346 S + h.A.v918804 (v675756 h.ω (tov129527 (w179921 κ κ'))) (h.e (κ ⊕ κ') S) / Fintype.card h.D -
        Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.w445346 (S.v663963 ((w788089 κ κ').map (Int.castRingHom L))) +
        h.w445346 (S.map ((w179921 κ κ').map (Int.castRingHom L))) := by
  have hd := h.w962403
  have hw := h.w918207 S hS
  have hpq : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β),
      w223589 ℚ f * w223589 ℚ f.symm = 1 := by
    intro α β _ _ _ _ f
    ext k k'
    simp only [Matrix.mul_apply, w223589, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (f.symm k')]
    · simp [eq_comm]
    · intro i _ hi
      have : f.symm k' ≠ i := fun e => hi e.symm
      simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
    · simp
  set σ := Equiv.sumProdDistrib κ κ' h.D
  set T : h.A.M.Sub (κ × h.D ⊕ κ' × h.D) := v746865.v639631 σ (h.e (κ ⊕ κ') S) with w954161
  have hT : h.A.v968609 T := v746865.w807091 _ hw
  have key := h.deg.cut T hT
  have e1 : h.deg.deg T = h.deg.deg (h.e (κ ⊕ κ') S) := h.deg.reindex σ _ hw
  have w236722 : T = (h.e (κ ⊕ κ') S).v663963 (w223589 ℚ σ.symm) :=
    v747052.Sub.w922803 (hpq σ) (by simpa using hpq σ.symm) _
  have e2 : h.A.v918804 (w179921 (κ × h.D) (κ' × h.D)) T = h.A.v918804 (v675756 h.ω (tov129527 (w179921 κ κ'))) (h.e (κ ⊕ κ') S) := by
    rw [w077691 h.ω κ κ', ← w773256.w166677 σ (Equiv.refl _)]
    congr 1
    ext x y
    simp [Matrix.submatrix_apply, σ]
  have w694113 : h.e κ' (S.v663963 ((w788089 κ κ').map (Int.castRingHom L))) = v746865.flat T := by
    rw [h.w578560, w143047 h.b κ κ', w236722]
    show _ = v747052.Sub.v663963 (w837720 ℚ (w788089 (κ × h.D) (κ' × h.D))) (v747052.Sub.v663963 (w223589 ℚ σ.symm) _)
    rw [v747052.Sub.v915491]
    rfl
  have w033666 : h.e κ (S.map ((w179921 κ κ').map (Int.castRingHom L))) = v746865.w771921 T := by
    rw [h.e_map, w633514 h.b κ κ', w954161]
    show _ = v747052.Sub.map (w837720 ℚ (w179921 (κ × h.D) (κ' × h.D))) (v747052.Sub.map (w223589 ℚ σ) _)
    rw [v747052.Sub.v708928]
    rfl
  rw [e1, e2] at key
  simp only [Fintype.card_sum, Fintype.card_prod] at key ⊢
  unfold w445346
  rw [w694113, w033666]
  rw [show ((Fintype.card κ + Fintype.card κ' : ℕ) : ℝ) * Real.log 2 =
    ((Fintype.card κ * Fintype.card h.D + Fintype.card κ' * Fintype.card h.D : ℕ) : ℝ) * Real.log 2 /
      Fintype.card h.D by push_cast; field_simp]
  rw [← add_div, ← sub_div, ← add_div, div_le_div_iff_of_pos_right hd]
  exact key

theorem w101234 (S : h.W.M.Sub κ) (hS : h.W.v968609 S) (t : Matrix κ' κ (𝓞 L)) {N : ℝ} (hN : 0 < N)
    (ht : w027489 (v675756 h.b (toF t)) N) :
    h.w445346 S - h.w445346 (S ⊓ (⊥ : h.W.M.Sub κ').v663963 (toF t)) - h.w445346 (S.map (toF t)) +
        h.A.v918804 (v675756 h.ω t) (h.e κ S) / Fintype.card h.D ≤
      w322504.w553964 (S.map (toF t)) * Real.log N + 2 * w894435 (Fintype.card κ + Fintype.card κ') +
        2 * (Fintype.card κ + Fintype.card κ') * Real.log (Fintype.card h.D) := by
  have hd := h.w962403
  have hw := h.w918207 S hS
  have e1 : h.e κ (S ⊓ (⊥ : h.W.M.Sub κ').v663963 (toF t)) =
      h.e κ S ⊓ v747052.Sub.v663963 (w837720 ℚ (v675756 h.ω t)) ⊥ := by
    rw [map_inf, h.w578560, map_bot, h.w176718]
  have e2 : h.e κ' (S.map (toF t)) = v747052.Sub.map (w837720 ℚ (v675756 h.ω t)) (h.e κ S) := by
    rw [h.e_map, h.w176718]
  have key := h.deg.w843038 hw hN ht
  rw [h.w176718 t, h.deg.w830389 hw] at key
  unfold v622112.w907786 at key
  simp only [v746865.w373349, v746865.v569334] at key
  rw [← e1, ← e2, h.w878645, Fintype.card_prod, Fintype.card_prod, ← add_mul, h.w553850] at key
  unfold w445346
  rw [div_sub_div_same, div_sub_div_same, ← add_div, div_le_iff₀ hd]
  refine key.trans (le_of_eq (by push_cast; ring))

theorem w341288 (S S' : h.W.M.Sub κ) (hS : h.W.v968609 S) (hS' : h.W.v968609 S') :
    h.w445346 S + h.w445346 S' +
        (∑' ℓ : Nat.Primes, Real.log ℓ * h.A.w640768 ℓ (h.e κ S) (h.e κ S')) / Fintype.card h.D -
        4 * Fintype.card κ ≤
      h.w445346 (S ⊔ S') + h.w445346 (S ⊓ S') := by
  have hd := h.w962403
  have key := h.deg.v281426 (h.w918207 S hS) (h.w918207 S' hS')
  rw [← map_sup, ← map_inf, Fintype.card_prod] at key
  push_cast at key
  unfold w445346
  have w415429 := div_le_div_of_nonneg_right key hd.le
  calc _ = (h.deg.deg (h.e κ S) + h.deg.deg (h.e κ S') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * h.A.w640768 ℓ (h.e κ S) (h.e κ S') -
          4 * (Fintype.card κ * Fintype.card h.D)) / Fintype.card h.D := by
        rw [eq_div_iff hd.ne']
        simp only [sub_mul, add_mul, div_mul_cancel₀ _ hd.ne']
        ring
    _ ≤ _ := w415429
    _ = _ := by rw [add_div]

theorem w102114 (w829584 : h.W.M.Sub κ') (w364312 : h.W.v968609 w829584) (t : Matrix κ' κ (𝓞 L)) {N : ℝ} (hN : 1 ≤ N)
    (ht : w027489 (v675756 h.b (toF t)) N) :
    h.w445346 w829584 - (Fintype.card κ' * Real.log N + 3 * w894435 (Fintype.card κ + 2 * Fintype.card κ') +
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) ≤
      h.w445346 (w829584.v663963 (toF t)) := by
  have hd := h.w962403
  have hw := h.w918207 w829584 w364312
  have ht' : w027489 (w837720 ℚ (v675756 h.ω t)) N := by rw [← h.w176718]; exact ht
  have hc : h.e κ (w829584.v663963 (toF t)) = (h.e κ' w829584).v663963 (w837720 ℚ (v675756 h.ω t)) := by
    rw [h.w578560, h.w176718]
  have w102701 := h.deg.nonpos _ (v746865.w807091 (w837720 ℚ (w982506.v388986 (v675756 h.ω t)))
    (v746865.w999643 (v746865.w515103 (A := h.A) (ι := κ × h.D)) hw))
  have hm : w894435 (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      Fintype.card h.D * (w894435 (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ' : ℕ) * Real.log (Fintype.card h.D)) := by
    rw [show Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
      (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D by ring, h.w553850]
  have key := w982506.w800544 (t := v675756 h.ω t) (d := h.deg) (ν := v746865.v001272.triv h.A) hw hN ht' ∅
    (Finset.disjoint_empty_left _)
  simp only [h.deg.w772610, w982506.w194281, Finset.sum_empty, v746865.w373349, v746865.w550236,
    Fintype.card_prod] at key w102701
  rw [hm] at key
  push_cast at key
  unfold w445346
  rw [hc, le_div_iff₀ hd, sub_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith [key, w102701]

theorem w937453 (w829584 : h.W.M.Sub κ') (w364312 : h.W.v968609 w829584) (t : Matrix κ' κ (𝓞 L)) {N : ℝ}
    (hN : 1 ≤ N) (ht : w027489 (v675756 h.b (toF t)) N) (s : Finset Nat.Primes) :
    (∑ ℓ ∈ s, Real.log ℓ * h.A.w884184 ℓ (w982506.v388986 (v675756 h.ω t)) (v747052.Sub.w530411 ⊤ (h.e κ' w829584))) /
        Fintype.card h.D ≤
      -h.w445346 w829584 + (Fintype.card κ' * Real.log N + 3 * w894435 (Fintype.card κ + 2 * Fintype.card κ') +
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) := by
  have hd := h.w962403
  have hw := h.w918207 w829584 w364312
  have ht' : w027489 (w837720 ℚ (v675756 h.ω t)) N := by rw [← h.w176718]; exact ht
  have hc : h.e κ (w829584.v663963 (toF t)) = (h.e κ' w829584).v663963 (w837720 ℚ (v675756 h.ω t)) := by
    rw [h.w578560, h.w176718]
  have w102701 := h.deg.nonpos _ (v746865.w807091 (w837720 ℚ (w982506.v388986 (v675756 h.ω t)))
    (v746865.w999643 (v746865.w515103 (A := h.A) (ι := κ × h.D)) hw))
  have hm : w894435 (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      Fintype.card h.D * (w894435 (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ' : ℕ) * Real.log (Fintype.card h.D)) := by
    rw [show Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
      (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D by ring, h.w553850]
  have w351557 := h.deg.nonpos _ (v746865.w258868 (w837720 ℚ (v675756 h.ω t)) hw)
  have key := w982506.w800544 (t := v675756 h.ω t) (d := h.deg) (ν := v746865.v001272.triv h.A) hw hN ht' s
    (Finset.disjoint_empty_right _)
  simp only [h.deg.w772610, w982506.w194281, v746865.w373349, v746865.w550236, Fintype.card_prod] at key w102701
  rw [hm] at key
  push_cast at key
  unfold w445346
  rw [div_le_iff₀ hd, add_mul, neg_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith [key, w102701, w351557]

end Ext

namespace v166225
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L) {κ : Type} [Fintype κ]
  [DecidableEq κ]

theorem w015841 (S S' : h.W.M.Sub κ) (hS : h.W.v968609 S) (hS' : h.W.v968609 S') (s : Finset (v921748 L)) :
    h.w445346 S + h.w445346 S' + ∑ p ∈ s, h.w866283 p * ((h.w683382 p).w640768 S S').toReal - 4 * Fintype.card κ ≤
      h.w445346 (S ⊔ S') + h.w445346 (S ⊓ S') := by
  have w456038 := h.toExt.w341288 S S' hS hS'
  have w475049 := w610975.w979523 h S S' hS hS' s
  linarith

end v166225

end w883580.Field
