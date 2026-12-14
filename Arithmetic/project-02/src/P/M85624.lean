import P.M30414

noncomputable section

namespace w439130.w893729.Val.w490677

open w902588
open scoped Classical

variable {k K : Type} [Field k] [Field K] [Algebra k K] [w030724 k K]

def w602588 (X : Frame k K) (a : Derivation ℤ K K) (z : K) : Derivation ℤ K K :=
  a - (a z / X.D z) • X.D.restrictScalars ℤ

variable (L : w325526)
include L

theorem w235626 (P : w877358 k K) {z : K} (hz : P.v121985 z = 1) (j : ℤ) : P.v010477 z j 0 = 0 := by
  have h := L.w368870 k K P z 0 0 j (j + 1) (fun _ => 0) hz (Or.inl rfl) (by omega)
    (by simp)
  exact h.2 j (by simp)

theorem w559304 (X : Frame k K) (P : w877358 k K) {z : K} (hz : P.v121985 z = 1)
    (d : Derivation ℤ k k) (a : Derivation ℤ K K) (hl : w076961 d a) (f : K) (i : ℤ) :
    P.v010477 z i (w602588 X a z f) = d (P.v010477 z i f) := by
  have hDz := X.w489988 L.w041664 L.w348956 L.w302471 P hz
  have w333658 : w602588 X a z z = 0 := by
    simp only [w602588, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul]
    rw [div_mul_cancel₀ _ hDz, sub_self]
  have hlift : ∀ c : k, w602588 X a z (algebraMap k K c) = algebraMap k K (d c) := by
    intro c
    simp only [w602588, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, Derivation.map_algebraMap, mul_zero, sub_zero]
    exact hl c
  obtain ⟨-, h⟩ := L.w078483 k K P z (w602588 X a z) d hz hlift
  rw [h f i, w333658]
  rw [Finset.sum_eq_zero fun j _ => by rw [w235626 L P hz, zero_mul, zero_mul], add_zero]

theorem w817317 (X : Frame k K) (P : w877358 k K) {z : K} (hz : P.v121985 z = 1)
    (d : Derivation ℤ k k) (a : Derivation ℤ K K) (hl : w076961 d a) {n : ℤ} {f : K}
    (hf : P.v494659 n f) : P.v494659 n (w602588 X a z f) := by
  by_cases h0 : w602588 X a z f = 0
  · exact Or.inl h0
  refine Or.inr ?_
  by_contra hlt
  replace hlt := not_le.mp hlt
  have w713276 := (L.w604795 k K P z _ hz h0).2
  rw [w559304 L X P hz d a hl] at w713276
  apply w713276
  rcases hf with hf | hf
  · rw [hf, w235626 L P hz, map_zero]
  · have w029106 : f ≠ 0 := by
      rintro rfl
      exact h0 (map_zero _)
    rw [(L.w604795 k K P z f hz w029106).1 _ (by omega), map_zero]

theorem w850761 (X : Frame k K) (P : w877358 k K) (d : Derivation ℤ k k) (a : Derivation ℤ K K)
    (hl : w076961 d a) (hx : a X.x = 0) {c : k} (ht : P.v494659 (X.K P + 1) (X.x - algebraMap k K c))
    {η : K} (hη : P.v494659 (-(2 * X.K P)) η) :
    X.v163401 P (η * a P.v901826 / X.D P.v901826) = -(d c * X.v163401 P η) := by
  have hz := P.w768506 L.w477299
  set z := P.v901826
  set q := a z / X.D z
  have w784771 : w602588 X a z (X.x - algebraMap k K c) = -algebraMap k K (d c) - q := by
    simp only [w602588, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, map_sub, Derivation.map_algebraMap, hx, hl c, X.hD, mul_one, q]
    ring
  have hg := w817317 L X P hz d a hl ht
  rw [w784771] at hg
  have w728137 : P.v494659 (-(X.K P)) (-(η * (-algebraMap k K (d c) - q))) :=
    P.w621548 L.w633397 (P.w826404 (by omega) (P.w058150 L.w633397 hη hg))
  have heq : η * a z / X.D z =
      -(η * (-algebraMap k K (d c) - q)) + algebraMap k K (-d c) * η := by
    simp only [q, map_neg]
    ring
  rw [heq, (L.w848692 k K X P _ _ 0).1, L.w921809 k K X P _ w728137,
    (L.w848692 k K X P η η (-d c)).2]
  ring

theorem w157651 (X : Frame k K) (P : w877358 k K) (d : Derivation ℤ k k) (a : Derivation ℤ K K)
    (hl : w076961 d a) (hx : a X.x = 0) (hK : X.K P = -2) (w472461 : P.v494659 (-1) X.x)
    {η : K} (hη : P.v494659 (-(2 * X.K P)) η) : X.v163401 P (η * a P.v901826 / X.D P.v901826) = 0 := by
  have hz := P.w768506 L.w477299
  set z := P.v901826
  set q := a z / X.D z
  have w784771 : w602588 X a z X.x = -q := by
    simp only [w602588, Derivation.sub_apply, Derivation.smul_apply, Derivation.restrictScalars_apply,
      smul_eq_mul, hx, X.hD, mul_one, zero_sub, q]
  have hg := w817317 L X P hz d a hl w472461
  rw [w784771] at hg
  have hq := P.w621548 L.w633397 hg
  rw [neg_neg] at hq
  have w728137 : P.v494659 (-(X.K P)) (η * q) := P.w826404 (by omega) (P.w058150 L.w633397 hη hq)
  rw [mul_div_assoc]
  exact L.w921809 k K X P _ w728137

end w439130.w893729.Val.w490677

namespace w439130.w893729.Val

open w902588
open scoped Classical

theorem w980863 : w574475 := by
  intro L hO k K _ _ _ _ X s b hb d a hl hx η hη
  obtain ⟨w592256, -, -, hfin, hy⟩ := hO k K X s b hb
  have w069916 : ∀ P : w877358 k K, P.v494659 (-(2 * X.K P)) η := by
    intro P
    have h := (L.w335429 k K _ η).1 hη P
    simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using h
  have hxc : ∀ c : k, X.x - algebraMap k K c ≠ 0 := fun c h =>
    w592256 (sub_eq_zero.mp h ▸ isAlgebraic_algebraMap c)
  have w167635 : ∀ P : w877358 k K, X.v163401 P (η * a P.v901826 / X.D P.v901826) =
      ∑ i, if P.v494659 1 (X.x - algebraMap k K (b i)) then -(d (b i) * X.v163401 P η) else 0 := by
    intro P
    by_cases h0 : P.v494659 0 X.x
    · have h1 : P.v494659 1 (X.x - algebraMap k K (P.val X.x)) := L.w701526 k K P _ h0
      obtain ⟨-, -, w430520, w845572, w077111⟩ := (hy P).2 _ h1
      have ht : P.v494659 (X.K P + 1) (X.x - algebraMap k K (P.val X.x)) :=
        Or.inr (by rw [w430520]; omega)
      rw [w490677.w850761 L X P d a hl hx ht (w069916 P)]
      by_cases hc : P.val X.x ∈ Set.range b
      · obtain ⟨i0, w802658⟩ := hc
        rw [Finset.sum_eq_single i0]
        · simp only [w802658, h1, ↓reduceIte]
        · intro j _ hj
          refine ite_eq_right_iff.mpr fun w112245 => ?_
          exfalso
          have hbj : b j ≠ P.val X.x := by
            rw [← w802658]
            exact fun h => hj (hb.inj h)
          have w918091 := w077111 (b j) hbj
          rcases w112245 with h | h
          · exact hxc _ h
          · omega
        · simp
      · have hK0 := w845572 hc
        have hr : X.v163401 P η = 0 := L.w921809 k K X P η (by simpa [hK0] using w069916 P)
        rw [hr, mul_zero, neg_zero]
        refine (Finset.sum_eq_zero fun i _ => ?_).symm
        simp
    · have w937357 := ((hy P).1 h0)
      have hx0 : P.v121985 X.x = -1 := by simpa using w937357.2 0
      rw [w490677.w157651 L X P d a hl hx w937357.1 (Or.inr hx0.ge) (w069916 P)]
      refine (Finset.sum_eq_zero fun i _ => ?_).symm
      exact ite_eq_right_iff.mpr fun h => absurd ((hy P).2 _ h).1 h0
  have hsupp : ∀ i, (Function.support fun P : w877358 k K =>
      if P.v494659 1 (X.x - algebraMap k K (b i)) then -(d (b i) * X.v163401 P η) else 0).Finite := by
    intro i
    refine (hfin (b i)).subset fun P hP => ?_
    by_contra h
    exact hP (ite_eq_right_iff.mpr fun h' => absurd h' h)
  unfold w076561
  rw [finsum_congr w167635, finsum_sum_comm _ _ fun i _ => hsupp i, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold w398963
  simp only [finsum_eq_if]
  rw [neg_mul_eq_neg_mul, mul_finsum]
  refine finsum_congr fun P => ?_
  split_ifs <;> ring

end w439130.w893729.Val
