module
public import P.M83498

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v747052 v747052.Sub
namespace w904492.w122954
variable {K : Type} [Field K] {M : w322504.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} {𝔟 : w657597 M}

theorem w549712 {z : M.F} {R : ℕ} {j : Fin (2 * R + 1)} {w : M.W} :
    w ∈ (𝔟.v382616 g z R j).v602622 ↔ ∃ x ∈ (𝔟.w324956 g (2 * R + 1)).1,
      (∀ i : Fin (2 * R + 1), x i ∈ (v512875 z (R - i + if i < j then 1 else 0)).v602622) ∧
        w - x j ∈ (v512875 z (R - j + 1)).v602622 := by
  unfold w657597.v382616
  simp only [w688056, w677084, v695908, w380618, w690527, w121207, v512875, Int.cast_add,
      Int.cast_sub,
    Int.cast_natCast, Int.cast_ite, Int.cast_one, Int.cast_zero, Fin.lt_def]
  exact ⟨fun ⟨_, ⟨x, ⟨hx, hi⟩, rfl⟩, hw⟩ => ⟨x, hx, hi, hw⟩, fun ⟨x, hx, hi, hw⟩ =>
      ⟨_, ⟨x, ⟨hx, hi⟩, rfl⟩, hw⟩⟩

theorem w977759 (𝔟 : w657597 M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) :
    v512875 z (R - j + 1) ≤ 𝔟.v382616 g z R j := by
  unfold w657597.v382616
  simp only [v512875, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one]
  exact le_sup_right

theorem w460749 (𝔟 : w657597 M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.v382616 g z R j ≤ v512875 z (R - j) := by
  refine w876561 fun w hw => ?_
  obtain ⟨x, -, hx, hw⟩ := w549712.1 hw
  have h := add_mem (by simpa using hx j)
      (w319274 (w394216 z (by omega : (R : ℤ) - j ≤ R - j + 1)) hw)
  rwa [add_sub_cancel] at h

theorem w307210 (𝔟 : w657597 M) (g : Matrix (Fin 2) (Fin 2) K) (c : v174840 M) :
    𝔟.w467236 g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.v382616 g c.z c.R j ⊓ v512875 c.z' (-(c.R - j)) := by
  unfold w657597.w467236
  congr 1
  funext j
  rw [v512875]
  congr 2
  push_cast
  ring

variable {c : v174840 M}

theorem w324934 {w : M.W} : w ∈ (v288850 𝔟 g c).v602622 ↔ ∃ x ∈ (𝔟.w324956 g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (v512875 c.z (c.R - i)).v602622) ∧ w483276 c _ c.R x = w := by
  unfold v288850
  rw [w737068 (w570909 𝔟 (v512875 c.z))]
  simp only [v762676, v695908, w164950]
  exact ⟨fun ⟨x, ⟨hx, hi⟩, e⟩ => ⟨x, hx, hi, e⟩, fun ⟨x, hx, hi, e⟩ => ⟨x, ⟨hx, hi⟩, e⟩⟩

private theorem w282460 (j : Fin (2 * c.R + 1)) :
    𝔟.v382616 g c.z c.R j ⊓ v512875 c.z' (-(c.R - j)) ≤ (swap c).w888118 Unit (v288850 𝔟 g c) := by
  rw [w618373]
  refine le_iSup_of_le (-((c.R : ℤ) - j)) (w876561 fun w hw => ?_)
  obtain ⟨hwc, hw'⟩ := w362631.1 hw
  obtain ⟨x, hx, hi, hxj⟩ := w549712.1 hwc
  have w800715 : ∀ i : Fin (2 * c.R + 1), x i ∈ (v512875 c.z (c.R - i)).v602622 := fun i =>
    w319274 (w394216 c.z (by split_ifs <;> omega)) (hi i)
  have w573381 : w483276 c _ c.R x ∈ (v512875 c.z' (-(c.R - j))).v602622 := by
    unfold w483276
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hij : i < j
    · have h0 : x i ∈ (v512875 c.z (c.R - i + 1)).v602622 := by simpa [hij] using hi i
      rw [w319508.1 h0 (c.R - i) (by omega)]
      exact zero_mem _
    · rw [Fin.lt_def] at hij
      exact w319274 (w394216 c.z' (by omega)) (w920194 c _ _)
  have w710571 : v780494 c (c.R - j) (w483276 c _ c.R x) = w := by
    have h := w319508.1 hxj (c.R - j) (by omega)
    rw [map_sub, sub_eq_zero] at h
    rw [w490325, ← h, w942929 (w319274 (w460749 𝔟 g c.z j) hwc) hw']
  have hd : w - w483276 c _ c.R x ∈ (v512875 c.z' (-((c.R : ℤ) - j - 1))).v602622 := by
    have h := neg_mem (w292939 w573381)
    rwa [w710571, neg_sub (w483276 c _ c.R x)] at h
  refine w362631.2 ⟨w688056.2 ⟨_, w362631.2 ⟨w324934.2 ⟨x, hx, w800715, rfl⟩, w573381⟩, ?_⟩, ?_⟩
  · show _ ∈ (v512875 c.z' _).v602622
    rwa [show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
  · show _ ∈ (v512875 c.z _).v602622
    rw [neg_neg]
    exact w319274 (w460749 𝔟 g c.z j) hwc

private theorem w604078 : (swap c).w888118 Unit (v288850 𝔟 g c) ≤ 𝔟.w467236 g c := by
  rw [w618373, w307210]
  refine iSup_le fun m => ?_
  show ((v288850 𝔟 g c ⊓ v512875 c.z' m) ⊔ v512875 c.z' (m + 1)) ⊓ v512875 c.z (-m) ≤ _
  rcases lt_or_ge (c.R : ℤ) m with hm | hm
  · rw [w876114 c.w318804 hm, w876114 c.w318804 (by omega)]
    simp
  rcases lt_or_ge m (-c.R) with hm' | hm'
  · rw [w876114 c.int (by omega : (c.R : ℤ) < -m)]
    simp
  obtain ⟨j, hj⟩ : ∃ j : Fin (2 * c.R + 1), ((j : ℕ) : ℤ) = m + c.R :=
    ⟨⟨(m + c.R).toNat, by omega⟩, Int.toNat_of_nonneg (by omega)⟩
  refine le_iSup_of_le j (w876561 fun w hw => ?_)
  obtain ⟨hw, hwz⟩ := w362631.1 hw
  obtain ⟨v, w573381, hwv⟩ := w688056.1 hw
  obtain ⟨w498977, w483633⟩ := w362631.1 w573381
  obtain ⟨x, hx, w800715, rfl⟩ := w324934.1 w498977
  have w277080 : w483276 c _ c.R x ∈ (v512875 c.z' (-(c.R - j))).v602622 := by
    rwa [show -((c.R : ℤ) - j) = m by omega]
  refine w362631.2 ⟨w549712.2 ⟨x, hx, fun i => ?_, ?_⟩, ?_⟩
  · split_ifs with hij
    · have h0 : v780494 c (c.R - i) (x i) = 0 := by
        rw [← w490325 (c := c) (N := c.R) x i]
        exact w802680.1 w277080 _ (by rw [Fin.lt_def] at hij; omega)
      simpa [h0] using w696826 (w800715 i)
    · simpa using w800715 i
  · refine w319508.2 fun l hl => ?_
    rw [map_sub, sub_eq_zero]
    rcases (Int.lt_add_one_iff.1 hl).lt_or_eq with hl | rfl
    · rw [w319508.1 hwz l (by omega), w319508.1 (w800715 j) l hl]
    · have h1 := w802680.1 (show w - w483276 c _ c.R x ∈ (v512875 c.z' (-((c.R : ℤ) - j - 1))).v602622 by
        rwa [show -((c.R : ℤ) - j - 1) = m + 1 by omega]) (c.R - j) (by omega)
      rwa [map_sub, sub_eq_zero, w490325] at h1
  · rw [show -((c.R : ℤ) - j) = m by omega]
    have h2 := add_mem w483633 (w319274 (w394216 c.z' (by omega : m ≤ m + 1)) hwv)
    rwa [add_sub_cancel] at h2

private theorem w449596 (j : Fin (2 * c.R + 1)) {w : M.W} (hw : w ∈ (𝔟.w467236 g c).v602622) :
    v780494 c (c.R - j) w ∈ (𝔟.v382616 g c.z c.R j).v602622 := by
  rw [w307210] at hw
  refine w319274 ?_ (w872898.2 ⟨w, hw, w122550 c _ w⟩)
  refine (Sub.w702029 _).l_le (iSup_le fun i => (Sub.w702029 _).le_u (w876561 fun u hu => ?_))
  obtain ⟨v, w573381, rfl⟩ := w872898.1 hu
  obtain ⟨hvc, hv'⟩ := w362631.1 w573381
  have w547274 := w942929 (w319274 (w460749 𝔟 g c.z i) hvc) hv'
  rw [w122550]
  by_cases hij : i = j
  · subst hij
    rwa [w547274]
  · rw [← w547274, w720777 c (fun h => hij (Fin.ext (by omega)))]
    exact zero_mem _

theorem w069220 (𝔟 : w657597 M) (g : Matrix (Fin 2) (Fin 2) K) (c : v174840 M) :
    𝔟.w467236 g c = (swap c).w888118 Unit (v288850 𝔟 g c) :=
  le_antisymm (by rw [w307210]; exact iSup_le w282460) w604078

theorem w304464 (hg : g.det ≠ 0) (𝔟 : w657597 M) (c : v174840 M) : w322504.w553964 (𝔟.w467236 g c) = 𝔟.v857391 := by
  rw [w069220, v174840.w947992, w383007 𝔟 hg]

theorem w112733 (𝔟 : w657597 M) (g : Matrix (Fin 2) (Fin 2) K) (c : v174840 M) :
    w560912.w911999 c.z c.z' (𝔟.w467236 g c) := by
  rw [w069220]
  exact w233299.1 ((swap c).w560988 _)

theorem w380531 (𝔟 : w657597 M) (g : Matrix (Fin 2) (Fin 2) K) (c : v174840 M)
    (j : Fin (2 * c.R + 1)) :
    (𝔟.w467236 g c ⊓ v512875 c.z (c.R - j)) ⊔ v512875 c.z (c.R - j + 1) = 𝔟.v382616 g c.z c.R j := by
  refine le_antisymm (sup_le (w876561 fun w hw => ?_) (w977759 𝔟 g c.z c.R j))
      (w876561 fun w hw => ?_)
  · obtain ⟨hw, hwz⟩ := w362631.1 hw
    have h := add_mem (w449596 j hw) (w319274 (w977759 𝔟 g c.z c.R j) (w696826 hwz))
    rwa [add_sub_cancel] at h
  · have hs := w696826 (w319274 (w460749 𝔟 g c.z j) hw)
    refine w688056.2 ⟨v780494 c (c.R - j) w, w362631.2 ⟨?_, w719578 c _ w⟩, hs⟩
    rw [w307210]
    refine w319274 (le_iSup (fun i : Fin (2 * c.R + 1) => 𝔟.v382616 g c.z c.R i ⊓ v512875 c.z' (-(c.R - i)))
        j) (w362631.2 ⟨?_, w920194 c _ w⟩)
    have h := sub_mem hw (w319274 (w977759 𝔟 g c.z c.R j) hs)
    rwa [sub_sub_cancel] at h

end w904492.w122954
end w357961
