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
  have e : ∀ i : Fin (2 * R + 1), z.step (R - i + if (i : ℕ) < j then 1 else 0) =
      v512875 z (R - i + if i < j then 1 else 0) := fun i => w597385 z (by simp [apply_ite (Int.cast (R := ℝ))])
  rw [w657597.v382616, w597385 z (m := R - j + 1) (by simp), w688056]
  simp only [e, w677084, w121207]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, h⟩
    exact ⟨x, hx.1, (w380618 _ x).1 hx.2, h⟩
  · rintro ⟨x, hx, hx', h⟩
    exact ⟨_, ⟨x, ⟨hx, (w380618 _ x).2 hx'⟩, rfl⟩, h⟩

theorem w977759 (𝔟 : w657597 M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) (R j : ℕ) :
    v512875 z (R - j + 1) ≤ 𝔟.v382616 g z R j := (w597385 z (by simp)).ge.trans le_sup_right

theorem w460749 (𝔟 : w657597 M) (g : Matrix (Fin 2) (Fin 2) K) (z : M.F) {R : ℕ} (j : Fin (2 * R + 1)) :
    𝔟.v382616 g z R j ≤ v512875 z (R - j) := w876561 fun w hw => by
  obtain ⟨x, -, hx, h⟩ := w549712.1 hw
  rw [← sub_add_cancel w (x j)]
  exact Submodule.add_mem _ (w319274 (w394216 z (by omega)) h) (by simpa using hx j)

theorem w307210 (𝔟 : w657597 M) (g : Matrix (Fin 2) (Fin 2) K) (c : v174840 M) :
    𝔟.w467236 g c = ⨆ j : Fin (2 * c.R + 1), 𝔟.v382616 g c.z c.R j ⊓ v512875 c.z' (-(c.R - j)) :=
  iSup_congr fun j => by rw [w597385 c.z' (m := -(c.R - j)) (by simp)]

variable {c : v174840 M}

theorem w324934 {w : M.W} : w ∈ (v288850 𝔟 g c).v602622 ↔ ∃ x ∈ (𝔟.w324956 g (2 * c.R + 1)).1,
    (∀ i : Fin (2 * c.R + 1), x i ∈ (v512875 c.z (c.R - i)).v602622) ∧ w483276 c _ c.R x = w :=
  (w737068 (w570909 _ _)).trans
    ⟨fun ⟨x, hx, e⟩ => ⟨x, hx.1, w164950.1 hx.2, e⟩, fun ⟨x, hx, hx', e⟩ => ⟨x, ⟨hx, w164950.2 hx'⟩, e⟩⟩

private theorem w992273 (j : Fin (2 * c.R + 1)) :
    𝔟.v382616 g c.z c.R j ⊓ v512875 c.z' (-(c.R - j)) ≤ (swap c).w888118 Unit (v288850 𝔟 g c) := by
  rw [w618373]
  refine le_iSup_of_le (-(c.R - j)) (w876561 fun w hw => ?_)
  have hw₀ : w ∈ (v512875 c.z (c.R - j)).v602622 := w319274 (w460749 𝔟 g c.z j) hw.1
  obtain ⟨x, hx, hx', h⟩ := w549712.1 hw.1
  have ht : w483276 c _ c.R x ∈ (v512875 c.z' (-(c.R - j))).v602622 := w802680.2 fun l hl => by
    rcases lt_or_ge (c.R : ℤ) l with hR | hR
    · exact w570744 hR _
    · obtain ⟨i, rfl⟩ : ∃ i : Fin (2 * c.R + 1), l = c.R - i := ⟨⟨(c.R - l).toNat, by omega⟩, by simp; omega⟩
      rw [w490325]
      exact w319508.1 (hx' i) _ (by rw [ite_eq_left (by omega)]; omega)
  have e : v780494 c (c.R - j) (w483276 c _ c.R x) = w := by
    rw [w490325, ← w942929 hw₀ hw.2, eq_comm, ← sub_eq_zero, ← map_sub]
    exact w319508.1 h _ (by omega)
  refine w362631.2 ⟨w688056.2 ⟨_, w362631.2 ⟨w324934.2 ⟨x, hx, fun i => ?_, rfl⟩, ht⟩, ?_⟩, ?_⟩
  · exact w319274 (w394216 _ (by split_ifs <;> omega)) (hx' i)
  · rw [← e, sub_mem_comm_iff, show -((c.R : ℤ) - j) + 1 = -(c.R - j - 1) by ring]
    exact w292939 ht
  · rwa [neg_neg]

private theorem w742006 : (swap c).w888118 Unit (v288850 𝔟 g c) ≤ 𝔟.w467236 g c := by
  rw [w618373, w307210]
  refine iSup_le fun m => w876561 fun w hw => ?_
  obtain ⟨m, rfl⟩ := neg_surjective m
  obtain ⟨t, ht, h⟩ := w688056.1 hw.1
  have hw₀ : w ∈ (v512875 c.z m).v602622 := neg_neg m ▸ hw.2
  have ht₀ : t ∈ (v512875 c.z' (-m)).v602622 := ht.2
  replace h : w - t ∈ (v512875 c.z' (-(m - 1))).v602622 := by rwa [neg_sub, sub_eq_neg_add]
  have hw₁ : w ∈ (v512875 c.z' (-m)).v602622 := by
    rw [← sub_add_cancel w t]
    exact Submodule.add_mem _ (w319274 (w394216 _ (by omega)) h) ht₀
  by_cases hm : m < -c.R ∨ c.R < m
  · rw [← w942929 hw₀ hw₁, hm.elim (w790859 · w) (w570744 · w)]
    exact Submodule.zero_mem _
  obtain ⟨j, rfl⟩ : ∃ j : Fin (2 * c.R + 1), m = c.R - j := ⟨⟨(c.R - m).toNat, by omega⟩, by simp; omega⟩
  obtain ⟨x, hx, hx', rfl⟩ := w324934.1 ht.1
  refine w319274 (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.v382616 g c.z c.R j ⊓ v512875 c.z' (-(c.R - j))) j)
    (w362631.2 ⟨w549712.2 ⟨x, hx, fun i => ?_, ?_⟩, hw₁⟩)
  · split_ifs with hi
    · have := w696826 (hx' i)
      rwa [← w490325, w802680.1 ht₀ _ (by omega), sub_zero] at this
    · simpa using hx' i
  · have e : v780494 c (c.R - j) (x j) = w := by
      rw [← w490325, ← w942929 hw₀ hw₁, eq_comm, ← sub_eq_zero, ← map_sub]
      exact w802680.1 h _ (by omega)
    rw [← e, sub_mem_comm_iff]
    exact w696826 (hx' j)

theorem w069220 (𝔟 : w657597 M) (g : Matrix (Fin 2) (Fin 2) K) (c : v174840 M) :
    𝔟.w467236 g c = (swap c).w888118 Unit (v288850 𝔟 g c) :=
  le_antisymm ((w307210 𝔟 g c).trans_le (iSup_le w992273)) w742006

theorem w304464 (hg : g.det ≠ 0) (𝔟 : w657597 M) (c : v174840 M) : w322504.w553964 (𝔟.w467236 g c) = 𝔟.v857391 := by
  rw [w069220, v174840.w947992, w383007 𝔟 hg]

theorem w112733 (𝔟 : w657597 M) (g : Matrix (Fin 2) (Fin 2) K) (c : v174840 M) :
    w560912.w911999 c.z c.z' (𝔟.w467236 g c) := by
  rw [w069220]
  exact w233299.1 ((swap c).w560988 _)

theorem w380531 (𝔟 : w657597 M) (g : Matrix (Fin 2) (Fin 2) K) (c : v174840 M) (j : Fin (2 * c.R + 1)) :
    (𝔟.w467236 g c ⊓ v512875 c.z (c.R - j)) ⊔ v512875 c.z (c.R - j + 1) = 𝔟.v382616 g c.z c.R j := by
  have part : 𝔟.w467236 g c ≤ (𝔟.v382616 g c.z c.R j).w884235 (v252668 c (c.R - j)) := by
    rw [w307210]
    refine iSup_le fun i => w876561 fun w hw => w478419.2 ?_
    rw [w122550, ← w942929 (w319274 (w460749 𝔟 g c.z i) hw.1) hw.2]
    rcases eq_or_ne j i with rfl | h
    · rw [w128075, w942929 (w319274 (w460749 𝔟 g c.z j) hw.1) hw.2]
      exact hw.1
    · rw [w720777 c (by omega)]
      exact Submodule.zero_mem _
  refine le_antisymm (sup_le (w876561 fun w hw => ?_) (w977759 𝔟 g c.z c.R j)) (w876561 fun w hw => ?_)
  · rw [← sub_add_cancel w (v780494 c (c.R - j) w)]
    exact Submodule.add_mem _ (w319274 (w977759 𝔟 g c.z c.R j) (w696826 hw.2)) (w319274 part hw.1)
  · have h := w696826 (w319274 (w460749 𝔟 g c.z j) hw)
    refine w688056.2 ⟨_, w362631.2 ⟨?_, w719578 c _ w⟩, h⟩
    rw [w307210]
    refine w319274 (le_iSup (fun j : Fin (2 * c.R + 1) => 𝔟.v382616 g c.z c.R j ⊓ v512875 c.z' (-(c.R - j))) j)
      (w362631.2 ⟨?_, w920194 c _ w⟩)
    rw [← sub_sub_cancel w (v780494 c (c.R - j) w)]
    exact Submodule.sub_mem _ hw (w319274 (w977759 𝔟 g c.z c.R j) h)

end w904492.w122954
end w357961
