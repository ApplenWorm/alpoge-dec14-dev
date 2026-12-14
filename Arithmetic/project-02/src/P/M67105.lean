import P.M20203
import P.M49711

noncomputable section

namespace w439130.w902588.v349236

open Module
open scoped NNReal Classical

theorem w158430 : w506178 := by
  intro G w833363 w144644 hF L Ω F _ _ _ _ _ _ t hB X b S M hM β y hy
  have hC := G.w482450
  have hV := hM.tow398337
  obtain ⟨-, -, x1, w838305⟩ := w833363 L Ω F t hB X b S M hM β
  have w752463 := M.w766522 hC hV β (b.v179990 (β.2.val y))
  suffices h : ∃ a ∈ M.v129527 β, M.red β.1 a = y - algebraMap L _ (β.2.val y) ∧ (β ∈ S.v259673 → M.v (S.w224517 β).1 a < 1) by
    obtain ⟨a, a1, a2, a3⟩ := h
    refine ⟨_, (M.ring hC β).add_mem a1 w752463, ?_, fun hβ => ?_⟩
    · rw [hV.w315292 _ _ _ a1.2.1 w752463.2.1, a2, hV.w369072, sub_add_cancel]
    · rw [hV.w315292 _ _ _ a1.2.2 w752463.2.2, (hV.w156057 _ _ a1.2.2).mpr (a3 hβ), hV.w369072, zero_add]
  have h1 := β.2.w424189 hC hy
  generalize y - algebraMap L _ (β.2.val y) = y' at h1
  rcases eq_or_ne y' 0 with rfl | w253539
  · exact ⟨0, (M.ring hC β).zero_mem, hV.w239868 _, fun _ => by simp⟩
  obtain ⟨f, hf, rfl⟩ := hV.w429765 β.1 y'
  have f1 := (hV.w978195 hf).mpr w253539
  obtain ⟨e, k, m, u, he, -, hm, hu, w986238, -⟩ := hF L Ω F t hB X b S M hM β f fun h => by simp [h] at f1
  have cl := fun ξ hξ => (w144644 L Ω F t hB X b S M hM β).1 ξ (hm ξ hξ)
  have w575353 := (hV.w978195 x1.le).mp x1
  obtain ⟨p1, j, p2⟩ : M.v β.1 (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = 1 ∧
      ∃ j : ℤ, M.red β.1 (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = M.red β.1 (M.par β) ^ j :=
    Finset.prod_induction _ (fun g => M.v β.1 g = 1 ∧ ∃ j : ℤ, M.red β.1 g = M.red β.1 (M.par β) ^ j)
      (fun g g' ⟨h1, j, h2⟩ ⟨h3, j', h4⟩ => ⟨by rw [map_mul, h1, h3, one_mul], j + j', by
        rw [hV.w574632 _ _ _ h1.le h3.le, h2, h4, zpow_add₀ w575353]⟩) ⟨map_one _, 0, by rw [hV.w668737, zpow_zero]⟩
      fun ξ hξ => ⟨by rw [map_zpow₀, (cl ξ hξ).1, one_zpow], m ξ, by rw [hV.w096968 (cl ξ hξ).1, (cl ξ hξ).2.1]⟩
  generalize (m.prod fun ξ j => (M.par β - algebraMap Ω F ξ) ^ j) = p at *
  obtain ⟨u1, w780697⟩ := hu.2 β (.inl rfl)
  have w890725 : ∀ i : ℤ, M.v β.1 (M.par β ^ i) = 1 := fun i => by rw [map_zpow₀, x1, one_zpow]
  have be : b.1 e = 1 := by rwa [w986238, hV.w098248, map_mul, map_mul, w890725, p1, u1, mul_one, mul_one, mul_one] at f1
  have e1 : M.red β.1 f = M.red β.1 (e • (M.par β ^ (k + j) * u)) := by
    have h0 := (hV.ext β.1 e).trans be
    have h2 := hV.w585049 (w890725 k).le p1.le
    rw [w986238, Algebra.smul_def, Algebra.smul_def, hV.w574632 _ _ _ h0.le (hV.w585049 h2 u1.le),
      hV.w574632 _ _ _ h0.le (hV.w585049 (w890725 _).le u1.le), hV.w574632 _ _ _ h2 u1.le,
      hV.w574632 _ _ _ (w890725 _).le u1.le, hV.w574632 _ _ _ (w890725 k).le p1.le, p2, hV.w096968 x1, hV.w096968 x1,
      zpow_add₀ w575353]
  obtain ⟨l, w702372, -, hl⟩ := hV.w700087 (G.w246212.mean L Ω t hB) be (hV.w585049 (w890725 (k + j)).le u1.le)
  have h2 := h1.resolve_left w253539
  rw [e1, hl, β.2.w107207 hC.w633397 hC.w041664 w702372, hV.w574632 _ _ _ (w890725 _).le u1.le, hV.w096968 x1,
    hC.w633397 _ _ _ _ _ (zpow_ne_zero _ w575353) (β.2.w777748 hC w780697), β.2.w674486 hC.w633397 w575353,
    (hM.par β).2.1, β.2.w990165 hC w780697] at h2
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k + j by omega)
  rw [hn, zpow_natCast] at e1
  refine ⟨_, ?_, e1.symm, fun hβ => ?_⟩
  · rw [Algebra.smul_def]
    exact (M.ring hC β).mul_mem (M.w766522 hC hV β be.le)
      ((M.ring hC β).mul_mem (M.w686996 hC β (hM.par β).1 n) hu.w228450)
  · rw [hV.w098248, be, map_mul, hu.w218358, one_mul, mul_one, map_pow, pow_lt_one_iff (by omega)]
    exact (w607921 ((map_ne_zero (M.v (S.w224517 β).1)).mpr fun h => by simp [h] at x1)).mp (w838305 hβ).1

end w439130.w902588.v349236
