import P.M82316
import P.M33241
import P.M32220

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w540578 : w965126 := by
  intro hC hK hD L Ω F _ _ _ _ _ _ b S V hb hV β hβ C g g' a ha a' ha' w802905 s2 w538570 s1 r hr
  have k := hK L Ω F b S V hb hV
  have w425014 : V.red β.1 a ≠ 0 := fun h0 => by rw [h0, w877358.v511322] at w802905; exact zero_ne_one w802905
  have ra' : V.red (S.w224517 β).1 a' ≠ 0 := fun h0 => by rw [h0, w877358.v511322] at w538570; exact zero_ne_one w538570
  have hu : a + a' ∈ V.Loc β C := (w086452 V hC β C).add_mem ha ha'
  have e1 : V.red β.1 (a + a') = V.red β.1 a := by
    rw [hV.w315292 _ _ _ ha.2.1 ha'.2.1, (hV.w156057 _ _ s1.le).2 s1, add_zero]
  have e2 : V.red (S.w224517 β).1 (a + a') = V.red (S.w224517 β).1 a' := by
    rw [hV.w315292 _ _ _ ha.2.2 ha'.2.2, (hV.w156057 _ _ s2.le).2 s2, zero_add]
  have u1 := (hV.w978195 hu.2.1).2 (e1 ▸ w425014)
  have w780697 := (hV.w978195 hu.2.2).2 (e2 ▸ ra')
  have u0 : a + a' ≠ 0 := fun h => by simp [h] at u1
  have hs := g.slope _ u0
  rw [if_pos hβ, k.w697669 β _ 1 (by simpa using u1), k.w697669 (S.w224517 β) _ 1 (by simpa using w780697), one_smul, e1, e2, w802905,
    w538570] at hs
  obtain ⟨c, c0, hc⟩ := hD Ω F C (a + a') 2 ![r, 1, a] u0 (fun x hx => ⟨hu.1 x hx, fun j => by
    fin_cases j
    exacts [hr.1 x hx, (w086452 V hC β C).one_mem.1 x hx, ha.1 x hx]⟩) hs
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j => b (c j)) Finset.univ_nonempty
  have w391106 : 0 < b (c j) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 c0
    exact lt_of_lt_of_le (by simpa [pos_iff_ne_zero] using hi) (hj i (Finset.mem_univ _))
  have le : ∀ i, b (c i / c j) ≤ 1 := fun i => by rw [map_div₀]; exact (div_le_one₀ w391106).2 (hj i (Finset.mem_univ _))
  have one : ∃ i, b (c i / c j) = 1 := ⟨j, by rw [map_div₀, div_self w391106.ne']⟩
  have hc' : ∀ x, C x → x.v494659 0 ((algebraMap Ω F (c 0 / c j) * r + algebraMap Ω F (c 1 / c j) +
      algebraMap Ω F (c 2 / c j) * a) / (a + a')) := fun x hx => by
    have := x.w058150 hC.w633397 (x.w133803 hC.w041664 (c j)⁻¹) (hc x hx)
    rw [add_zero] at this
    convert this using 1
    rw [Fin.sum_univ_three]
    simp only [Algebra.smul_def, map_div₀, map_inv₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have cm := fun i => w428249 V hC hV β C (le i)
  obtain ⟨d, hd⟩ : ∃ d : Fin 3 → Ω, ∀ i, c i / c j = d i := ⟨_, fun _ => rfl⟩
  simp only [hd] at le one hc' cm
  set N := algebraMap Ω F (d 0) * r + algebraMap Ω F (d 1) + algebraMap Ω F (d 2) * a with hN
  let R := w086452 V hC β C
  have w194011 : N ∈ V.Loc β C := R.add_mem (R.add_mem (R.mul_mem (cm 0) hr) (cm 1)) (R.mul_mem (cm 2) ha)
  have hr' : N / (a + a') ∈ V.Loc β C :=
    ⟨hc', by rw [map_div₀, u1, div_one]; exact w194011.2.1, by rw [map_div₀, w780697, div_one]; exact w194011.2.2⟩
  have hq : (a + a') * (N / (a + a')) = N := mul_div_cancel₀ _ u0
  generalize N / (a + a') = q at hr' hq
  rcases (le 0).lt_or_eq with h | h
  · exfalso
    have w942729 : ∀ (i) (y z : F), V.v i y < 1 → V.v i z ≤ 1 → V.v i (y * z) < 1 := fun i y z h1 h2 => by
      rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h2
    have l1 := w942729 β.1 _ r (by rwa [hV.ext]) hr.2.1
    have w079641 := w942729 (S.w224517 β).1 _ r (by rwa [hV.ext]) hr.2.2
    have w570428 := w942729 _ _ _ s2 (cm 2).2.2
    have w753680 := w483139 hC hV (β := S.w224517 β) ⟨hu.2.2, Or.inr (e2 ▸ w538570.ge)⟩ hr'.2.2 (g'.value q (by rwa [w890754])).1
    have m : b (d 1) < 1 := (w635502 (β := S.w224517 β) hC hb hV).1 (by
      convert w168563 hC hV (w168563 hC hV w753680 (w084238 hV w079641)) (w084238 hV w570428) using 1
      rw [hq, hN]; ring)
    have w105579 : V.v (S.w224517 β).1 q < 1 := by
      have := Valuation.map_add_lt _ (Valuation.map_add_lt _ w079641 ((hV.ext _ _).trans_lt m)) w570428
      rwa [mul_comm a, ← hN, ← hq, map_mul, w780697, one_mul] at this
    have w972854 : V.w929671 β q := (w454966 hC).2 ⟨hr'.2.1, (g.value q hr').1, by
      rw [w605361 hb g g' hr']; exact ((w454966 hC).1 (w084238 hV w105579)).2.2⟩
    have w087246 : V.v β.1 (q - algebraMap Ω F (d 2)) < 1 := by
      have := Valuation.map_sub_lt _ (Valuation.map_add_lt _ l1 ((hV.ext _ _).trans_lt m)) (w942729 _ _ _ s1 (cm 2).2.1)
      have w694113 : algebraMap Ω F (d 0) * r + algebraMap Ω F (d 1) - a' * algebraMap Ω F (d 2) =
          (a + a') * (q - algebraMap Ω F (d 2)) := by rw [mul_sub, hq, hN]; ring
      rwa [w694113, map_mul, u1, one_mul] at this
    have n : b (d 2) < 1 := (w635502 (β := β) hC hb hV).1 (by simpa using w168563 hC hV w972854 (w084238 hV w087246))
    obtain ⟨i, hi⟩ := one
    fin_cases i
    exacts [h.ne hi, m.ne hi, n.ne hi]
  · have d0 : algebraMap Ω F (d 0) ≠ 0 := (_root_.map_ne_zero _).2 fun h0 => by simp [h0] at h
    have im := w428249 V hC hV β C (c := (d 0)⁻¹) (by simp [h])
    refine ⟨-(d 1) / d 0, by simpa [h] using le 1, _, R.mul_mem (R.sub_mem hr' (cm 2)) im, _, R.mul_mem hr' im, ?_⟩
    simp only [map_div₀, map_neg, map_inv₀]
    field_simp
    linear_combination -hq - hN

end w439130.w902588.w984841
