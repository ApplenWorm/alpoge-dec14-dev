import P.M70776

noncomputable section
namespace w439130.E
open w357961 w357961.w075803 w357961.w075803.w700974

theorem w416119 (hE : w854019) (hL : w820553) (hA : w430242) : w009148 := by
  intro A d c₀ M hc hM n J w513829
  obtain ⟨h0, h1, h2, h3⟩ := hA M n J w513829
  have m1 : n ≤ w487940 M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have w066881 : 10 ≤ w487940 M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have w894543 : M ≤ w487940 M n := le_max_right _ _
  have w258653 : (2 : ℝ) ≤ (w487940 M n : ℝ) := by exact_mod_cast (show 2 ≤ w487940 M n by omega)
  have w743280 : c₀ ≤ (w487940 M n : ℝ) := hM.trans (by exact_mod_cast w894543)
  have lifts := hL d c₀ hc n 10 (w487940 M n) (w188202 M n) (w333408 n) 2 J le_rfl m1 w066881 w258653 w743280 le_rfl le_rfl h1 h2
  obtain ⟨W, hW, hb, hC, hc'⟩ := hE d c₀ n (w188202 M n) (w355463 M n) J hc (h3 c₀ hM) lifts
  refine ⟨W, hW, hc', hb, hC, ?_⟩
  show w744651 ≤ Real.log W.J
  rw [hW]
  exact h0

theorem w250176 (h : w781066) (i : w166753) (ii : w448445) (w164837 : w348057) (w136914 : w669118) (k : w392624)
    (w : w535710) (l : w400157) (c : w469415) : w317744 :=
  h (i w) (ii l) (w164837 c) w136914 k

theorem w732422 (w747348 : w338359) (w583709 : w606450) (w462446 : w459593) (w810668 : w499542) (w623347 : w824647) (w355749 : w203290) (w331617 : w057864)
    (m1 : w702482) (w066881 : w457454) (w894543 : w077257) (w258653 : w874226) (w743280 : w354875) (w399601 : w482867)
    (w605206 : w070208) (w247127 : w854019) (w187560 : w820553) (w850106 : w430242) (w702372 : w781066) (l1 : w400157)
    (w079641 : w469415) (w166225 : w535710) (w285968 : w392624) (e1 : w166753) (e2 : w448445) (w694113 : w348057) (w033666 : w669118)
    (w131407 : w415911) : w564478 :=
  ⟨w747348, w583709, w462446, w810668, w623347, w355749, w331617, m1, w066881, w894543, w258653, w743280, w399601, w605206, w416119 w247127 w187560 w850106, w250176 w702372 e1 e2 w694113 w033666 w285968 w166225 l1 w079641, w131407⟩

end w439130.E
