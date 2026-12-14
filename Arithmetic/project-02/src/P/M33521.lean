import P.M46347

noncomputable section

namespace w439130.w893729.v999155.w386538

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w281695 (k : w032377) (no : w845019) (w794211 : w073076) (lc : w112670) (fb : w273711) (ce : w216880) (w456816 : w729556)
    (ta : v732650) (w236842 : w578264) (w170323 : v262492) : w207321 := by
  intro S Ω F _ _ _ _ D hD L _ _ t J n' p hB hn htan hs
  have hg : 2 ≤ w236986 Ω F := hD.w236986 ▸ hD.low.1
  obtain ⟨C, hC⟩ := k.family L Ω F t hB D.X
  obtain ⟨h1, h2⟩ := w794211 Ω F D.X S.s D.b hD.branch
  choose ξ hξ using fun a => h1 (D.u a)
  obtain ⟨d, hd, hd'⟩ := w236842 L Ω t hB
  obtain ⟨a, ⟨ha, -⟩, -⟩ := (k.pairing Ω F D.X).1 d 0
  obtain ⟨c, hc⟩ := (ta Ω S.s S.r n' p D.b D.u).1 htan d
  have hka : C.w488808 ≤ v463997 fun β : w267866 L t => D.v952775.w466720 J (w691979 β.1) := by
    refine fb L Ω F t hB hg C S.r ξ d a hd hd' ha ?_ _ hs ?_
    · rw [hC]
      intro η hη h0
      have : v908891 D.X D.b (fun i => d (D.b i)) η = ∑ a, c a * v908891 D.X D.b (D.u a) η := by
        simp only [v908891, hc, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [h2 d a ha η hη, this, Finset.sum_eq_zero fun a _ => by rw [← hξ a η hη, h0, mul_zero], neg_zero]
    · rw [hC]
      intro β
      rcases min_choice ((2 * S.g - 2) * v798554 (w691979 β.1) D.v952775.b D.v952775.u S.r) (⨅ ν, D.v952775.w150905 J (w691979 β.1) ν) with h | h
      · have := lc L Ω F t hB D.X β hg S.s D.b hD.branch S.r D.u ξ hξ
        rw [hD.w236986] at this
        rw [v037641.w466720, h]
        exact this
      · have : Nonempty (Fin S.g) := ⟨⟨0, by have := hD.low.1; omega⟩⟩
        obtain ⟨⟨ν, κ⟩, hν⟩ := exists_eq_ciInf_of_finite (f := fun ν => D.v952775.w150905 J (w691979 β.1) ν)
        have := hB.char
        have hu : w691979 β.1 (S.L.factorial : Ω) = 1 := by
          have := β.2.1 (S.L.factorial : L) (Nat.cast_ne_zero.mpr S.L.factorial_ne_zero)
          rw [map_natCast] at this
          simp [w650715, this]
        obtain ⟨c1, c2, w915672, -⟩ := ce S Ω F D hD (w691979 β.1) (w251884 _) hu ν κ.ν
        obtain ⟨t1, t2⟩ := w456816 S Ω F D hD (w691979 β.1) ν κ.ν κ.m
        rw [v037641.w466720, h, ← hν]
        exact hn L Ω F t hB D.X β hg S.s D.b hD.branch hD.w236986 S.r J κ D.u ξ (D.G ν) (D.q ν) _ _
          (add_nonneg c1 t1) c2 hξ (w915672 _ (le_add_of_nonneg_right t1))
          ((t2 _ (add_nonneg c1 t1)).mp (le_add_of_nonneg_left c1))
  have hm : (2 : ℤ) ≤ S.m := by exact_mod_cast hD.low.2.2.2
  obtain ⟨v1, v2⟩ := w170323 L Ω F t hB hg C S.s S.L' S.m S.M' _ D.b D.Q' D.f (hC ▸ hD.branch) (by omega)
    (hC ▸ hD.w253013.2.1) (hC ▸ hD.w623496.2.1) (hC ▸ hD.basis.1) (k.w614348 L Ω F t hB hg C _ hm).1
    (fun β => D.v952775.w907786 (w691979 β.1)) fun β => by rw [hC]; rfl
  obtain ⟨n1, w570428, -⟩ := no L Ω F t hB hg C
  obtain ⟨w247127, w187560⟩ := w170323 L Ω F t hB hg C S.s S.L₁ 1 S.M₁ _ D.b D.Q₁ D.f₁ (hC ▸ hD.branch) one_pos
    (hC ▸ hD.w253013.2.2) (hC ▸ hD.w623496.2.2) (hC ▸ hD.basis.2) n1 (fun β => D.v952775.w352048 (w691979 β.1)) fun β => by rw [hC]; rfl
  have mu := (k.w439052 L Ω F t hB hg C).2.2 _ hm
  have w222759 := k.w246212.mean L Ω t hB
  set x : ℝ := S.m * (S.m - 1) / 2 with hx
  have s1 : v114827 (x • fun β : w267866 L t => D.v952775.w466720 J (w691979 β.1)) := w222759.map₂ (fun a _ => x * a) _ _ (by simp) hs hs
  have s2 : v114827 ((-1 : ℝ) • fun β : w267866 L t => D.v952775.w352048 (w691979 β.1)) :=
    w222759.map₂ (fun a _ => -1 * a) _ _ (by simp) w247127 w247127
  have w624511 : v114827 ((x • fun β : w267866 L t => D.v952775.w466720 J (w691979 β.1)) + fun β => D.v952775.w907786 (w691979 β.1)) :=
    w222759.map₂ (fun a b => a + b) _ _ (by simp) s1 v1
  have e : (fun β : w267866 L t => D.v952775.w768158 J (w691979 β.1)) = ((x • fun β : w267866 L t => D.v952775.w466720 J (w691979 β.1)) +
      fun β => D.v952775.w907786 (w691979 β.1)) + (-1 : ℝ) • fun β : w267866 L t => D.v952775.w352048 (w691979 β.1) := by
    funext β
    simp only [v037641.w768158, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hx0 : 0 ≤ x := by
    have : (2 : ℝ) ≤ S.m := by exact_mod_cast hm
    exact div_nonneg (mul_nonneg (by linarith) (by linarith)) two_pos.le
  rw [e, w222759.w327158.add _ _ w624511 s2, w222759.w327158.add _ _ s1 v1, w222759.w327158.smul _ _ hs, w222759.w327158.smul _ _ w247127, v2, w187560, mu,
    Nat.cast_one, w570428]
  push_cast
  have := mul_le_mul_of_nonneg_left hka hx0
  rw [← hx]
  linarith

end w439130.w893729.v999155.w386538
