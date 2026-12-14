import P.M38354
import P.M85440

noncomputable section

namespace w439130.w242815

open NumberField IsDedekindDomain Height Module w439130.w559789 w439130.w559789.Field w439130.w057554 w439130.w208215

namespace w807282

theorem v537254 {K : Type} [Field K] [CharZero K] (F : Subfield K) (x y : K)
    (hP : y ^ 2 = x ^ 3 + x + 2) (h0 : (x ^ 2 + 3 - 2 * y) ^ 2 ∈ F)
    (h1 : (x ^ 2 + 3 + 2 * y) ^ 2 ∈ F) (h2 : -2 * (x + 1) ^ 4 ∈ F) (ht : x + 1 ≠ 0)
    (hq : x ^ 2 + 3 ≠ 0) (hA : (x + 1) ^ 2 + 4 ≠ 0) (hB : (x + 1) ^ 4 + 16 ≠ 0)
    (w831488 : (x - 1) ^ 4 + 8 * (x + 1) ^ 2 ≠ 0)
    (hL2 : (x - 1) ^ 4 + 8 * (x + 1) * (x - 1) ^ 2 + 32 * (x + 1) ^ 2 ≠ 0)
    (w643367 : (x - 1) ^ 4 + 2 * (x + 1) * (x - 1) ^ 2 + 2 * (x + 1) ^ 2 ≠ 0) :
    x ∈ F ∧ y ∈ F := by
  have hQ : ∀ q : ℚ, (q : K) ∈ F := fun q => SubfieldClass.ratCast_mem F q
  have c2 : (2 : K) ∈ F := by exact_mod_cast hQ 2
  have w905775 : (4 : K) ∈ F := by exact_mod_cast hQ 4
  have w421463 : (8 : K) ∈ F := by exact_mod_cast hQ 8
  have w349820 : (16 : K) ∈ F := by exact_mod_cast hQ 16
  have hw : (x + 1) ^ 4 ∈ F := by
    have e : (x + 1) ^ 4 = -(-2 * (x + 1) ^ 4) / 2 := by ring
    rw [e]; exact F.div_mem (F.neg_mem h2) c2
  have w191572 : (x ^ 2 + 3) * y ∈ F := by
    have e : (x ^ 2 + 3) * y = ((x ^ 2 + 3 + 2 * y) ^ 2 - (x ^ 2 + 3 - 2 * y) ^ 2) / 8 := by ring
    rw [e]; exact F.div_mem (F.sub_mem h1 h0) w421463
  have hm : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 = (x - 1) ^ 8 := by
    linear_combination (-4 * (2 * (x ^ 2 + 3) ^ 2 - 4 * y ^ 2 - 4 * (x ^ 3 + x + 2))) * hP
  have hz2 : ((x ^ 2 + 3) * y) ^ 2 = (x ^ 2 + 3) ^ 2 * (x ^ 3 + x + 2) := by
    linear_combination (x ^ 2 + 3) ^ 2 * hP
  obtain ⟨W, hW⟩ : ∃ W : K, W = -(x - 1) ^ 2 / (2 * (x + 1)) := ⟨_, rfl⟩
  have hr : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 / (16 * (x + 1) ^ 4) = W ^ 4 := by
    rw [hm, hW]; field_simp; ring
  have hc : 1 - ((x ^ 2 + 3) * y) ^ 2 / (4 * (x + 1) ^ 4) = 2 * W ^ 3 - 5 * W ^ 2 + 4 * W := by
    rw [hz2, hW]; field_simp; ring
  have w635146 : w881496.Lw W ≠ 0 := by
    have e : w881496.Lw W = ((x - 1) ^ 4 + 8 * (x + 1) ^ 2) *
        ((x - 1) ^ 4 + 8 * (x + 1) * (x - 1) ^ 2 + 32 * (x + 1) ^ 2) *
        ((x - 1) ^ 4 + 2 * (x + 1) * (x - 1) ^ 2 + 2 * (x + 1) ^ 2) / (32 * (x + 1) ^ 6) := by
      unfold w881496.Lw; rw [hW]; field_simp; ring
    rw [e]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero w831488 hL2) w643367)
      (mul_ne_zero (by norm_num) (pow_ne_zero _ ht))
  have w461320 : (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 / (16 * (x + 1) ^ 4) ∈ F :=
    F.div_mem (F.mul_mem h0 h1) (F.mul_mem w349820 hw)
  have hcF : 1 - ((x ^ 2 + 3) * y) ^ 2 / (4 * (x + 1) ^ 4) ∈ F :=
    F.sub_mem F.one_mem (F.div_mem (F.pow_mem w191572 2) (F.mul_mem w905775 hw))
  have w143720 : W ∈ F := by
    rw [w881496.w204871 W _ _ hr hc w635146]
    generalize (x ^ 2 + 3 - 2 * y) ^ 2 * (x ^ 2 + 3 + 2 * y) ^ 2 / (16 * (x + 1) ^ 4) = r at w461320
    generalize 1 - ((x ^ 2 + 3) * y) ^ 2 / (4 * (x + 1) ^ 4) = c at hcF
    have w383179 : (5 : K) ∈ F := by exact_mod_cast hQ 5
    have w851754 : (45 : K) ∈ F := by exact_mod_cast hQ 45
    have w785064 : (40 : K) ∈ F := by exact_mod_cast hQ 40
    have w769048 : (34 : K) ∈ F := by exact_mod_cast hQ 34
    have w989572 : (64 : K) ∈ F := by exact_mod_cast hQ 64
    refine F.div_mem (F.neg_mem ?_) ?_
    · exact F.sub_mem (F.sub_mem (F.sub_mem (F.mul_mem w383179 (F.pow_mem hcF 2))
        (F.mul_mem (F.mul_mem w905775 hcF) w461320)) (F.mul_mem w349820 hcF)) (F.mul_mem w851754 w461320)
    · exact F.add_mem (F.add_mem (F.sub_mem (F.mul_mem c2 (F.pow_mem hcF 2))
        (F.mul_mem w785064 hcF)) (F.mul_mem w769048 w461320)) w989572
  obtain ⟨a, ha⟩ : ∃ a : K, a = 4 - 2 * W := ⟨_, rfl⟩
  have haF : a ∈ F := by rw [ha]; exact F.sub_mem w905775 (F.mul_mem c2 w143720)
  have ha' : a = ((x + 1) ^ 2 + 4) / (x + 1) := by rw [ha, hW]; field_simp; ring
  have w713276 : a ^ 3 - 8 * a ≠ 0 := by
    have e : a ^ 3 - 8 * a = ((x + 1) ^ 2 + 4) * ((x + 1) ^ 4 + 16) / (x + 1) ^ 3 := by
      rw [ha']; field_simp; ring
    rw [e]; exact div_ne_zero (mul_ne_zero hA hB) (pow_ne_zero _ ht)
  have hX : x + 1 = ((x + 1) ^ 4 + 4 * (a ^ 2 - 4)) / (a ^ 3 - 8 * a) := by
    rw [eq_div_iff w713276, ha']; field_simp; ring
  have hxF : x ∈ F := by
    have e : x = ((x + 1) ^ 4 + 4 * (a ^ 2 - 4)) / (a ^ 3 - 8 * a) - 1 := by
      rw [← hX]; ring
    rw [e]
    refine F.sub_mem (F.div_mem (F.add_mem hw (F.mul_mem w905775 (F.sub_mem (F.pow_mem haF 2) w905775))) ?_)
      F.one_mem
    exact F.sub_mem (F.pow_mem haF 3) (F.mul_mem w421463 haF)
  refine ⟨hxF, ?_⟩
  have e : y = (x ^ 2 + 3) * y / (x ^ 2 + 3) := by field_simp
  rw [e]
  have w915672 : (3 : K) ∈ F := by exact_mod_cast hQ 3
  exact F.div_mem w191572 (F.add_mem (F.pow_mem hxF 2) w915672)

def d : Polynomial ℚ :=
  (Polynomial.X + 1) * (Polynomial.X ^ 2 + 3) * ((Polynomial.X + 1) ^ 2 + 4) *
    ((Polynomial.X + 1) ^ 4 + 16) * ((Polynomial.X - 1) ^ 4 + 8 * (Polynomial.X + 1) ^ 2) *
    ((Polynomial.X - 1) ^ 4 + 8 * (Polynomial.X + 1) * (Polynomial.X - 1) ^ 2 +
      32 * (Polynomial.X + 1) ^ 2) *
    ((Polynomial.X - 1) ^ 4 + 2 * (Polynomial.X + 1) * (Polynomial.X - 1) ^ 2 +
      2 * (Polynomial.X + 1) ^ 2)

end w807282

theorem w807282 : v405209 := by
  refine ⟨w807282.d, ?_, ?_⟩
  · intro h
    have := congrArg (Polynomial.eval 0) h
    norm_num [w807282.d] at this
  · rintro K _ _ F ⟨x, y⟩ hP hd hF
    simp only [w807282.d, map_mul, map_add, map_sub, map_pow, Polynomial.aeval_X,
      map_ofNat, map_one] at hd
    simp only [mul_ne_zero_iff] at hd
    obtain ⟨⟨⟨⟨⟨⟨ht, hq⟩, hA⟩, hB⟩, w831488⟩, hL2⟩, w643367⟩ := hd
    have h0 := hF 0
    have h1 := hF 1
    have h2 := hF 2
    simp only [v477196, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_two, Matrix.tail_cons] at h0 h1 h2
    exact w807282.v537254 F x y hP h0 h1 h2 ht hq hA hB w831488 hL2 w643367

end w439130.w242815
