module
public import P.M91876
public import P.M96835
public import P.M75980
public import P.M92907
public import P.M41580
public import P.M86859
public import P.M18843
public import P.M58991
public import P.M64608
public import P.M80717
public import P.M88122
public import P.M07387
public import P.M76341
public import P.M64423

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped ENNReal NNReal
namespace w883580.Field
open w357961 w903466 w904492

namespace v640539
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : w322504.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : v640539 𝔽 O M P 𝔓)

theorem w517528 (c : w569116 M) (s : O) (E : ℝ) :
    MeasureTheory.Integrable fun a => B.w630965 (c.step a) s E := by
  have h := w904492.w043232.w855786 c (fun 𝔟 => B.w630965 𝔟 s E) (B.w008922 s E)
    (B.w647888 s E)
  simpa using h

theorem w360276 (c : w569116 M) {s u : O} (w905690 : s ≠ u) (hP : s - u ∈ 𝔓) {z : M.F} {R : ℕ}
    (hz : w327685 z R) :
    c.w625229 (toF (w025540 u)) z R - z.v463997 * (c.v892529 (algebraMap O 𝔽 s, 1)).v463997 -
        ∫ a, B.w630965 (c.step a) s (2 * R) ≤
      B.v485645.b (c.v892529 (algebraMap O 𝔽 s, 1)) (B.v485645.v885041 z) := by
  classical
  set p : 𝔽 × 𝔽 := (algebraMap O 𝔽 s, 1) with w218842
  have hp : p ≠ 0 := by simp [w218842, Prod.ext_iff]
  have w615933 : s - u ≠ 0 := sub_ne_zero.2 w905690
  have hw1 : 1 ≤ B.val (s - u) := (B.w086193 (s - u) w615933 1).1 (by simpa using hP)
  set w010739 : ℝ≥0 := (B.val (s - u) : ℝ≥0) with w516914
  set w : ℝ := (B.val (s - u) : ℝ) with hw
  have w398848 : 0 < w := by rw [hw]; exact_mod_cast hw1
  have hqr : ((w010739 : ℝ≥0) : ℝ) = w := by simp [w516914, hw]
  have hm : v296260 (M.Sub Unit) = 1 := B.w136977
  set y := c.v892529 p with hy
  have w424931 : ∀ a, y.step a = (c.step a).v892529 p := fun a => w023178.w120855 _ a
  have w152392 : (Set.range y.step).Finite := by
    have hsub : Set.range y.step ⊆ (fun 𝔟 : w657597 M => 𝔟.v892529 p) '' Set.range c.step := by
      rintro _ ⟨a, rfl⟩
      exact ⟨c.step a, ⟨a, rfl⟩, (w424931 a).symm⟩
    exact (c.fin.image _).subset hsub
  set n0 := B.v485645.v885041 (w010739 • z) with w143865
  have w951778 : B.v485645.w907786 n0 = 0 := (B.v485645.w453492 (w010739 • z) 0).2.1
  have hg : (toF (w025540 u) : Matrix (Fin 2) (Fin 2) 𝔽).det ≠ 0 := by
    simp [w025540, Matrix.det_fin_two]
  set f : w657597 M → ℝ := fun 𝔟 =>
    𝔟.w625229 (toF (w025540 u)) z R - z.v463997 * 𝔟.v857391 - B.w630965 𝔟 s (2 * R) with hf
  have hI1 : MeasureTheory.Integrable fun a =>
      (c.step a).w625229 (toF (w025540 u)) z R - if a < 0 then z.v463997 else 0 :=
    w904492.w043232.w855786 c (fun 𝔟 => 𝔟.w625229 (toF (w025540 u)) z R)
      (by simp only [w904492.w043232.w968896 hg hz, w560912.w390320, w468558])
      (by simp only [w904492.w043232.w968896 hg hz, w560912.w259590])
  have hI2 := w560912.w038903 y
  have w568827 := B.w517528 c s (2 * R)
  have hfeq : (fun a => f (c.step a)) = fun a =>
      ((c.step a).w625229 (toF (w025540 u)) z R - if a < 0 then z.v463997 else 0) -
        z.v463997 * (w919496.val (y.step a) - if a < 0 then v296260 (M.Sub Unit) else 0) -
          B.w630965 (c.step a) s (2 * R) := by
    funext a
    rw [w424931 a, w322504.w230914, w657597.w453610 _ hp, hm]
    simp only [hf]
    split_ifs <;> ring
  have w513829 : MeasureTheory.Integrable fun a =>
      ((c.step a).w625229 (toF (w025540 u)) z R - if a < 0 then z.v463997 else 0) -
        z.v463997 * (w919496.val (y.step a) - if a < 0 then v296260 (M.Sub Unit) else 0) :=
    hI1.sub (hI2.const_mul _)
  have w386013 : ∫ a, f (c.step a) =
      c.w625229 (toF (w025540 u)) z R - z.v463997 * y.v463997 - ∫ a, B.w630965 (c.step a) s (2 * R) := by
    rw [hfeq, MeasureTheory.integral_sub w513829 w568827,
      MeasureTheory.integral_sub hI1 (hI2.const_mul _), MeasureTheory.integral_const_mul,
      ← w560912.w740753]
    rfl
  have hfint : MeasureTheory.Integrable fun a => f (c.step a) := by
    rw [hfeq]
    exact w513829.sub w568827
  have hgint : MeasureTheory.Integrable fun a => B.v485645.T.w605439 (B.v485645.w199037 ((c.step a).v892529 p)) n0.pt.1 := by
    have h' := w904492.w043232.w855786 (r := 0) c (fun 𝔟 => B.v485645.T.w605439 (B.v485645.w199037 (𝔟.v892529 p)) n0.pt.1)
      (by
        simp only [w657597.w166962]
        rw [B.v485645.w422231]
        exact v556251.w753899 n0.pt.2)
      (by
        simp only [w657597.w166962]
        rw [B.v485645.w557385, v556251.w286355.w389573 n0.pt.2]
        exact w951778)
    simp only [ite_self, sub_zero] at h'
    exact h'
  have w167635 : ∀ a, w * f (c.step a) ≤ B.v485645.T.w605439 (B.v485645.w199037 ((c.step a).v892529 p)) n0.pt.1 :=
    fun a => B.w870590 (c.deg a) w905690 hP hz
  have hmono : ∫ a, w * f (c.step a) ≤ ∫ a, B.v485645.T.w605439 (B.v485645.w199037 ((c.step a).v892529 p)) n0.pt.1 :=
    MeasureTheory.integral_mono (hfint.const_mul w) hgint w167635
  rw [MeasureTheory.integral_const_mul, w386013] at hmono
  have hby : B.v485645.b y n0 = ∫ a, B.v485645.T.w605439 (B.v485645.w199037 ((c.step a).v892529 p)) n0.pt.1 := by
    rw [B.v485645.w832949 y w152392 n0 w951778]
    simp_rw [w424931]
  rw [← hby] at hmono
  have w446419 : ∀ n, B.v485645.b y n = B.v485645.b y.w219048 n := fun n => by
    have h' := B.v485645.w110835 1 (-y.v463997) y n
    rw [one_smul, NNReal.coe_one, one_mul] at h'
    exact h'.symm
  have w247376 : ∀ (x : M.F) (t : ℝ≥0), B.v485645.v885041 (t • x) = B.v485645.v885041 (t • x.w219048) := by
    intro x t
    show B.v485645.w893878 (t • x).w219048 = B.v485645.w893878 (t • x.w219048).w219048
    rw [w560912.w500733, w560912.w500733, w560912.w549154 hm]
  have hy0 : y.w219048.v463997 = 0 := w560912.w432460 hm y
  have hx0 : (w010739 • z.w219048).v463997 = 0 := by rw [w560912.w064075, w560912.w432460 hm, mul_zero]
  have w094685 : (1 : ℝ≥0) ≤ w010739 := by rw [w516914]; exact_mod_cast hw1
  have w781514 : w010739⁻¹ ≤ 1 := inv_le_one_of_one_le₀ w094685
  have w890153 := w264880 B.v485645 hy0 hx0 w781514
  have w190203 : w010739 ≠ 0 := ne_of_gt (lt_of_lt_of_le one_pos w094685)
  have w985840 : w010739⁻¹ • w010739 • z.w219048 = z.w219048 := by rw [smul_smul, inv_mul_cancel₀ w190203, one_smul]
  rw [w985840] at w890153
  have e1 : B.v485645.b y n0 = B.v485645.b y.w219048 (B.v485645.v885041 (w010739 • z.w219048)) := by
    rw [w446419, w143865, w247376]
  have e2 : B.v485645.b y (B.v485645.v885041 z) = B.v485645.b y.w219048 (B.v485645.v885041 z.w219048) := by
    rw [w446419]
    have h' := w247376 z 1
    rw [one_smul, one_smul] at h'
    rw [h']
  rw [e2]
  have w239754 : ((w010739⁻¹ : ℝ≥0) : ℝ) = 1 / w := by rw [NNReal.coe_inv, hqr, one_div]
  rw [w239754, ← e1] at w890153
  calc _ = 1 / w * (w * (c.w625229 (toF (w025540 u)) z R - z.v463997 * y.v463997 -
          ∫ a, B.w630965 (c.step a) s (2 * R))) := by field_simp
    _ ≤ 1 / w * B.v485645.b y n0 := by gcongr
    _ ≤ _ := w890153

end v640539
end w883580.Field
