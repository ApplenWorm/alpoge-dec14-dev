import P.M06183
import P.M85110

set_option autoImplicit false
noncomputable section
namespace w399838.w624951.v129527
open Matrix Complex MvPolynomial w581521 w581521.w063846 w174642.B w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.H
open w581521.w624951 hiding w123946
open w581521.w624951.P
open w581521.w234091 (v778588 SL w563233 w023450 w917721 w125699 w608540 w587449 w825642)
open w581521.w234091.w801962 (w636601 w047497 w201548)
open w581521.v783488 (w122178)
open scoped IntermediateField

theorem w108230 (kf : w399838.w624951.w225665) (g : w399838.w624951.w562011) (hc : Lie.w725101) (ce : Lie.w264051) (cn : w731612) (wz : w023450) (pc : w234091.w516496)
    (hk : w234091.w678707) : w399838.w624951.w876214 := fun F D C R k hI w331580 => by
  obtain ⟨sd, -, zeta, -, c, k₀, z, y, w, -, hq, -, -⟩ := hI
  obtain ⟨θ, a1, w674330, e⟩ := (kf R sd.1).2.2.2
  have w882505 : w182391 C θ := ⟨w674330, e.ge (IntermediateField.subset_adjoin ℚ {z : ℂ | w399838.w123946 R z} zeta)⟩
  have H := (g D C c k₀ w R z θ hq w882505 e.ge).2.2
  have B := (C.base 3 three_pos dvd_rfl).1
  have w219224 : ∀ γ x, D.w825404 γ x ^ k = D.w825404 γ x ^ k₀ := by
    rcases eq_or_ne k k₀ with rfl | ne
    · exact fun _ _ => rfl
    obtain ⟨d, hd⟩ : ∃ d, ∀ γ ∈ D.w499190 3, ∀ x ∈ D.X, D.w825404 (v930430 D γ) x ^ (d + 1) = 1 := by
      have e : ∀ γ ∈ D.w499190 3, ∀ x ∈ D.X, D.w825404 (v930430 D γ) x ^ k = D.w825404 (v930430 D γ) x ^ k₀ := fun γ a x b =>
        let ⟨i, hi⟩ := Function.ne_iff.1 (B.model.ne x b)
        mul_right_cancel₀ hi (((w331580 i).2 γ a x b).symm.trans ((w854350 w i).2 γ a x b))
      rcases ne.lt_or_gt with h | h <;> obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h <;> refine ⟨d, fun γ a x b => ?_⟩ <;>
        have := e γ a x b <;> rw [add_assoc, pow_add] at this
      · exact (mul_eq_left₀ (pow_ne_zero _ (w733844 cn (v783488.w851393.w206181 a) b).1)).1 this.symm
      · exact (mul_eq_left₀ (pow_ne_zero _ (w733844 cn (v783488.w851393.w206181 a) b).1)).1 this
    obtain ⟨i₀, h0⟩ : ∃ i, w456816 C i D.y₀ ≠ 0 := Function.ne_iff.1 (B.model.ne _ w350410)
    obtain ⟨I, hI⟩ : ∃ I, w581521.w234091.v778588 c (w456816 C ∘ I) D.y₀ ≠ 0 := (wz D 3 _ _ _ three_pos dvd_rfl B c _ w350410).2
    have cs : ∀ i, ∃ a, ∀ x ∈ D.X, w456816 C i₀ x ^ d * w456816 C i x = a := fun i => by
      have f := w186267 (w233756 (w854350 w i₀) d) (w854350 w i)
      obtain ⟨P, a, b⟩ := (w.2 0 _).1 ⟨f.1, fun γ a x b => (f.2 γ a x b).trans (by
        rw [← add_one_mul, pow_mul, ← v930430, hd γ a x b, one_pow, mul_zero, pow_zero])⟩
      refine ⟨eval 0 P, fun x h => (b x h).trans ?_⟩
      rw [← zero_smul ℂ (C.θ 3 x), w406886.w145791 a, pow_zero, one_mul]
    choose a ha using cs
    haveI : IsEmpty (Fin c.N) := ⟨fun p => mul_ne_zero (pow_ne_zero _ (pow_ne_zero d h0)) hI ((w367182 c hc ce cn (F := w456816 C ∘ I) w350410
      (w233756 (w854350 w i₀) d).1.1 fun _ => (w854350 w _).1.1).symm.trans ((w072504 c (F' := fun l _ => a (I l)) (fun l => ha _)
        w350410).trans (det_eq_zero_of_column_eq_zero p.succ fun l => by simp)))⟩
    obtain ⟨G, -, e⟩ := v099498 c hc ce w350410
    have e1 : D.pm D.y₀ = 0 := e.symm.trans (Matrix.ext fun i j => by simp [mul_apply])
    have e2 : (D.v132842 D.y₀)ᵀ * w825663 D.L ℂ * 1 = 0 := w307637 fun u v => by
      rw [← v783488.w505966.w156724, ← v783488.w505966.w201046, e1]; simp
    rw [mul_one, ((isUnit_iff_isUnit_det _).2 (w450018 (D := D))).mul_left_eq_zero, transpose_eq_zero] at e2
    simp [w063846.w825404, e2]
  refine ⟨θ, a1, w674330.isAlgebraic.extendScalars Int.cast_injective, fun σ x x' x'' u v α β e a b m m' l i j => ?_⟩
  obtain ⟨β', -, l', -, U⟩ := hk D D (w234091.w964141 C) (w234091.w964141 C) σ α x x' x'' u v (pc D D C C) a m m'
  obtain ⟨u', m₁, w136914⟩ := C.inv _ _ _ _ m
  have c1 : w234091.w966720 u := (C.wf _ _ _ _ m).2.2.2.1
  have c2 : w234091.w966720 v := (C.wf _ _ _ _ m').2.2.2.1
  have := w234091.w254000 (v := fun _ => 1) fun N p => w234091.w641549 (w136914 N p)
  rw [w234091.w001372, w234091.w762015] at this
  obtain rfl : β = β' := w234091.w230366 (by
    rw [← mul_one (w234091.w693447 β), ← this, ← mul_assoc, ← (w234091.w394899 c1 c2).1 l, (w234091.w394899 c1 c2).1 l', mul_assoc, this, mul_one])
  obtain ⟨M, p, U⟩ := U 3 three_pos
  obtain ⟨s, s0, t, -⟩ := H σ u α β M e a b p (fun y y' r => (U y y' r).imp fun _ => And.left) x x' ⟨u, m, w608540⟩
  rw [w219224, w219224, ← div_div, ← div_div, map_div₀]
  exact ((congrArg₂ (· / ·) (t i).2 (t j).1).trans (mul_div_mul_left _ _ s0)).symm

end w399838.w624951.v129527
