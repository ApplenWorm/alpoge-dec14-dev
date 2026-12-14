import P.M52151
import P.M82021
import P.M55249
import P.M90061
import P.M56379

namespace w595962.v274497

open w242173.K w123946 Matrix w807688 NumberField Height Module w544855 v240081 w439130.w611278.v274497
open scoped Polynomial AlgebraicGeometry

namespace w498715

open MvPolynomial

theorem dependent [Algebra w340002 ℂ] {G M : ℕ} {L : w870640} [NumberField L] (z : w644027 G M L) (hz : z.i = v929462 L)
    (M₀ : M ≠ 0) (hM : 4 * (w100696 G 4).factorial ∣ M) : v834387 (w632358 z.Ω) G := by
  intro e
  set d := w100696 G 4
  have hN : Even 4 := by decide
  obtain ⟨Q, w828684, hQ, w573381⟩ := v834990.w261796 z.w499241 hN four_ne_zero e
  obtain ⟨ρ, rfl⟩ := v834990.w354140 d Q hQ
  obtain ⟨y, hy⟩ : ∃ y, eval y (∑ m, C (ρ m) * ∏ j, X (m j) : MvPolynomial _ ℂ) ≠ 0 := by
    by_contra! h
    exact w828684 (MvPolynomial.funext fun y => by simpa using h y)
  choose x hx hh using w692273 G 4 M L z M₀ (dvd_of_mul_right_dvd hM)
  have h0 := logHeight_nonneg z.y
  have value : ∀ (w : (Fin d → Option (Option (Fin G))) → ℂ) l,
      ∑ m, w m * ∏ j, v779970 4 z.Ω (v422919 M l) (e (m j)) = 0 ↔
        ∑ m, w m * z.i (∏ j, x l (e (m j))) = 0 := fun w l => by
    obtain ⟨c, c0, hc⟩ := hx l
    rw [← mul_eq_zero_iff_left (pow_ne_zero d c0) (b := ∑ m, w m * z.i _), Finset.mul_sum, hc]
    simp [Finset.prod_mul_distrib, mul_left_comm]
  obtain ⟨v, v1, v2, -, -⟩ := v834990.w696618 z.i (fun l (m : Fin d → _) => ∏ j, x l (e (m j)))
    (mul_nonneg d.cast_nonneg h0)
    (fun l => (v834990.w465102 fun _ => x l ∘ e).trans (by
      simpa using mul_le_mul_of_nonneg_left ((logHeight_comp_le _ _).trans (hh l)) d.cast_nonneg))
    (fun m => ∏ j, y (m j)) ρ (fun l => (value ρ l).1 (by simpa using w573381 (v422919 M l))) (by simpa using hy)
  refine ⟨∑ m, C (algebraMap L w340002 (v m)) * ∏ j, X (m j), d, fun hP => v2 ?_, ?_, fun b => ?_⟩
  · have := congrArg (aeval y) hP
    simp only [map_sum, map_mul, aeval_C, map_prod, aeval_X, map_zero] at this
    simpa [hz, v929462] using this
  · exact IsHomogeneous.sum _ _ _ fun m _ => IsHomogeneous.C_mul (by
      simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X w340002 (m j)) _
  · have := v834990.w596874 w111656 z.w499241 hN M₀ hM e (fun m => z.i (v m))
      (fun l => (value _ l).2 (by simpa using congrArg z.i (v1 l))) ((4 : ℝ) • b)
    simp only [map_sum, map_mul, aeval_C, map_prod, aeval_X, Function.comp_apply]
    simpa [hz, v929462, w632358, w871485] using this

end w498715

theorem w197307 : w195693 := by
  intro _ G M L _ z hz M₀ hM
  refine ⟨?_, w498715.dependent z hz M₀ hM⟩
  exact v834990.w445927 (p := v779970 4 z.Ω) (v761929 4 z.Ω) (v834990.w031822 z.w499241 (by decide) id)
    (fun n Q => w602587 G 4 n z.Ω Q z.w499241)
    fun a => Function.ne_iff.1 (w117025 four_ne_zero (by decide) z.Ω z.w499241 a)

end w595962.v274497
