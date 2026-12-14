import P.M51998
import P.M86607
import P.M73077
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w556393.w570399
open Matrix w380013 w380013.w559729
open w692049 (w555103)
open Lie (v298013)
open w476069 (G w681938 w753623)
open Ideal (span)
open Ideal.Quotient (mk)
variable {n l p c k : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B : Type} [CommRing A] [CommRing B] {g g' g'' : w427199 n A}
variable {m : ℕ} {R W : Type} [CommRing R] [CommRing W] {σ : W →+* W} {a : w151962 n m R} {U J : w798693 p W m}
theorem w915748 (h : w476069.w271660) (h' : w476069.w259636) (ex : w870515) (el : w760503) (w910061 : w748115) (cl : w500482) (e1 : w842124) (w694113 : w258687) (fb : w010274) : w335568 :=
    fun n l H s => by
  obtain ⟨c, c0, κ, w384715⟩ := w297172 h h' s
  obtain ⟨c₁, -, cl⟩ := cl n l H s
  obtain ⟨c₂, -, fb⟩ := fb n l H s
  refine ⟨c + c₁ + c₂, by omega, fun Λ p μ hp hc w m R _ a ok W _ hΛ σ U w788783 w811440 I k hu => ?_⟩
  rcases k with _ | k
  · exact ⟨U, I, .id _, ⟨⟨rfl, fun _ => rfl⟩, rfl, .id _, fun _ => id⟩, fun _ _ _ y _ _ _ _ _ _ _ _ _ _ =>
      ⟨y, ⟨rfl, w305214⟩, fun _ z => z.1⟩, fun _ _ _ _ _ _ _ => ⟨1, ⟨one_mem _, w823280 σ⟩, w305214⟩⟩
  obtain ⟨pl, cn⟩ := (cl Λ p μ hp (by omega) w m R a ok W hΛ σ U w788783 w811440).2 0 I
  replace fb := fb Λ p μ hp (by omega) w m R a ok
  replace hc : c < p := by omega
  have γ : ∀ {T : Type} [CommRing T], w590302 p T → w753623 H T := fun P => (κ.w858857 _ (w858303 hp hc (v511422 P))).1
  obtain ⟨u, w109143, -, w659517⟩ := I.ok.2.2
  obtain ⟨B, _, i, ψ, g, b⟩ := w494780 ex el hp hc κ w384715 U.pad I.ok.1.pad.2 w109143 (hu u w659517) k
  let V : w798693 p W m := ⟨B, i.comp U.j, fun r => i (U.t r), b.pad, MvPolynomial.comp_eval₂Hom U.j U.t i ▸ w972601 U.w368920 b.w368920⟩
  obtain ⟨-, -, -, -, loc, r, ε, co, pr⟩ := e1 p W m V w788783
  obtain ⟨η, w449444, hη⟩ := v252668 hp hc κ b.pad b.aut.1 co pr
  obtain ⟨J, π, hm, un, w592866, w537118, ub⟩ := loc η
  have hm' : w954675 U J (π.comp i) := hm
  obtain ⟨I', -, x', e', φ', G', -⟩ := pl J _ hm'
  have w283166 : I'.c.φ.comp π = π.comp ψ := w437747 el hp b.pad b.w368920 J.pad b.w384715 I'.ok.1.pad.2 b.w067924 φ'
  have w583643 : w060560 H (g.map π) := ⟨w468587 b.aut.1 π, fun F _ f => (hη F (f.comp π)).1 (un.map f).ne_zero⟩
  have sl := w128290 w283166 b.eq
  obtain ⟨I₁, x₁, e₁⟩ := v761929 w694113 w788783 (γ J.pad) w I' (w179757 (w179757 w109143 i) π) (by rw [G', w659517, Matrix.map_mul, w449680]; rfl)
    (w179757 b.aut π) w583643 sl
  have ev : ∀ {T : Type} [CommRing T] (z : J.S →+* T), I₁.e.map z = g.map (z.comp π) * I.e.map (z.comp (π.comp i)) := fun z => by
    rw [e₁, e', Matrix.map_mul]; rfl
  refine ⟨J, I₁, π.comp i, ⟨hm', x₁.trans x', (w059297 π b.pad.2 J.pad.2 (.of_surjective _ fun y => ?_)).comp b.fin, fun y d => ?_⟩,
    fun A _ φ y G _ θ P l f w583220 w089370 ⟨v, w691979, w628036, eq⟩ cm => ?_, fun A _ z z' P q e => ?_⟩
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨x, j, d⟩ := w592866 y
    rw [un.mul_left_cancel ((map_mul π η η).symm.trans ((congrArg π w449444).trans (mul_one _).symm)), one_pow, one_mul] at d
    exact ⟨x, (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 d)).symm⟩
  · obtain ⟨j, d⟩ := w537118 (i y) d
    refine Ideal.mem_span_singleton.1 ((e1 p W m U w788783).2.1 ?_)
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro Q ⟨le, q⟩
    obtain ⟨F, _, _, f, rfl⟩ := w809121 Q q
    have z := (map_natCast f p).symm.trans (le (Ideal.mem_span_singleton_self _))
    obtain ⟨f, rfl, t⟩ := b.w020667 F f z
    have := w044465 z f _ (Ideal.mem_span_singleton.2 d)
    rw [map_mul, map_pow] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ ((hη F f).2 z t))
  · subst eq
    have d := w433939 (w179757 (w743603.2 w583220.1) φ)
    have w093081 := (cn A φ y G P l f).1 (nonsing_inv_mul_cancel_left _ G d ▸ w318516 (v165967 (w384863 w089370 φ) d)
      (cm ▸ w318516 (w318516 w528111 (w710962 w691979)) w089370))
    obtain ⟨G₀, f₀, c₀⟩ := I.fr.2.2.2
    obtain rfl : G = G₀.map y := (fb A φ _ P l).1.unique f (w381010 f₀ y w093081)
    have w140793 := w305617 I.fr.1 y
    have de := w433939 (w743603.2 w140793.1)
    obtain ⟨θ, i', f', rfl⟩ : ∃ θ', w060560 H θ' ∧ w925180 H μ θ' ∧ θ' * I.e.map y = θ := ⟨_, w051850 w583220 (w435398 (γ P) w140793),
      w318516 w089370 (v165967 (w384863 I.fr.2.1 y) de), nonsing_inv_mul_cancel_right _ _ de⟩
    have c₁ : w697109 φ (w237790 p H μ A * u.map y) (w237790 p H μ A * v) θ := w165959 de (by
      rw [mul_assoc, show _ * (θ * _) = _ from cm, Matrix.map_mul, mul_assoc, ← w328044 w093081.symm, ← Matrix.map_mul (f := y),
        ← show _ * I.e = _ from c₀, w659517, Matrix.map_mul, Matrix.map_mul, w449680, mul_assoc (θ.map φ)])
    have w482932 : w231902 H (w476069.w095070 ⊤ μ) θ := ⟨i'.1, w561670 w P (w179757 w109143 y) w691979 f' c₁⟩
    rw [w697109, ← mul_assoc, ← w356125 (w179757 w482932 φ), mul_assoc, mul_assoc] at c₁
    obtain ⟨z, ⟨rfl, w020316⟩, w872534⟩ := b.un A φ y θ P l w093081.symm w482932 w305214 (by
      rw [← w771491 P.1 c₁]; simpa only [one_mul] using w942315 w628036 (w655861 (g := θ)))
    obtain ⟨t, rfl, w753228⟩ := ub A z P.2 (by
      by_contra z0
      obtain ⟨M, hM, z0⟩ := exists_max_ideal_of_mem_nonunits z0
      obtain ⟨F, _, _, f, rfl⟩ := w809121 M hM.isPrime
      have p0 := (map_natCast f p).symm.trans (w405014 P hM)
      exact (hη F (f.comp z)).2 p0 (Set.mem_of_eq_of_mem (w391789 w020316 p0) (i'.2 F f)) z0)
    refine ⟨t, ⟨rfl, by rw [ev]; exact w942315 w020316 w655861⟩, fun t' ⟨w223984, y2⟩ => w753228 _ (w872534 _ ⟨w223984, ?_⟩)⟩
    rw [ev, w223984] at y2
    exact w102750 de y2
  · obtain ⟨f, hf, t⟩ := v224196 el w910061 hc κ w788783 σ ((w694113 p W m U w788783).1 J _ hm') J.pad I'.ok.1.pad.2 φ' (w179757 b.aut π) w583643 sl P q (z.comp J.j) e
    exact ⟨f, hf, by rw [ev, ev, ← e, ← mul_assoc]; exact w942315 t w655861⟩
end w581521.w556393.w570399
