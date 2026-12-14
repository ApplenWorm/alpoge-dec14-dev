import P.M05329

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

theorem w305617 (h : w060560 H g) (f : A →+* B) : w060560 H (g.map f) := ⟨w468587 h.1 f, fun F _ f' => h.2 F (f'.comp f)⟩
theorem w051850 (h : w060560 H g) (h' : w060560 H g') : w060560 H (g * g') := ⟨(w939312 (w743603.2 h.1) (w743603.2 h'.1)).1, fun F _ f => by
  rw [Matrix.map_mul]; exact mul_mem (h.2 F f) (h'.2 F f)⟩
theorem w435398 (γ : w753623 H A) (h : w060560 H g) : w060560 H g⁻¹ := ⟨(w860305 (w743603.2 h.1)).1, fun F _ f => by
  rw [w769529 (w433939 (w743603.2 h.1))]; exact w790433 (γ.map f).tow161820 (h.2 F f)⟩
theorem w328044 {φ : A →+* A} {ψ : B →+* B} {f : A →+* B} (e : ψ.comp f = f.comp φ) : (g.map φ).map f = (g.map f).map ψ :=
  Matrix.ext fun _ _ => (DFunLike.congr_fun e _).symm
theorem w128290 {φ : A →+* A} {ψ : B →+* B} {f : A →+* B} (e : ψ.comp f = f.comp φ) (h : w686899 p k (g.map φ * g') g) :
    w686899 p k ((g.map f).map ψ * g'.map f) (g.map f) := by
  rw [← w328044 e, ← Matrix.map_mul]; exact w745825 h f
theorem v761929 (w410163 : w258687) (w788783 : w371044 p W) (γ : w753623 H J.S) (w : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) (I : w387077 p H μ σ 0 a J) {u h : w427199 n J.S}
    (w109143 : w231902 H (w476069.w095070 ⊤ μ) u) (e : I.c.G = w237790 p H μ _ * u) (w877789 : w231902 H (w476069.w095070 ⊤ μ) h) (ih : w060560 H h)
    (s : w686899 p k (h.map I.c.φ * u) h) : ∃ I' : w387077 p H μ σ k a J, I'.x = I.x ∧ I'.e = h * I.e := by
  obtain ⟨-, d, -, ch, -⟩ := w410163 p W m J w788783
  have ht : ∀ i, J.t i = I.c.t i := fun i => (I.w541791 i).2.symm
  have hd : ∀ i f, I.c.d i f = d i f := fun i f =>
    (ch _ (.id _) _ J.pad.2.toIsHausdorff f).trans (by simp [ht, I.ok.1.dt])
  have a' := w939312 (w939312 (w179757 w877789 I.c.φ) w109143) (w860305 w877789)
  have e' := nonsing_inv_mul_cancel_right h (h.map I.c.φ * u) (w433939 w877789)
  have cm : w697109 I.c.φ I.c.G (w237790 p H μ _ * (h.map I.c.φ * u * h⁻¹)) h := by
    rw [w697109, mul_assoc, e', e, ← mul_assoc, w356125 (w179757 w877789 _), mul_assoc]
  obtain ⟨A', ok, fl⟩ := v386819 γ w I.ok.1 (fun x δ f => by simpa only [hd, ← ht] using ch _ x δ J.pad.2.toIsHausdorff f) w877789.1
    (w710962 w877789) ⟨_, w743603.2 a'.1, rfl⟩ cm
  obtain ⟨G₀, fb, c⟩ := I.fr.2.2.2
  exact ⟨⟨I.x, ⟨I.c.t, I.c.d, A', I.c.φ, w237790 p H μ _ * (h.map I.c.φ * u * h⁻¹)⟩, h * I.e,
     I.w541791, ⟨ok, I.ok.2.1, _, a', w102750 (w433939 w877789) (by rw [e', one_mul]; exact s), rfl⟩, w051850 ih I.fr.1,
    w318516 (w710962 w877789) I.fr.2.1, fun δ => (w394610 (I.fr.2.2.1 δ) h).trans ((congrArg (· * I.e) (fl (.id _) δ)).trans (mul_assoc _ _ _)),
    G₀, fb, by rw [w697109, ← mul_assoc, show _ * h = _ from cm, mul_assoc, show _ * I.e = _ from c, Matrix.map_mul, mul_assoc]⟩, rfl, rfl⟩
theorem v224196 (el : w760503) (w910061 : w748115) (hc : c < p) (κ : w313887 H c) (w788783 : w371044 p W) (σ : W →+* W) {π : R →+* B} (w368920 : w377851 p π) (Q : w590302 p B)
    {φ ψ} (l : Lift p ψ) (e : ψ.comp π = π.comp φ) {u : w427199 n R} {h : w427199 n B} (w877789 : w231902 H (w476069.w095070 ⊤ μ) h) (ih : w060560 H h)
    (s : w686899 p (k + 1) (h.map ψ * u.map π) h) (P : w590302 p A) (q : (w584435 p A).IsPrime) (j : W →+* A) {z z' : B →+* A}
    (x : z.comp π = z'.comp π) : ∃ g ∈ w619142 H μ σ, w686899 p (k + 1) (h.map z') (g.map j * h.map z) := by
  obtain ⟨T, _, i, i', PT, e1, y, w606797⟩ := w910061 p R B B π w788783.1 Q w368920 π Q.1
  obtain ⟨χ, l', c1⟩ := w914689 el w788783.1 PT e1 l
  have c2 : χ.comp i' = i'.comp ψ := w437747 el w788783.1 Q w368920 PT l l' e (by
    rw [y, ← RingHom.comp_assoc, c1, RingHom.comp_assoc, e, RingHom.comp_assoc])
  obtain ⟨w, ⟨rfl, rfl⟩, -⟩ := w606797 A z z' P.2 x.symm
  obtain ⟨f, w975834, w825404, w160708⟩ : ∃ f, w231902 H (w476069.w095070 ⊤ μ) f ∧ w060560 H f ∧ f * h.map i = h.map i' := ⟨_, w939312 (w179757 w877789 i') (w860305 (w179757 w877789 i)),
    w051850 (w305617 ih i') (w435398 (κ.w858857 T (w858303 w788783.1 hc (v511422 PT))).1 (w305617 ih i)),
    nonsing_inv_mul_cancel_right _ _ (w433939 (w179757 w877789 i))⟩
  have s2 := w128290 c2 s
  rw [← w160708, Matrix.map_mul, mul_assoc, show (u.map π).map i' = (u.map π).map i from
    Matrix.ext fun _ _ => DFunLike.congr_fun y _] at s2
  have := w102750 (w433939 (w179757 w877789 i)) (w861308 (w942315 w655861 (w839970 (w128290 c1 s))) s2)
  choose t ht using fun r r' => w120045 w788783.1 PT.1 l' w q (k + 1) _ (Ideal.mem_span_singleton.1 (this r r'))
  obtain ⟨g, hg, e⟩ := w646542 w788783.1 hc κ σ w788783.2.1 w788783.2.2.1 j P q (w179757 w975834 w) (w305617 w825404 w) (z := of t)
    fun r r' => Ideal.mem_span_singleton.2 (ht r r')
  refine ⟨g, hg, w861308 ?_ (w942315 e w655861)⟩
  rw [show h.map (w.comp i') = (h.map i').map w from rfl, ← w160708, Matrix.map_mul]; exact w655861

theorem w544316 (h : w476069.w781405) (h' : w476069.w275654) (ex : w870515) (el : w760503) (w910061 : w748115) (cl : w943314) (e1 : w842124) (w694113 : w258687) (fb : w920562) : w505211 :=
    fun n l H s => by
  obtain ⟨c, c0, κ, w384715⟩ := w346712 h h' s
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
