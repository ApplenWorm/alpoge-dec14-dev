import P.M15574
import P.M86607
import P.M31634
import P.M23623
import P.M32157
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.A
open Matrix w063846 K
open w933418 (w940399 v159054 v083616 w467740 w605271 w289150)
variable {D : w063846} {C : D.v410370} {p d : ℕ} [Fact p.Prime] {e : w579524 D C p} {P Q T : w300491 e} {y y' : w295602 D.n ℝ} {α : w427199 D.n ℚ}
  {a a' η : w427199 D.n (w119390 p)} {c c' : w289150 e.w C e.s 3} {h h' : w427199 e.s.N ℂ}
variable (h3 : 3 < p)
include h3
omit h3
theorem w880940 (grp : w843167) (w303724 : w201125) (w644784 : w460388) (w895915 : w557007) (w213413 : w181655) (fb : w010274) (w451289 : w476069.w318497) : w450873 := fun D C g w996693 => by
  obtain ⟨c1, -, grp⟩ := grp D C g w996693
  obtain ⟨c2, -, w303724⟩ := w303724 D C g w996693
  obtain ⟨w915672, -, w213413⟩ := w213413 D C g w996693
  obtain ⟨w905775, -, fb⟩ := fb _ _ g.H g.hH.1
  obtain ⟨w383179, -, w451289⟩ := w451289 _ _ g.H g.hH.1
  refine ⟨c1 + c2 + w915672 + w905775 + w383179 + 3, by omega, fun p _ e he hc => ?_⟩
  obtain ⟨w979360, G2, w792351, -⟩ := grp p e he (by omega)
  replace w303724 := w303724 p e he (by omega)
  replace w213413 := w213413 p e he (by omega)
  subst he
  have h3 : 3 < p := by omega
  have n := w283741 w792351
  refine ⟨fun P o => ?_, fun P Q => ⟨w237871, fun r => ⟨w178935 h3 r, fun T t => t.elim (w436521 h3 r) fun t => ?_,
    fun η => w208219 h3 n r⟩⟩, fun P c x h u => ⟨fun η g => ?_, fun Q c' x' h' r v => ?_, fun x' t => w496615 h3 u (w078764.1 t),
      fun Q => w169192 h3 u, fun η g c' x' h' v => ?_⟩⟩
  · obtain ⟨y, a, u, k⟩ := n _ o.2 P.y
    obtain ⟨c, m, x, E, w⟩ := w511153 (u.w583643 o.1)
    obtain ⟨F, v⟩ := w463005 (P := (⟨y, a, (1 : w427199 e.s.N ℂ) * E⟩ : w300491 e)) u
    have t := w373776 m v k w
    refine ⟨w583579 u u k (w669257.v419109 (u.w583643 o.1)), ⟨F, c, x, t⟩, ?_, fun η => w468591 h3 n o⟩
    obtain ⟨x', w733626⟩ := w462014 w644784 w895915 e.toLoc c.t ⟨c.w589363, c.w619158⟩ c.w368920 x
    obtain ⟨Q, ⟨_, _, s, s', j, r⟩, t'⟩ := w496615 h3 t w733626 ((1 : w427199 e.s.N e.K).map e.K.subtype)
    obtain ⟨⟨φ, l⟩, ok⟩ := w213413 3 c m
    obtain ⟨-, w857491, -, w384715, -⟩ := w644784.2 p e.toLoc
    obtain ⟨⟨G, f, -⟩, wn⟩ := fb ⊤ p e.μ v387606 (by omega) (w569586 _) _ _ _ (ok φ l).1 _ e.w836620 x' w857491 w384715
    obtain ⟨g, ⟨⟨i, -⟩, -⟩, rfl⟩ := (wn G f).1
    refine ⟨Q, (p : e.K) • ((w237790 p e.H e.μ e.W * g).map e.W.subtype)⁻¹, w583579 (w623584 s :) (w623584 s') j r, one_mem _, c, x', t', φ, _, l,
      f, ?_⟩
    rw [Matrix.map_one _ (map_zero _) (map_one _), mul_one, smul_mul_assoc, nonsing_inv_mul]
    rw [← isUnit_iff_isUnit_det, Matrix.map_mul, w237790, diagonal_map (map_zero _)]
    refine .mul (isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i => ?_)) (i.map e.W.subtype.mapMatrix)
    rw [map_pow, map_natCast, ← e.hϖ]
    exact e.ϖ.isUnit.pow _
  · obtain ⟨_, _, s, s', j, r⟩ := r
    exact ⟨_, _, s, v475396 (w237871 t) s', j, r⟩
  · obtain ⟨y, a, E, w, k, o⟩ := w506488 u
    exact w922289 h3 n u.1 (w344974 w η) (w893178 k.1 (G2 g)) o
  · obtain ⟨x'', h'', s, t⟩ := w622779 h3 u r v
    exact ⟨x'', h'', s, w078764.2 t⟩
  obtain ⟨y, a, E, w, k, o⟩ := w506488 u
  obtain ⟨y', a', E', w', k', o'⟩ := w506488 v
  obtain ⟨d, cd, α, hk, (rfl : y' = v159054 α y), (rfl : a' = w342685 p α * (a * η)), f⟩ := v475396 (w237871 (w344974 w η)) w'
  obtain ⟨j, -, fl, t⟩ := w317807 h3 u.1 v.1 cd hk o o'
  have w492569 : ∀ k ∈ w784683 D p 3, k ∈ e.w611110 := fun k u => ⟨1, 1, k, u, w150567, by rw [w410623, one_mul],
    fun _ _ _ _ E _ => ⟨1, one_mem _, by rw [w501138, Matrix.mul_one, Matrix.one_mul]⟩⟩
  have I := (w979360 e.w611110 (.inl (.inr rfl))).2
  have s := (I _ (w492569 a k)).2.2 η g
  obtain ⟨d₀, α₀, κ, k₀, hk₀, f₀, w857745⟩ := (I _ (w492569 _ k')).2.2 _ (I _ s).2.1
  rw [mul_assoc, w282462 h3 (G2 s), mul_one] at f₀
  obtain ⟨g₁, m₁, e₁⟩ := w857745 c u.1 x y E o
  obtain ⟨g₂, m₂, e₂⟩ := w303724 _ _ (w138600 (w991288 hk₀) hk) (by rwa [w439922, f₀, ← mul_assoc, w753809 hk₀, one_mul]) c u.1 x y E o
  obtain ⟨g₃, m₃, rfl⟩ := e.w369873.w857745 3 3 c u.1 c' v.1 _ _ _ _ _ _ o o'
  refine ⟨j.map e.w.V.subtype, (w451289 ⊤ ℂ e.w.V (w692178 e.toLoc (by omega)) _ ?_).1 fun i i' => (j i i').2, fun i i' l => ?_,
    w458016 o (f.symm.trans ((Matrix.mul_assoc _ _ _).trans (by rw [t, Matrix.mul_assoc])))⟩
  · rw [w458016 o (t.symm.trans (show _ = g₃ * (g₁ * g₂) * E by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, ← e₂, ← Matrix.mul_assoc g₁, ← e₁, Matrix.mul_assoc, ← w728465,
        ← mul_assoc, w518282 hk₀, one_mul]))]
    exact mul_mem m₃ (mul_mem m₁ m₂)
  · have := e.hH.2.2 i
    have := e.hH.2.2 i'
    exact (congrArg e.w.V.subtype (fl i i' (Fin.lt_def.2 (by omega)))).trans (map_zero _)
end w581521.w380013.A
