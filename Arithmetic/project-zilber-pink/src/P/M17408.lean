import P.M81918
import P.M71544
import P.M15518
import P.M78420
import P.M62028

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w624951.Q
open Matrix Complex Filter Topology w581521.w964983 w581521.w964983.P w581521.w234091.Ab w581521.H w581521.w624951.P
open w581521.L (w764984 w926741)
open w581521.w234091 (v778588)
variable {D : w063846} {g g' : w427199 D.n ℝ}

theorem w810415 (g g' : w427199 D.n ℝ) : (g * g').map ofReal = g.map ofReal * g'.map ofReal := Matrix.map_mul (f := ofRealHom)
theorem w310978 (e : g * g' = 1) : g.map ofReal * g'.map ofReal = 1 := by
  rw [← w810415, e, Matrix.map_one _ ofReal_zero ofReal_one]
theorem w562004 (h : w379299 D g) (h' : w379299 D g') : w379299 D (g * g') :=
  ⟨⟨by rw [det_mul]; exact h.1.1.mul h'.1.1, L.w954675.mul h.1.2 h'.1.2⟩, fun y m => by
    rw [← mulVec_mulVec]; exact h.2 _ (h'.2 y m)⟩
theorem w671750 (a : N.v298013 D g) (x y : w295602 D.n ℝ) : D.co (g *ᵥ x) (g *ᵥ y) = g.map ofReal *ᵥ D.co x y := by
  have u := (w556210 a).1
  have p := w595873 a
  have c := L.w801708 g x
  generalize g.map ofReal = G at u p c
  have q : ∀ y, G * (1 - D.pm y) = (1 - D.pm (g *ᵥ y)) * G := fun y => by rw [mul_sub, sub_mul, p, mul_one, one_mul]
  have e : D.pm (g *ᵥ y) * D.pm (g *ᵥ x) + (1 - D.pm (g *ᵥ y)) * (1 - D.pm (g *ᵥ x)) =
      G * (D.pm y * D.pm x + (1 - D.pm y) * (1 - D.pm x)) * G⁻¹ := by
    rw [mul_add, ← mul_assoc, ← mul_assoc, p, q, mul_assoc _ G, mul_assoc _ G, p, q, ← mul_assoc, ← mul_assoc, ← add_mul,
      mul_nonsing_inv_cancel_right _ _ u]
  rw [w063846.co, w063846.co, e, c, mulVec_mulVec (v337716 x), ← p, Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv _ u,
    mulVec_smul]
  simp only [mulVec_mulVec, mul_assoc, nonsing_inv_mul_cancel_left _ _ u]
theorem w795199 (x : w295602 D.n ℝ) : D.co x x = 0 := by
  have : D.w046811 x *ᵥ v337716 x = 0 := L.w567354 _
  rw [w063846.co, show D.pm x *ᵥ v337716 x = 0 by
    rw [w063846.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, this]; simp, mulVec_zero, smul_zero]

theorem w399128 (cn : w731612) (w457948 : v783488.v824674) : w051868 := by
  intro D c y hy
  obtain ⟨-, -, -, -, w499379⟩ := w457948 D c
  obtain ⟨h, h', a, a', u, rfl⟩ : ∃ h h', w379299 D h ∧ w379299 D h' ∧ h * h' = 1 ∧ y = h *ᵥ D.y₀ := by
    obtain ⟨Y, -, -, e⟩ := (w764984 _ _ _ D.mem).2.2.2.2.2.1 y hy
    exact ⟨_, _, L.w445618 D Y, ((cn D).2.1 _ (L.w445618 D Y)).1, mul_nonsing_inv _ (L.w445618 D Y).1.1, e⟩
  have u' := mul_eq_one_comm.1 u
  obtain ⟨G, g1, g2⟩ := v099498 c w764984 w926741 w350410
  have pb := c.op.2.2.2.2
  rw [pb] at g1 g2
  obtain ⟨m0, p0, z⟩ := c.bij.2 _ w350410
  rw [c.op.2.2.2.1 (z.trans ((w795199 _).trans (mulVec_zero _).symm))] at m0 p0
  have nb := (c.op.1.eventually_mem m0).mono c.bij.1
  have w464246 : ∀ f : w902096 D, AnalyticOnNhd ℂ (fun v => f.1 (h *ᵥ c.pt v)) c.Ω := fun f =>
    (w499379 _).1 (w342029 c w764984 w926741 a f.2).1
  obtain ⟨t, ht⟩ : ∃ t : w902096 D →ₐ[ℂ] w456352 c.N, ∀ f v, (t f).1 v = f.1 (h *ᵥ c.pt v) :=
    ⟨⟨⟨⟨⟨fun f => ⟨_, w464246 f 0 m0⟩, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩, fun _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : w902096 D, E.1 = D.w825404 (h'.map ofReal) := ⟨⟨_, w006277 cn _⟩, rfl⟩
  have e1 : ∀ x ∈ D.X, E.1 (h *ᵥ x) * D.w825404 (h.map ofReal) x = 1 := fun x m => by
    rw [hE, ← (w692588 cn a m).2, w310978 u', w827375 cn m]
  obtain ⟨A, _, _, R, π, w293545, lo, eq, r, sub⟩ := w686596 c.N
  have w857491 : ∀ k f, π.comp t E ^ k * π.comp t f = π (t (E ^ k * f)) := fun k f => by
    rw [← map_pow, ← map_mul]; rfl
  have w733208 : ∀ f, R.ev (π.comp t f) = f.1 (h *ᵥ D.y₀) := fun f => (r _).1.trans ((ht f 0).trans (by rw [p0]))
  refine ⟨A, _, _, R, π.comp t, π.comp t E, h.map ofReal * c.B, G * h'.map ofReal, w293545, lo, ?_, ?_,
    (w733208 E).trans_ne (left_ne_zero_of_mul_eq_one (e1 _ w350410)), fun f => ⟨w733208 f, ?_⟩, fun k f w hw => ?_, fun g i e => ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ _ c.B, w310978 u', Matrix.one_mul, g1]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc c.B, g2, ← mul_assoc, w595873 a.1, mul_assoc, w310978 u, mul_one]
  · rw [← map_zero π]
    refine (eq _ _).trans ⟨fun s x m => ?_, fun s => nb.mono fun v m => (ht f v).trans (s _ (a.2 _ m.1))⟩
    have := (w464246 f).eqOn_zero_of_preconnected_of_eventuallyEq_zero c.op.2.1.isPreconnected m0
      (s.mono fun v e => (ht f v).symm.trans e) (c.bij.2 _ (a'.2 x m)).1
    beta_reduce at this
    rwa [(c.bij.2 _ (a'.2 x m)).2.1, mulVec_mulVec, u, one_mulVec] at this
  · simp only [w857491]
    rw [show (R.w874362 fun i => π (t (E ^ k * f i))) = π.mapMatrix (of fun i => Fin.cons (t (E ^ k * f i))
      fun p => w396367 p (t (E ^ k * f i))) from Matrix.ext fun i j => Fin.cases rfl (fun p => (r _).2 p) j, ← AlgHom.map_det]
    refine (eq _ _).2 (nb.mono fun v m => (ht _ v).trans (Eq.trans ?_ ((ev v).map_det _).symm))
    have s := w505257 c w764984 w926741 a m.1 (w342029 c w764984 w926741 a (E ^ k).2).1 fun i => (f i).2.1
    have s' : v778588 c (fun i x => (E ^ k).1 (h *ᵥ x) * (f i).1 (h *ᵥ x)) (c.pt v) = ((ev v).mapMatrix (of fun i =>
        Fin.cons (t (E ^ k * f i)) fun p => w396367 p (t (E ^ k * f i)))).det := congrArg det (Matrix.ext fun i j =>
      Fin.cases (ht (E ^ k * f i) v).symm (fun p => congrArg₂ (fun F w => fderiv ℂ F w (Pi.single p 1))
        (funext (ht (E ^ k * f i))).symm m.2) j)
    rw [← s']
    rw [← hw] at s
    change _ = (E.1 (h *ᵥ c.pt v) ^ k) ^ (c.N + 1) * _ at s
    change E.1 (h *ᵥ c.pt v) ^ ((c.N + 1) * k + 1) * w.1 (h *ᵥ c.pt v) = _
    rw [pow_succ, mul_comm _ k, pow_mul, mul_right_comm, ← s, mul_assoc, mul_comm (D.w825404 _ _), e1 _ m.1, mul_one]
  · have b := w562004 (w562004 a' (w425014 i)) a
    have hg : ∀ x, h *ᵥ (h' * w343542 g * h) *ᵥ x = v481252 D g (h *ᵥ x) := fun x => by
      rw [mulVec_mulVec, ← mul_assoc, ← mul_assoc, u, one_mul, ← mulVec_mulVec]; rfl
    have w085608 : (h' * w343542 g * h) *ᵥ D.y₀ = D.y₀ := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, show w343542 g *ᵥ h *ᵥ D.y₀ = _ from e, mulVec_mulVec, u', one_mulVec]
    have w630743 : ∀ x ∈ D.X, D.w825404 ((h' * w343542 g * h).map ofReal) x =
        E.1 (v481252 D g (h *ᵥ x)) * D.w825404 (v083616 g) (h *ᵥ x) * D.w825404 (h.map ofReal) x := fun x m => by
      rw [w810415, w810415, (w692588 cn a m).2, (w692588 cn (w425014 i) (a.2 x m)).2, hE, w243898]; rfl
    rw [show G * h'.map ofReal * v083616 g * (h.map ofReal * c.B) = G * ((h' * w343542 g * h).map ofReal * c.B) by
      simp only [w810415, w243898, Matrix.mul_assoc]]
    generalize h' * w343542 g * h = s at b hg w085608 w630743
    have w320200 : c.B * (G * (s.map ofReal * c.B)) = s.map ofReal * c.B := by
      have := w595873 b.1 D.y₀
      rw [w085608] at this
      rw [← Matrix.mul_assoc, g2, ← Matrix.mul_assoc, ← this, Matrix.mul_assoc, pb]
    generalize G * (s.map ofReal * c.B) = T at w320200
    obtain ⟨ψ, s1, s2⟩ := sub T
    refine ⟨ψ, s1, fun k f f' w160708 => ?_⟩
    rw [w857491, w857491, s2, ← map_smul]
    refine (eq _ _).2 (nb.mono fun v m => (ht _ v).trans (Eq.trans ?_ (congrArg (T.det ^ k * ·) (ht _ (T *ᵥ v))).symm))
    obtain ⟨-, w087246, w105579⟩ := c.bij.2 _ (b.2 _ m.1)
    have w358612 := w671750 b.1 D.y₀ (c.pt v)
    rw [w085608, ← w105579, ← (c.bij.2 _ m.1).2.2, m.2, mulVec_mulVec, ← w320200, ← mulVec_mulVec] at w358612
    have w367541 := v511422 c w764984 w926741 b m.1 (A := T) (by
      rw [Matrix.mul_assoc, w320200, ← Matrix.mul_assoc, ← w595873 b.1, Matrix.mul_assoc])
    rw [w630743 _ m.1] at w367541
    rw [← c.op.2.2.2.1 w358612, w087246, hg]
    change E.1 (h *ᵥ c.pt v) ^ k * f'.1 (h *ᵥ c.pt v) = T.det ^ k * (E.1 (v481252 D g (h *ᵥ c.pt v)) ^ k * f.1 (v481252 D g (h *ᵥ c.pt v)))
    rw [w160708, w624951.v728589, mul_div_assoc', div_eq_iff (pow_ne_zero _ (w542547 cn i (a.2 _ m.1))),
      show E.1 (h *ᵥ c.pt v) = T.det * E.1 (v481252 D g (h *ᵥ c.pt v)) * D.w825404 (v083616 g) (h *ᵥ c.pt v) by
        linear_combination T.det * E.1 (v481252 D g (h *ᵥ c.pt v)) * D.w825404 (v083616 g) (h *ᵥ c.pt v) * e1 _ m.1 - E.1 (h *ᵥ c.pt v) * w367541]
    ring

end w581521.w624951.Q
