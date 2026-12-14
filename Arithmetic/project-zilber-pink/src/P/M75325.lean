import P.M40568
import P.M86607
import P.M37438
import P.M01517
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.X
open Matrix w063846 K w559729 IsLocalRing
open w933418 (w940399 v159054 v083616 w289150 Over)
open w476069.w413174 (w147120)
variable {D : w063846} {𝒞 : D.v410370} {p : ℕ} [Fact p.Prime] {e : w579524 D 𝒞 p} {L L' M d : ℕ} {a : w289150 e.w 𝒞 e.s L}
  {a' : w289150 e.w 𝒞 e.s L'} {η : a'.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : w427199 D.n ℚ} {P P' Q : w300491 e} {b h h' : w427199 e.s.N e.K}
  {G G₀ k : w427199 e.s.N e.W} {x : a.R →+* e.W}
theorem w494517 (w : w460388) (n : w755299) : w386815 (w185926 := (w399838.Y.v836415 3)) (Sₜ := w399838.Y.w632472.top) w084715 := w581521.w380013.X.w386815.up ( (w215284 n).mono fun _ ⟨_, l, u⟩ A _ _ j => u A (w638869 w l j fun _ => trivial))
def w491688 {w534445 : ℕ} {w531310 : w399838.Y.w632472} {X : Prop} {S : w218171} (_ : X = w386815 (w185926 := w534445) (Sₜ := w531310) S) (e : w579524 D 𝒞 p) : Prop := S e
namespace w613442
variable (κ : w613442 e)
include κ
variable (red : w491688 (rfl : w450873 = w386815 (w185926 := _) (Sₜ := _) _) e) (w042884 : w491688 (rfl : w030203 = w386815 (w185926 := _) (Sₜ := _) _) e)
include w042884
theorem w980970 (f : w196953 P h b) : b ∈ w476069.G e.H ⊤ ⊤ := by
  obtain ⟨k, -, -, m⟩ := f
  obtain ⟨k', u, t⟩ := (w042884.2 P _ b m).2.1
  have := mul_mem (mul_mem m.1 (t ▸ mul_mem (w674759 u) (w476069.w202949 (w476069.w553200 _ trivial trivial)))) (κ.w763547 (w620125 m.1)).2.2
  rwa [mul_assoc, mul_assoc _ _ _⁻¹, (κ.w763547 (w620125 m.1)).1, mul_one, ← mul_assoc, (κ.w763547 m.1).1, one_mul] at this
include red
theorem w864332 (f : w196953 P h b) {θ} (m : θ ∈ e.w611110) : w196953 (P.v475459 θ) h b := by
  obtain ⟨k, mk, w331580, w⟩ := f
  obtain ⟨_, w', k', mk', rfl⟩ := (w042884.2 P _ b w).2.2.1 θ m
  obtain ⟨w005041, c, x, t, -⟩ := w
  obtain ⟨-, c', x', t', -⟩ := id w'
  obtain ⟨k₁, -, f₁, s⟩ := (red.2.2 P c _ _ t).2.2.2.2 θ m c' _ _ t'
  have s : e.C k' * k₁ = 1 := ((IsUnit.of_mul_eq_one _ (κ.w763547 w005041).1).map e.K.subtype.mapMatrix).mul_left_cancel
    (((mul_assoc _ _ _).symm.trans (congrArg (· * k₁) (v338785 _ _ _).symm)).trans (s.symm.trans (mul_one _).symm))
  exact ⟨k * k', mul_mem mk mk', w318516 w331580 fun i j l => Subtype.ext
    (w304167 f₁ (isUnit_det_of_left_inverse s).isRegular (s ▸ w990750.w906533) i j l), mul_assoc h k k' ▸ w'⟩
omit w042884
theorem w783302 (w599590 : w084715 e) (m : w704268 P h b) (s : e.w660190 h h') (w : e.w696482 ⊤ b h' G) : ∃ Q, w625294 P Q ∧ w196953 Q h' b := by
  obtain ⟨w005041, c, x, t, φ, G₁, l, fb, z⟩ := m
  obtain ⟨k, mk, rfl⟩ := s
  obtain ⟨mk', k, rfl, w075445⟩ := κ.w327204 mk
  have cm := w665366 (κ.w293848 w005041 z w.2.2) (w433939 w075445)
  obtain ⟨g, w412269, rfl⟩ := w.2.1
  obtain ⟨g₁, w956527, s⟩ := κ.w717462 t.1 κ.w518100 κ.w271016 ⟨φ, l, fb⟩
  have w656176 := κ.k.w656176 _ _ _ (w990750.w219399 e t.1 l) _ _ _ x (κ.v592540 κ.w518100)
  obtain ⟨Z, ⟨lo, f⟩, -⟩ := w656176.2 _ (w860305 w075445) fun i j q => w559729.v040221 κ.w271016 (fun a h => Ideal.mem_span_singleton.1
    ((κ.w894606 ▸ maximalIdeal.isMaximal e.W).isPrime.mem_of_pow_mem p (Ideal.mem_span_singleton.2 h))) (by
      have : k⁻¹.map e.w836620 * w237790 p e.H e.μ e.W = w237790 p e.H e.μ e.W * (g * k⁻¹ * g₁⁻¹) := by
        rw [← mul_assoc, ← mul_assoc, cm, s, ← mul_assoc, mul_nonsing_inv_cancel_right _ _ (w433939 w956527)]
      have := congrFun₂ this i j
      obtain ⟨n, hn⟩ : ∃ n, (1 - e.H.wt i ⬝ᵥ e.μ).toNat = (1 - e.H.wt j ⬝ᵥ e.μ).toNat + (1 + n) :=
        ⟨(e.H.wt j ⬝ᵥ e.μ - e.H.wt i ⬝ᵥ e.μ - 1).toNat, by have := abs_le.1 (w858843 e.tow681938 j); omega⟩
      rw [w237790, mul_diagonal, diagonal_mul, hn, mul_comm, pow_add, mul_assoc, pow_add, pow_one, mul_assoc] at this
      exact ⟨_, (κ.w518100.1.pow _).left this⟩)
  obtain ⟨x', ⟨m, Y, ty, f'⟩, -⟩ := w656176.1 Z lo
  obtain ⟨w959806, w234395⟩ := κ.w609755 t.1 (κ.v592540 κ.w518100) m (w102200 ty)
  have ae := (κ.w113447 κ.w518100).w107602 (Z := (p : e.W) • Z) fun i q => lo i (right_ne_zero_of_mul q)
  have f := w318516 f (v165967 f' (w433939 (w939312 w959806 ae)))
  rw [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (w433939 ae)] at f
  have w117776 : Y⁻¹.map e.W.subtype ∈ _ := w769529 (w433939 w959806) e.W.subtype ▸ (κ.w327204 (w147120 e.W.subtype (isUnit_of_mul_isUnit_left (y := 3)
    (by norm_num; exact (κ.w113447 κ.w518100).w042391)) (fun w _ => w.2) (w599590 _ (.id _) Y w959806 (κ.w894606 ▸ w234395)))).1
  obtain ⟨Q, w293067, t'⟩ := (red.2.2 P c _ _ t).2.2.1 (e.ι.comp x') (fun r => (w382937 _ _).1 (w445489 m _ κ.v387518.ge r))
    (e.C (h * Y⁻¹.map e.W.subtype))
  obtain ⟨G', φ', l', w551588⟩ := κ.w901181 t.1 κ.w518100 κ.w271016 x'
  refine ⟨Q, ⟨w293067, c, _, _, _, φ, p, _, ?_, t', ?_, w378780 ty e.ι (w630808 _)⟩, _, mul_mem mk' w117776, ?_, ?_⟩
  · rwa [← w591178, ← v338785, mul_assoc, ← Matrix.map_mul, nonsing_inv_mul _ (w433939 w959806), Matrix.map_one _ (map_zero _) (map_one _), mul_one]
  · have := κ.v371353
    rw [show e.v.ν (p : e.w.V).1 = _ from e.v.hp.2]
    exact pow_lt_self_of_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast v387606.one_lt)) (by omega)
  · rw [← w769529 (w433939 w075445), ← Matrix.map_mul]; exact w384863 f _
  · rw [mul_assoc, ← mul_assoc (k.map _), (κ.w763547 (w674759 mk)).1, one_mul]
    exact ⟨mul_mem w005041 (w674759 w117776), c, x', t', φ', G', l', w551588, w381194 z
      (w665366 (κ.w555284 t.1 κ.w518100 κ.w271016 ⟨φ, l, fb⟩ ⟨φ', l', w551588⟩ (w102200 ty)) (w433939 w959806))⟩
end w613442
theorem w100029 (k : w386815 (w185926 := (w399838.Y.v836415 4)) (Sₜ := w399838.Y.w632472.top) w613442) (w599590 : w386815 (w185926 := (w399838.Y.v836415 3)) (Sₜ := w399838.Y.w632472.top) w084715) (red : w450873) (w042884 : w030203) : w324113 := w581521.w380013.w786381.up ( (k.v873474 (w599590.v873474 (w386815.v873474 red w042884))).mono
  fun _ ⟨κ, n, r, s⟩ _ _ _ => ⟨fun f => ⟨κ.w171003 f, fun _ t => w065145 t f, fun _ => κ.w864332 r s f,
    fun N _ _ w => w741754 (κ.w980970 s f) w N⟩, fun _ _ => κ.w783302 r n⟩)
end w581521.w380013.X
