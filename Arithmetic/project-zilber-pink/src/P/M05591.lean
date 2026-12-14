import P.M33388
import P.M92253

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w701186
open w581521.w234091 hiding k
open Matrix w581521.L w581521.w234091.v747052 w581521.w397618 w581521.w397618.w534253 w581521.w397618.w534253.w558391
variable {T : w534253} {a : Fin (T.n + 1) → T.R} {J : T.R}

def w121925 (a : Fin (T.n + 1) → T.R) (J : T.R) : Prop := (∀ b, T.v593690 1 (a b)) ∧ ∀ t : Fin T.n → T.F,
  (∀ b, T.φ (t b) = T.ι (a b.succ) / T.ι (a 0)) → T.ι J = T.ι (a 0) ^ (T.k * (T.n + 1)) * T.w907786 t
theorem w121925.map (h : w121925 a J) {σ Φ} (s : T.w926396 σ Φ) : w121925 (fun b => Φ (a b)) (Φ J) := ⟨fun b => s.2.1 _ _ (h.1 b), fun t' e => by
  choose t ht using fun b : Fin T.n => v455516 (h.1 b.succ) (h.1 0)
  rw [← w584038, h.2 t ht, map_mul, map_pow, w584038, s.2.2 t t' fun b => by rw [e, ht, map_div₀, w584038, w584038]]⟩
theorem w121925.eq (h : w121925 a J) {a' J'} (h' : w121925 a' J') (n : a 0 ≠ 0) (n' : a' 0 ≠ 0) (e : ∀ b, a b * a' 0 = a' b * a 0) :
    J' * a 0 ^ (T.k * (T.n + 1)) = J * a' 0 ^ (T.k * (T.n + 1)) := w644635 (by
  choose t ht using fun b : Fin T.n => v455516 (h.1 b.succ) (h.1 0)
  rw [map_mul, map_mul, h.2 t ht, h'.2 t fun b => by
    rw [ht, div_eq_div_iff ((map_ne_zero_iff _ w644635).2 n) ((map_ne_zero_iff _ w644635).2 n'), ← map_mul, ← map_mul, e], map_pow, map_pow]
  ring)
theorem w121925.v201174 (h : w121925 a J) : T.v593690 (T.k * (T.n + 1) + 1) J := by
  choose t ht using fun b : Fin T.n => v455516 (h.1 b.succ) (h.1 0)
  have q := h.2 t ht
  obtain ⟨j, f, g, u, v, e⟩ := (T.w101846 _).1 ⟨T.h * (of fun a b => T.d a (t b)).det ^ T.k, rfl⟩
  rw [w907786, e] at q
  by_cases c : g = 0
  · rw [w644635 (q.trans (by simp [c] : _ = T.ι 0))]; exact fun _ _ => by simp
  have d := w288762 (w288762 (w524589 (h.1 0) (T.k * (T.n + 1))) T.w450665.2) u
  rw [one_mul, ← w644635 (show T.ι (J * g) = T.ι (a 0 ^ _ * T.ν * f) by
    rw [map_mul, q, map_mul, map_mul, map_pow, mul_assoc, mul_assoc, div_mul_cancel₀ _ ((map_ne_zero_iff _ w644635).2 c), mul_assoc])] at d
  have := w929262 d
  rw [map_mul, w929262 v, ← Polynomial.monomial_mul_monomial, mul_left_inj' (by simpa using c)] at this
  simpa [this] using w279595 J (T.k * (T.n + 1) + 1)

theorem w308860 (fn : w365847) : w243304.w563079 := by
  rintro D C M T o m p t is σ y y' u Ψ g g' k - ⟨w302158, w001209, mk⟩ li
  obtain ⟨d, h⟩ := (o.inj.2 _).1 ⟨g, rfl⟩
  obtain ⟨d', h'⟩ := (o.inj.2 _).1 ⟨g', rfl⟩
  obtain ⟨u', w, -⟩ := (v674970 D (w964141 C) σ _ _ u k).1
  have p2 := Nat.mul_pos p p
  have lv : ∀ g, ∀ γ ∈ D.w499190 M, o.mat g = w277309 γ.1 → g ∈ m.Γ := fun g γ a e => (is.w499190 g).2 ⟨γ, a, by rw [e, one_mul, mul_one]⟩
  have key : ∀ y, ∃ s : ℂ, s ≠ 0 ∧ ∀ j, ∀ f ∈ T.v062926 m.Γ, T.v593690 j f → Ψ f = f → T.ev y (T.ρ g' (Ψ (T.ρ g⁻¹ f))) = s ^ j * T.ev y f := fun y => by
    obtain ⟨_, v, n, e⟩ := w640732 v674970 (T := w964141 C) k (Nat.mul_pos p2 (pow_pos h.1 2)) ((t.mul_right _).mul_right _) _
      (o.im.1.le ⟨g'⁻¹ • y, rfl⟩)
    obtain ⟨x, rfl⟩ := o.im.1.ge (C.wf _ _ _ _ n).1
    obtain ⟨_, v', n', e'⟩ := (w964141 C).tot _ σ _ _ u p2 (t.mul_right _) k _ (h.2.1.2 _ (C.wf _ _ _ _ n).1)
    obtain ⟨r, q, -, c⟩ := v481252 fn h h' p2 (t.mul_right _) w.c w.symm.c w.i ((w394899 w.c w.c).1 li) n n' e
      (w917721 (w587449 e' w608540) (w.inv _ p2).2)
    rw [← o.eqv, ← o.eqv, smul_inv_smul] at q
    obtain ⟨s₂, q₂⟩ := mk M m.Γ p lv _ _ r q (w917721 c e')
    obtain ⟨s₁, q₁⟩ := mk (M * d ^ 2) (m.Γ.comap (MulAut.conj g).toMonoidHom) (Nat.mul_pos p (pow_pos h.1 2)) (fun a γ b z =>
      let ⟨γ', b', z'⟩ := w316940 h b
      lv (g * a * g⁻¹) γ' b' (by rw [map_mul, map_mul, z, z', mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one])) _ _ v n
      (mul_assoc M M _ ▸ e)
    refine ⟨s₂ / s₁, by simp, fun j f b dg z => ?_⟩
    have e1 := (w302158.2.1 _ _ (w230087 (g := g⁻¹) dg) s₁ _).symm.trans (q₁ _ fun a r => by
      rw [← w735624, show a * g⁻¹ = g⁻¹ * (g * a * g⁻¹) by group, w735624, b (g * a * g⁻¹) r])
    rw [w001073 g⁻¹, inv_inv, ← q₂ f b, z, show T.ev _ f = _ from dg s₂ y] at e1
    rw [w001073, div_pow, div_mul_eq_mul_div, ← e1, mul_div_cancel_left₀ _ (by simp)]
  have w776711 := fun y i => (key y).choose_spec.2 1 _ (m.w053239 i) (m.w617143 i) (w001209 i)
  refine fun i => (T.ρ g').injective ((w652441 fun y => ?_).trans (v074746 g' _).symm)
  obtain ⟨I, n, -⟩ := m.w729444 y
  rw [map_mul, mul_ne_zero_iff] at n
  have n0 : m.z (I 0) ≠ 0 := fun z => n.1 (by rw [z, map_zero])
  have j : w121925 (fun b => m.z (I b)) (m.J I) := ⟨fun b => m.w617143 _, m.jac I⟩
  have w630743 := j.map w302158
  simp only [w001209] at w630743
  have e := congrArg (T.ev y) (j.eq (((j.map (o.can.1 g⁻¹)).map w302158).map (o.can.1 g')) n0 (by simpa using n0) fun b => w652441 fun x =>
    (map_mul _ _ _).trans (((congrArg _ (w776711 x _)).trans (by ring)).trans ((congrArg (· * _) (w776711 x _)).symm.trans (map_mul _ _ _).symm)))
  rw [map_mul, map_mul, map_pow, map_pow] at e
  replace e := (congrArg (· * _) ((key y).choose_spec.2 _ _ (m.w353905 I) j.v201174 (mul_right_cancel₀ (pow_ne_zero _ n0)
    (j.eq w630743 n0 n0 fun _ => rfl)))).symm.trans (e.trans (congrArg (_ * · ^ _) (w776711 y _)))
  rw [w776711, pow_one, mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (pow_ne_zero (T.k * (T.n + 1)) (key y).choose_spec.1) n.2)
    (pow_ne_zero (T.k * (T.n + 1)) n.1)) (show _ * (key y).choose = _ * 1 by linear_combination e), one_mul]

theorem w623148 (w109143 : w810138.F.w410957) (p1 : w810138.F.w047994) (w586492 : w810138.F.w579015) (w059456 : F.w406020) (c2 : F.w171972) (w858088 : F.w600746) (ib : w063370) (w379032 : w240745)
    (w845117 : w930257) (sg : w337583) (w583709 : w188027) : w933418.w307686 := fun ⟨_, _, _, _, fn, w654577, _, dep, _, _, _, _, _, sp, _⟩ =>
  have w592866 := w671804 w109143 w059456 w858088 (w284799 c2) w654577 (v485831 sp)
  w335914 w109143 w059456 (w284799 c2) w845117 sg v456095 w050328 w035035 w053627 w875123 w583709 (move fn) w592866 (w279909 w109143 w858088 w059456 w845117 sg v456095 w050328 star w124419 w875123 w623099 w592866)
    (w606411 w109143 (move fn) (w340529 dep w379032 w845117 w124419 (w375114 p1 w586492 ib) w875123))

end w581521.w701186
