import P.M69088
import P.M52827

set_option autoImplicit false
noncomputable section
namespace w581521.w380013.A
open Matrix w063846 K
open w933418 (w940399 v159054 v083616 w467740 w605271 w289150)
variable {D : w063846} {C : D.v410370} {p M M' d d' : ℕ} {y y' y'' z z' : w295602 D.n ℝ} {α β : w427199 D.n ℚ} {γ γ' : w473129 D.n}
  {a a' a'' b k k' η : w427199 D.n (w119390 p)}
def w238941 : Prop := w632955 fun {D _ p _} e _ => ∀ d α, w940399 D D d α → w342685 p α ∈ w784683 D p 3 → ∀ c ∈ e.𝒜 3, ∀ x y E, c.w662836 x y E →
  ∃ g ∈ w476069.G e.H ⊤ (⊤ : Subring ℂ), E * v083616 α = g * E
theorem w608540 : w929197 M a a := w206640.2 fun _ => w238908 (norm_nonneg _)
theorem w125699 (h : w929197 M a b) : w929197 M b a := w206640.2 fun q => (w206640.1 h q).symm
theorem w917721 (h : w929197 M a b) (h' : w929197 M b k) : w929197 M a k := w206640.2 fun q => (w206640.1 h q).trans (w206640.1 h' q)
theorem w218201 (l : M ∣ M') (h : w929197 M' a b) : w929197 M a b := w206640.2 fun q => (w206640.1 h q).mono (w631263 q l)
theorem w769196 (i : ∀ q, w153377 q 1 k) (h : w929197 M a b) : w929197 M (k * a) (k * b) := w206640.2 fun q => by
  rw [← mul_sub]; exact ((i q).mul (w206640.1 h q) zero_le_one (norm_nonneg _)).mono (one_mul _).le
theorem w003214 (i : ∀ q, w153377 q 1 k) (h : w929197 M a b) : w929197 M (a * k) (b * k) := w206640.2 fun q => by
  rw [← sub_mul]; exact ((w206640.1 h q).mul (i q) (norm_nonneg _) zero_le_one).mono (mul_one _).le
theorem w211629 (d0 : 0 < d) (d1 : 0 < d') (i : ∀ q : w661628 p, w153377 q ‖(d : ℚ_[q.1.1])‖⁻¹ k) (j : ∀ q : w661628 p, w153377 q ‖(d' : ℚ_[q.1.1])‖⁻¹ η)
    (h : w929197 (M * (d * d')) a b) : w929197 M (k * (a * η)) (k * (b * η)) := w206640.2 fun q => by
  have := (w252948 q d0).ne'
  have := (w252948 q d1).ne'
  rw [← mul_sub, ← sub_mul]
  exact ((i q).mul ((w206640.1 h q).mul (j q) (norm_nonneg _) (by positivity)) (by positivity) (by positivity)).mono
    (le_of_eq (by rw [Nat.cast_mul, Nat.cast_mul, norm_mul, norm_mul]; field_simp))
theorem w963817 (γ γ' : w473129 D.n) (y : w295602 D.n ℝ) : v089970 (γ * γ') y = v089970 γ (v089970 γ' y) := by
  rw [← w149260, ← w149260, ← w149260, w697218, w354353]
theorem w658983 : w430843 (1 : w473129 D.n) = 1 := L.w533388
theorem v834731 (y : w295602 D.n ℝ) : v089970 (1 : w473129 D.n) y = y := by rw [← w149260, w658983, w221738]
theorem w303234 (γ : w473129 D.n) (y : w295602 D.n ℝ) : v089970 γ⁻¹ (v089970 γ y) = y := by rw [← w963817, inv_mul_cancel, v834731]
theorem w642816 (γ : w473129 D.n) (a : w427199 D.n (w119390 p)) : w342685 p (w430843 γ⁻¹) * (w342685 p (w430843 γ) * a) = a := by
  rw [← mul_assoc, ← w439922, ← w697218, inv_mul_cancel, w658983, w410623, one_mul]
theorem w233892 (h : w940399 D D d α) : v083616 α * v083616 α⁻¹ = 1 := by rw [← w728465, w518282 h, w501138]
theorem w625542 (h : w940399 D D d α) : v083616 α⁻¹ * v083616 α = 1 := by rw [← w728465, w840396 h, w501138]
def w957932 (y : w295602 D.n ℝ) (a : w427199 D.n (w119390 p)) (y' : w295602 D.n ℝ) (a' : w427199 D.n (w119390 p)) : Prop :=
  ∃ d α, Nat.Coprime d p ∧ w940399 D D d α ∧ y' = v159054 α y ∧ a' = w342685 p α * a
theorem w957932.v419109 : w957932 y a y a := ⟨1, 1, Nat.coprime_one_left p, w150567, (w221738 y).symm, by rw [w410623, one_mul]⟩
theorem w957932.symm (h : w957932 y a y' a') : w957932 y' a' y a := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  exact ⟨d, α⁻¹, c, w991288 h, by rw [← w354353, w840396 h, w221738], by rw [← mul_assoc, w753809 h, one_mul]⟩
theorem w957932.trans (h : w957932 y a y' a') (h' : w957932 y' a' y'' a'') : w957932 y a y'' a'' := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  obtain ⟨d', β, c', h', rfl, rfl⟩ := h'
  exact ⟨_, _, c'.mul_left c, w138600 h' h, (w354353 _ _ _).symm, by rw [w439922, mul_assoc]⟩
theorem w957932.v475459 (h : w957932 y a y' a') (η) : w957932 y (a * η) y' (a' * η) :=
  let ⟨d, α, c, h, u, w⟩ := h; ⟨d, α, c, h, u, by rw [w, mul_assoc]⟩
section
variable {v : w933418.v921748 p}
theorem w925025 (h : w605271 v C y) : w467740 v C M 0 y y :=
  let ⟨i, h⟩ := h; ⟨i, h, h, fun _ _ _ => by rw [sub_self, map_zero]; exact zero_lt_one⟩
theorem w972745 (h : w467740 v C M 0 y y') : w467740 v C M 0 y' y :=
  let ⟨i, a, b, h⟩ := h; ⟨i, b, a, fun f u w => by rw [Valuation.map_sub_swap]; exact h f u w⟩
theorem w201943 (h : w467740 v C M 0 y y') : w605271 v C y := let ⟨i, a, _⟩ := h; ⟨i, a⟩
theorem w073508 (h : w605271 v C y) : y ∈ D.X := let ⟨_, a⟩ := h; a.1
theorem w871686 (h3 : 3 ∣ M) (l : M ∣ M') (m : 0 < M') (h : w467740 v C M' 0 y y') : w467740 v C M 0 y y' := by
  obtain ⟨i, a, b, h⟩ := h
  refine ⟨i, a, b, fun f u w => h f ?_ fun γ g => w γ ⟨w912113 l g.1, g.2⟩⟩
  rw [pow_zero, mul_one] at u ⊢
  obtain ⟨k, -, hk⟩ := (C.base M (Nat.pos_of_dvd_of_pos l m) h3).1.full
  obtain ⟨k', w456038, hk'⟩ := (C.base M' m (h3.trans l)).1.full
  have t : ∀ j (P : MvPolynomial (Fin (C.r M)) ℂ), P.IsHomogeneous (j * k') → ∃ P' : MvPolynomial (Fin (C.r M')) ℂ,
      P'.IsHomogeneous (k * j) ∧ ∀ y ∈ D.X, MvPolynomial.eval (C.θ M y) P = MvPolynomial.eval (C.θ M' y) P' := fun j P hP => by
    have := (hk _ fun y => MvPolynomial.eval (C.θ M y) P).2 ⟨P, hP, fun _ _ => rfl⟩
    refine (hk' _ _).1 ⟨this.1, fun γ g y hy => (this.2 γ (w912113 l g) y hy).trans ?_⟩
    rw [show k * (j * k') = k' * (k * j) by ring]
  refine ⟨u.1, fun y₀ h₀ n₀ => ?_⟩
  obtain ⟨j, P, Q, hP, hQ, nz, e⟩ := u.2 y₀ h₀ n₀
  obtain ⟨k'', rfl⟩ := Nat.exists_eq_add_one_of_ne_zero w456038.ne'
  obtain ⟨P', p1, p2⟩ := t j (Q ^ k'' * P) (by rw [mul_add, mul_one]; exact (hQ.pow k'').mul hP)
  obtain ⟨Q', w087246, w105579⟩ := t j (Q ^ (k'' + 1)) (hQ.pow _)
  exact ⟨_, P', Q', p1, w087246, by rw [← w105579 _ h₀, map_pow]; exact pow_ne_zero _ nz, fun y hy n => by
    rw [← w105579 y hy, ← p2 y hy, map_mul, map_pow, map_pow, ← e y hy n]; ring⟩
def w237649 {R : Type} [CommRing R] (x x' : R →+* v.V) : Prop := ∀ f, v.V.valuation (x f - x' f : ℂ) < 1
variable {R : Type} [CommRing R] {x x' x'' : R →+* v.V} in
theorem w237649.v913498 (h : w237649 x x') (h' : w237649 x x'') : w237649 x' x'' := fun f => by
  rw [← sub_sub_sub_cancel_left _ _ (x f : ℂ)]; exact Valuation.map_sub_lt _ (h' f) (h f)
variable {R : Type} [CommRing R] {x : R →+* v.V} in
theorem w237649.v419109 : w237649 x x := fun _ => by rw [sub_self, map_zero]; exact zero_lt_one
variable [Fact p.Prime] {s : w933418.v088177} {c : w289150 v C s M} {x x' : c.R →+* v.V} {E E' : Matrix (Fin s.N) (Fin D.n) ℂ}
theorem w238020 (h : c.w662836 x y E) : w605271 v C y := (c.fr _ _ _ h).1
theorem w679049 (h : c.w662836 x y E) (h' : c.w662836 x' y' E') (n : w237649 x x') : w467740 v C M 0 y y' :=
  (c.w739387 x y E h y').2 ⟨x', ⟨⟨E', h'⟩, n⟩, fun _ u =>
    ((c.w739387 x' y' E' h' y').1 (w925025 (w238020 h'))).unique ⟨u.1, n.v913498 u.2⟩ ⟨⟨E', h'⟩, w237649.v419109⟩⟩
theorem w041507 (h : c.w662836 x y E) (n : w467740 v C M 0 y y') : ∃ x' E', c.w662836 x' y' E' ∧ w237649 x x' :=
  let ⟨x', ⟨⟨E', a⟩, b⟩, _⟩ := (c.w739387 x y E h y').1 n; ⟨x', E', a, b⟩
theorem w570223 (g : γ ∈ D.w499190 M) (h : c.w662836 x (v089970 γ y) E) : c.w662836 x y (E * v083616 (w430843 γ)) :=
  ((c.fr _ _ _ h).2.2 _ _).2 ⟨γ⁻¹, inv_mem g, (w303234 γ y).symm, by
    rw [← w743427, ← w002485, Matrix.mul_assoc, w233892 (w316940 g), Matrix.mul_one]⟩
theorem w815735 (g : γ ∈ D.w499190 M) (h : c.w662836 x y E) : c.w662836 x (v089970 γ y) (E * v083616 (w430843 γ⁻¹)) :=
  w570223 (inv_mem g) ((w303234 γ y).symm ▸ h)
theorem w458016 (h : c.w662836 x y E) {g g' : w427199 s.N ℂ} (u : g * E = g' * E) : g = g' := mulVec_injective (funext fun z => by
  obtain ⟨z', rfl⟩ : z ∈ LinearMap.range E.mulVecLin := by
    rw [Submodule.eq_top_of_finrank_eq ((c.fr _ _ _ h).2.1.1.trans (Module.finrank_fin_fun ℂ).symm)]
    trivial
  rw [mulVecLin_apply, mulVec_mulVec, mulVec_mulVec, u])
variable (v) in
def v667774 (E E' : Matrix (Fin s.N) (Fin D.n) ℂ) : Prop := ∃ k : w427199 s.N v.V, IsUnit k ∧ w933418.w925180 k ∧ E' = k.map v.V.subtype * E
omit [Fact p.Prime] in
theorem v667774.v913498 {E''} (h : v667774 v E E') (h' : v667774 v E E'') : v667774 v E' E'' := by
  obtain ⟨k, u, f, rfl⟩ := h
  obtain ⟨k', u', f', rfl⟩ := h'
  have i := nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).1 u)
  letI := u.invertible
  exact ⟨k' * k⁻¹, u'.mul (.of_mul_eq_one _ i), fun i j l => BlockTriangular.mul (b := fun i => OrderDual.toDual (s.w i))
    (fun i j l => f' i j l) (blockTriangular_inv_of_blockTriangular fun i j l => f i j l) l, by
      rw [← Matrix.mul_assoc, ← Matrix.map_mul, mul_assoc, i, mul_one]⟩
omit [Fact p.Prime] in
theorem v667774.symm (h : v667774 v E E') : v667774 v E' E := h.v913498 ⟨1, isUnit_one, fun i j l => one_apply_ne fun u => l.ne (u ▸ rfl), by
  rw [Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]⟩
end
variable [Fact p.Prime] (e : w579524 D C p)
theorem w794951 (c : M.Coprime p) (h : w467740 e.w C (3 * M) 0 y y') (h' : w467740 e.w C (3 * M) 0 y' y'') : w467740 e.w C (3 * M) 0 y y'' := by
  obtain ⟨a, -, x, E, o⟩ := e.w369873.cover M y' c (w201943 h')
  obtain ⟨_, _, w802905, n1⟩ := w041507 o (w972745 h)
  obtain ⟨_, _, w538570, w570428⟩ := w041507 o h'
  exact w679049 w802905 w538570 (n1.v913498 w570428)
theorem w507632 (c : M.Coprime p) (g : γ ∈ D.w499190 3) (h : w467740 e.w C (3 * M) 0 y y') : w467740 e.w C (3 * M) 0 (v089970 γ y) (v089970 γ y') := by
  rw [← w149260, ← w149260]
  exact (e.w883369.w719260 M 0 c).2.2 1 (Nat.coprime_one_left p) _ y y' (w316940 g) (by rwa [one_pow, mul_one])
theorem w050328 (c : M.Coprime p) (g : γ ∈ D.w499190 3) (g' : γ' ∈ D.w499190 3) (h : w467740 e.w C (3 * M) 0 (v089970 γ y) (v089970 γ' y)) :
    w929197 (3 * M) (w342685 p (w430843 γ)) (w342685 p (w430843 γ')) := by
  have := w507632 e c (inv_mem g') h
  rw [w303234, ← w963817] at this
  have := w769196 (fun _ => w719297 γ') (w977139 (((e.w883369.w719260 M 0 c).1 y y (w925025 (w201943 (w972745 this)))).2 _
    (mul_mem (inv_mem g') g) this).1 (v387606 (p := p)))
  rwa [← w439922, ← w697218, mul_inv_cancel_left, mul_one] at this
def w669257 (y : w295602 D.n ℝ) (a : w427199 D.n (w119390 p)) (y' : w295602 D.n ℝ) (a' : w427199 D.n (w119390 p)) : Prop := ∀ M, 0 < M → M.Coprime p →
  ∃ γ ∈ D.w499190 3, w467740 e.w C (3 * M) 0 (v089970 γ y) y' ∧ w929197 (3 * M) (w342685 p (w430843 γ) * a) a'
variable {e}
theorem w669257.v419109 (h : w605271 e.w C y) : w669257 e y a y a := fun _ _ _ =>
  ⟨1, one_mem _, by rw [v834731]; exact w925025 h, by rw [w658983, w410623, one_mul]; exact w608540⟩
theorem w669257.symm (h : w669257 e y a y' a') : w669257 e y' a' y a := fun M m c => by
  obtain ⟨γ, g, s, u⟩ := h M m c
  exact ⟨γ⁻¹, inv_mem g, by simpa only [w303234] using w507632 e c (inv_mem g) (w972745 s),
    by simpa only [w642816] using w769196 (fun _ => w719297 γ⁻¹) (w125699 u)⟩
theorem w669257.trans (h : w669257 e y a y' a') (h' : w669257 e y' a' y'' a'') : w669257 e y a y'' a'' := fun M m c => by
  obtain ⟨γ, g, s, u⟩ := h M m c
  obtain ⟨γ', g', s', u'⟩ := h' M m c
  exact ⟨γ' * γ, mul_mem g' g, by rw [w963817]; exact w794951 e c (w507632 e c g' s) s',
    by rw [w697218, w439922, mul_assoc]; exact w917721 (w769196 (fun _ => w719297 γ') u) u'⟩
theorem w957932.w583643 (h : w957932 y a y' a') (i : w605271 e.w C y) : w605271 e.w C y' := let ⟨d, α, _, h, u, _⟩ := h; u ▸ e.w236842 d α y h i
theorem w957932.v413562 (h : w957932 y a y' a') (i : a ∈ w234091 D p) : a' ∈ w234091 D p := let ⟨_, _, _, h, _, u⟩ := h; u ▸ w893178 (w803180 h) i
variable (h3 : 3 < p)
include h3
theorem w072121 (h : ∀ M, 0 < M → M.Coprime p → w929197 (3 * M) a b) : a = b :=
  w773678 v387606 h3 fun M l => w218201 (Dvd.intro_left 3 rfl) (h M l.1 l.2.2)
theorem w566326 (u : a ∈ w784683 D p 3) (u' : b * a ∈ w784683 D p 3) : b ∈ w784683 D p 3 := by
  simpa only [mul_assoc, w282462 h3 u.1, mul_one] using w459576 u' (w520097 h3 u)
theorem w632848 (u : k ∈ w234091 D p) (h : a * k = b * k) : a = b := by
  simpa only [mul_assoc, w282462 h3 u, mul_one] using congrArg (· * k⁻¹) h
theorem w957932.w499190 (h : w957932 y a y' a') (u : a ∈ w784683 D p 3) (u' : a' ∈ w784683 D p 3) : ∃ γ ∈ D.w499190 3, y' = v089970 γ y ∧ a' = w342685 p (w430843 γ) * a := by
  obtain ⟨d, α, c, h, rfl, rfl⟩ := h
  obtain ⟨γ, g, rfl⟩ := w728312 h c three_pos (w915672 h3) (w566326 h3 u u')
  exact ⟨γ, g, w149260 γ y, rfl⟩
theorem w669257.w488808 (h : w669257 e y a y' a') (u : a ∈ w784683 D p 3) : a' ∈ w784683 D p 3 := by
  have : a' * a⁻¹ ∈ w056596 D p := fun M m c => let ⟨γ, g, _, w⟩ := h M m c; ⟨γ, g, by
    simpa only [mul_assoc, w282462 h3 u.1, mul_one] using w003214 (w396064.1 u.2.2) (w218201 (Dvd.intro_left 3 rfl) w)⟩
  simpa only [mul_assoc, w994853 h3 u.1, mul_one] using w459576 (w558873 h3 this) u
theorem w743056 (g : b ∈ w234091 D p) (u : k ∈ w784683 D p 3) (u' : k' ∈ w784683 D p 3) (h : w929197 3 (b * k) k') (h' : w929197 1 (b⁻¹ * k') k) :
    b ∈ w784683 D p 3 := by
  have := w003214 (w396064.1 u.2.2) h
  have t := w003214 (w396064.1 u'.2.2) h'
  rw [mul_assoc, w282462 h3 u.1, mul_one] at this
  rw [mul_assoc, w282462 h3 u'.1, mul_one] at t
  exact ⟨g, w917721 this (w459576 u' (w520097 h3 u)).2.1, w917721 t (w396064.2 fun _ => w367226 (w459576 u (w520097 h3 u')))⟩
theorem w669257.v475459 (h : w669257 e y a y' a') (u : a ∈ w784683 D p 3) (h1 : w957932 y (a * η) z k) (h2 : w957932 y' (a' * η) z' k') (v : k ∈ w784683 D p 3)
    (v' : k' ∈ w784683 D p 3) : w669257 e z k z' k' := fun M m c => by
  obtain ⟨d, α, c1, h1, rfl, rfl⟩ := h1
  obtain ⟨d', β, c2, h2, rfl, rfl⟩ := h2
  have := h1.1
  have := h2.1
  obtain ⟨γ, g, s, w⟩ := h (M * (d * d') ^ 2) (by positivity) (c.mul_left ((c1.mul_left c2).pow_left 2))
  have i : ∀ q : w661628 p, w153377 q ‖(d : ℚ_[q.1.1])‖⁻¹ η := fun q => by
    have := (w396064.1 u.2.2 q).mul ((w228848 (w991288 h1)).mul (w367226 v) (by positivity) zero_le_one) zero_le_one (by positivity)
    rwa [one_mul, mul_one, ← mul_assoc (w342685 p _), w753809 h1, one_mul, ← mul_assoc, w994853 h3 u.1, one_mul] at this
  have hk := w138600 (w138600 h2 (w316940 g)) (w991288 h1)
  have A : w929197 (3 * M) (w342685 p (β * w430843 γ * α⁻¹) * (w342685 p α * (a * η))) (w342685 p β * (a' * η)) := by
    rw [w439922, mul_assoc, ← mul_assoc (w342685 p α⁻¹), w753809 h1, one_mul, w439922, mul_assoc, ← mul_assoc _ a]
    exact w211629 h2.1 h1.1 (fun _ => w228848 h2) i (w218201 ⟨d * d', by ring⟩ w)
  have B : w929197 1 ((w342685 p (β * w430843 γ * α⁻¹))⁻¹ * (w342685 p β * (a' * η))) (w342685 p α * (a * η)) := by
    rw [w803080 hk, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_left_inv (w518282 h1), w002485, w439922, w439922, mul_assoc, mul_assoc,
      ← mul_assoc (w342685 p β⁻¹), w753809 h2, one_mul, ← mul_assoc _ a']
    exact w211629 h1.1 h1.1 (fun _ => w228848 h1) i (w218201 ⟨3 * M * d' ^ 2, by ring⟩ (w642816 γ a ▸ w769196 (fun _ => w719297 γ⁻¹) (w125699 w) :
      w929197 (3 * (M * (d * d') ^ 2)) _ _))
  obtain ⟨γ', g', t⟩ := w728312 hk ((c2.mul_left (Nat.coprime_one_left p)).mul_left c1) three_pos (w915672 h3)
    (w743056 h3 (w803180 hk) v v' (w218201 (Dvd.intro M rfl) A) B)
  refine ⟨γ', g', ?_, t ▸ A⟩
  rw [← w149260, ← t, ← w354353, mul_assoc, w840396 h1, mul_one, w354353, w149260]
  exact (e.w883369.w719260 M 0 c).2.2 d' c2 _ _ _ h2 (w871686 ⟨M * d' ^ 2, by ring⟩ ⟨d ^ 2, by ring⟩ (by positivity) s)
theorem w560314 (s : w467740 e.w C 3 0 y y') (u : a ∈ w784683 D p 3) : ∃ a', w669257 e y a y' a' := by
  choose! γ g t using fun M (c : Nat.Coprime M p) => ((e.w883369.w719260 M 0 c).1 y y' s).1
  have k : ∀ M M', 0 < M' → M'.Coprime p → M ∣ M' → w929197 (3 * M) (w342685 p (w430843 (γ M)) * a) (w342685 p (w430843 (γ M')) * a) := fun M M' m c l =>
    have c' := c.coprime_dvd_left l
    w003214 (fun _ => w367226 u) (w050328 e c' (g M c') (g M' c) (w794951 e c' (t M c')
      (w972745 (w871686 (Dvd.intro M rfl) (mul_dvd_mul_left 3 l) (by positivity) (t M' c)))))
  obtain ⟨a', h⟩ := v054060 v387606 (fun M => w342685 p (w430843 (γ M)) * a) fun M M' m c l => w218201 (Dvd.intro_left 3 rfl) (k M M' m c l)
  exact ⟨a', fun M m c => have c' := (w915672 h3).mul_left c
    ⟨γ M, g M c, t M c, w917721 (k M _ (by positivity) c' (Dvd.intro_left 3 rfl)) (h (3 * M) (by positivity) c')⟩⟩
theorem w823089 (l : 3 ∣ M) {c : w289150 e.w C e.s M} {x E E'} (h : c.w662836 x y E) (h' : c.w662836 x y E') : E = E' := by
  obtain ⟨γ, g, u, rfl⟩ := ((c.fr _ _ _ h).2.2 _ _).1 h'
  rw [← w743427, w897329 (w072121 h3 fun N _ c => w050328 e c (w912113 l g) (one_mem _) (by
    rw [← u, v834731]; exact w925025 (w238020 h'))), w658983, w501138, Matrix.mul_one]
theorem w884595 (l : 3 ∣ M) (l' : 3 ∣ M') {c : w289150 e.w C e.s M} {c' : w289150 e.w C e.s M'} {φ g x E E'} (o : w933418.Over c c' φ g α)
    (h : c.w662836 x y E) (h' : c'.w662836 (x.comp φ) (v159054 α y) E') : v667774 e.w E (E' * v083616 α) := by
  obtain ⟨F, F', u, u', w⟩ := o.2.2.2 x y E h
  rw [w823089 h3 l u h, w823089 h3 l' u' h', Nat.cast_one, one_smul] at w
  exact ⟨g.1.map x, g.isUnit.map x.mapMatrix, fun i j t => (congrArg x (o.2.1 i j t)).trans (map_zero x), w⟩
theorem w317807 {c c' : w289150 e.w C e.s 3} (m : c ∈ e.𝒜 3) (m' : c' ∈ e.𝒜 3) {x x' E E'} (cd : d.Coprime p) (hk : w940399 D D d α)
    (h : c.w662836 x y E) (h' : c'.w662836 x' (v159054 α y) E') : v667774 e.w E (E' * v083616 α) := by
  have X := w073508 (w238020 h)
  have o := Nat.coprime_one_left p
  have l : 3 ∣ 3 * 1 * d ^ 2 := ⟨d ^ 2, by ring⟩
  have t := w221738 y
  obtain ⟨a, w845128, ξ, φ, g, ⟨F, u⟩, rfl, w⟩ := e.w369873.w548916 1 d α y c' m' x' E' o cd hk X h'
  obtain ⟨b, w841755, w005195, φ', g', ⟨F', u'⟩, rfl, w'⟩ := e.w369873.w548916 1 d 1 y c m x E o cd (w089934 hk.1) X (t.symm ▸ h)
  obtain ⟨f, -, ψ, ψ', j, j', ζ, v, v', rfl, rfl, F'', u''⟩ := e.w369873.meet _ a w845128 b w841755 ξ w005195 y F F' u u'
  have A := w884595 h3 l l v u'' (t.symm ▸ u)
  have B := w884595 h3 l l v' u'' (t.symm ▸ u')
  have B' := w884595 h3 l dvd_rfl w' u' (t.symm ▸ h)
  rw [w501138, Matrix.mul_one] at A B B'
  exact ((B.v913498 A).v913498 B').v913498 (w884595 h3 l dvd_rfl w u h')

end w581521.w380013.A
