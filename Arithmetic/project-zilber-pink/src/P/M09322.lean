import P.M11648
import P.M87656

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.H.X
open MvPolynomial W V K
open w703024 (w048350)
open w810138.F (w340002)

section
variable {a b : ℝ} {n m : ℕ}
def w161148 (a : ℝ) (n : ℕ) : Prop := 0 ≤ a ∧ (n : ℝ) ≤ Real.exp a
theorem w161148.v376620 (h : (n : ℝ) ≤ a) : w161148 a n := ⟨n.cast_nonneg.trans h, by linarith [Real.add_one_le_exp a]⟩
theorem w161148.le (h : w161148 a n) (l : m ≤ n) : w161148 a m := ⟨h.1, (Nat.cast_le.2 l).trans h.2⟩
theorem w161148.mul (h : w161148 a n) (h' : w161148 b m) : w161148 (a + b) (n * m) :=
  ⟨add_nonneg h.1 h'.1, by rw [Nat.cast_mul, Real.exp_add]; exact mul_le_mul h.2 h'.2 m.cast_nonneg (Real.exp_pos _).le⟩
theorem w161148.pow (h : w161148 a n) (u : (m : ℝ) ≤ b) : w161148 (b * a) (n ^ m) := ⟨mul_nonneg (m.cast_nonneg.trans u) h.1, by
  rw [Nat.cast_pow]
  exact (pow_le_pow_left₀ n.cast_nonneg h.2 m).trans ((Real.exp_nat_mul a m).ge.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right u h.1)))⟩
theorem w161148.add (h : w161148 a n) (h' : w161148 b m) : w161148 (a + b + 1) (n + m) := ⟨by linarith [h.1, h'.1], by
  have u := Real.exp_le_exp.2 (le_add_of_nonneg_right h'.1 : a ≤ a + b)
  have v := Real.exp_le_exp.2 (le_add_of_nonneg_left h.1 : b ≤ a + b)
  rw [Nat.cast_add, Real.exp_add]
  nlinarith [Real.add_one_le_exp 1, Real.exp_pos (a + b), h.2, h'.2]⟩
theorem w161148.v224196 (h : w161148 a n) : w161148 (a + 2 + 1) (n + 2) := h.add (.v376620 (by simp))
theorem w161148.v236714 (h : (n : ℝ) ≤ a) : w161148 (a * a) n.factorial := ((w161148.v376620 h).pow h).le n.factorial_le_pow
theorem w161148.v246913 (h : w161148 a n) : w134706 a n := ⟨by simpa using isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := n), fun σ => by simpa using h.2⟩
end
section
variable {A A' κ : Type} {Y : Set A} {ω : A → κ → ℂ} {y : A} {B B' : ℝ} {k e e' Q Q' : ℕ} {a : A → ℂ} {t : Fin e → ℂ} {f : ℂ} {x : κ → ℂ}
theorem w604047 {Y' : Set A'} {π : A' → A} {y : A'} (m : Set.MapsTo π Y' Y ∧ Set.SurjOn π Y' Y) (h : w245186 Y' (fun x => ω (π x)) y) :
    w245186 Y ω (π y) := ⟨m.1 h.1, fun R z _ u => let ⟨x, v, w⟩ := m.2 u; w ▸ h.2 R z x v⟩
theorem w148920 (h : w245186 Y ω y) : Y ⊆ w810138.F.v807956 Y ω w340002 y := fun x u => ⟨u, by
  rintro _ ⟨k, P, -, c, rfl⟩ z
  obtain ⟨q, rfl⟩ := w933133.lift w340002.toSubring P c
  exact (eval_map _ _ q).trans (h.2 q ((eval_map _ _ q).symm.trans z) x u)⟩
theorem w277309 {c : ℂ} (h : IsIntegral ℤ c) : c ∈ w340002 := mem_algebraicClosure_iff'.2 h.tower_top
theorem w395087 (h : w816339 Q x f) (l : Q ≤ Q') : w816339 Q' x f :=
  let ⟨R, a, b, c, d⟩ := h; ⟨R, a, b.trans l, fun m => ⟨(c m).1.trans l, (c m).2⟩, d⟩
theorem w621070 (i j : κ) (n : x j ≠ 0) (h : x j * f = x i) (l : 0 < Q) : w816339 Q x f := by
  refine (w650980.w041353 _ _ _).2 ⟨.C (x j) * .X + .C (-x i), fun z => n ?_, le_trans (Polynomial.natDegree_linear_le (a := x j) (b := -x i)) l,
    fun m => w650980.w857491 (a := 1) (w650980.v841465 _) l ?_, by simp [h]⟩
  · simpa using congrArg (Polynomial.coeff · 1) z
  rw [pow_one, Polynomial.coeff_add, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  refine Submodule.add_mem _ ?_ ?_ <;> split_ifs
  exacts [w650980.w433480 x j, Submodule.zero_mem _, Submodule.neg_mem _ (w650980.w433480 x i), Submodule.zero_mem _]
def w201609 (t : Fin e → ℂ) : Subfield ℂ := (algebraicClosure (v457408 t) ℂ).toSubfield
theorem w183701 : f ∈ w201609 t ↔ IsIntegral (v457408 t) f := mem_algebraicClosure_iff'
theorem w791408 : v457408 t ≤ w201609 t := fun f h => w183701.2 (isIntegral_algebraMap (x := (⟨f, h⟩ : v457408 t)))
theorem w413391 (j) : t j ∈ v457408 t := le_sup_right (a := w340002) (Subfield.subset_closure ⟨j, rfl⟩)
theorem w892407 (h : f ∈ w340002) : f ∈ w201609 t := w791408 (le_sup_left (a := w340002) h)
theorem w100799 {F : Subfield ℂ} (l : F ≤ w201609 t) (h : IsIntegral F f) : f ∈ w201609 t :=
  w183701.2 (isIntegral_trans (A := algebraicClosure (v457408 t) ℂ) f (h.map_of_comp_eq (Subfield.inclusion l) (.id _) rfl))
theorem w688870 {R : Polynomial (MvPolynomial κ ℂ)} (n : R.map (eval x) ≠ 0) (c : ∀ m μ, (R.coeff m).coeff μ ∈ w340002) (h : ∀ j, x j ∈ w201609 t)
    (z : R.eval₂ (eval x) f = 0) : f ∈ w201609 t := by
  obtain ⟨P, p⟩ := (Polynomial.mem_lifts _).1 ((Polynomial.lifts_iff_coeff_lifts (f := algebraMap (w201609 t) ℂ) (R.map (eval x))).2 fun m =>
    ⟨⟨_, eval_mem (fun μ _ => w892407 (c m μ)) h⟩, (Polynomial.coeff_map (eval x) m).symm⟩)
  exact w100799 le_rfl (IsAlgebraic.isIntegral ⟨P, fun o => n (by rw [← p, o, Polynomial.map_zero]), by
    rw [← Polynomial.eval_map_algebraMap, p, Polynomial.eval_map, z]⟩)
theorem w974951 {s : Fin (e + 1) → ℂ} (n : s 0 ≠ 0) (j) : (Fin.cons 1 (w975834 s) : Fin (e + 1) → ℂ) j = s j / s 0 :=
  j.cases (div_self n).symm fun _ => rfl
theorem w065145 {r : ℕ} {A : Fin (e + 1) → Fin r → ℂ} (h : ∀ j i, A j i ∈ w340002) (z : Fin r → ℂ) {s : Fin (e + 1) → ℂ}
    (u : ∀ j, s j = ∑ i, A j i * z i) (n : s 0 ≠ 0) : (∀ i, z i / s 0 ∈ v099498 z) ∧ (∀ j, w975834 s j ∈ v099498 z) ∧
      v099498 z = v457408 (w975834 s) ⊔ .closure (.range (z · / s 0)) := by
  have v : ∀ j c, (∀ i, z i / c ∈ v099498 z) → s j / c ∈ v099498 z := fun j c k => by
    rw [u, Finset.sum_div]
    exact sum_mem fun i _ => (mul_div_assoc (A j i) _ c).symm ▸ mul_mem (le_sup_left (a := w340002) (h j i)) (k i)
  have a : ∀ i, z i / s 0 ∈ v099498 z := fun i => inv_div (s 0) (z i) ▸ inv_mem (v 0 _ fun k =>
    le_sup_right (a := w340002) (Subfield.subset_closure ⟨(k, i), rfl⟩))
  refine ⟨a, fun j => v _ _ a, le_antisymm (sup_le (le_sup_left.trans le_sup_left) (le_sup_right.trans' (Subfield.closure_le.2 ?_)))
    (sup_le (sup_le le_sup_left (Subfield.closure_le.2 ?_)) (Subfield.closure_le.2 ?_))⟩ <;> rintro _ ⟨p, rfl⟩
  exacts [show z p.1 / z p.2 ∈ _ from div_div_div_cancel_right₀ n (z p.1) (z p.2) ▸
    div_mem (Subfield.subset_closure ⟨p.1, rfl⟩) (Subfield.subset_closure ⟨p.2, rfl⟩), v _ _ a, a p]
theorem v511422 (d : Fin e → Derivation ℚ ℂ ℂ) {s : Fin (e + 1) → ℂ} (n : s 0 ≠ 0) :
    (Matrix.of fun i j => d i (w975834 s j)).det = v489123 s (fun j a => d a (s j)) / s 0 ^ (e + 1) := by
  have := w722501 (s 0)⁻¹ (fun a => d a (s 0)⁻¹) s fun j a => d a (s j)
  simp only [← smul_eq_mul, ← Derivation.leibniz] at this
  rw [w026361 _ _ fun a => by simp [n], ← Matrix.det_transpose] at this
  simpa [n, div_eq_inv_mul, w975834, Matrix.transpose] using this
theorem v757872 (h : e' = e) (d : Fin e' → Derivation ℚ ℂ ℂ) {s : Fin (e + 1) → ℂ} {s' : Fin (e' + 1) → ℂ} (n : s 0 ≠ 0) (n' : s' 0 ≠ 0)
    {J W W' l l' : ℂ} {w w' : ℕ} (u : v489123 (fun j => s (j.cast (congrArg (· + 1) h))) (fun j a => d a (s (j.cast (congrArg (· + 1) h)))) = J * W)
    (u' : v489123 s' (fun j a => d a (s' j)) = W') (v : l * W ^ w ≠ 0) (v' : W' ≠ 0) : ∃ δ, Dual (w975834 s') δ ∧
      l' ^ w / l ^ w' * (J ^ w * s 0) ^ w' / s' 0 ^ w = ((Matrix.of fun i j => δ i (w975834 s (Fin.cast h j))).det ^ w /
        (l * W ^ w / s 0 ^ (w * (e + 1) + 1))) ^ w' * (l' * W' ^ w' / s' 0 ^ (w' * (e' + 1) + 1)) ^ w := by
  subst h
  have p := (v511422 d n).trans (congrArg (· / _) u)
  have p' := (v511422 d n').trans (congrArg (· / _) u')
  generalize hT : (Matrix.of fun i j => d i (w975834 s' j)) = T at p'
  have q : ∀ x : Fin e' → ℂ, (Matrix.of fun a j => (∑ i, T⁻¹ a i • d i) (x j)) = T⁻¹ * Matrix.of fun i j => d i (x j) := fun x =>
    Matrix.ext fun a j => (congrFun (map_sum Derivation.coeFnAddMonoidHom (fun i => T⁻¹ a i • d i) _) _).trans (by simp [Matrix.mul_apply])
  refine ⟨fun a => ∑ i, T⁻¹ a i • d i, fun a j => (congrFun₂ (q _) a j).trans ?_, ?_⟩
  · rw [hT, Matrix.nonsing_inv_mul _ (p'.trans_ne (div_ne_zero v' (pow_ne_zero _ n'))).isUnit, Matrix.one_apply]
  · have := left_ne_zero_of_mul v
    have := right_ne_zero_of_mul v
    simp only [Fin.cast_eq_self]
    rw [q, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', p, p', pow_succ (s 0) (_ * _), pow_succ (s' 0) (_ * _), pow_mul', pow_mul' (s' 0)]
    have := pow_ne_zero (e' + 1) n
    have := pow_ne_zero (e' + 1) n'
    generalize s 0 ^ (e' + 1) = a at *
    generalize s' 0 ^ (e' + 1) = a' at *
    simp only [mul_pow, div_pow, inv_pow]
    rw [pow_right_comm W' w', pow_right_comm a' w']
    generalize W ^ w = b at *
    field_simp
variable [Fintype κ]
theorem w339806 (h : v441415 Y B k a ω) (l : B ≤ B') : v441415 Y B' k a ω :=
  let ⟨P, p, q, r, s⟩ := h; ⟨P, p, q, r, fun σ x t z => (s σ x t z).trans (by gcongr)⟩
theorem w581077 (h : v441415 Y B k a ω) (m : y ∈ Y) (ρ : ℂ) (u : f = ρ ^ k * a y) (v : ∀ j, x j = ρ * ω y j) :
    v441415 (Set.univ : Set Unit) B k (fun _ => f) fun _ => x := by
  obtain ⟨P, p, q, r, s⟩ := h
  rw [u, funext v]
  exact (w703024.w255593 _ _ _ _ B 0 k 1 (fun _ => a y) (fun _ => ω y) (fun _ => x) one_pos ⟨P, p, q, fun _ _ => r y m, s⟩).2.2.2.2 fun _ => ρ
theorem w735266 (v : w245186 Y (fun x (o : Option κ) => o.elim (a x) (ω x)) y) (h : v441415 (Set.univ : Set Unit) B k (fun _ => a y) fun _ => ω y) :
    v441415 Y B k a ω := by
  obtain ⟨P, p, q, r, s⟩ := h
  obtain ⟨F, rfl⟩ := (optionEquivLeft ℂ κ).surjective P
  obtain ⟨R, u⟩ := w933133.lift w340002.toSubring F fun μ => w277309 (optionEquivLeft_coeff_some_coeff_none ℂ κ μ F ▸ (q _).2 _)
  have w : ∀ x, (optionEquivLeft ℂ κ F).eval₂ (eval (ω x)) (a x) = aeval (R := w340002) (fun o : Option κ => o.elim (a x) (ω x)) R := fun x =>
    (Polynomial.eval_map _ _).symm.trans ((optionEquivLeft_elim_eval ℂ κ _ _ F).symm.trans (u ▸ eval_map _ _ R))
  exact ⟨_, p, q, fun x m => (w x).trans (v.2 R ((w y).symm.trans (r () trivial)) x m), s⟩
theorem w144627 {d : ℂ} (h : v441415 Y B k (fun _ => d * f) ω) (m : y ∈ Y) (n : d ≠ 0 ∧ w134706 B' d) (u : ∀ j, ω y j ∈ w201609 t) : f ∈ w201609 t :=
  let ⟨_, p, q, r, _⟩ := h
  inv_mul_cancel_left₀ n.1 f ▸ mul_mem (inv_mem (w892407 (w277309 n.2.1))) (w688870 (p.map _).ne_zero (fun m μ => w277309 ((q m).2 μ)) u (r y m))
end
variable {D : w063846} {P P' : w295602 D.n ℝ → Prop} {β : Fin (v426578 D) → w295602 D.n ℂ} {cd : w295602 D.n ℝ → Fin (v426578 D) → ℂ} {σ : Type} {U : w295602 D.n ℝ → σ → ℂ}
def w961495 (D : w063846) (P : w295602 D.n ℝ → Prop) : Prop := ∃ (ι : Type) (_ : Countable ι) (F : ι → w295602 D.n ℝ → ℂ), (∀ i, D.w750543 (F i)) ∧
  ∀ y ∈ D.X, (∀ i, F i y = 0 → ∀ x ∈ D.X, F i x = 0) → P y
theorem w961495.v873474 (h : w961495 D P) (h' : w961495 D P') : w961495 D fun y => P y ∧ P' y :=
  let ⟨_, _, F, a, b⟩ := h; let ⟨_, _, F', a', b'⟩ := h'
  ⟨_, inferInstance, Sum.elim F F', Sum.rec a a', fun y m u => ⟨b y m fun i => u (.inl i), b' y m fun i => u (.inr i)⟩⟩
theorem w376258 {ι : Type} [Countable ι] [Countable σ] {U : ι → w295602 D.n ℝ → σ → ℂ} (h : ∀ i o, D.w750543 (U i · o)) :
    w961495 D fun y => ∀ i, w245186 D.X (U i) y :=
  have := w933133.w430135; have := w933133.w335936 σ w340002
  ⟨ι × MvPolynomial σ w340002, inferInstance, fun p x => aeval (U p.1 x) p.2, fun p => w690205 _ (h p.1) p.2,
    fun _ m u i => ⟨m, fun R => u (i, R)⟩⟩
theorem w425456 [Countable σ] (h : ∀ o, D.w750543 (U · o)) : w961495 D (w245186 D.X U) :=
  let ⟨ι, c, F, a, b⟩ := w376258 (U := fun _ : Unit => U) fun _ => h; ⟨ι, c, F, a, fun y m u => b y m u ()⟩
theorem w961495.ex (c : w688233 D β cd) (h : w961495 D P) : ∃ y, P y := let ⟨_, _, F, a, b⟩ := h; let ⟨y, m, u⟩ := c.w806244 F a; ⟨y, b y m u⟩
theorem w107538 [Fintype σ] (w287158 : w192061) (c : w688233 D β cd) (h : ∀ o, D.w750543 (U · o)) {y} (v : w245186 D.X U y) (i) :
    ∃ d : Derivation ℚ ℂ ℂ, ∀ o, d (U y o) = v592540 D (β i) (U · o) y := by
  classical
  let φ : MvPolynomial σ w340002 →+* ℂ := eval₂Hom w340002.subtype (U y)
  let d : MvPolynomial σ w340002 →+ ℂ := .mk' (fun P => ∑ o, φ (pderiv o P) * v592540 D (β i) (U · o) y) fun P Q => by
    simp only [map_add, add_mul, Finset.sum_add_distrib]
  have k : φ.rangeRestrict.toAddMonoidHom.ker ≤ d.ker := fun P z => by
    have := c.w215410 (f := fun x => eval (U x) (map w340002.subtype P)) (g := fun x => eval (U x) 0) (fun x m =>
      (eval_map _ _ P).trans ((v.2 P (congrArg Subtype.val z) x m).trans (map_zero _).symm)) v.1 i
    rw [c.w650717 h _ v.1, c.w650717 h _ v.1] at this
    simp only [pderiv_map, eval_map, map_zero, zero_mul, Finset.sum_const_zero] at this
    exact this
  obtain ⟨d', e⟩ : ∃ d' : φ.range →+ ℂ, ∀ P, d' (φ.rangeRestrict P) = d P :=
    ⟨φ.rangeRestrict.toAddMonoidHom.liftOfSurjective φ.rangeRestrict_surjective ⟨d, k⟩,
      φ.rangeRestrict.toAddMonoidHom.liftOfRightInverse_comp_apply _ _ ⟨d, k⟩⟩
  obtain ⟨δ, u⟩ := w287158 _ φ.range.subtype d' Subtype.val_injective (φ.rangeRestrict_surjective.forall₂.2 fun P Q => by
    rw [← map_mul, e, e, e]
    show ∑ _, _ = φ P * ∑ _, _ + φ Q * ∑ _, _
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc])
  refine ⟨δ, fun o => (congrArg δ (eval₂Hom_X' _ _ o).symm).trans ((u (φ.rangeRestrict (X o))).trans ((e _).trans ?_))⟩
  show ∑ _, _ = _
  simp [pderiv_X, Pi.single_apply, apply_ite φ]

end w581521.w632733.H.X
