import P.M95504

set_option autoImplicit false
noncomputable section
namespace w581521.w747705
open Matrix Complex w581521.w063846
open MvPolynomial (eval X C)
open w810138 (w890648 w536605)

variable {D : w063846} {x y : w295602 D.n ℝ} {u ξ η Δ q : w295602 D.n ℂ} {c : w427199 D.n ℂ}

theorem w142278 (hx : x ∈ D.X) (h : w654877 x (-I) η) (a : N.v298013 D (D.e2 η)) (t : D.w062698 η x y) :
    (∀ u, w654877 y I u → w654877 x I (D.e2 (-η) *ᵥ u)) ∧ ∀ u, D.pm x *ᵥ (D.e2 (-η) *ᵥ u) = 0 → D.pm y *ᵥ u = 0 := by
  obtain ⟨w674330, w399631⟩ := w116488 hx h
  have n1 := t.2 ▸ w624273 t.1 (v337716 y - D.e2 η *ᵥ v337716 x)
  have e : D.e2 η * D.w046811 x = (D.w046811 y - ad D.L ℂ (v337716 y - D.e2 η *ᵥ v337716 x)) * D.e2 η := by
    rw [w550753, w046811, w046811, sub_sub_cancel, a.2]
  generalize v337716 y - D.e2 η *ᵥ v337716 x = m at n1 e
  generalize D.e2 η = g, D.e2 (-η) = g' at w674330 w399631 e ⊢
  have w570428 : ∀ u, w654877 y I u → ad D.L ℂ m *ᵥ u = 0 := fun u w => (n1.w059037 w).v665726 t.1 2 (by push_cast; ring) (by norm_num)
  refine ⟨fun u w => ?_, fun u w => ?_⟩
  · rw [w654877, mulVec_mulVec, ← one_mul (D.w046811 x), ← w674330, mul_assoc g', e, mul_assoc, mul_assoc, w399631, mul_one, ← mulVec_mulVec,
      sub_mulVec, w570428 u w, sub_zero, w, mulVec_smul]
  · have w074350 : D.pm y * ad D.L ℂ m = ad D.L ℂ m * D.v132842 y := by
      have s := n1.shift
      have s2 : D.w046811 y * (ad D.L ℂ m * D.w046811 y) = _ := (mul_assoc _ _ _).symm.trans (congrArg (· * D.w046811 y) s)
      simp only [w063846.pm, v132842, sq, smul_mul_assoc, mul_smul_comm, sub_mul, mul_add, add_mul, mul_neg, mul_assoc, s, s2]
      module
    rw [show ad D.L ℂ m * D.v132842 y = 0 from ext_iff_mulVec.2 fun u => by
      rw [← mulVec_mulVec, w570428 _ (w624273 t.1 u), zero_mulVec]] at w074350
    have w809400 : D.pm y * g * D.w046811 x = -I • (D.pm y * g) := by
      rw [mul_assoc, e, ← mul_assoc, mul_sub, w074350, sub_zero, (w910285 t.1).2.1, smul_mul_assoc]
    have w888237 : D.pm y * g * D.pm x = D.pm y * g := by
      generalize D.pm y * g = G at w809400
      simp only [w063846.pm, sq, mul_smul_comm, mul_sub, ← mul_assoc, w809400, smul_mul_assoc]
      match_scalars
      linear_combination -I_mul_I
    rw [← mul_one (D.pm y), ← w399631, ← mul_assoc, ← w888237, ← mulVec_mulVec, ← mulVec_mulVec, w, mulVec_zero]

def w354531 (x : w295602 D.n ℝ) (c : w427199 D.n ℂ) (q η : w295602 D.n ℂ) : w295602 D.n ℂ := D.pm x *ᵥ (D.e2 (-η) *ᵥ (c *ᵥ (v337716 x - q + I • η)))

theorem top (h : w654877 x (-I) η) (t : D.w062698 η x y) (h1 : c * D.w046811 y = D.w046811 y * c) (h2 : c *ᵥ (v337716 y - q) = 0) :
    w654877 y I (c *ᵥ (v337716 x - q + I • η)) := by
  have n1 := t.2 ▸ w624273 t.1 (v337716 y - D.e2 η *ᵥ v337716 x)
  rw [show v337716 x - q + I • η = v337716 y - q - (v337716 y - D.e2 η *ᵥ v337716 x) by rw [w564451 h]; abel, mulVec_sub c (v337716 y - q), h2,
    zero_sub]
  refine w654877.v480196 ?_
  rw [w654877, mulVec_mulVec, ← h1, ← mulVec_mulVec, n1, mulVec_smul]

theorem w040158 {n : ℕ} {f : ℂ → w295602 n ℂ} (a b c d : w295602 n ℂ) (h : ∀ e, f e = a + e • b + e ^ 2 • c + e ^ 3 • d)
    (h' : ∀ i, deriv (fun e => f e i) 0 = 0) : b = 0 := funext fun i => by
  have : HasDerivAt (fun e : ℂ => a i + e * b i + e ^ 2 * c i + e ^ 3 * d i) _ 0 :=
    ((((hasDerivAt_id' 0).mul_const _).const_add _).fun_add ((hasDerivAt_pow 2 0).mul_const _)).fun_add
      ((hasDerivAt_pow 3 0).mul_const _)
  simpa using this.deriv.symm.trans (Eq.trans (by simp only [h]; rfl) (h' i))

theorem w107538 (hx : x ∈ D.X) (h : w654877 x (-I) η) (a : N.v298013 D (D.e2 η)) (t : D.w062698 η x y) (h1 : c * D.w046811 y = D.w046811 y * c)
    (h2 : c *ᵥ (v337716 y - q) = 0) (hΔ : w654877 x (-I) Δ) (h3 : ∀ i, deriv (fun e : ℂ => w354531 x c q (η + e • Δ) i) 0 = 0) :
    c *ᵥ (D.pm y *ᵥ Δ) = 0 := by
  obtain ⟨f1, f2⟩ := w142278 hx h a t
  have m1 := (hΔ.w059037 (f1 _ (top h t h1 h2))).pm (by ring)
  have e : ∀ e : ℂ, w354531 x c q (η + e • Δ) = D.pm x *ᵥ (D.e2 ((-e) • Δ) *ᵥ (D.e2 (-η) *ᵥ (c *ᵥ (v337716 x - q + I • η)) +
      (e * I) • D.e2 (-η) *ᵥ (c *ᵥ Δ))) := fun e => by
    rw [w354531, neg_add_rev, ← neg_smul, w633736 hx (hΔ.smul _) h.v480196, ← mulVec_mulVec, smul_add, ← add_assoc, smul_smul,
      mulVec_add c, mulVec_add (D.e2 (-η)), mulVec_smul, mulVec_smul, mul_comm I]
  replace f2 := f2 (c *ᵥ Δ)
  generalize D.e2 (-η) *ᵥ (c *ᵥ (v337716 x - q + I • η)) = m, D.e2 (-η) *ᵥ (c *ᵥ Δ) = k at m1 e f2
  have := w040158 (D.pm x *ᵥ m) (I • D.pm x *ᵥ k) ((2 : ℂ)⁻¹ • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ (ad D.L ℂ Δ *ᵥ m)) -
    I • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ k)) ((2⁻¹ * I) • D.pm x *ᵥ (ad D.L ℂ Δ *ᵥ (ad D.L ℂ Δ *ᵥ k))) (fun s => (e s).trans (by
      simp only [w003624, w758509, smul_mulVec, mulVec_add, mulVec_smul, m1]
      module)) h3
  rw [mulVec_mulVec, show c * D.pm y = D.pm y * c from ((((show Commute c _ from h1).smul_right I).sub_right
    ((show Commute c _ from h1).pow_right 2)).smul_right _), ← mulVec_mulVec]
  exact f2 ((smul_eq_zero.1 this).resolve_left I_ne_zero)

section
variable {σ : Type} {n : ℕ} {f g : (σ → ℂ) → w295602 n ℂ}
def w863079 (f : (σ → ℂ) → w295602 n ℂ) : Prop := ∀ j, ∃ P, ∀ z, eval z P = f z j
theorem w863079.const (a : w295602 n ℂ) : w863079 fun _ : σ → ℂ => a := fun j => ⟨C (a j), fun _ => MvPolynomial.eval_C _⟩
theorem w863079.v910903 (e : Fin n → σ) : w863079 fun z => z ∘ e := fun j => ⟨X (e j), fun _ => MvPolynomial.eval_X _⟩
theorem w863079.add (h : w863079 f) (h' : w863079 g) : w863079 fun z => f z + g z := fun j =>
  (h j).elim fun P a => (h' j).elim fun Q b => ⟨P + Q, fun z => by rw [map_add, a, b]; rfl⟩
theorem w863079.v121055 (h : w863079 f) (h' : w863079 g) : w863079 fun z => f z - g z := fun j =>
  (h j).elim fun P a => (h' j).elim fun Q b => ⟨P - Q, fun z => by rw [map_sub, a, b]; rfl⟩
theorem w863079.smul (h : w863079 f) (c : ℂ) : w863079 fun z => c • f z := fun j =>
  (h j).elim fun P a => ⟨C c * P, fun z => by rw [map_mul, a, MvPolynomial.eval_C]; rfl⟩
theorem w863079.mul {M : (σ → ℂ) → w427199 n ℂ} (h : ∀ i, w863079 fun z => M z i) (h' : w863079 f) : w863079 fun z => M z *ᵥ f z := fun i => by
  choose P a using h i
  choose Q b using h'
  exact ⟨∑ j, P j * Q j, fun z => by simp only [map_sum, map_mul, a, b]; rfl⟩
theorem w863079.ad (L : w148367 n) (h : w863079 f) (i : Fin n) : w863079 fun z => ad L ℂ (f z) i := fun j => by
  choose Q b using h
  exact ⟨∑ k, Q k * C (L.c k i j : ℂ), fun z => by simp [w581521.ad, b, Matrix.sum_apply]⟩
end

theorem w566369 {σ : Type} {M : (σ → ℂ) → w427199 D.n ℂ} {f : (σ → ℂ) → w295602 D.n ℂ} (x : w295602 D.n ℝ) (q : w295602 D.n ℂ)
    (h : ∀ i, w863079 fun z => M z i) (h' : w863079 f) : w863079 fun z => w354531 x (M z) q (f z) := by
  have a := w863079.mul h ((w863079.const (v337716 x - q)).add (h'.smul I))
  have b := ((w863079.const 0).v121055 h').ad D.L
  simp only [zero_sub] at b
  simp only [w354531, w003624]
  exact w863079.mul (fun _ => .const _) ((a.add (w863079.mul b a)).add ((w863079.mul b (w863079.mul b a)).smul _))

theorem w667821 (ch : N.w722121) (w109143 : N.w781405) (hx : x ∈ D.X) (hy : y ∈ D.X) :
    w654877 x (-I) (D.co x y) ∧ N.v298013 D (D.e2 (D.co x y)) ∧ D.w062698 (D.co x y) x y :=
  have h := ((ch D).1 x hx).2 y hy
  ⟨h.1 ▸ w061928 hx _, (w109143 D).1 _ (((w109143 D).2.2 x hx).2.1 _ h.1), h.2.1⟩

theorem v379739 (ta : w810138.w491145) (w924829 : F.w311857) (w497427 : F.w973823) (ch : N.w722121) (w109143 : N.w781405) : F.v999912 := by
  intro D U U' N v y w hy hw rk w579066 w573381 hU hU' h
  have x0 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem
  have w277002 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self one_pos
  obtain ⟨⟨N', d⟩, a1, -, -, -, -, -, -, a2⟩ := w924829 D U' _ hU'
  obtain ⟨v', hv'⟩ := (a1 N').1 d
  have c := fun t ht => w667821 ch w109143 x0 (hy.2.1 t ht)
  have c1 := fun t ht => w206987 (N := N') w109143 (hy.2.1 t ht) ((a2 N' v' hv' _ (hy.2.1 t ht)).2
    ((w497427 D U' _ hU').1 _ (h t ht).1).1)
  have c2 : ∀ t ∈ Metric.ball (0 : ℂ) 1, v879687 N' (v'.map Int.cast) *ᵥ (v337716 (y t) - v337716 (y 0)) = 0 := fun t ht =>
    (congrArg _ (funext fun i => (ofReal_sub _ _).symm)).trans (w026602 hv' hU' (h t ht).1.2)
  have w165243 := w863079.v910903 (σ := Fin D.n × Fin D.n ⊕ Fin D.n) .inr
  choose w465394 e0 using (w863079.mul (fun i => .const (D.pm D.y₀ i)) w165243).v121055 w165243
  choose w926895 e1 using w566369 (M := fun z => v879687 N (of fun i j => z (Sum.inl (i, j)))) D.y₀ 0
    (fun i => (w863079.const _).v121055 (w863079.v910903 fun j => Sum.inl (i, j))) w165243
  choose E2 e2 using w566369 (M := fun _ => v879687 N' (v'.map Int.cast)) D.y₀ (v337716 (y 0)) (fun _ => .const _) w165243
  obtain ⟨W, w352017, w926680⟩ : ∃ W : Submodule ℂ (w295602 D.n ℂ), Module.finrank ℂ W = Module.finrank ℂ ↥(D.slice U' (y 0) ⊓
      D.slice U (y 0)) ∧ ∀ Δ, D.pm D.y₀ *ᵥ Δ = Δ → D.pm (y 0) *ᵥ Δ ∈ D.slice U' (y 0) ⊓ D.slice U (y 0) → Δ ∈ W := by
    have i := invertibleOfIsUnitDet _ (((ch D).1 _ x0).2 _ hU.1).2.2.1.isUnit
    refine ⟨_, (toLinearEquiv' _ i).symm.finrank_map_eq _, fun Δ a b => ⟨_, b, (toLinearEquiv' _ i).symm_apply_eq.2 ?_⟩⟩
    change _ = (_ + _) *ᵥ Δ
    rw [add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, sub_mulVec 1 (D.pm D.y₀), one_mulVec, a, sub_self, mulVec_zero,
      add_zero]
  rw [← w352017]
  refine ta _ _ _ 1 (w536605 w) _ (Sum.elim w465394 (Sum.elim w926895 E2)) W hw hy.1 rk ?_ fun Δ k => ?_
  · rintro (i | i | i) t ht
    · exact (e0 i _).trans (congrFun (sub_eq_zero.2 (((ch D).1 _ x0).2 _ (hy.2.1 t ht)).1) i)
    · obtain ⟨w456038, w475049, w303567⟩ := c t ht
      have w824431 := congrArg (· *ᵥ v337716 D.y₀) (((((w109143 D).2.2 _ x0).2.2.2 _ _ w475049 w303567).2.2 (w t)).1 (h t ht).2).1
      have w353047 := (w823051 D.y₀).pm (by ring)
      simp only [← mulVec_mulVec, sub_mulVec, one_mulVec, w353047, sub_zero, zero_mulVec,
        inv_eq_left_inv (w116488 x0 w456038).1] at w824431
      refine (e1 i _).trans (congrFun (show w354531 D.y₀ (v879687 N (w t)) 0 (D.co D.y₀ (y t)) = 0 from ?_) i)
      rw [w354531, sub_zero, ← w564451 w456038, v879687, sub_mulVec, mulVec_sub, mulVec_sub, w824431, sub_zero, smul_mulVec, one_mulVec,
        mulVec_smul, mulVec_mulVec (v337716 D.y₀), (w116488 x0 w456038).1, one_mulVec, mulVec_smul, w353047, smul_zero]
    · obtain ⟨w456038, w475049, w303567⟩ := c t ht
      exact (e2 i _).trans (congrFun (((w142278 x0 w456038 w475049 w303567).1 _ (top w456038 w303567 (c1 t ht) (c2 t ht))).pm rfl) i)
  obtain ⟨w456038, w475049, w303567⟩ := c 0 w277002
  have d0 := sub_eq_zero.1 (w040158 (f := fun e => D.pm D.y₀ *ᵥ (D.co D.y₀ (y 0) + e • Δ) - (D.co D.y₀ (y 0) + e • Δ))
    (D.pm D.y₀ *ᵥ D.co D.y₀ (y 0) - D.co D.y₀ (y 0)) (D.pm D.y₀ *ᵥ Δ - Δ) 0 0
    (fun e => by rw [mulVec_add, mulVec_smul]; module) fun i => by
      have := k (.inl i)
      simp only [Sum.elim_inl, e0] at this
      exact this)
  have d1 : w654877 D.y₀ (-I) Δ := d0 ▸ w061928 x0 Δ
  refine w926680 Δ d0 ⟨⟨w987219 hv' (w107538 x0 w456038 w475049 w303567 (c1 0 w277002) (c2 0 w277002) d1 fun i => ?_), _, rfl⟩, w987219 w573381 (w107538 (q := 0) x0 w456038 w475049 w303567
    (w206987 w109143 hU.1 (w579066 ▸ (h 0 w277002).2)) (by rw [sub_zero]; exact w026602 w573381 (w405687 hU) hU.2.2) d1 fun i => ?_), _, rfl⟩
  · have := k (.inr (.inr i))
    simp only [Sum.elim_inr, e2] at this
    exact this
  · have := k (.inr (.inl i))
    simp only [Sum.elim_inr, Sum.elim_inl, e1] at this
    rw [← w579066]
    exact this

end w581521.w747705
