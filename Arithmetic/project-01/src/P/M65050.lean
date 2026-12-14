import P.M75496
import P.M80863
import P.M45004

namespace w595962

open w242173.K Matrix Complex w439130.w611278

variable {g M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem v818345.w849549 (T : v818345 (Fin g)) : ∃ γ : w618230 (Fin g),
    (∀ a, γ.map a = T.map a + v422919 2 T.w755921) ∧ ∀ a, γ.phase a = ex (sym (v422919 2 T.w755921) (T.map a)) := by
  have key : ∀ (n : ℕ) l, ∃ l', T.map (v422919 n l) = v422919 n l' := fun n l =>
    (T.w127640 l).imp fun l' e => by rw [v422919, v422919, map_smul, e]
  refine ⟨⟨T.map.toEquiv.trans (Equiv.addRight (v422919 2 T.w755921)),
    fun a => ex (sym (v422919 2 T.w755921) (T.map a)), fun n a a' => ?_, ⟨T.w755921, by simp⟩,
    fun a => w649072 _, fun M l _ => ?_⟩, fun _ => rfl, fun _ => rfl⟩
  · simp only [v154270, Equiv.trans_apply, LinearEquiv.coe_toEquiv, Equiv.coe_addRight,
      add_sub_add_right_eq_sub, ← map_sub]
    refine ⟨fun ⟨l, e⟩ => (T.w014816 l).imp fun l' e' => ?_, fun ⟨l, e⟩ => e ▸ key n l⟩
    rw [← T.map.symm_apply_apply (a - a'), e, v422919, v422919, map_smul, e']
  · rcases eq_or_ne M 0 with rfl | hM
    · simp
    obtain ⟨l', e⟩ := key M l
    have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
    rw [e, v422919, v422919, w561525.w370283, w561525.w542873, w561525.w319795, ex, ← exp_nat_mul,
      ← exp_int_mul_two_pi_mul_I (T.w755921.1 ⬝ᵥ l'.2 - T.w755921.2 ⬝ᵥ l'.1)]
    generalize T.w755921.1 ⬝ᵥ l'.2 - T.w755921.2 ⬝ᵥ l'.1 = k
    congr 1
    push_cast
    field_simp
    ring

theorem w811532 {b b' : w529675 (Fin g) M} (h : v154270 1 (v749107 b) (v749107 b')) : b = b' := by
  obtain ⟨l, hl⟩ := h
  have key (u v : Fin M) (k : ℤ) (e : (u : ℝ) / M - (v : ℝ) / M = k) : u = v := by
    have M0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 u.pos.ne'
    rw [← sub_div, div_eq_iff M0] at e
    have e' : ((u : ℕ) : ℤ) - (v : ℕ) = k * M := by exact_mod_cast e
    have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left k e'.symm) (abs_lt.2 (by omega))
    omega
  exact Prod.ext (funext fun i => key _ _ (l.1 i) (by simpa [v749107, v422919, w502884] using congrFun (congrArg Prod.fst hl) i))
    (funext fun i => key _ _ (l.2 i) (by simpa [v749107, v422919, w502884] using congrFun (congrArg Prod.snd hl) i))

theorem w910223 (hM : M ≠ 0) (b : w529675 (Fin g) M) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym (v749107 b) (w502884 l)) ^ (2 * M) = 1 := by
  have M0 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  rw [w561525.w971033, w561525.w370283, w561525.w319795]
  generalize (w561525.up b).1 ⬝ᵥ l.2 - (w561525.up b).2 ⬝ᵥ l.1 = k
  generalize l.1 ⬝ᵥ l.2 = m
  rw [ex, ← exp_nat_mul, ← exp_int_mul_two_pi_mul_I (M * m + k)]
  congr 1
  push_cast
  field_simp

theorem v818345.w423476 (T : v818345 (Fin g)) (hM : M ≠ 0) (h₂ : Even M) :
    ∃ s : v697191 g M, ∀ Ω W κ, w421579 Ω → w421579 W → T.w643928 Ω W κ → s.w891620 Ω W := by
  obtain ⟨γ, hγ, hφ⟩ := T.w849549
  have h₁ (b : w529675 (Fin g) M) : ∃ (b' : w529675 (Fin g) M) (l : _), γ.map (v749107 b) = v749107 b' + w502884 l := by
    obtain ⟨b', l, e⟩ := (((γ.w819990 M _ _).2 (w397813 hM dvd_rfl b)).trans
      (γ.map_zero.w955924 h₂ hM)).w828406 hM
    exact ⟨b', l, by simpa [v422919, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : v154270 1 (γ.map (v749107 b)) (v749107 (σ b)) := ⟨l b, by simp [hσ, v422919]⟩
  have h₄ (b : w529675 (Fin g) M) : w855666 b ≠ 0 := w561525.w714227 _
  refine ⟨⟨σ, fun b => w855666 b * γ.phase (v749107 b) * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (v749107 (σ b)) (w502884 (l b))) /
    w855666 (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, fun Ω W κ w976298 hW h => ?_⟩
  · obtain ⟨b', e⟩ := γ.w936063 hM h₂ (w397813 hM dvd_rfl b)
    exact ⟨b', w811532 ((h₃ b').symm.trans e)⟩
  · have k (b : w529675 (Fin g) M) : w855666 b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, w864774, one_pow]
    have k' : γ.phase (v749107 b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, w561525.w971033, ← v422919, γ.w033751 M _ h₂, one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, w910223 hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ := hχ q ((γ.w819990 4 _ _).1 (hq.trans (γ.map_zero.w955924 (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.v873494 two_ne_zero (one_dvd 2)).trans ((γ.w819990 2 _ _).2 hc)⟩
  obtain ⟨B, hB, hj⟩ := h.w698566 w976298 hW
  refine ⟨κ, h.1, funext fun b => ?_, funext fun f => ?_⟩
  · have := h₄ (σ b)
    rw [Pi.smul_apply, v697191.null, w360781 w976298.1, w360781 hW.1,
      h.2.2, v159054, ofReal_one, one_mul, ← hφ, ← hγ, hσ, ← w279448 hW.1, w833951, w279448 hW.1,
      smul_eq_mul]
    field_simp
  · have e : (of fun i j => w769181 Ω (v749107 (f i)) j) = of (fun i j => (κ * (γ.phase (v749107 (f i)) *
        ex (((l (f i)).1 ⬝ᵥ (l (f i)).2 : ℤ) + sym (v749107 (σ (f i))) (w502884 (l (f i)))))) *
          ((of fun i j => w769181 W (v749107 (σ (f i))) j) * B) i j) := by
      ext i j
      simp only [of_apply, hj, ← hφ, ← hγ, hσ, Pi.smul_apply, vecMul, dotProduct, mul_apply, w833951,
        smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    have k : ∏ i, w855666 (σ (f i)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => h₄ _
    rw [Pi.smul_apply, v697191.v489398, w282201 w976298, w282201 hW, w283965, e, det_mul_column,
      det_mul, w283965, smul_eq_mul]
    simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_option, w825767, Function.comp_apply, w277345]
    rw [← mul_assoc (_ / _), div_mul_cancel₀ _ k, ← mul_assoc, ← mul_assoc, mul_pow _ B.det, hB]
    ring

theorem v697191.w280352 : ∃ s : v697191 g M, s.v223920 ∧ ∀ Ω, s.null Ω = w667951 M Ω ∧
    s.v489398 Ω = fun f => w593078 M Ω f ^ 4 := by
  let s : v697191 g M := ⟨id, fun _ => 1, Function.surjective_id, fun _ => one_pow _, fun _ h => h⟩
  have h (Ω) : s.null Ω = w667951 M Ω ∧ s.v489398 Ω = fun f => w593078 M Ω f ^ 4 :=
    ⟨funext fun b => one_mul _, funext fun f => by simp [v697191.v489398, s]⟩
  have k (Ω) : s.w891620 Ω Ω := ⟨1, one_ne_zero, by simp [h], by simp [h]⟩
  exact ⟨s, ⟨fun Ω w976298 => ⟨Ω, w976298, k Ω⟩, fun Ω w976298 => ⟨Ω, w976298, k Ω⟩⟩, h⟩

theorem v697191.w904714 (r s : v697191 g M) :
    ∃ u : v697191 g M, ∀ Ω W Z, r.w891620 Ω W → s.w891620 W Z → u.w891620 Ω Z := by
  refine ⟨⟨s.map ∘ r.map, fun b => r.phase b * s.phase (r.map b), s.surjective.comp r.surjective,
    fun b => by rw [mul_pow, r.w033751, s.w033751, one_mul], fun χ h => s.w537560 _ (r.w537560 χ h)⟩, ?_⟩
  rintro Ω W Z ⟨c, c0, h₁, h₂⟩ ⟨d, d0, k₁, k₂⟩
  refine ⟨c * d, mul_ne_zero c0 d0, funext fun b => ?_, funext fun f => ?_⟩
  · simp only [h₁, Pi.smul_apply, v697191.null, k₁, smul_eq_mul, Function.comp_apply]
    ring
  · have k := congrFun k₂ (r.map ∘ f)
    rw [congrFun h₂ f]
    simp only [Pi.smul_apply, v697191.v489398, smul_eq_mul, Function.comp_apply, mul_pow, Finset.prod_mul_distrib,
      Function.comp_assoc] at k ⊢
    rw [k]
    ring

theorem v155653.w862070 {W : Matrix (Fin g) (Fin g) ℂ} (s : v155653 Ω W) :
    ∃ (T : v818345 (Fin g)) (f : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ), f Ω = W ∧
      ∀ Z, w421579 Z → w421579 (f Z) ∧ (∃ Y, w421579 Y ∧ f Y = Z) ∧ ∃ κ, T.w643928 Z (f Z) κ := by
  cases s with
  | translate S hS =>
    obtain ⟨T, hT⟩ := w866868 hS
    exact ⟨T, fun Z => Z + S.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨w368538 k hS, w793610 k hS, _, hT Z k⟩⟩
  | rotate U hU =>
    obtain ⟨T, hT⟩ := w756514 hU
    exact ⟨T, fun Z => (U.map (Int.cast : ℤ → ℂ))ᵀ * Z * U.map (Int.cast : ℤ → ℂ), rfl, fun Z k =>
      ⟨w974912 k hU, w272194 k hU, _, hT Z k⟩⟩
  | invert i =>
    exact ⟨_, w452761 i, rfl, fun Z k =>
      ⟨w711506 k i, w684166 k i, _, w432085 k i⟩⟩

theorem w423476 (hM : M ≠ 0) (h₂ : Even M) (h : w421579 Ω) {W : Matrix (Fin g) (Fin g) ℂ}
    (c : Relation.ReflTransGen v155653 Ω W) : ∃ s : v697191 g M, s.v223920 ∧ s.w891620 Ω W := by
  induction c with
  | refl =>
    obtain ⟨s, hs, k⟩ := v697191.w280352 (g := g) (M := M)
    exact ⟨s, hs, 1, one_ne_zero, by simp [k], by simp [k]⟩
  | tail c st ih =>
    obtain ⟨r, r₁, r₂⟩ := ih
    obtain ⟨T, f, rfl, hf⟩ := st.w862070
    obtain ⟨s, hs⟩ := T.w423476 hM h₂
    have k (Z) (w512847 : w421579 Z) : s.w891620 Z (f Z) := (hf Z w512847).2.2.elim fun κ => hs _ _ κ w512847 (hf Z w512847).1
    obtain ⟨u, hu⟩ := r.w904714 s
    refine ⟨u, ⟨fun X hX => ?_, fun Z w512847 => ?_⟩, hu _ _ _ r₂ (k _ (w923339 c h))⟩
    · obtain ⟨Y, hY, e⟩ := r₁.1 X hX
      exact ⟨_, (hf Y hY).1, hu _ _ _ e (k Y hY)⟩
    · obtain ⟨Y, hY, rfl⟩ := (hf Z w512847).2.1
      obtain ⟨X, hX, e⟩ := r₁.2 Y hY
      exact ⟨X, hX, hu _ _ _ e (k Y hY)⟩

end w595962
