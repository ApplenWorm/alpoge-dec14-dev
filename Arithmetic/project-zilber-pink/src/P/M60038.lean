import P.M30289

set_option autoImplicit false
noncomputable section
namespace w581521.w926680.A
open Matrix Complex w581521.L
open W (w945785 w997872)
open w964983 (w379299 v376252 w595371 w731612)
open w964983.P (w350410 w744003 w088943)
open Z.w384949 (w810415 w568519)

section
variable {n : ℕ} {L L' : w148367 n} {g g' h : w427199 n ℝ} {a a' : w295602 n ℝ} {m : a ∈ w715738 L} {m' : a' ∈ w715738 L'} (i : Is L L' g g')
  (b : g *ᵥ a ∈ w581521.v202846 L' a')
include i b
lemma Is.w425014 (r : w379299 ⟨n, L, a, m⟩ h) : w379299 ⟨n, L', a', m'⟩ (g * (h * g')) :=
  have j := (i.symm.mul (w586945 r)).mul i
  ⟨⟨isUnit_det_of_right_inverse j.e, j.h⟩, fun y hy => by
    rw [← mulVec_mulVec, ← mulVec_mulVec]
    exact i.v202846 b m (r.2 _ (i.symm.v202846 (i.v037707 b m m') m' hy))⟩
lemma Is.v424036 (r : h ∈ w997872 ⟨n, L, a, m⟩) : g * (h * g') ∈ w997872 ⟨n, L', a', m'⟩ :=
  (isPreconnected_connectedComponentIn.image (fun h => g * (h * g')) (continuous_const.matrix_mul
    (continuous_id.matrix_mul continuous_const)).continuousOn).subset_connectedComponentIn
    ⟨1, mem_connectedComponentIn (connectedComponentIn_nonempty_iff.1 ⟨h, r⟩), (congrArg _ (one_mul _)).trans i.e⟩
    (by rintro _ ⟨_, c, rfl⟩; exact i.w425014 b (connectedComponentIn_subset {g | w379299 ⟨n, L, a, m⟩ g} 1 c)) ⟨h, r, rfl⟩
lemma Is.w883369 : ∃ h₀ G G', w379299 ⟨n, L', a', m'⟩ h₀ ∧ Is L L' G G' ∧ a' = G *ᵥ a ∧ g = h₀ * G := by
  obtain ⟨h₀, k, r, r', e, z⟩ := w568519 (D := ⟨n, L', a', m'⟩) b
  have j : Is L' L' h₀ k := ⟨e, r.1.2⟩
  exact ⟨h₀, _, _, r, i.mul j.symm, by rw [← mulVec_mulVec, ← show h₀ *ᵥ a' = _ from z, j.v153197], by rw [← mul_assoc, e, one_mul]⟩
lemma Is.w411020 (w130284 : v783488.w832119) {f : w295602 n ℝ → ℂ} (k : w063846.w750543 ⟨n, L', a', m'⟩ f) : w063846.w750543 ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) := by
  obtain ⟨h₀, G, G', r, j, e, rfl⟩ := i.w883369 (m' := m') b
  simpa only [mulVec_mulVec] using j.w499379 (m := m) e (w238612 w130284 r k)
lemma Is.w733708 (w130284 : v783488.w832119) (f : w295602 n ℝ → ℂ) : w063846.w750543 ⟨n, L', a', m'⟩ f ↔ w063846.w750543 ⟨n, L, a, m⟩ fun x => f (g *ᵥ x) :=
  ⟨i.w411020 b w130284, fun k => by simpa only [i.symm.v153197] using i.symm.w411020 (m := m') (i.v037707 b m m') w130284 k⟩
end

theorem v159054 (cn : w731612) (w130284 : v783488.w832119) : w975152 := by
  rintro ⟨n, L, a, m⟩ ⟨n', L', a', m'⟩ g ⟨h1, rfl : n = n', h2, b⟩
  have i : Is L L' g g⁻¹ := ⟨mul_nonsing_inv g ((isUnit_iff_isUnit_det g).1 (mulVec_surjective_iff_isUnit.1 (LinearMap.range_eq_top.1
    (Submodule.eq_top_of_finrank_eq (h1.trans (Module.finrank_fin_fun ℝ).symm))))), h2⟩
  have b' := i.v037707 b m m'
  refine ⟨Set.InvOn.bijOn (f' := (g⁻¹ *ᵥ ·)) ⟨fun x _ => i.v153197 x, fun x _ => i.symm.v153197 x⟩ (fun x => i.v202846 b m) fun x => i.symm.v202846 b' m',
    i.w770535, i.co, i.w733708 b w130284, ?_⟩
  obtain ⟨h₀, G, G', r, j, e, eg⟩ := i.w883369 (m' := m') b
  have mG : ∀ x ∈ v202846 L a, G *ᵥ x ∈ v202846 L' a' := fun x => j.v202846 (by rw [← e]; exact mem_connectedComponentIn m') m
  have w507285 : ∀ x, g *ᵥ x = h₀ *ᵥ G *ᵥ x := fun x => by rw [mulVec_mulVec, ← eg]
  have w729944 : ∀ h x, w917840 ⟨n, L', a', m'⟩ (G * h * G') (G *ᵥ x) = w917840 ⟨n, L, a, m⟩ h x := fun h x =>
    (congrArg (w063846.w825404 _ · _) (j.w881288 h)).trans (j.w825404 e _ x)
  have w130028 : ∀ y x, w063846.w825404 ⟨n, L', a', m'⟩ (w595371 _ (G *ᵥ y)) (G *ᵥ x) = w063846.w825404 ⟨n, L, a, m⟩ (w595371 _ y) x := fun y x =>
    (congrArg (w063846.w825404 _ · _) (j.w595371 e y)).trans (j.w825404 e _ x)
  have w457948 : (fun x => w917840 ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)) ∈ w063846.w414667 ⟨n, L, a, m⟩ := by
    have := w729944 (G' * h₀ * G)
    simp only [← mul_assoc, j.e, one_mul] at this
    simp only [mul_assoc, j.e, mul_one] at this
    simp only [this]
    exact w964983.P.w006277 cn _
  have w779923 : ∀ x ∈ v202846 L a, ‖w917840 ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)‖ ^ 2 * v376252 ⟨n, L', a', m'⟩ (g *ᵥ x) = v376252 ⟨n, L, a, m⟩ x :=
    fun x hx => by rw [w507285]; exact (w900572 r (mG x hx)).trans (congrArg norm (w130028 x x))
  obtain ⟨C, c, s, -⟩ := (cn ⟨n, L, a, m⟩).2.2.2.2
  obtain ⟨_, _, s', -⟩ := (cn ⟨n, L', a', m'⟩).2.2.2.2
  have n0 : ∀ x ∈ v202846 L a, w917840 ⟨n, L', a', m'⟩ h₀ (G *ᵥ x) ≠ 0 := fun x hx z => (s x hx).1.ne (by rw [← w779923 x hx, z]; simp)
  refine ⟨_, w457948, ⟨?_, 1 + |C|, c, fun x hx => ?_⟩, fun x hx => ⟨w779923 x hx, fun y hy => ?_⟩, fun h₁ h w766643 => ⟨?_, ?_, fun w156232 x hx => ?_⟩⟩
  · simpa only [pow_one, one_div] using w964983.P.w065635 (f := fun _ => 1) ⟨fun _ => 1, differentiableOn_const 1, fun _ _ => rfl⟩ w457948.1 n0 1
  · have p := norm_pos_iff.2 (n0 x hx)
    have q := (s x hx).2.2.2.1
    have o : 1 ≤ (1 + ‖x‖) ^ c := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg x))
    replace q := q.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) ((w779923 x hx).symm.trans_le
      (mul_le_of_le_one_right (sq_nonneg _) (s' _ (i.v202846 b m hx)).2.1)) (s x hx).1.le (by positivity))
    rw [← div_le_iff₀ (pow_pos p 2), one_div, ← inv_pow] at q
    rw [norm_inv]
    nlinarith [sq_nonneg (‖w917840 ⟨n, L', a', m'⟩ h₀ (G *ᵥ x)‖⁻¹ - 1), inv_pos.2 p]
  · rw [w507285, w507285]
    exact (w660198 r (mG x hx) (mG y hy)).trans (w130028 y x)
  all_goals
    have e1 : h = g * (h₁ * g⁻¹) := by rw [← mul_assoc, ← show h * g = g * h₁ from w766643, mul_assoc, i.e, mul_one]
    have e2 : h₁ = g⁻¹ * (h * g) := by rw [show h * g = g * h₁ from w766643, ← mul_assoc, i.e', one_mul]
  · exact ⟨fun k => e2 ▸ i.symm.w425014 b' k, fun k => e1 ▸ i.w425014 b k⟩
  · exact ⟨fun k => e2 ▸ i.symm.v424036 b' k, fun k => e1 ▸ i.v424036 b k⟩
  have r1 := j.w425014 (m := m) (m' := m') (mG a (mem_connectedComponentIn m)) (e2 ▸ i.symm.w425014 b' w156232)
  have t := w129199 r1 (mG x hx) (h₀.map ofReal)
  rw [← mulVec_mulVec, ← mulVec_mulVec, j.v153197, ← w810415, ← mul_assoc G, w729944, ← mul_assoc, ← mul_assoc, ← eg,
    ← show h * g = g * h₁ from w766643, eg, mul_assoc, mul_assoc, j.e, mul_one, w810415] at t
  rw [w507285]
  exact (w129199 r (mG x hx) _).symm.trans t

theorem w364907 (cn : w731612) (w130284 : v783488.w832119) : w738794 := fun D y hy => by
  obtain ⟨g, g', r, r', e, z⟩ := w568519 hy
  refine ⟨fun f => ?_, ?_, fun x hx => ⟨w584031 x y, fun c => ?_, ?_, fun g a => w660198 a hx hy⟩, fun θ x hx => ?_⟩
  · have := Is.w733708 (g := 1) (g' := 1) (m := w964983.P.v749107 hy) (m' := D.mem) ⟨one_mul 1, by simp⟩ (by rwa [one_mulVec]) w130284 f
    simp only [one_mulVec] at this
    rw [w140045, ← w088943 hy]
    exact this
  · have k := w660198 r w350410 w350410
    have k' := congrArg ofReal (w900572 r w350410)
    rw [z, w594646 cn w350410, mul_assoc, star_def, mul_conj'] at k
    rw [z, show v376252 D D.y₀ = 1 from (congrArg norm (w594646 cn w350410)).trans norm_one, ofReal_mul, ofReal_pow, ofReal_one] at k'
    exact (eq_inv_of_mul_eq_one_left k).trans (eq_inv_of_mul_eq_one_right k').symm
  · have k := w660198 r (r'.2 x hx) w350410
    rw [z, mulVec_mulVec, e, one_mulVec, c, zero_mul, zero_mul, w594646 cn (r'.2 x hx)] at k
    exact zero_ne_one k
  · have k : ∀ x y, v974390 D y x = -((x - y) ⬝ᵥ w825663 D.L ℝ *ᵥ (x - y)) + 2 * ((ad D.L ℝ y *ᵥ x) ⬝ᵥ w825663 D.L ℝ *ᵥ ad D.L ℝ y *ᵥ x) :=
      fun x y => by
      rw [show ad D.L ℝ y *ᵥ x = ad D.L ℝ y *ᵥ (x - y) by rw [mulVec_sub, w567354, sub_zero], w519622, v974390, w770535, w063846.w569409, neg_mulVec,
        ← mulVec_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec, mulVec_add, mulVec_smul, dotProduct_neg,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      ring
    rw [k, k, w605519 y x, ← neg_sub x y]
    simp only [mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  have a : w379299 D (NormedSpace.exp (θ • ad D.L ℝ y)) := w758509 θ y ▸ w445618 D _
  have c : (NormedSpace.exp (θ • ad D.L ℝ y)).map ofReal = NormedSpace.exp ((θ : ℂ) • D.w046811 y) := by
    rw [N.w490972.w681559, w063846.w046811, w108612]
    exact congrArg _ (Matrix.ext fun _ _ => ofReal_mul _ _)
  have f : NormedSpace.exp (θ • ad D.L ℝ y) *ᵥ y = y := funext fun j => ofReal_injective (congrFun (show v337716 _ = v337716 y by
    rw [w801708, c, w790402 (a := 0) (by rw [smul_mulVec, w063846.w046811, w567354, smul_zero, zero_smul]), exp_zero, one_smul]) j)
  have := (w586945 a).co (m := D.mem) (m' := D.mem) y x
  rw [f, c] at this
  refine this.trans (w790402 ?_)
  rw [smul_mulVec, show D.w046811 y *ᵥ D.co y x = _ from N.w019269.w466634 (N.w019269.w778835 hy) (((w172982 D).1 y hy).2 x hx).1, smul_smul, mul_neg]

end w581521.w926680.A
