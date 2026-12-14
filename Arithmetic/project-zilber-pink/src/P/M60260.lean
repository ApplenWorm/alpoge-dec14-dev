import P.M30825
import P.M73138
import P.M92289
import P.M79850
import P.M80521
import P.M06464

set_option autoImplicit false
set_option pp.maxSteps 150
noncomputable section
namespace w399838.Z.w241185
open w581521 w581521.Z w581521.Z.w601201 w581521.H Matrix Filter Topology Metric
open w810138.F (v343061)
open w581521.w964983 (w379299)

theorem w927250 {D : w063846} {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯 M} (b : D.Base M θ 𝒯) {c : v783488.w122178 D} {v₀ v₁ : w779472 c.N} (h₀ : v₀ ∈ c.Ω)
    (h : v₁ ∈ c.Ω) {ε a : ℝ} {e i m n q : ℕ} (ε0 : 0 < ε) (a0 : 0 < a) (w555825 : w961230 i c.N n)
    (w467719 : ∀ t r, w379299 D t → r = ε * w987572 D θ 𝒯 (t *ᵥ c.pt v₀) ^ e → ∃ i₀, ∃ I : Fin c.N → _, r ≤ 1 ∧ (∀ i, ‖v343061 θ i₀ (t *ᵥ c.pt v₀) i‖ ≤ 1) ∧
      AnalyticOnNhd ℂ (fun v => v343061 θ i₀ (t *ᵥ c.pt v) ∘ I) (ball v₀ r) ∧ (∀ v ∈ ball v₀ r, ‖v343061 θ i₀ (t *ᵥ c.pt v)‖ ≤ 3) ∧
      r ≤ ‖(fderiv ℂ (fun v => v343061 θ i₀ (t *ᵥ c.pt v) ∘ I) v₀).det‖)
    (dep : ∀ y ∈ D.X, ∃ α, w802580 D q α ∧ a * w987572 D θ 𝒯 y ≤ w987572 D θ 𝒯 (v481252 D α y) ^ (e * (n * (n * m)))) : ∃ B : ℝ, ∀ t, w379299 D t →
    ∃ (α : w427199 D.n ℚ) (i₀ : _), w802580 D q α ∧ (∀ j, ‖v343061 θ i₀ (v481252 D α (t *ᵥ c.pt v₁)) j‖ ≤ 1) ∧
      ∀ s (A : w779472 s → Fin s → w779472 s) (v : w779472 s → w779472 c.N) w (x : ℝ), AnalyticAt ℂ A w → AnalyticAt ℂ v w → v w = v₁ → 1 ≤ x →
        (∀ j, v579169 A i (fun w' => v343061 θ i₀ (v481252 D α (t *ᵥ c.pt (v w'))) j) w x) → ∃ x' : ℝ, 1 ≤ x' ∧
          (∀ j, v579169 A i (fun w' => v w' j - v₁ j) w x') ∧ w987572 D θ 𝒯 (t *ᵥ c.pt v₁) * x' ^ m ≤ B * x ^ (n * (n * m)) := by
  obtain ⟨g, g1, g2, w731638, -⟩ := w581521.Z.w384949.mid D ⊤ _ ⟨(c.bij.1 _ h).1, fun _ _ _ _ => trivial, fun _ _ => L.w889875⟩ _ ⟨(c.bij.1 _ h₀).1, L.w889875⟩
  have k : ∀ u ∈ c.Ω, g *ᵥ c.pt (c.cd (g *ᵥ c.pt u)) = c.pt u := fun u m => by
    rw [(c.bij.2 _ (g1.2 _ (c.bij.1 _ m).1)).2.1, mulVec_mulVec, g2, one_mulVec]
  obtain rfl : c.cd (g *ᵥ c.pt v₁) = v₀ := by rw [w731638, (c.bij.1 _ h₀).2]
  obtain ⟨ρ, w873201, hρ⟩ := eventually_nhds_iff_ball.1 (((w581521.Z.w384949.w628987 D c g g1 _ h₀).1.continuousAt.eventually (closedBall_mem_nhds _ one_pos)).and
    (c.op.1.mem_nhds h₀))
  simp only [k _ h, (c.bij.1 _ h).2] at hρ
  obtain ⟨r, w575353, r1, r2⟩ : ∃ r, 0 < r ∧ r ≤ 1 ∧ r ≤ ρ := ⟨_, lt_min one_pos w873201, min_le_left _ _, min_le_right _ _⟩
  refine ⟨a⁻¹ * (2 / r * (2 * 3 / ε) ^ n) ^ (n * m), fun t ht => ?_⟩
  have y := ht.2 _ (c.bij.1 _ h).1
  obtain ⟨α, d, l⟩ := dep _ y
  have w425014 : w379299 D (α.map (Rat.cast : ℚ → ℝ)) := ⟨⟨(isUnit_iff_isUnit_det _).1 (mulVec_injective_iff_isUnit.1 (L.w984431 d.1).1.1),
    L.w381899 d.1.2.2⟩, d.1.2.2.2⟩
  obtain ⟨i₀, I, p1, p2, w042049, w182631, w682313⟩ := w467719 _ _ (w384949.w562004 (w384949.w562004 w425014 ht) g1) rfl
  have E := w694066 b (w425014.2 _ y)
  simp only [← mulVec_mulVec, k _ h] at p1 p2 w042049 w182631 w682313
  refine ⟨α, i₀, d, p2, fun s A v w x hA w573381 e0 x1 hj => ?_⟩
  subst e0
  have o := w573381.continuousAt.eventually (c.op.1.mem_nhds h)
  have hz := (w581521.Z.w384949.w628987 D c g g1 _ h).1.comp w573381
  have w838305 : 1 ≤ (2 * 3 * x / _) ^ n := one_le_pow₀ ((one_le_div (mul_pos ε0 (pow_pos E e))).2 (by linarith))
  refine ⟨_, one_le_pow₀ ((one_le_div w575353).2 (by linarith)), fun j => w435358 (o.mono fun u m => by
    simp only [Function.comp_apply, k _ m, (c.bij.1 _ m).2]) ((w555825 s A w _ r 1 _ hA hz w575353 r1 le_rfl w838305).1
      (fun u => c.cd (g *ᵥ c.pt u) j - v w j) (fun u m => (analyticAt_pi_iff.1 (w581521.Z.w384949.w628987 D c g g1 _ (hρ u (ball_subset_ball r2 m)).2).1 j).sub
        analyticAt_const) (fun u m => (norm_le_pi_norm (_ - v w) j).trans (mem_closedBall_iff_norm.1 (hρ u (ball_subset_ball r2 m)).1))
      ((w555825 s A w _ _ 3 x hA hz (by positivity) p1 (by norm_num) x1).2 _ w042049 (fun u z => (pi_norm_le_iff_of_nonneg (by norm_num)).2
        fun j => (w182631 u z).trans' (norm_le_pi_norm _ (I j))) w682313 fun j => w435358 (o.mono fun u m => by
          simp only [Function.comp_apply, k _ m, v481252]) (hj (I j)))),
    (mul_le_mul_of_nonneg_right ((le_inv_mul_iff₀ a0).2 l) (by positivity)).trans_eq ?_⟩
  rw [← pow_mul, pow_mul _ e, pow_mul _ n (n * m), pow_mul x, mul_assoc, mul_assoc a⁻¹, ← mul_pow, ← mul_pow, v481252]
  congr 2
  simp only [div_pow, mul_pow]
  field_simp
theorem w524856 {i N y : ℕ} (a : N ≤ y) (b : i < y) (t : 3 ≤ y) : ∃ n ≤ A 2 y, w961230 i N n := by
  have k : ∀ w, ∃ u, (w + 2) * (w + 2) ≤ u ∧ w.factorial ≤ u ∧ (u + 2) * (u + 2) ≤ w060607.w857491^[2] w := fun w =>
    ⟨_, w060607.v032406 w, w060607.w414567 w, w060607.v032406 _⟩
  refine ⟨_, (w246440 (p := w060607.w857491^[2]) (fun w => ?_) (fun w => ?_) a b).trans ?_, w555825 i N⟩
  iterate 2
    obtain ⟨u, w456038, w475049, w303567⟩ := k w
    exact le_trans (by nlinarith) w303567
  rw [← Function.iterate_mul, w160126]
  exact (w060607.w098987 _ _).trans (ack_le_ack (by omega) (w069397 (by nlinarith [Nat.mul_le_mul_right (y * y) t])))
theorem w701389 : w759934 := fun D C c F R g I v₁ h i m => by
  have b : 65536 ≤ R := I.sz.1
  have n1 : c.N ≤ D.n := by simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
  have w570428 := I.sz.2.1
  obtain ⟨v₀, h₀, ε, ε0, e, e1, w467719⟩ := I.w467719
  obtain ⟨n, w074350, w555825⟩ := w524856 (i := i) (N := c.N) (y := R + i + m) (by omega) (by omega) (by omega)
  obtain ⟨q, w087246, a, a0, q0, dep⟩ := I.dep (e * (n * (n * m)))
  obtain ⟨B, hB⟩ := w927250 (C.base 3 three_pos dvd_rfl).1 h₀ h ε0 a0 w555825 w467719 dep
  refine ⟨q, _, B, q0, w825178 g (le_trans (w069397 ?_) (w599283 (by omega) _)), hB⟩
  have l := w214441 2 (R + i + m)
  have k := (w857491 (b := A 2 (R + i + m)) (k := 4) le_rfl (by omega)).trans ((w160126 2 _).ge.trans (w014652 g (by omega) _))
  have w456038 : n * (n * m) ≤ _ := Nat.mul_le_mul w074350 (Nat.mul_le_mul w074350 ((Nat.le_add_left m _).trans l))
  have w475049 := Nat.mul_le_mul (e1.trans ((show R ≤ R + i + m by omega).trans l)) w456038
  generalize A 2 (R + i + m) = u at *
  have w303567 : u + u * (u * u) + u * (u * (u * u)) ≤ (u + 3) ^ 4 := by nlinarith [Nat.zero_le (u * u), Nat.zero_le (u * (u * u))]
  have w824431 : q ≤ F^[2] (R + i + m) := w087246.trans (g.mono (by omega))
  have w353047 : F (R + i + m) ≤ F^[2] (R + i + m) := w429721 g one_le_two _
  generalize F^[2] (R + i + m) = w at *
  exact le_trans (show _ ≤ 2 * w by omega) (by nlinarith [Nat.zero_le (w ^ 3), Nat.zero_le (w ^ 2)])
end w399838.Z.w241185
