module
public import P.M27415
public import P.M24607
public import P.M76725

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w407366

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

set_option maxHeartbeats 800000 in
theorem w347763 (hS : w416668) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : w883580.w178017) (sc : w816080) (g : w566519), w111917 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl w776805 σ : Type} [Fintype Pl] [Fintype w776805] [Fintype σ] [DecidableEq σ] [Nonempty σ] (e : w561867 Pl w776805 σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      w780015 c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ Θ : ℝ, (m : ℝ) ≤ Θ → (∀ α, Real.log (Q α) ≤ Θ) → sc.n * Real.log sc.Y ≤ Θ → Real.log (g.β * sc.T) ≤ Θ →
    ∀ (J : ∀ α, w.w514595 sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) → (∀ u, ν u ≠ 0) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (Z : w131897 → Box N), w369767 Z →
    ∀ D : w904492.v999155 w.A.M k, (∀ u, D.g u = w320320 (ν u)) →
      (∀ u, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ D.R u ∧ (D.R u : ℝ) ≤ sc.G ^ 7) →
      (∀ u, dist (D.z u) (σ' • (w828377 e (fun α => (J α).tow223076.tow889322) (ν u) N).Y Z) ≤ 2 + (σ' : ℝ) / sc.T ^ 2) →
      ∀ p : ℚ × ℚ, p ≠ 0 →
        w225675 (D.v565840.v892529 p) ^ 2 ≤ (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * w249205 sc.n st - 2 * k * σ' * w216725 e sc.n st +
          Θ ^ c * Fintype.card σ * (hi ^ 2 + Fintype.card σ * k ^ 2 * (σ' : ℝ) ^ ((3 : ℝ) / 2) +
            k ^ 2 * (σ' : ℝ) ^ 2 / sc.T) := by
  obtain ⟨w441057, hU⟩ := w712230 hS 1
  obtain ⟨w809109, hL⟩ := w920300.v307400.w816737.w061226 hS 1
  refine ⟨w441057 + w809109 + 20, fun c hc w sc g hR hG Pl w776805 σ _ _ _ _ _ e st m l L q₀ N Q _ _ H w181343 lo hi hsupp
    w950397 hlh Θ w394628 hQ w981415 w813904 J k ν hν w809222 w602379 w198784 w221587 σ' hσ1 w733617 w246832 hΛ Z w512847 D w105040 w054985 hDz p hp => ?_⟩
  have w879478 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w857782 : (1 : ℝ) ≤ sc.T := by linarith
  have w259957 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have w732630 : (0 : ℝ) < σ' := by linarith
  have w084550 : (0 : ℝ≥0) < σ' := by exact_mod_cast w732630
  have w471488 : (3 : ℝ) ≤ k := by exact_mod_cast w809222
  have w532320 : (0 : ℝ) < k := by linarith
  have hlo : 0 < lo := by linarith
  have w094699 : 0 ≤ hi := by linarith
  obtain ⟨w155282, w075696⟩ := w450136.w452336 (c := c) (by omega) hR w813904 w981415
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hPl : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (show Fintype.card Pl ≤ Fintype.card σ by omega)
  obtain ⟨-, w658205⟩ := w652298 sc.n st hlo hsupp w950397 w181343.le_one
  have w375690 := w218912 e sc.n st hlo w094699 hsupp w181343.le_one
  obtain ⟨hR1, w043364⟩ := w054985 ⟨0, by omega⟩
  set R : ℕ := D.R ⟨0, by omega⟩
  have w534712 : sc.G ^ 5 ≤ (R : ℝ) / σ' := by
    rw [le_div_iff₀ w732630]
    linarith [mul_comm (sc.G ^ 5) (σ' : ℝ)]
  set z := fun v : Fin k => w828377 e (fun α => (J α).tow223076.tow889322) (ν v) N
  have hm : v296260 (w.A.M.Sub Unit) = 1 := w280452 w.A
  have w996284 : (σ' : ℝ) * (sc.T ^ 1)⁻¹ = σ' / sc.T := by rw [pow_one, div_eq_mul_inv]
  have w833458 : ∀ v, dist (w904492.w381057 R (σ' • (z v).Y Z)) (σ' • (z v).Y Z) ≤ 2 * (σ' / sc.T) + 1 := by
    intro v
    obtain ⟨x, hx, hxd⟩ :=
      (hL c (by omega) w sc g hR hG e st m l L q₀ N Q H w181343 J (ν v) (w198784 v) _ w534712).2 Z w512847
    have h := w450136.w975970 w084550 hx hxd
    rw [w996284] at h
    exact h
  have w110887 : ∀ v, (σ' • (z v).Y Z).v463997 = 0 := fun v => by
    rw [w560912.w064075, (z v).mean Z w512847, mul_zero]
  set D' : w904492.v999155 w.A.M k := v477383.w143472 hν σ' R z Z with hD'
  have hz' : ∀ v, D'.z v = w904492.w381057 R (σ' • (z v).Y Z) := fun v => rfl
  have hg : D.g = D'.g := by
    funext v
    rw [w105040 v]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hD', v477383.w143472, w348812, v477383.w004295, w320320, w837720]
  set q0 : ℚ × ℚ := (((0 : ℤ) : ℚ), ((1 : ℤ) : ℚ)) with w746075
  have w190203 : q0 ≠ 0 := by simp [w746075]
  have w268891 : ∀ v, dist (D.z v) (D'.z v) ≤ 3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T) := by
    intro v
    have h1 : dist (D.z v) (σ' • (z v).Y Z) ≤ 2 + σ' / sc.T ^ 2 := hDz v
    have h2 : dist (σ' • (z v).Y Z) (D'.z v) ≤ 2 * (σ' / sc.T) + 1 := by
      rw [dist_comm, hz' v]
      exact w833458 v
    linarith [dist_triangle (D.z v) (σ' • (z v).Y Z) (D'.z v)]
  have hdist : dist (D.v565840.v892529 q0) (D'.v565840.v892529 q0) ≤ k * (3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T)) := by
    calc dist (D.v565840.v892529 q0) (D'.v565840.v892529 q0) ≤ ∑ v, dist (D.z v) (D'.z v) := w904492.w477901 D D' hg q0 w190203
      _ ≤ ∑ _v : Fin k, (3 + (σ' : ℝ) / sc.T ^ 2 + 2 * (σ' / sc.T)) :=
          Finset.sum_le_sum fun v _ => w268891 v
      _ = k * (3 + σ' / sc.T ^ 2 + 2 * (σ' / sc.T)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w599348 : |(D'.v565840.v892529 q0).v463997| ≤ k * (2 * (σ' / sc.T) + 1) := by
    rw [D'.w818702 w190203]
    calc |∑ v, (D'.z v).v463997| ≤ ∑ v, |(D'.z v).v463997| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : Fin k, (2 * ((σ' : ℝ) / sc.T) + 1) := Finset.sum_le_sum fun v _ => by
          have h := w560912.w869930 hm (D'.z v) (σ' • (z v).Y Z)
          rw [w110887 v, sub_zero] at h
          have h2 := w833458 v
          rw [← hz' v] at h2
          linarith
      _ = k * (2 * (σ' / sc.T) + 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have w167635 : v477383.w318935 ν (0, 1) := ⟨by simp, fun v => by simpa using w221587 v⟩
  have w539097 := hU c (by omega) w sc g hR hG e st m l L q₀ N Q H w181343 lo hi hsupp w950397 hlh J ν hν w809222 w602379 w198784
    σ' hσ1 w733617 w246832 hΛ R hR1 w043364 0 w167635 (by norm_num; linarith [w181343.w587268]) Θ hQ Z w512847
  set a := w225675 ((v477383.w482450 hν (0, 1) σ' R z).Y Z) with w112074
  have ha0 : 0 ≤ a := w603083 _
  have w037248 : (k : ℝ) ≠ 0 := w532320.ne'
  have w355918 : (σ' : ℝ) ≠ 0 := w732630.ne'
  have w829029 : w225675 (D'.v565840.v892529 q0).w219048 = (k : ℝ) * σ' * a := by
    have hY : (v477383.w482450 hν (0, 1) σ' R z).Y Z = ((k : ℝ≥0) * σ')⁻¹ • (D'.v565840.v892529 q0).w219048 := rfl
    rw [w112074, hY, w903466.w889675]
    push_cast
    field_simp
  set s := √(σ' : ℝ) with w333378
  have hss : (σ' : ℝ) = s * s := (Real.mul_self_sqrt w732630.le).symm
  have hs1 : 1 ≤ s := by rw [w333378]; exact Real.one_le_sqrt.mpr w259957
  have hs0 : 0 < s := by linarith
  have w004836 : a ^ 2 ≤ w249205 sc.n st - 2 * w216725 e sc.n st / (k * σ') +
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
      c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / s + (sc.T ^ 1)⁻¹ := w539097
  have w930635 : ((k : ℝ) * σ' * a) ^ 2 ≤ (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * w249205 sc.n st - 2 * k * σ' * w216725 e sc.n st +
      2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 +
      c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) * ((k : ℝ) ^ 2 * σ' * s) + (k : ℝ) ^ 2 * σ' * (σ' / sc.T) := by
    have h := mul_le_mul_of_nonneg_left w004836 (sq_nonneg ((k : ℝ) * σ'))
    have hE : ((k : ℝ) * σ') ^ 2 * (w249205 sc.n st - 2 * w216725 e sc.n st / (k * σ') +
        2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 / (k * σ') ^ 2 +
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) / s + (sc.T ^ 1)⁻¹) =
        (k : ℝ) ^ 2 * (σ' : ℝ) ^ 2 * w249205 sc.n st - 2 * k * σ' * w216725 e sc.n st +
        2 * Fintype.card Pl * sc.n * hi ^ 2 * Real.log 2 +
        c * ((Fintype.card σ : ℝ) ^ 2 * Θ + 1) * ((k : ℝ) ^ 2 * σ' * s) + (k : ℝ) ^ 2 * σ' * (σ' / sc.T) := by
      rw [pow_one, hss]
      field_simp
    calc ((k : ℝ) * σ' * a) ^ 2 = ((k : ℝ) * σ') ^ 2 * a ^ 2 := by ring
      _ ≤ _ := h
      _ = _ := hE
  have w839783 : w225675 (D.v565840.v892529 p) = w225675 (D.v565840.v892529 q0) := by
    rw [D.v565840.w693819 hp, D.v565840.w693819 w190203]
  have hA : w225675 (D'.v565840.v892529 q0) ≤ k * σ' * a + k * (2 * (σ' / sc.T) + 1) := by
    have h := w560912.w643623 hm (D'.v565840.v892529 q0)
    rw [w829029] at h
    have h1 : (D'.v565840.v892529 q0).v463997 ^ 2 ≤ (k * (2 * (σ' / sc.T) + 1)) ^ 2 :=
      sq_le_sq.mpr (w599348.trans (le_abs_self _))
    have hx : 0 ≤ (k : ℝ) * σ' * a := by positivity
    have hy : 0 ≤ (k : ℝ) * (2 * (σ' / sc.T) + 1) := by positivity
    apply w450136.w366461 (by positivity)
    linarith [mul_nonneg hx hy]
  have hF : w225675 (D.v565840.v892529 p) ≤ k * σ' * a + k * (4 + 5 * (σ' / sc.T)) := by
    have h := dist_triangle (D.v565840.v892529 q0) (D'.v565840.v892529 q0) 0
    have e1 : w225675 (D.v565840.v892529 q0) = dist (D.v565840.v892529 q0) 0 := rfl
    have e2 : w225675 (D'.v565840.v892529 q0) = dist (D'.v565840.v892529 q0) 0 := rfl
    have w414016 : (σ' : ℝ) / sc.T ^ 2 ≤ σ' / sc.T :=
      div_le_div_of_nonneg_left w732630.le w404670 (by nlinarith)
    linarith [mul_le_mul_of_nonneg_left w414016 w532320.le]
  have w262360 : (0 : ℝ) ≤ Real.log 2 := Real.log_nonneg one_le_two
  have w831488 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have w564338 : s ≤ (σ' : ℝ) := by rw [hss]; nlinarith
  have hab := w450136.w095245 w471488 w259957 hs0.le w564338 w857782 hM1 hPl (Nat.cast_nonneg _) w075696 (Nat.cast_nonneg _) w155282 hc0
    w262360 w831488 w658205 w375690 w094699 w246832 ha0 w930635
  have hfin := w450136.w602904 w532320.le hss hs1 w857782 hM1 hPl (Nat.cast_nonneg _) w075696 (Nat.cast_nonneg _) w155282 hc0 w262360 w831488
    rfl (w450136.w692718 (by omega) w155282) (w603083 _) hF hab w930635
  have hrp : (σ' : ℝ) ^ ((3 : ℝ) / 2) = σ' * s := by
    rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add w732630, Real.rpow_one, w333378,
      Real.sqrt_eq_rpow]
  rw [hrp]
  calc w225675 (D.v565840.v892529 p) ^ 2 ≤ _ := hfin
    _ = _ := by ring

end w920300.v307400.w407366
