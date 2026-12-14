import P.M74246
import P.M66878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400
open w439130.G (w036615 w536022)

private theorem w036494 {σ : Type} [Fintype σ] (Z : σ → v936915) (w512847 : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  (w080701.Loc.v361912 w512847).comp f

private theorem w198957 {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : w536022 dep → v936915) (α : w536022 dep) (ω : w131897) :
    G.v099498 dep z E α ω = G.v099498 dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl

private theorem w065145 {ι : Type} {dep : ι → ℕ} (z : ι → ℤ) (E : w536022 dep → v936915) :
    G.v099498 dep z E = fun α ω => G.v099498 dep z (fun α' => E α' ω) α :=
  funext fun α => funext fun ω => w198957 z E α ω

private theorem w232438 {ι : Type} {dep : ι → ℕ} (g : w354531) (z : ι → ℤ) (E : w536022 dep → v936915) :
    w060389 g (G.v099498 dep z E) = G.v099498 dep z (w060389 g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl

theorem w272708 : w003868 := by
  intro w763812 _ w265442 w598612 w086643 A d n ι _ _ K dep τ hN hS R q m hG z hz
  obtain ⟨-, -, -, -, w419093, -, -, -, -, w970287, hComp, -, -, -, -, -, -, -, -, -, -, -, -, w607907, w851231,
    -, -, -, -, -⟩ := w763812.var
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨⟨w778375, w656620, w546845⟩, w285893, -⟩ := w086643 K dep τ hN hS R q m hG
  have w862524 := w265442 K dep τ hN hS
  have w512847 : ∀ α, Loc (R.Z α) := R.w024166.1
  have hπ := hN.w987722.1
  have w143018 : v405171 (fun β : w036615 dep => (Sum.inr (β, false) : w529675 K dep)) (fun β => .inr (β, true)) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have w277716 : ∀ β : w036615 dep, |((y (G.w036615.v153197 β) : ℤ) : ℝ)| * Real.exp (v115716 K dep (.inr (β, true)) + K.w922789) ≤
      Real.exp (v115716 K dep (.inr (β, false))) := by
    intro β
    simp only [v115716]
    calc |((y (G.w036615.v153197 β) : ℤ) : ℝ)| * Real.exp (K.w922789 + K.w922789)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.w922789 + K.w922789) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.w922789) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp K.w085161 := Real.exp_le_exp.2 hN.w846178.2.2.2.1
  obtain ⟨w327204, w832956⟩ := w598612 K hN (fun β : w036615 dep => (Sum.inr (β, false) : w529675 K dep))
    (fun β => .inr (β, true)) (fun β => y (G.w036615.v153197 β)) R.Z (v115716 K dep) w143018 hS.card R.w024166 w277716
  have w026338 : w932892 (w060389 w327204 (R.Z ∘ Sum.inl)) (fun (x : w001217 K dep) (ω : w131897) => v987712 (w950052 K dep y) R.Z (.inl x) ω)
      (K.π / 4) := w419093 _ _ _ w832956 fun (x : w001217 K dep) v => v (.inl x)
  have w823749 : (fun (x : w001217 K dep) (ω : w131897) => v987712 (w950052 K dep y) R.Z (.inl x) ω) = R.Z ∘ Sum.inl := by
    funext x ω
    exact w862524.w813223 y _ x
  rw [w823749] at w026338
  have w040182 : dist (w327204 • R.v749107 q m) (R.v749107 q m) ≤ m * (3 * K.w485201 60) :=
    w285893 w327204 (le_trans w026338 (by linarith))
  refine ⟨w778375⁻¹ * w327204 * w778375, ?_, ?_⟩
  ·
    have hdist : dist ((w778375⁻¹ * w327204 * w778375) • R.v749107 q m) (R.v749107 q m) ≤
        2 * dist (w778375 • R.v749107 q m) (R.v749107 q m) + dist (w327204 • R.v749107 q m) (R.v749107 q m) := by
      calc dist ((w778375⁻¹ * w327204 * w778375) • R.v749107 q m) (R.v749107 q m)
          = dist (w327204 • w778375 • R.v749107 q m) (w778375 • R.v749107 q m) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul w778375, smul_inv_smul]
        _ ≤ dist (w327204 • w778375 • R.v749107 q m) (w327204 • R.v749107 q m) + dist (w327204 • R.v749107 q m) (R.v749107 q m) +
            dist (R.v749107 q m) (w778375 • R.v749107 q m) := dist_triangle4 _ _ _ _
        _ = 2 * dist (w778375 • R.v749107 q m) (R.v749107 q m) + dist (w327204 • R.v749107 q m) (R.v749107 q m) := by
            rw [_root_.dist_smul, dist_comm (R.v749107 q m)]; ring
    have w463900 : 0 ≤ Real.log ((q : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast q.2.one_lt.le)
    have w418460 : (m : ℝ) * Real.log ((q : ℕ) : ℝ) ≤ K.L := hG.hi.trans (by linarith [hN.w846178.1])
    have w513829 := hN.w705503
    have w341140 : K.L * ((K.Q : ℝ) ^ 2 * K.lam) = K.w485201 11 * K.J := by
      have h1 : K.L * K.w485201 0 = K.w485201 13 * K.J := v479324.w306008.w905924 0
      have h2 : (K.Q : ℝ) ^ 2 * K.w485201 13 = K.w485201 11 := hN.w576254 rfl
      rw [v479324.w306008.w962076] at h1
      calc K.L * ((K.Q : ℝ) ^ 2 * K.lam) = (K.Q : ℝ) ^ 2 * (K.L * K.lam) := by ring
        _ = K.w485201 11 * K.J := by rw [h1, ← mul_assoc, h2]
    have w776187 : K.L * K.w485201 60 = K.w485201 73 * K.J := v479324.w306008.w905924 60
    have w153027 : K.w485201 73 ≤ K.w485201 11 := hN.w841343 (by norm_num)
    have w206190 : 100 * K.w485201 11 ≤ K.w485201 10 := hN.w059576 (by norm_num)
    have w863543 := hN.w317451 11
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.w485201 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (pow_nonneg hN.w955518.le 2) hN.w885716.le))
        (mul_nonneg (by norm_num) (hN.w317451 60).le)
    calc Real.log ((q : ℕ) : ℝ) * dist ((w778375⁻¹ * w327204 * w778375) • R.v749107 q m) (R.v749107 q m)
        ≤ Real.log ((q : ℕ) : ℝ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.lam)) + m * (3 * K.w485201 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) w463900
      _ = ((m : ℝ) * Real.log ((q : ℕ) : ℝ)) * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.w485201 60) := by ring
      _ ≤ K.L * (4 * ((K.Q : ℝ) ^ 2 * K.lam) + 3 * K.w485201 60) := mul_le_mul_of_nonneg_right w418460 hB
      _ = (4 * K.w485201 11 + 3 * K.w485201 73) * K.J := by
          linear_combination 4 * w341140 + 3 * w776187
      _ ≤ K.w485201 10 * K.J := mul_le_mul_of_nonneg_right (by linarith) w513829.le
  ·
    have w926895 : w932892 (w060389 w778375 R.F)
        (fun α ω => w318681 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (v929462 K dep τ α)) (K.π / 4) :=
      w419093 _ _ _ w656620 fun α v => v (v929462 K dep τ α)
    have w023921 : ∀ α, Loc (w060389 w778375 R.F α) := fun α => (w512847 _).w205776 w778375
    have w983509 : ∀ α, Loc ((fun α ω => w318681 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω)
        (v929462 K dep τ α) : w536022 dep → v936915) α) :=
      fun α => w036494 R.Z w512847 fun v => w318681 K dep τ (((q : ℕ) : ℤ) ^ m) v (v929462 K dep τ α)
    have E2 := w970287 _ _ _ w327204 w023921 w983509 w926895
    have w608183 : w932892 (w060389 w327204 (fun α ω => w318681 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (v929462 K dep τ α)))
        (fun α ω => w318681 K dep τ (((q : ℕ) : ℤ) ^ m) (w950052 K dep y fun α' => R.Z α' ω) (v929462 K dep τ α))
        (K.π / 4) :=
      w419093 _ _ _ w832956 fun α v => w318681 K dep τ (((q : ℕ) : ℤ) ^ m) v (v929462 K dep τ α)
    have w248003 : (fun α (ω : w131897) => w318681 K dep τ (((q : ℕ) : ℤ) ^ m) (w950052 K dep y fun α' => R.Z α' ω)
          (v929462 K dep τ α)) =
        G.v099498 dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * v153280 K τ l))
          (fun α ω => w318681 K dep τ (((q : ℕ) : ℤ) ^ m) (fun α' => R.Z α' ω) (v929462 K dep τ α)) := by
      funext α ω
      rw [w198957]
      have h := congrFun (w862524.w598444 (((q : ℕ) : ℤ) ^ m) y fun α' => R.Z α' ω) α
      simp only [Function.comp_apply] at h
      simp only [pow_mul]
      exact h
    rw [w248003] at w608183
    have E6 := w419093 _ _ _ (w607907 _ _ _ w926895) fun α v => G.v099498 dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * v153280 K τ l)) v α
    rw [← w065145, ← w065145] at E6
    have T := w851231 _ _ _ _ _ (w851231 _ _ _ _ _ E2 w608183) E6
    have w262874 : ∀ α, Loc (w060389 w327204 (w060389 w778375 R.F) α) := fun α => ((w512847 _).w205776 w778375).w205776 w327204
    have w805789 : ∀ α, Loc (G.v099498 dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * v153280 K τ l)) (w060389 w778375 R.F) α) := by
      intro α
      rw [w065145]
      exact w036494 (w060389 w778375 R.F) w023921 fun v => G.v099498 dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * v153280 K τ l)) v α
    have E7 := w970287 _ _ _ w778375⁻¹ w262874 w805789 T
    have hInv : w060389 w778375⁻¹ (w060389 w778375 R.F) = R.F := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : w060389 (w778375⁻¹ * w327204 * w778375) R.F = w060389 w778375⁻¹ (w060389 w327204 (w060389 w778375 R.F)) := by
      rw [hComp, hComp]
    rw [w232438, hInv, ← hH] at E7
    exact le_trans E7 (by linarith)

end w439130.E.w816080
