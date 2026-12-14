import P.M90801
import P.M38777
import P.M46515

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615 w536022)

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem w115755 (h : K.w919035) {ℓ N X₀ w974918 : ℝ} (hN : 1 ≤ N)
    (w453151 : ℓ ≤ K.w861225) (w640087 : 0 ≤ X₀)
    (w279851 : K.w861225 * X₀ ≤ (K.Q : ℝ) ^ 8 * K.w014017 * K.J / 2) (w593295 : 0 ≤ w974918)
    (w813441 : w974918 ≤ N * (K.Q * K.w014017)) :
    ℓ * (N * K.w717789 50 * X₀ + K.w717789 60 * (w974918 + 2 * (N * K.w717789 50)) + 1) ≤
      N * ((K.w717789 9 - 2 * K.w717789 10) * K.w014017 * K.J) := by
  have w513829 := h.w705503
  have w605702 := h.w355061
  have w595136 : 0 ≤ N := zero_le_one.trans hN
  set P := N * (K.w014017 * K.J) with hP
  have hP0 : 0 ≤ P := by positivity
  have w406841 : (K.Q : ℝ) ^ 8 * K.w717789 50 = K.w717789 42 := h.w257874 rfl
  have w776187 : (K.Q : ℝ) ^ 31 * K.w717789 73 = K.w717789 42 := h.w257874 rfl
  have eL : K.w861225 * K.w717789 60 = K.w717789 73 * K.J := K.w760867 60
  have w502008 := (h.w978070 50).le
  have w264636 := (h.w978070 60).le
  have b₁ : ℓ * (N * K.w717789 50 * X₀) ≤ K.w717789 42 * P / 2 := by
    have hX : ℓ * X₀ ≤ (K.Q : ℝ) ^ 8 * K.w014017 * K.J / 2 :=
      (mul_le_mul_of_nonneg_right w453151 w640087).trans w279851
    calc ℓ * (N * K.w717789 50 * X₀) = N * K.w717789 50 * (ℓ * X₀) := by ring
      _ ≤ N * K.w717789 50 * ((K.Q : ℝ) ^ 8 * K.w014017 * K.J / 2) :=
        mul_le_mul_of_nonneg_left hX (mul_nonneg w595136 w502008)
      _ = K.w717789 42 * P / 2 := by rw [← w406841]; ring
  have b₂ : ℓ * (K.w717789 60 * (w974918 + 2 * (N * K.w717789 50))) ≤ K.w717789 42 * P := by
    have w356648 : K.w717789 50 ≤ K.w014017 := K.w346492 ▸ h.w216088 (by norm_num)
    have w376242 : (K.Q : ℝ) + 2 ≤ (K.Q : ℝ) ^ 31 := by
      have := h.w473987 (i := 1) (j := 31) (by norm_num)
      linarith [h.w521076, pow_one (K.Q : ℝ)]
    calc ℓ * (K.w717789 60 * (w974918 + 2 * (N * K.w717789 50)))
        ≤ K.w861225 * (K.w717789 60 * (N * (K.Q * K.w014017) + 2 * (N * K.w014017))) :=
          mul_le_mul w453151 (mul_le_mul_of_nonneg_left (by nlinarith) w264636)
            (mul_nonneg w264636 (add_nonneg w593295 (mul_nonneg zero_le_two (mul_nonneg w595136 w502008))))
            h.w026634.le
      _ = K.w717789 73 * ((K.Q : ℝ) + 2) * P := by
          linear_combination (K.Q + 2) * (N * K.w014017) * eL
      _ ≤ K.w717789 73 * (K.Q : ℝ) ^ 31 * P :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w376242 (h.w978070 73).le) hP0
      _ = K.w717789 42 * P := by rw [← w776187]; ring
  have b₃ : ℓ ≤ K.w717789 42 * P := by
    have w065034 : K.w861225 ≤ K.J := div_le_self w513829.le (h.w429866 13)
    have h1 : 1 ≤ K.w717789 42 * N * K.w014017 :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (h.w823120 (by norm_num)) hN) h.w416030
    calc ℓ ≤ K.J := w453151.trans w065034
      _ ≤ K.w717789 42 * N * K.w014017 * K.J := le_mul_of_one_le_left w513829.le h1
      _ = K.w717789 42 * P := by ring
  have hm : 2 * K.w717789 10 + 3 * K.w717789 42 ≤ K.w717789 9 := by
    have c₁ := h.w057182 (i := 9) (j := 10) (by norm_num)
    have c₂ := h.w057182 (i := 41) (j := 42) (by norm_num)
    have c₃ := h.w216088 (i := 9) (j := 41) (by norm_num)
    linarith [h.w978070 10, h.w978070 42]
  have w780938 := mul_le_mul_of_nonneg_right hm hP0
  have w325837 := mul_nonneg (h.w978070 42).le hP0
  clear_value P
  subst hP
  linarith

omit [Fintype ι] [DecidableEq ι] in
private theorem w036494 {σ : Type} [Finite σ] (Z : σ → w226370) (w512847 : ∀ α, Loc (Z α))
    (f : (σ → ℤ) → ℤ) : Loc fun ω => f fun α => Z α ω :=
  have := Fintype.ofFinite σ
  (w080701.Loc.v361912 w512847).comp f

omit [Fintype ι] [DecidableEq ι] in
private theorem w198957 (z : ι → ℤ) (E : w536022 dep → w226370) (α : w536022 dep) (ω : w131897) :
    G.v099498 dep z E α ω = G.v099498 dep z (fun α' => E α' ω) α := by
  rcases α with ⟨β, _ | _⟩ <;> rfl

omit [Fintype ι] [DecidableEq ι] in
private theorem w065145 (z : ι → ℤ) (E : w536022 dep → w226370) :
    G.v099498 dep z E = fun α ω => G.v099498 dep z (fun α' => E α' ω) α :=
  funext₂ (w198957 z E)

omit [Fintype ι] [DecidableEq ι] in
private theorem w232438 (g : w354531) (z : ι → ℤ) (E : w536022 dep → w226370) :
    w982874 g (G.v099498 dep z E) = G.v099498 dep z (w982874 g E) := by
  funext α
  rcases α with ⟨β, _ | _⟩ <;> rfl

namespace w319818
variable {R : w348423 K dep τ} {q : Nat.Primes} {m : ℕ}

theorem w153483 (h : K.w919035) (hs : w554842 K dep τ) (hg : w319818 R q m) :
    w224007 K q (R.v922057 q m) R.v761929 (w719274 K dep ∘ w766202 K dep τ) := by
  intro N s t y hN hst hy
  have w463900 := Real.log_natCast_nonneg (q : ℕ)
  have hℓ : 0 ≤ (m : ℝ) * Real.log (q : ℕ) := mul_nonneg m.cast_nonneg w463900
  have w453151 : (m : ℝ) * Real.log (q : ℕ) ≤ K.w861225 := hg.hi.trans (by linarith [h.w169921.1])
  obtain ⟨a, w029750, w631855, w141228, w868256⟩ :=
    w564934 h hs N s t (m * Real.log (q : ℕ)) hst hg.lo
  have hya : K.w876224 R.Z a y (N * K.w717789 50) 10 (K.Q ^ 10) :=
    hy.v290810 h (w779453 hs) w029750 w631855
  have w887369 := (K.w977628 h (Z' := R.Z) 1 R.w024166 (fun x => (w006251 h x).2)
    (w525460 h hs).1).2.1
  have hc : K.Q ^ 10 + 1 ≤ K.Q ^ 59 := by
    have := h.w811410 (i := 10) (j := 59) (by norm_num)
    have := h.w037240 10
    omega
  have hip := (abs_le.1 (hya.w890664 h w887369 R.w595336 le_rfl (by norm_num) hc).2.1).1
  have w355028 := ((A.pl q).w429547 y ((m : ℝ≥0) • R.y₀)).1
  rw [w560912.w500733, w903466.w659468, NNReal.coe_natCast] at w355028
  have w032394 := w115755 h (Nat.one_le_cast.2 hN) w453151 (X₀ := w982958.w530450 K.level
      (w507064 K dep τ) 0)
    (Real.sqrt_nonneg _) (w404939 h hs) (w974918 := w982958.w530450
        K.level a 0)
    (Real.sqrt_nonneg _) w141228
  have := mul_le_mul_of_nonneg_left w355028 w463900
  have := mul_le_mul_of_nonneg_left (neg_le_sub_iff_le_add.1 hip) hℓ
  unfold w348423.v922057
  linarith

theorem w981697 (h : K.w919035) (hs : w554842 K dep τ) (hg : w319818 R q m) :
    w634958 K q (fun l => m * w183528 K τ l) (R.v922057 q m) R.v761929 := by
  obtain ⟨-, -, -, -, w419093, -, -, -, -, w970287, hComp, -, -, -, -, -, -, -, -, -, -, -, -, w607907,
    w851231, -, -, -, -, -⟩ := w776761
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨w778375, w656620, w546845⟩ := hg.w097448 h hs
  have w512847 : ∀ α, Loc (R.Z α) := R.w024166.1
  have hπ := h.w987722.1
  have w143018 : w180949 (fun β : w036615 dep => (.inr (β, false) : w028244 K dep))
      fun β => .inr (β, true) :=
    ⟨fun β β' h => by simpa using h, fun β β' h => by simp at h⟩
  have w277716 : ∀ β : w036615 dep, |((y (G.w036615.v153197 β) : ℤ) : ℝ)| *
      Real.exp (w719274 K dep (.inr (β, true)) + K.w544112) ≤
        Real.exp (w719274 K dep (.inr (β, false))) := by
    intro β
    calc |((y (G.w036615.v153197 β) : ℤ) : ℝ)| * Real.exp (K.w544112 + K.w544112)
        ≤ Real.exp (K.J / (K.Q : ℝ) ^ 12) * Real.exp (K.w544112 + K.w544112) :=
          mul_le_mul_of_nonneg_right (hy _) (Real.exp_pos _).le
      _ = Real.exp (K.J / (K.Q : ℝ) ^ 12 + 2 * K.w544112) := by rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp K.w070873 := Real.exp_le_exp.2 h.w169921.2.2.2.1
  obtain ⟨w327204, w832956⟩ := h.w174597 (fun β => y (G.w036615.v153197 β)) w143018
    hs.w345748 R.w024166 w277716
  change w587580 _ (w975189 (w716716 K dep y) R.Z) _ at w832956
  have w026338 : w587580 (w982874 w327204 (R.Z ∘ Sum.inl)) (R.Z ∘ Sum.inl) (K.π / 4) := by
    have := w419093 _ _ _ w832956 fun (x : w480783 K dep) v => v (.inl x)
    simp only [w975189, w434965] at this
    exact this
  have w040182 : dist (w327204 • R.v922057 q m) (R.v922057 q m) ≤ m * (3 * K.w717789 60) :=
    hg.w812502 h hs w327204 (w026338.trans (by linarith))
  refine ⟨w778375⁻¹ * w327204 * w778375, ?_, ?_⟩
  ·
    set Λ := R.v922057 q m
    have hdist : dist ((w778375⁻¹ * w327204 * w778375) • Λ) Λ ≤ 2 * dist (w778375 • Λ) Λ + dist (w327204 • Λ) Λ := by
      calc dist ((w778375⁻¹ * w327204 * w778375) • Λ) Λ = dist (w327204 • w778375 • Λ) (w778375 • Λ) := by
            rw [mul_smul, mul_smul, ← _root_.dist_smul w778375, smul_inv_smul]
        _ ≤ dist (w327204 • w778375 • Λ) (w327204 • Λ) + dist (w327204 • Λ) Λ + dist Λ (w778375 • Λ) :=
            dist_triangle4 _ _ _ _
        _ = 2 * dist (w778375 • Λ) Λ + dist (w327204 • Λ) Λ := by
            rw [_root_.dist_smul, dist_comm Λ]; ring
    have w418460 : (m : ℝ) * Real.log (q : ℕ) ≤ K.w861225 :=
      hg.hi.trans (by linarith [h.w169921.1])
    have w341140 : K.w861225 * ((K.Q : ℝ) ^ 2 * K.w014017) = K.w717789 11 * K.J := by
      have h1 := K.w760867 0
      have h2 : (K.Q : ℝ) ^ 2 * K.w717789 13 = K.w717789 11 := h.w257874 rfl
      rw [K.w346492] at h1
      linear_combination (K.Q : ℝ) ^ 2 * h1 + K.J * h2
    have w776187 := K.w760867 60
    have w153027 : K.w717789 73 ≤ K.w717789 11 := h.w216088 (by norm_num)
    have w206190 : 100 * K.w717789 11 ≤ K.w717789 10 := h.w057182 (by norm_num)
    have hB : 0 ≤ 4 * ((K.Q : ℝ) ^ 2 * K.w014017) + 3 * K.w717789 60 :=
      add_nonneg (mul_nonneg (by norm_num) (mul_nonneg (h.w108856 2).le h.w355061.le))
        (mul_nonneg (by norm_num) (h.w978070 60).le)
    calc Real.log (q : ℕ) * dist ((w778375⁻¹ * w327204 * w778375) • Λ) Λ
        ≤ Real.log (q : ℕ) * (2 * (m * (2 * (K.Q : ℝ) ^ 2 * K.w014017)) +
            m * (3 * K.w717789 60)) :=
          mul_le_mul_of_nonneg_left (hdist.trans (by linarith)) (Real.log_natCast_nonneg _)
      _ = (m * Real.log (q : ℕ)) * (4 * ((K.Q : ℝ) ^ 2 * K.w014017) + 3 * K.w717789 60) := by
          ring
      _ ≤ K.w861225 * (4 * ((K.Q : ℝ) ^ 2 * K.w014017) + 3 * K.w717789 60) :=
          mul_le_mul_of_nonneg_right w418460 hB
      _ = (4 * K.w717789 11 + 3 * K.w717789 73) * K.J := by
          linear_combination 4 * w341140 + 3 * w776187
      _ ≤ K.w717789 10 * K.J :=
          mul_le_mul_of_nonneg_right (by linarith [h.w978070 11]) h.w705503.le
  ·
    set u : ℤ := ((q : ℕ) : ℤ) ^ m with hu
    have w926895 : w587580 (w982874 w778375 R.v761929)
        (fun α ω => w078492 K dep τ u (fun α' => R.Z α' ω) (w766202 K dep τ α)) (K.π / 4) :=
      w419093 _ _ _ w656620 fun α v => v (w766202 K dep τ α)
    have w023921 : ∀ α, Loc (w982874 w778375 R.v761929 α) := fun α => (w512847 _).w205776 w778375
    have w983509 : ∀ α, Loc ((fun α ω => w078492 K dep τ u (fun α' => R.Z α' ω)
        (w766202 K dep τ α) : w536022 dep → w226370) α) :=
      fun α => w036494 R.Z w512847 fun v => w078492 K dep τ u v (w766202 K dep τ α)
    have E2 := w970287 _ _ _ w327204 w023921 w983509 w926895
    have w608183 : w587580 (w982874 w327204
        fun α ω => w078492 K dep τ u (fun α' => R.Z α' ω) (w766202 K dep τ α))
        (fun α ω => w078492 K dep τ u (w716716 K dep y fun α' => R.Z α' ω) (w766202 K dep τ α))
        (K.π / 4) :=
      w419093 _ _ _ w832956 fun α v => w078492 K dep τ u v (w766202 K dep τ α)
    have w248003 : (fun α (ω : w131897) => w078492 K dep τ u (w716716 K dep y fun α' => R.Z α' ω)
          (w766202 K dep τ α)) =
        G.v099498 dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * w183528 K τ l))
          (fun α ω => w078492 K dep τ u (fun α' => R.Z α' ω) (w766202 K dep τ α)) := by
      funext α ω
      rw [w198957]
      simp only [pow_mul, ← hu]
      exact congrFun (w151610 hs u y fun α' => R.Z α' ω) α
    rw [w248003] at w608183
    have E6 := w419093 _ _ _ (w607907 _ _ _ w926895) fun α v =>
      G.v099498 dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * w183528 K τ l)) v α
    rw [← w065145, ← w065145] at E6
    have T := w851231 _ _ _ _ _ (w851231 _ _ _ _ _ E2 w608183) E6
    have w262874 : ∀ α, Loc (w982874 w327204 (w982874 w778375 R.v761929) α) :=
        fun α => ((w512847 _).w205776 w778375).w205776 w327204
    have w805789 : ∀ α, Loc (G.v099498 dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * w183528 K τ l))
        (w982874 w778375 R.v761929) α) := by
      intro α
      rw [w065145]
      exact w036494 (w982874 w778375 R.v761929) w023921 fun v =>
        G.v099498 dep (fun l => y l * ((q : ℕ) : ℤ) ^ (m * w183528 K τ l)) v α
    have E7 := w970287 _ _ _ w778375⁻¹ w262874 w805789 T
    have hInv : w982874 w778375⁻¹ (w982874 w778375 R.v761929) = R.v761929 := by
      rw [← hComp, inv_mul_cancel]
      rfl
    have hH : w982874 (w778375⁻¹ * w327204 * w778375) R.v761929 = w982874 w778375⁻¹ (w982874 w327204 (w982874 w778375
        R.v761929)) := by
      rw [hComp, hComp]
    rw [w232438, hInv, ← hH] at E7
    exact E7.trans (by linarith)

end w319818

end w403962.w816080
