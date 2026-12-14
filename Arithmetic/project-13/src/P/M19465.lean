module

public import P.M89801

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380.w602720
open w322504 v747052

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : w342987 dep)

def w830936 (τ : w846893.v973332 dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (w799124 τ c N')
def w361913 (τ : w846893.v973332 dep → ℝ) (c : ℝ) : ℝ := (w715738 (fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
def w654877 (τ : w846893.v973332 dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β

theorem w359365 : 100 * (Fintype.card (w846893.v973332 dep) * S.P.ε) ≤ 1 := by linarith [S.ok.w421817, S.ok.ε_pos]
theorem w315521 : S.P.ε ≤ 1 := by
  have : 0 ≤ Fintype.card (w846893.v973332 dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.w421817, S.ok.ε_pos]
theorem w883859 (τ : w846893.v973332 dep → ℝ) (c N' : ℝ) : 0 ≤ w830936 S τ c N' := mul_nonneg S.ok.r_pos.le measureReal_nonneg
theorem w433690 (τ : w846893.v973332 dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) : w830936 S τ c N₁ ≤ w830936 S τ c' N₂ :=
  mul_le_mul_of_nonneg_left (w345422 hc hN) S.ok.r_pos.le
theorem w492189 : S.P.r * volume.real (w790592 (w846893.v973332 dep) S.P.N) ≤ 2 * S.X.w702372 S.P := by
  have pos : 0 ≤ S.P.r * volume.real (w790592 (w846893.v973332 dep) S.P.N) := w883859 S 0 0 _
  have w305471 := (abs_le.1 S.w391641).1
  nlinarith [w359365 S]
theorem w015842 (τ : w846893.v973332 dep → ℝ) (c : ℝ) : w830936 S τ c S.P.N ≤ 2 * S.X.w702372 S.P := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (w548577 _ _ _)) S.ok.r_pos.le) (w492189 S)
  exact fun x hx => ⟨hx.1, hx.2.1, by simp⟩

theorem w100459 (τ : w846893.v973332 dep → ℝ) (c : ℝ) : |(w733344 (w957165 dep) S.κ).real (S.P.w040854 (w799124 τ c S.P.N)) - w830936 S τ c S.P.N| ≤
    20 * Fintype.card (w846893.v973332 dep) * S.P.ε * S.X.w702372 S.P := by
  have flat := S.ok.w543108 _ (w736871 τ c S.P.N) fun x hx β =>
    ⟨(w810282 τ c _ x hx β).1, by linarith [(w810282 τ c _ x hx β).2, S.w161285]⟩
  have pos : 0 ≤ 10 * Fintype.card (w846893.v973332 dep) * S.P.ε := by have := S.ok.ε_pos; positivity
  exact flat.trans ((mul_le_mul_of_nonneg_left (w015842 S τ c) pos).trans_eq (by ring))

theorem w822113 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : w342987 dep) (τ : w846893.v973332 dep → ℝ) (c : ℝ), w654877 τ →
    w830936 S τ (c + 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ) (S.P.N + 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ) ≤
      w830936 S τ c S.P.N + C * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C, hC, w994276⟩ := w293150 (w846893.v973332 dep)
  refine ⟨8 * Fintype.card (w846893.v973332 dep) * C, by positivity, fun S τ c hτ => ?_⟩
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.w360961]
  have hε := S.ok.ε_pos
  have w721853 := (w994276 S.P.N (4 * Fintype.card (w846893.v973332 dep) * S.P.Δ) S.w161285 (by positivity)
    (by linarith [w179288 S, S.w161285])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ / S.P.N = 4 * Fintype.card (w846893.v973332 dep) * S.P.ε := by
    rw [S.ok.w339360, div_eq_iff S.w161285.ne']
    ring
  rw [ratio] at w721853
  have w836529 := mul_le_mul_of_nonneg_left w721853 S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (w492189 S)
    (show 0 ≤ C * (4 * Fintype.card (w846893.v973332 dep) * S.P.ε) by positivity)
  unfold w830936
  linarith

variable {S} {t : w846893.v973332 dep → ℕ} {C₀ : ℝ}
theorem w343460 (h : S.v893965 t C₀) : |S.w818240 * w553964 (S.v382616 t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r :=
  h.mass.trans (by have := S.ok.ε_pos; have := S.ok.r_pos; gcongr; exact le_abs_self C₀)

theorem w641486 (h : S.v893965 t C₀) {τ : w846893.v973332 dep → ℝ} (hτ : w654877 τ) (c : ℝ) :
    w830936 S τ c S.P.N ≤ w361913 S τ c * w553964 (S.v382616 t) + 2 * |C₀| * S.P.ε * S.X.w702372 S.P := by
  have count := mul_le_mul_of_nonneg_right (w031988 (w := fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2)
    (fun β => v523752 S _) (fun β => (hτ.1 β).1) c S.P.N) (w694147.w919790 (S.v382616 t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (w343460 h)).1
    (measureReal_nonneg (μ := volume) (s := w799124 τ c S.P.N))
  have bound := mul_le_mul_of_nonneg_left (w015842 S τ c) (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  unfold w830936 w361913 w342987.w818240 at *
  rw [w230914] at count
  linarith

theorem w704530 (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : w342987 dep) t, S.v893965 t C₀ →
    ∀ (τ : w846893.v973332 dep → ℝ) (c c' : ℝ), w654877 τ → c + Fintype.card (w846893.v973332 dep) ≤ c' + 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ →
      w361913 S τ c * w553964 (S.v382616 t) ≤ w830936 S τ c' S.P.N + C * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C, hC, w721853⟩ := w822113 dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hc => ?_⟩
  have hε := S.ok.ε_pos
  have hl := S.w309776
  have count := mul_le_mul_of_nonneg_right (w249408 (w := fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2)
    (fun β => v523752 S _) hτ.1 c S.P.N) (w694147.w919790 (S.v382616 t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (w343460 h)).2 (measureReal_nonneg (μ := volume)
    (s := w799124 τ (c + Fintype.card (w846893.v973332 dep)) (S.P.N + Fintype.card (w846893.v973332 dep))))
  have wide : (Fintype.card (w846893.v973332 dep) : ℝ) * 1 ≤ Fintype.card (w846893.v973332 dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.w360961]) (Nat.cast_nonneg _)
  have w305471 := (w433690 S τ hc (N₁ := S.P.N + Fintype.card (w846893.v973332 dep)) (by linarith)).trans (w721853 S τ c' hτ)
  have small : C * S.P.ε * S.X.w702372 S.P ≤ C * 1 * S.X.w702372 S.P := by gcongr; exact w315521 S
  have bound : w830936 S τ (c + Fintype.card (w846893.v973332 dep)) (S.P.N + Fintype.card (w846893.v973332 dep)) ≤ (2 + C) * S.X.w702372 S.P := by
    linarith [w015842 S τ c']
  have w836529 := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold w830936 w361913 w342987.w818240 at *
  rw [w230914] at count
  linarith

variable (S)
theorem w241452 (ω : ι → ℝ) (c : ℝ) (a : w846893.v174850 dep) :
    a ∈ w715738 (fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      w846893.w935783 S.p 1 a < S.P.N ∧ w846893.w935783 S.p ω a ≤ c := by
  have := v544855 S
  simp only [w150651, Pi.one_apply, one_mul]
  exact and_iff_right fun β => by positivity

theorem w357344 (t : w846893.v973332 dep → ℕ) (b : Submodule (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N)) :
    w553964 (S.v804134 t b) = Module.finrank (w646443 S.p) b * w553964 (S.v382616 t) := by
  rw [w342987.v804134, w425310, LinearEquiv.finrank_map_eq]

theorem w172157 (t : w846893.v973332 dep → ℕ) {b b' : Submodule (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N)} (h : b ≤ b') :
    S.v804134 t b ≤ S.v804134 t b' := w599750.2 fun v w573381 => w599750.1 le_rfl v (Submodule.map_mono h w573381)

theorem w896499 (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') : S.w421557 z T θ ≤ S.w421557 z T θ' := by
  rw [w342987.w421557, w342987.w421557, ← S.h.dist.w905348 _ S.w314989, ← S.h.dist.w905348 _ S.w314989]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans h))

theorem w338527 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (w646443 S.p) (S.w421557 z T θ) : ℝ) = w361913 S (fun β => w344779 (v834982 dep T) β) θ := by
  rw [w342987.w421557, w846893.w143246, w361913]
  simp only [w542970]
  exact congrArg (fun s : Set (w846893.v174850 dep) => (s.ncard : ℝ)) (Set.ext fun a => (w241452 S _ θ a).symm)

theorem w445104 (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (w529675 S.p dep S.P.N) : ℝ) ≤
    Module.finrank (w646443 S.p) (S.w694382 ω γ) + w361913 S (fun β => ω β.1.1) γ := by
  have fin := w181864 (w := fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) fun β => v523752 S _
  have total := w241452 S 0 0
  rw [S.w002451, w342987.w694382, w846893.w213596, w361913, ← Nat.cast_add, Nat.cast_le]
  refine le_trans (Set.ncard_le_ncard (fun a ha => ?_) (.union ((fin 0 0 S.P.N).subset fun a ha => ?_) (fin _ _ _)))
    (Set.ncard_union_le _ _)
  · have lt := ((total a).1 ha).1
    exact (le_total γ _).imp (fun le => ⟨lt, le⟩) fun le => (w241452 S (fun l => ω l) γ a).2 ⟨lt, le⟩
  · exact (total a).2 ⟨ha.1, by simp [w150651]⟩

theorem w430413 {T : Finset ι} (h : (v834982 dep T).Nonempty) : w654877 fun β => (w344779 (v834982 dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨fun β => ?_, β, by norm_num [w344779, hβ]⟩
  by_cases h : β ∈ v834982 dep T <;> simp [w344779, h]

end w357961.w560388.w779380.w602720
