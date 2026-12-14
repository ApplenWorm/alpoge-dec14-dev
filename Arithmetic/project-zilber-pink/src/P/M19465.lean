module

public import P.M89801
import P.M19143

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380.w602720
open w322504 v747052

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : w342987 dep)

def w830936 (τ : w846893.v973332 dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (w799124 τ c N')
def w361913 (τ : w846893.v973332 dep → ℝ) (c : ℝ) : ℝ :=
  (w715738 (fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
def w654877 (τ : w846893.v973332 dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β

theorem w315521 : S.P.ε ≤ 1 := by
  exact w403251.w315521 S
theorem w433690 (τ : w846893.v973332 dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) :
    w830936 S τ c N₁ ≤ w830936 S τ c' N₂ := by
  exact mul_le_mul_of_nonneg_left (w345422 hc hN) S.ok.r_pos.le
theorem w492189 : S.P.r * volume.real (w790592 (w846893.v973332 dep) S.P.N) ≤ 2 * S.X.w702372 S.P := by
  exact w403251.w793685 S
theorem w015842 (τ : w846893.v973332 dep → ℝ) (c : ℝ) : w830936 S τ c S.P.N ≤ 2 * S.X.w702372 S.P := by
  exact (mul_le_mul_of_nonneg_left (measureReal_mono
    (show w799124 τ c S.P.N ⊆ w790592 _ S.P.N from fun x hx => ⟨hx.1, hx.2.1, by simp⟩)
    (w548577 _ _ _)) S.ok.r_pos.le).trans (w492189 S)

theorem w100459 (τ : w846893.v973332 dep → ℝ) (c : ℝ) :
    |(w733344 (w957165 dep) S.κ).real (S.P.w040854 (w799124 τ c S.P.N)) - w830936 S τ c S.P.N| ≤
    20 * Fintype.card (w846893.v973332 dep) * S.P.ε * S.X.w702372 S.P := by
  refine (S.ok.w543108 _ (w736871 τ c S.P.N) fun x hx β => ⟨(w810282 _ _ _ x hx β).1, by
    linarith [(w810282 _ _ _ x hx β).2, S.w161285]⟩).trans ?_
  have := mul_le_mul_of_nonneg_left (w015842 S τ c)
    (by positivity [S.ok.ε_pos] : (0 : ℝ) ≤ 10 * Fintype.card (w846893.v973332 dep) * S.P.ε)
  rw [w830936] at this
  linarith

theorem w822113 (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (S : w342987 dep) (τ : w846893.v973332 dep → ℝ) (c : ℝ), w654877 τ →
    w830936 S τ (c + 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ)
      (S.P.N + 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ) ≤
      w830936 S τ c S.P.N + C * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C, hC, w573381⟩ := w293150 (w846893.v973332 dep)
  refine ⟨8 * Fintype.card (w846893.v973332 dep) * C, by positivity, fun S τ c hτ => ?_⟩
  set b := (Fintype.card (w846893.v973332 dep) : ℝ)
  have hN := S.w161285
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hε := S.ok.ε_pos
  have h := (w573381 S.P.N (4 * b * S.P.Δ) hN (by rw [S.ok.w339360]; positivity) (by
    rw [S.ok.w339360]; nlinarith [mul_le_mul_of_nonneg_right (w403251.w263995 S) hN.le])).2
      τ c hτ.1 hτ.2
  rw [show 4 * b * S.P.Δ / S.P.N = 4 * b * S.P.ε by rw [S.ok.w339360]; field_simp] at h
  have h1 := mul_le_mul_of_nonneg_left h S.ok.r_pos.le
  have h3 := mul_le_mul_of_nonneg_left (w492189 S) (by positivity : 0 ≤ C * (4 * b * S.P.ε))
  simp only [w830936]
  linarith

variable {S} {t : w846893.v973332 dep → ℕ} {C₀ : ℝ}
theorem w343460 (h : S.v893965 t C₀) : |S.w818240 * w553964 (S.v382616 t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r := by
  exact h.mass.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self _) S.ok.ε_pos.le) S.ok.r_pos.le)

theorem w641486 (h : S.v893965 t C₀) {τ : w846893.v973332 dep → ℝ} (hτ : w654877 τ) (c : ℝ) :
    w830936 S τ c S.P.N ≤ w361913 S τ c * w553964 (S.v382616 t) + 2 * |C₀| * S.P.ε * S.X.w702372 S.P := by
  have h1 : S.w818240 * volume.real (w799124 τ c S.P.N) ≤ w361913 S τ c :=
    w031988 (w403251.v523752 S) (fun β => (hτ.1 β).1) c S.P.N
  have h2 := (abs_le.1 (w343460 h)).1
  have h3 : S.P.r * volume.real (w799124 τ c S.P.N) ≤ 2 * S.X.w702372 S.P := w015842 S τ c
  have w573381 : 0 ≤ volume.real (w799124 τ c S.P.N) := measureReal_nonneg
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  have h5 := mul_le_mul_of_nonneg_left h1 (w847496 (S.v382616 t))
  have w911673 := mul_le_mul_of_nonneg_right
    (by linarith : S.P.r ≤ S.w818240 * w553964 (S.v382616 t) + |C₀| * S.P.ε * S.P.r) w573381
  rw [w830936]
  linarith

theorem w704530 (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : w342987 dep) t, S.v893965 t C₀ →
    ∀ (τ : w846893.v973332 dep → ℝ) (c c' : ℝ), w654877 τ →
      c + Fintype.card (w846893.v973332 dep) ≤
        c' + 4 * Fintype.card (w846893.v973332 dep) * S.P.Δ →
      w361913 S τ c * w553964 (S.v382616 t) ≤ w830936 S τ c' S.P.N + C * S.P.ε * S.X.w702372 S.P := by
  obtain ⟨C, hC, hl⟩ := w822113 dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hcc => ?_⟩
  set b := (Fintype.card (w846893.v973332 dep) : ℝ)
  have hV : 0 ≤ volume.real (w799124 τ (c + b) (S.P.N + b)) := measureReal_nonneg
  have hb : 0 ≤ b := Nat.cast_nonneg _
  have hΔ : 1 ≤ S.P.Δ := by nlinarith [S.ok.w641148, w315521 S, S.ok.ε_pos]
  have h1 : w361913 S τ c ≤ S.w818240 * volume.real (w799124 τ (c + b) (S.P.N + b)) :=
    w249408 (w403251.v523752 S) hτ.1 c S.P.N
  have h2 := mul_le_mul_of_nonneg_right (abs_le.1 (w343460 h)).2 hV
  have h3 : S.P.r * volume.real (w799124 τ (c + b) (S.P.N + b)) ≤
      w830936 S τ (c' + 4 * b * S.P.Δ) (S.P.N + 4 * b * S.P.Δ) :=
    w433690 S τ hcc (by nlinarith [mul_le_mul_of_nonneg_left hΔ hb, hb])
  have hk : 0 ≤ |C₀| * S.P.ε := mul_nonneg (abs_nonneg _) S.ok.ε_pos.le
  have h4 := hl S τ c' hτ
  have h5 := mul_le_mul_of_nonneg_left h3 hk
  have w911673 := mul_le_mul_of_nonneg_left (show w830936 S τ (c' + 4 * b * S.P.Δ) (S.P.N + 4 * b * S.P.Δ) ≤
    (2 + C) * S.X.w702372 S.P by nlinarith [w015842 S τ c', mul_nonneg hC S.w309776.le, w315521 S]) hk
  linarith [mul_le_mul_of_nonneg_right h1 (w847496 (S.v382616 t))]

variable (S)
theorem w241452 (ω : ι → ℝ) (c : ℝ) (a : w846893.v174850 dep) :
    a ∈ w715738 (fun β : w846893.v973332 dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      w846893.w935783 S.p 1 a < S.P.N ∧ w846893.w935783 S.p ω a ≤ c := by
  rw [w150651, w150651]
  simp only [w715738, w799124, Set.mem_ofPred_eq, Pi.one_apply, one_mul]
  exact ⟨fun h => h.2, fun h => ⟨fun β => by positivity, h⟩⟩

theorem w357344 (t : w846893.v973332 dep → ℕ)
    (b : Submodule (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N)) :
    w553964 (S.v804134 t b) = Module.finrank (w646443 S.p) b * w553964 (S.v382616 t) := by
  rw [w342987.v804134, w425310, LinearEquiv.finrank_map_eq]

theorem w172157 (t : w846893.v973332 dep → ℕ)
    {b b' : Submodule (w646443 S.p) (w846893.w461399 S.p dep (w646443 S.p) S.P.N)} (h : b ≤ b') :
    S.v804134 t b ≤ S.v804134 t b' := by
  exact w599750.2 fun v w573381 => w599750.1 le_rfl v (Submodule.map_mono h w573381)

theorem w896499 (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') :
    S.w421557 z T θ ≤ S.w421557 z T θ' := by
  rw [w342987.w421557, w342987.w421557, ← S.h.dist.w905348 _ S.w314989, ← S.h.dist.w905348 _ S.w314989]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a ha => le_trans ha h))

theorem w338527 (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (w646443 S.p) (S.w421557 z T θ) : ℝ) = w361913 S (fun β => w344779 (v834982 dep T) β) θ := by
  rw [w342987.w421557, w846893.w143246, w361913]
  simp_rw [w542970]
  congr 2
  ext a
  exact (w241452 S (w846893.w502878 T) θ a).symm

theorem w445104 (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (w529675 S.p dep S.P.N) : ℝ) ≤
    Module.finrank (w646443 S.p) (S.w694382 ω γ) + w361913 S (fun β => ω β.1.1) γ := by
  have hw := w403251.v523752 S
  rw [S.w002451, w342987.w694382, w846893.w213596, w361913, ← Nat.cast_add, Nat.cast_le]
  refine (Set.ncard_le_ncard (fun a ha => ?_) (((w181864 hw 0 0 S.P.N).subset
    fun a ha => w403251.w241452.2 ha.1).union (w181864 hw _ γ S.P.N))).trans
    (Set.ncard_union_le _ _)
  have h1 := w403251.w241452.1 ha
  exact (le_total γ _).imp (⟨h1, ·⟩) fun h => (w241452 S (fun l => (ω l : ℝ)) γ a).2 ⟨h1, h⟩

theorem w430413 {T : Finset ι} (h : (v834982 dep T).Nonempty) :
    w654877 fun β => (w344779 (v834982 dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  exact ⟨fun β' => by by_cases hb : β' ∈ v834982 dep T <;> simp [w344779, hb], β, by norm_num [w344779, hβ]⟩

end w357961.w560388.w779380.w602720
