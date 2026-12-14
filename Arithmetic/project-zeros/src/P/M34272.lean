module
public import P.M09698
public import P.M09622
public import P.M64312
public import P.M21736
public import P.M48366

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w098372

open w920300.Filter

open w883580 w357961 w357961.w080701 w903466 w920300.w047857

theorem w787314 {w : w883580.w178017} {R δ : ℝ}
    (l : List w.A.M.F) (h : ∀ x ∈ l, ∃ u : w.A.M.F, w032032 u R ∧ dist u x ≤ δ) :
    ∃ u : w.A.M.F, w032032 u (l.length * R) ∧ dist u (l.foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  induction l with
  | nil => exact ⟨0, by simpa using w936444.w624076 (le_refl (0:ℝ)), by simp⟩
  | cons a t ih =>
    obtain ⟨u, hu, hd⟩ := h a (by simp)
    obtain ⟨u', hu', hd'⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨u ⊞₂ u', ?_, ?_⟩
    · have := hu.box hu'
      simp only [List.length_cons, Nat.cast_succ]
      convert this using 1; ring
    · simp only [List.foldr_cons, List.length_cons, Nat.cast_succ]
      calc dist (u ⊞₂ u') (a ⊞₂ t.foldr (· ⊞₂ ·) 0) ≤ dist u a + dist u' (t.foldr (· ⊞₂ ·) 0) := w903466.w933315 _ _ _ _
        _ ≤ δ + t.length * δ := add_le_add hd hd'
        _ = (t.length + 1) * δ := by ring

theorem w262271 {w : w883580.w178017} {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (c : ℝ≥0) {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hH : ∀ X : w131897 → Γ, w369767 X → ∀ i < m, H (fun o => w694338 v i (T (X o))) ≤ σ ^ 2) :
    v477383.w790130 (w889322.smul c (v211162 (w := w) m v T)) (c * (m * (20 * σ * (1 + Real.log (σ / δ))))) (c * (m * δ)) := by
  intro X hX
  have hl : ∀ x ∈ ((Finset.range m).toList.map fun i => w851296 w.A.tow058570 fun o => w694338 v i (T (X o))),
      ∃ u : w.A.M.F, w032032 u (20 * σ * (1 + Real.log (σ / δ))) ∧ dist u x ≤ δ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' : i < m := by simpa using hi
    obtain ⟨y, hy, w590547, -⟩ := w254753 w.w727006 (Z := fun o => w694338 v i (T (X o)))
      (Loc.comp hX.1 (fun x => w694338 v i (T x))) hσ hδ hδ₁ (hH X hX i hi')
    exact ⟨y, hy.range, w590547⟩
  obtain ⟨u, hu, hd⟩ := w787314 _ hl
  have hlen : (((Finset.range m).toList.map fun i => w851296 w.A.tow058570 fun o => w694338 v i (T (X o))).length : ℝ) = m := by
    simp
  rw [hlen] at hu hd
  refine ⟨c • u, ?_, ?_⟩
  · simpa [mul_assoc] using hu.smul c
  · show dist (c • u) (c • w184575 v T X) ≤ _
    rw [w903466.v039638]
    exact mul_le_mul_of_nonneg_left hd c.2

theorem w214624 {w : w883580.w178017} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (w536022 κ m → ℤ)}
    (hinj : Function.Injective (w877402 𝓔 N)) {w223642 : ℝ} (h1 : 1 ≤ w223642) (hR : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642)
    (v : v617641) (c : ℝ≥0) {σ δ : ℝ} (hσ : 1 ≤ σ) (w873795 : κ * (m + 1) * Real.log (3 * w223642) ≤ σ ^ 2)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    v477383.w790130 (w889322.smul c (v211162 (w := w) m v (w877402 𝓔 N))) (c * (m * (20 * σ * (1 + Real.log (σ / δ)))))
      (c * (m * δ)) :=
  w262271 v _ c hσ hδ hδ₁ fun X hX i _ =>
    (w899499 hX.1 (fun ω ω' h => by simp only [h])).trans
      ((w331165.w321104 hinj h1 hR X hX).trans w873795)

theorem w035717 {w : w883580.w178017} {sc : w816080} {g : w566519} {c : ℕ} (hc : 1 ≤ c)
    {ε Θ : ℝ} {r κ m N : ℕ} [NeZero N] {ϖ : ℝ≥0} {i₀ kl w202795 : ℕ}
    (w712974 : w991617 8 c sc g ε Θ r κ m N ϖ i₀ kl w202795)
    {𝓔 : Finset (w536022 κ m → ℤ)} (hinj : Function.Injective (w877402 𝓔 N))
    {w223642 : ℝ} (w279686 : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) (w594416 : Real.log w223642 ≤ Θ ^ 2)
    {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ 8 ≤ R) (hϖ : 0 < (ϖ : ℝ))
    {sc' : w816080} (hT : sc'.T = sc.T) (v : v617641) :
    v477383.w790130 (w889322.smul (w364621 v) (v211162 (w := w) m v (w877402 𝓔 N))) (R / ϖ) (w648824.v670591 sc' 2) := by
  have hΘ : (100 : ℝ) ≤ Θ := w712974.w076532
  have hm1 : 1 ≤ m := w712974.w562341
  have w293533 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have w394628 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast w712974.w340158) w712974.r_le
  have w263410 : (κ : ℝ) ≤ Θ := w712974.w823281
  have w318966 : (100 : ℝ) ≤ sc'.T := sc'.w487912
  have w404670 : (0 : ℝ) < sc'.T := by linarith
  have w154330 : Real.log sc'.T ≤ Θ := by
    have hε0 : 0 < ε := w712974.ε_pos
    have w316566 : ε ≤ 1 / 10 := w712974.w421817
    have w376869 : (1 : ℝ) ≤ 8 / ε := by rw [le_div_iff₀ hε0]; linarith
    have hp : (1 : ℝ) ≤ (8 / ε) ^ r := one_le_pow₀ w376869
    have w236722 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by rw [← hT]; linarith) (by omega)
    have hN := w712974.w265841
    push_cast at hN
    have w665134 : sc'.T ≤ (N : ℝ) := by
      rw [hT]
      have : sc.T ^ c ≤ (8 / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by rw [← hT] at *; positivity) hp
      linarith
    exact (Real.log_le_log w404670 w665134).trans w712974.w701021
  set w905580 : ℝ := max w223642 1 with w664383
  have h1 : 1 ≤ w905580 := le_max_right _ _
  have hR' : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w905580 := fun x α => (w279686 x α).trans (le_max_left _ _)
  have w406896 : Real.log w905580 ≤ Θ ^ 2 := by
    rcases le_total w223642 1 with h | h
    · rw [w664383, max_eq_right h, Real.log_one]; positivity
    · rw [w664383, max_eq_left h]; exact w594416
  set σ : ℝ := 2 * Θ ^ 2 with w978826
  have hσ : 1 ≤ σ := by nlinarith
  have w873795 : (κ : ℝ) * (m + 1) * Real.log (3 * w905580) ≤ σ ^ 2 := by
    have w491648 : Real.log (3 * w905580) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have w308160 : 0 ≤ Real.log (3 * w905580) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul w263410 (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * w905580) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
      mul_le_mul e1 w491648 w308160 (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have w694113 : Θ * (Θ + 1) * (Θ ^ 2 + 2) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul f1 f2 (by positivity) (by positivity)
    have w033666 : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [w978826]; ring
    linarith
  have he0 : 0 < w648824.v670591 sc' 2 := by unfold w648824.v670591; positivity
  have he1 : w648824.v670591 sc' 2 ≤ 1 := by
    unfold w648824.v670591
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have w480414 : Real.log (w648824.v670591 sc' 2) = -((1 / 3 : ℝ) ^ 2) * Real.log sc'.T := by
    unfold w648824.v670591; rw [Real.log_rpow w404670]
  set δ : ℝ := w648824.v670591 sc' 2 / (4 * m) with w930953
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [w930953, div_le_one (by positivity)]; nlinarith
  have h := w214624 (w := w) hinj h1 hR' v (w364621 v) hσ w873795 hδ hδ₁
  have w351557 : ((w364621 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [w364621]
  have w990341 : (0 : ℝ) ≤ ((w364621 v : ℝ≥0) : ℝ) := (w364621 v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + (1 / 9) * Real.log sc'.T := by
    have : σ / δ = σ * (4 * m) / w648824.v670591 sc' 2 := by rw [w930953]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), w480414]
    ring
  have w355694 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have w040100 : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have w153720 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have w710389 : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have w662980 : 0 ≤ Real.log sc'.T := Real.log_nonneg (by linarith)
  have w671926 : 0 ≤ 1 + Real.log (σ / δ) := by rw [hL]; positivity
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 2 := by
    rw [hL]; rw [w978826] at w355694; nlinarith
  have hrange : ((w364621 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have w456038 : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 2) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have w475049 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (3 * Θ ^ 2)) :=
      mul_le_mul w394628 w456038 (by positivity) (by positivity)
    have w303567 : ((w364621 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) :=
      mul_le_mul w351557 w475049 (by positivity) (by norm_num)
    have w824431 : 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) = 480 * Θ ^ 5 := by rw [w978826]; ring
    have w353047 : 480 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (480 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 480 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have w629055 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by rw [le_div_iff₀ hϖ]; linarith
    linarith
  have w032394 : ((w364621 v : ℝ≥0) : ℝ) * (m * δ) ≤ w648824.v670591 sc' 2 := by
    have : (m : ℝ) * δ = w648824.v670591 sc' 2 / 4 := by rw [w930953]; field_simp
    rw [this]; nlinarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, w032032.mono hu hrange, hd.trans w032394⟩

end w920300.w098372
