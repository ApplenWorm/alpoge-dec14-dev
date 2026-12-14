module

public import P.M80458
public import P.M31659
public import P.M23111
public import P.M92464
import P.M09622
import P.M52114
import P.M65838
import P.M71103

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w192360
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field w920300.w541013

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem w438323 {w : v690086.w178017 L} {ρ ρ' o o' : ℝ} {z : w.W.M.F} (h : w682062 w.toExt ρ o z) (hρ : ρ ≤ ρ')
    (ho : o ≤ o') : w682062 w.toExt ρ' o' z := by
  obtain ⟨z', hz', hd⟩ := h
  exact ⟨z', w032032.mono hz' hρ, hd.trans ho⟩

private theorem w355845 {w : v690086.w178017 L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F) {ρ o : ℝ}
    (h : ∀ i ∈ s, w682062 w.toExt ρ o (u i)) : w682062 w.toExt (s.card * ρ) (s.card * o) (w381257 s u) := by
  have key : ∀ l : List σ, (∀ i ∈ l, w682062 w.toExt ρ o (u i)) →
      w682062 w.toExt (l.length * ρ) (l.length * o) ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil =>
      intro _
      exact ⟨0, w936444.w624076 (by simp), by simp⟩
    | cons x l ih =>
      intro hl
      have hx := hl x (by simp)
      have hr := ih fun i hi => hl i (by simp [hi])
      have e1 : ((x :: l).length : ℝ) * ρ = ρ + l.length * ρ := by rw [List.length_cons]; push_cast; ring
      have e2 : ((x :: l).length : ℝ) * o = o + l.length * o := by rw [List.length_cons]; push_cast; ring
      rw [List.map_cons, List.foldr_cons, e1, e2]
      exact v476373.w996571 hx hr
  unfold w381257
  rw [← Finset.length_toList s]
  exact key _ fun i hi => h i (Finset.mem_toList.mp hi)

private theorem w586851 {w : v690086.w178017 L} {σ : Type} (s : Finset σ) (u : σ → w.W.M.F)
    (h : ∀ i ∈ s, (u i).v463997 = 0) : (w381257 s u).v463997 = 0 := by
  have key : ∀ l : List σ, (∀ i ∈ l, (u i).v463997 = 0) → ((l.map u).foldr (· ⊞₂ ·) 0).v463997 = 0 := by
    intro l
    induction l with
    | nil => intro _; simpa using w560912.w745794
    | cons x l ih =>
      intro hl
      rw [List.map_cons, List.foldr_cons, w560912.w115079, hl x (by simp), ih fun i hi => hl i (by simp [hi]),
        add_zero]
  unfold w381257
  exact key _ fun i hi => h i (Finset.mem_toList.mp hi)

private theorem w572884 {w : v690086.w178017 L} (x y : w.W.M.F) : w225675 x ≤ w225675 y + dist x y := by
  have h0 : ∀ z : w.W.M.F, w225675 z = dist 0 z := fun z => by rw [← w809199 (0 : w.W.M.F) z, w305512]
  rw [h0 x, h0 y, dist_comm x y]
  exact dist_triangle _ _ _

theorem w033484 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (m : ℕ) (a : ν → w354910 L)
      (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, w131897 → w778835 E.w.D (q i)) (Γ : μ → Type) [∀ j, Fintype (Γ j)]
      (Y : ∀ j, w131897 → Γ j) (s : ν → ℝ≥0) (t : μ → ℝ≥0), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.w323743 m (a i) (q i)) → (∀ i, w369767 (X i)) → (∀ j, w369767 (Y j)) →
      (∀ j, Real.log (Fintype.card (Γ j)) ≤ E.Z ^ κ) → (∀ i, s i ≤ 1) → (∀ j, t j ≤ 1) →
      E.v970510 ((w381257 Finset.univ fun i => s i • E.ℛ.w293067 (a i) (q i) (X i)) ⊞₂
        w381257 Finset.univ fun j => t j • w851296 E.w.W (Y j)) := by
  intro κ
  obtain ⟨c₀, hc₀⟩ := w170708 (L := L)
  refine ⟨max c₀ (4 * κ + 4), ?_⟩
  intro E hE ν μ _ _ _ _ m a q _ X Γ _ Y s t hν hμ hF hX hY hΓ hs ht
  have w636585 : E.v364617 c₀ := hE.mono (le_max_left _ _)
  have hZT : E.Z ^ (max c₀ (4 * κ + 4)) ≤ E.sc.T := hE.2.1
  have w081952 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.w472339
  have w019127 : (0 : ℝ) ≤ E.Z := zero_le_one.trans w081952
  have w857782 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.w487912
  have w404670 : (0 : ℝ) < E.sc.T := lt_of_lt_of_le one_pos w857782
  have w462571 : ∀ k : ℕ, k ≤ 4 * κ + 4 → E.Z ^ k ≤ E.sc.T := fun k hk =>
    (pow_le_pow_right₀ w081952 (hk.trans (le_max_right _ _))).trans hZT
  have w795835 : (10 : ℝ) ^ 8 ≤ E.sc.T := by
    calc (10 : ℝ) ^ 8 = 100 ^ 4 := by norm_num
      _ ≤ E.Z ^ 4 := pow_le_pow_left₀ (by norm_num) E.w472339 4
      _ ≤ E.sc.T := w462571 4 (by omega)
  have w180398 : 4 * E.Z ^ κ ≤ Real.sqrt E.sc.T := by
    have hsq : (4 * E.Z ^ κ) ^ 2 ≤ E.sc.T := by
      calc (4 * E.Z ^ κ) ^ 2 = 16 * E.Z ^ (2 * κ) := by ring
        _ ≤ E.Z * E.Z ^ (2 * κ) := mul_le_mul_of_nonneg_right (by linarith [E.w472339]) (by positivity)
        _ = E.Z ^ (2 * κ + 1) := by ring
        _ ≤ E.sc.T := w462571 _ (by omega)
    calc 4 * E.Z ^ κ = Real.sqrt ((4 * E.Z ^ κ) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt E.sc.T := Real.sqrt_le_sqrt hsq
  have w921384 : E.Z ^ κ ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have w122819 : 0 ≤ E.sc.T ^ (1 / 4 : ℝ) := Real.rpow_nonneg w404670.le _
    have h4 : (E.sc.T ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = E.sc.T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul w404670.le]
      norm_num
    rw [← pow_le_pow_iff_left₀ (pow_nonneg w019127 κ) w122819 (by norm_num : (4 : ℕ) ≠ 0), h4, ← pow_mul]
    exact w462571 _ (by omega)
  have hs1 : (1 : ℝ) ≤ Real.sqrt E.sc.T := by simpa using Real.sqrt_le_sqrt w857782
  have w707094 : Real.sqrt E.sc.T * Real.sqrt E.sc.T = E.sc.T := Real.mul_self_sqrt w404670.le
  have hN : (Fintype.card ν : ℝ) + Fintype.card μ ≤ Real.sqrt E.sc.T / 2 := by linarith
  have hrd : ∀ i ∈ (Finset.univ : Finset ν),
      w682062 E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (s i • E.ℛ.w293067 (a i) (q i) (X i)) :=
    fun i _ => v476373.w429746 (hs i) (hc₀ E w636585 m (q i) (a i) (X i) (hF i) (hX i))
  have w167635 : ∀ j ∈ (Finset.univ : Finset μ),
      w682062 E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (t j • w851296 E.w.W (Y j)) := by
    intro j _
    refine v476373.w429746 (ht j) (w485868.w986147 E.w (hY j).1 w795835 ?_)
    rw [(hY j).H]
    exact (hΓ j).trans w921384
  have w073579 := v476373.w996571 (w355845 _ _ hrd) (w355845 _ _ w167635)
  rw [Finset.card_univ, Finset.card_univ] at w073579
  have hρ : (Fintype.card ν : ℝ) * Real.sqrt E.sc.T + Fintype.card μ * Real.sqrt E.sc.T ≤ E.sc.T / 2 := by
    have := mul_le_mul_of_nonneg_right hN (Real.sqrt_nonneg E.sc.T)
    nlinarith
  have ho : (Fintype.card ν : ℝ) * (E.sc.T ^ 3)⁻¹ + Fintype.card μ * (E.sc.T ^ 3)⁻¹ ≤ (E.sc.T ^ 2)⁻¹ := by
    have w690640 : (Fintype.card ν : ℝ) + Fintype.card μ ≤ E.sc.T := by nlinarith
    calc (Fintype.card ν : ℝ) * (E.sc.T ^ 3)⁻¹ + Fintype.card μ * (E.sc.T ^ 3)⁻¹
        = ((Fintype.card ν : ℝ) + Fintype.card μ) * (E.sc.T ^ 3)⁻¹ := by ring
      _ ≤ E.sc.T * (E.sc.T ^ 3)⁻¹ := mul_le_mul_of_nonneg_right w690640 (by positivity)
      _ = (E.sc.T ^ 2)⁻¹ := by field_simp
  have hB : (E.sc.T ^ 2)⁻¹ ≤ E.sc.T / 2 := (inv_le_one_of_one_le₀ (one_le_pow₀ w857782)).trans (by linarith)
  unfold w541013.v970510 v721114
  refine ⟨⟨?_, ?_⟩, w438323 w073579 (hρ.trans (by linarith)) ho⟩
  ·
    have hm1 : ∀ i ∈ (Finset.univ : Finset ν), (s i • E.ℛ.w293067 (a i) (q i) (X i)).v463997 = 0 := by
      intro i _
      have hmem : (E.ℛ.w293067 (a i) (q i) (X i), E.ℛ.w293067 (a i) (q i) (X i)) ∈ w156205 E.ℛ E.g :=
        ⟨m, q i, inferInstance, a i, a i, X i, (hF i).1, (hF i).2.1, (hF i).2.2.2.1, (hF i).2.2.2.1,
          (hF i).2.2.2.2, hX i, rfl⟩
      have h0 : (E.ℛ.w293067 (a i) (q i) (X i)).v463997 = 0 := (E.indep.size _ _ hmem).1.1
      rw [w560912.w064075, h0, mul_zero]
    have w304552 : ∀ j ∈ (Finset.univ : Finset μ), (t j • w851296 E.w.W (Y j)).v463997 = 0 := by
      intro j _
      have h0 : (w851296 E.w.W (Y j)).v463997 = 0 := (E.w.W.w292090 (w437213 (hY j).1)).1
      rw [w560912.w064075, h0, mul_zero]
    rw [w560912.w115079, w586851 _ _ hm1, w586851 _ _ w304552, add_zero]
  ·
    obtain ⟨z', hz', hd⟩ := w073579
    have w749115 : w357961.v296260 (E.w.W.M.Sub Unit) = 1 := by rw [w322504.w948958]; exact E.w.W.mass
    have w407919 := w936444.w152656 w749115 (by positivity) hz'
    refine (w572884 _ z').trans ?_
    linarith

end w920300.w192360

end
