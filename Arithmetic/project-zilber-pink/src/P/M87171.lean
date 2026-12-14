module
public import P.M53224
import P.M25638

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

open w678855

namespace w370565
variable {R : w913560} {a b c : ℕ → ℕ} (W : w370565 R a b c)
theorem w995138 (hn : 0 < R.n) {𝔭 : v921748} (h : 𝔭.v364617 R) (hd : 0 < 𝔭.depth R) {σ : Type} [Fintype σ] [DecidableEq σ]
    {Z : σ → w453644} {z} (w512847 : R.v490046 Z z) {α γ : σ} (w713276 : α ≠ γ)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z α i = z γ i + 2 * Real.log (R.J i) ∧
      Real.log (𝔭.u i) + Real.log (R.J i) ≤ z γ i)
    (h2 : R.w300071 fun i => z α i + Real.log (𝔭.u i)) (w : σ × Fin R.n → ℝ≥0)
    (hw : w004246 (fun j => w (α, j)) fun j => w (γ, j)) :
    W.ν 𝔭 (W.K (Function.update Z α (𝔭.v489398 (Z α) (Z γ))) w) = W.ν 𝔭 (W.K Z w) := by
  have hP := w708254.w866733 w512847 w713276 h.1 hd h1 h2
  cases 𝔭 with
  | fin u => exact w708254.w873454 W hn h w512847 w713276 hP hw
  | inf u => exact w708254.w313002 W hn h w512847 w713276 hP hw

private theorem w152215 {u : ℕ → ℕ} {w y : ℕ → ℝ} (hw : R.w300071 w) (hy : R.w300071 y)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 2 ≤ u i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), y i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    R.w300071 (fun i => y i + 2 * Real.log (R.J i)) ∧
      R.w300071 (fun i => y i + 2 * Real.log (R.J i) + Real.log (u i)) ∧
      (∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (y i + 2 * Real.log (R.J i)) ≤ Real.exp (w i)) ∧
      ∀ᶠ i in (R.U : Filter ℕ), R.J i * u i * Real.exp (y i) ≤ Real.exp (w i) := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 < R.J i ∧ 0 ≤ Real.log (R.J i) ∧ 0 < (u i : ℝ) ∧
      0 ≤ Real.log (u i) ∧ y i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i := by
    filter_upwards [w913560.w508728.eventually_ge_atTop 1, hu, h2] with i hJi hui h2i
    have hu1 : (1 : ℝ) ≤ u i := by exact_mod_cast le_trans (by norm_num) hui
    exact ⟨by linarith, Real.log_nonneg hJi, by linarith, Real.log_nonneg hu1, h2i⟩
  refine ⟨w708254.w042204 hw hy ?_, w708254.w042204 hw hy ?_, ?_, ?_⟩
  · filter_upwards [hb] with i ⟨_, hl, _, hl', h⟩
    constructor <;> linarith
  · filter_upwards [hb] with i ⟨_, hl, _, hl', h⟩
    constructor <;> linarith
  · filter_upwards [hb] with i ⟨w632629, hl, _, hl', h⟩
    rw [← Real.exp_log w632629, ← Real.exp_add, Real.exp_log w632629]
    exact Real.exp_le_exp.mpr (by linarith)
  · filter_upwards [hb] with i ⟨w632629, hl, hu0, hl', h⟩
    have e : R.J i * u i * Real.exp (y i) = Real.exp (Real.log (R.J i) + Real.log (u i) + y i) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log w632629, Real.exp_log hu0]
    exact e ▸ Real.exp_le_exp.mpr (by linarith)

private theorem w438971 : R.v860484 (1 : v998482) := ⟨0, Eventually.of_forall fun i => by simp⟩

private theorem w590207 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (v921748.fin u).v364617 R)
    (hd : 0 < (v921748.fin u).depth R) {ι : Type} [Fintype ι] [DecidableEq ι] {V : ι → w453644}
    {v : ι → ℕ → ℝ} (hV : R.v490046 V v) {α γ ξ : ι} (hαγ : α ≠ γ) (w638599 : α ≠ ξ) (w633209 : ξ ≠ γ)
    (hξ : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i))
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ v γ i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), v γ i + Real.log (u i) + 5 * Real.log (R.J i) ≤ v α i)
    (y : ι × Fin R.n → ℝ≥0) (hI : w004246 (fun j => y (α, j)) fun j => y (γ, j))
    (hy : ∀ j, y (ξ, j) = y (α, j)) :
    W.ν (.fin u) (W.K (Function.update V α (V α + w220534 u • V γ)) y) = W.ν (.fin u) (W.K V y) := by
  obtain ⟨-, -, w757178, w592277⟩ := w152215 (u := u) (hV.2.1 α) (hV.2.1 γ) h.1 h2
  have w957550 : R.w300071 fun i => v ξ i + Real.log (u i) :=
    w708254.w042204 (hV.2.1 α) (hV.2.1 γ) (by
      filter_upwards [hξ, h2, w913560.w508728.eventually_ge_atTop 1, h.1] with i w833242 h2i hJi hui
      have := Real.log_nonneg hJi
      have := Real.log_nonneg (show (1 : ℝ) ≤ u i by exact_mod_cast le_trans (by norm_num) hui)
      constructor <;> linarith)
  have w286148 : ∀ᶠ i in (R.U : Filter ℕ), v ξ i = v γ i + 2 * Real.log (R.J i) ∧
      Real.log ((v921748.fin u).u i) + Real.log (R.J i) ≤ v γ i := hξ.and h1
  have w332501 : w004246 (fun j => y (ξ, j)) fun j => y (γ, j) := by simpa only [hy] using hI
  have w378092 : ∀ l, w499190 (fun j => y (α, j)) l ≤ w499190 (fun j => y (ξ, j)) l := fun l => by
    simp only [hy, le_refl]
  have w713276 : ∀ᶠ i in (R.U : Filter ℕ), (1 : v998482) i ≠ 0 := Eventually.of_forall fun i => one_ne_zero
  set V₂ := Function.update V α (V α + w220534 u • V γ) with w681230
  set V₁ := Function.update V α (V α + (-1 : v998482) • V ξ) with w142010
  have hV₂ : R.v490046 V₂ v :=
    w708254.w425288 hV hαγ (by filter_upwards [w592277] with i hi; simpa [w220534] using hi)
  have hV₁ : R.v490046 V₁ v :=
    w708254.w425288 hV w638599 (by filter_upwards [w757178, hξ] with i hi w833242; simpa [w833242] using hi)
  have w527122 : V₂ ξ = V ξ := Function.update_of_ne w638599.symm _ _
  have w165101 : V₂ γ = V γ := Function.update_of_ne hαγ.symm _ _
  have w920421 : V₁ ξ = V ξ := Function.update_of_ne w638599.symm _ _
  have w123557 : V₁ γ = V γ := Function.update_of_ne hαγ.symm _ _
  have w926895 := w995138 W hn h hd hV₂ w633209 w286148 w957550 y w332501
  have w209888 := w995138 W hn h hd hV₁ w633209 w286148 w957550 y w332501
  set V₃ := Function.update V₁ ξ ((v921748.fin u).v489398 (V₁ ξ) (V₁ γ)) with w407382
  have w176862 : w889322 R V₃ := by
    have hs : R.v322820 (V₁ ξ + w220534 u • V₁ γ) fun i => v γ i + Real.log (u i) :=
      w913560.w206550.w187910 (w708254.w866733 hV₁ w633209 h.1 hd w286148 w957550) ()
    have := w889322.w381272 (w889322.w845256 hV₁) w633209 w438971 w713276 ⟨_, by rw [one_smul]; exact hs⟩
    rwa [one_smul] at this
  have hsum : (V α + (-1 : v998482) • V ξ) + (V ξ + w220534 u • V γ) = V α + w220534 u • V γ := by
    funext i ω
    change (V α i ω + (-1 : ℤ) * V ξ i ω) + (V ξ i ω + (u i : ℤ) * V γ i ω) =
      V α i ω + (u i : ℤ) * V γ i ω
    ring
  have w071670 : V₃ α + V₃ ξ = V₂ α := by
    rw [w407382, Function.update_self, Function.update_of_ne w638599, w920421, w123557, w142010, Function.update_self,
      w681230, Function.update_self]
    exact hsum
  have E2 := W.tow678855.w941383 V₃ α ξ 1 1 y w638599 w176862.1 w176862.2 w438971 w438971 w713276
    ⟨v α, by rw [one_smul, one_smul, w071670]; exact hV₂.w905906 α⟩ w378092
  have key : Function.update V₃ α ((1 : v998482) • V₃ α + (1 : v998482) • V₃ ξ) =
      Function.update V₂ ξ ((v921748.fin u).v489398 (V₂ ξ) (V₂ γ)) := by
    rw [one_smul, one_smul, w071670, w527122, w165101]
    funext β
    by_cases hβα : β = α
    · subst hβα; simp [Function.update_of_ne w638599]
    · by_cases w645553 : β = ξ
      · subst w645553; simp [V₃, w920421, w123557, Function.update_of_ne w638599.symm]
      · simp [V₃, V₁, V₂, Function.update_of_ne w645553, Function.update_of_ne hβα]
  have w608183 : W.K V₁ y = W.K V y := by
    have := W.tow678855.w941383 V α ξ 1 (-1) y w638599 (w889322.w845256 hV).1 (w889322.w845256 hV).2
      w438971 ⟨0, Eventually.of_forall fun i => by simp⟩ w713276
      ⟨v α, by have := hV₁.w905906 α; rwa [w142010, Function.update_self, ← one_smul v998482 (V α)] at this⟩ w378092
    rwa [one_smul] at this
  rw [← w926895, ← key, E2, w209888, w608183]

theorem w688395 (hn : 0 < R.n) {u : ℕ → ℕ} (h : (v921748.fin u).v364617 R) (hd : 0 < (v921748.fin u).depth R) {w w' : ℕ → ℝ}
    (hw : R.w300071 w) (hw' : R.w300071 w')
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) + Real.log (R.J i) ≤ w' i)
    (h2 : ∀ᶠ i in (R.U : Filter ℕ), w' i + Real.log (u i) + 5 * Real.log (R.J i) ≤ w i) :
    W.tow678855.v155653 (.fin u) Set.univ w w' := by
  obtain ⟨hx, -, -, w592277⟩ := w152215 (u := u) hw hw' h.1 h2
  intro σ _ _ Z z α γ y w713276 w512847 w242464 w818650 _ hI
  subst w242464 w818650
  change W.ν (.fin u) (W.K (Function.update Z α (Z α + w220534 u • Z γ)) y) = W.ν (.fin u) (W.K Z y)
  refine dist_le_zero.mp (w678855.w220357 W.tow678855 h _ _ 0
    (Real.sqrt (∑ j : Fin R.n, ∑ j' : Fin R.n,
      (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_)
  obtain ⟨X, -, -, w855606⟩ := w913560.w069119 (τ := Fin m) w512847.1
    (w := fun _ i => z γ i + 2 * Real.log (R.J i)) fun _ => hx
  have hV := w855606 (fun β _ v => v β) z w512847
  have hαγ : (Sum.inl α : σ ⊕ Fin m) ≠ Sum.inl γ := fun e => w713276 (Sum.inl_injective e)
  set V' := Function.update (Sum.elim Z X) (Sum.inl α)
    (Sum.elim Z X (Sum.inl α) + w220534 u • Sum.elim Z X (Sum.inl γ)) with w838645
  have hV' : R.v490046 V' _ :=
    w708254.w425288 hV hαγ (by filter_upwards [w592277] with i hi; simpa [w220534] using hi)
  have hF := w889322.w845256 hV
  have hF' := w889322.w845256 hV'
  set A : (σ ⊕ Fin m) × Fin R.n → ℝ≥0 := fun p => Sum.elim (fun β => y (β, p.2)) (fun _ => 0) p.1
  set B : Fin m → (σ ⊕ Fin m) × Fin R.n → ℝ≥0 :=
    fun l p => if p.1 = Sum.inr l then y (α, p.2) else 0 with w332491
  have hA : ∀ {Y : σ ⊕ Fin m → w453644}, w889322 R Y → W.K Y A = W.K (Y ∘ Sum.inl) y := fun hY => by
    rw [W.tow678855.w273594 _ Function.Embedding.inl A hY.1 hY.2 (by
      rintro ⟨β | l, j⟩ hβ
      · exact absurd ⟨β, rfl⟩ hβ
      · rfl)]
    rfl
  have w547492 : V' ∘ Sum.inl = Function.update Z α (Z α + w220534 u • Z γ) := by
    funext β
    rw [w838645, Function.comp_apply]
    by_cases hβ : β = α
    · subst hβ
      rw [Function.update_self, Function.update_self]
      rfl
    · rw [Function.update_of_ne fun e => hβ (Sum.inl_injective e), Function.update_of_ne hβ]
      rfl
  have hip : ∀ l l', w530770 (W.K V' (B l)) (W.K V' (B l')) = if l = l' then
      ∑ j : Fin R.n, ∑ j' : Fin R.n, (y (α, j) : ℝ) * y (α, j') * ((min (j : ℕ) j' + 1) * W.κ)
      else 0 := fun l l' => by
    rw [w678855.w152492 W.tow678855 hF']
    split_ifs with hl
    · subst hl
      rw [Finset.sum_eq_single (Sum.inr l) (fun δ _ hδ => by simp [B, hδ]) (by simp)]
      simp [B]
    · refine Finset.sum_eq_zero fun δ _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun j' _ => ?_
      by_cases hδ : δ = Sum.inr l
      · subst hδ; simp [B, hl]
      · simp [B, hδ]
  refine ⟨σ ⊕ Fin m, inferInstance, V', Sum.elim Z X, A, A, B, B, hF', hF,
    w798046 W hn h hd V' _ hV' fun _ => Set.mem_univ _,
    w798046 W hn h hd _ _ hV fun _ => Set.mem_univ _,
    by rw [hA hF', w547492], by rw [hA hF]; rfl, fun l => ?_, fun l => ?_, fun l l' hll' => ?_, fun l => ?_⟩
  ·
    refine w678855.w800217 W.tow678855 hF' hF (B l) ?_
    rintro β ⟨j, hj⟩
    have hβ : β = Sum.inr l := by
      by_contra hβ
      simp [B, hβ] at hj
    rw [hβ, w838645, Function.update_of_ne Sum.inr_ne_inl]
  · have hsq := hip l l
    rw [ite_eq_left rfl, ← w593988.w803044] at hsq
    rw [← hsq, Real.sqrt_sq dist_nonneg]
  · change w530770 _ _ = 0
    rw [hip, ite_eq_right hll']
  · rw [w838645, w590207 W hn h hd hV hαγ Sum.inl_ne_inr Sum.inr_ne_inl (ξ := Sum.inr l)
      (Eventually.of_forall fun i => rfl) h1 h2 _ (by simpa [A, B] using hI) (fun j => by simp [A, B]),
      dist_self]
end w370565

end w357961.w075803
