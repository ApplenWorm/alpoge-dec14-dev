module

public import P.M63356

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w707443
open w913560 Function

variable {R : w913560} {σ : Type}

theorem w688543 (𝔭 : v921748) (i : ℕ) : 0 ≤ 𝔭.v490912 i := by
  cases 𝔭 <;> simp [v921748.v490912]

theorem w937337 {Y : w453644} {N N' : ℕ → ℝ} (h : R.w098372 Y N) (u : v998482)
    (hu : ∀ᶠ i in (R.U : Filter ℕ), |(u i : ℝ)| * N i ≤ N' i) : R.w098372 (u • Y) N' := by
  refine w045432.mono' h (Eventually.of_forall fun _ => measureReal_nonneg)
    (hu.mono fun i hi => measureReal_mono fun ω hω => ?_)
  rw [Set.mem_ofPred_eq, w908549, Int.cast_mul, abs_mul] at hω
  exact lt_of_mul_lt_mul_left (hi.trans_lt hω) (abs_nonneg _)

def w381272 [DecidableEq σ] (α γ : σ) (u : v998482) (Z : σ → w453644) : σ → w453644 := update Z α (Z α + u • Z γ)

section w065918
variable [DecidableEq σ] {α β γ : σ}

theorem w377642 (w713276 : α ≠ γ) (u : v998482) (Z : σ → w453644) : w381272 α γ u (w381272 α γ (-u) Z) = Z := by
  simp [w381272, w713276.symm]

theorem w588424 (hαβ : α ≠ β) (w223819 : β ≠ γ) (hαγ : α ≠ γ) (u v : v998482) (Z : σ → w453644) :
    w381272 α β (-u) (w381272 β γ (-v) (w381272 α β u (w381272 β γ v Z))) = w381272 α γ (u * v) Z := by
  funext δ
  by_cases hα : δ = α
  · simp only [hα, w381272, update_self, update_of_ne hαβ, update_of_ne hαβ.symm, update_of_ne w223819.symm,
      update_of_ne hαγ.symm]
    module
  · by_cases hβ : δ = β
    · simp only [hβ, w381272, update_self, update_of_ne hαβ.symm, update_of_ne w223819.symm, update_of_ne hαγ.symm]
      module
    · simp only [w381272, update_of_ne hα, update_of_ne hβ]

variable [Fintype σ]

theorem w425288 {Z : σ → w453644} {s} (h : R.v490046 Z s) (w713276 : α ≠ γ) {u : v998482}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.v490046 (w381272 α γ u Z) s := by
  refine (w189246 h α (fun i x => u i * x γ) (fun i x y hxy => congrArg (u i * ·) (hxy γ w713276.symm)) ⟨1, ?_⟩).1
  refine w937337 (h.w905906 γ).v746011 u ?_
  filter_upwards [hu, w016296.w171240] with i hi w513829
  rw [le_div_iff₀ w513829]
  linarith

variable (W : w678855 R) (𝔭 : v921748) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)

def w746031 (α γ : σ) (u : v998482) : Prop := ∀ Z : σ → w453644, R.v490046 Z s →
  R.v490046 (w381272 α γ u Z) s ∧ W.ν 𝔭 (W.K (w381272 α γ u Z) a) = W.ν 𝔭 (W.K Z a)

variable {W 𝔭 s a}

theorem w746031.v827096 (hαβ : α ≠ β) (w223819 : β ≠ γ) (hαγ : α ≠ γ) {u v : v998482} (hu : w746031 W 𝔭 s a α β u)
    (hu' : w746031 W 𝔭 s a α β (-u)) (w573381 : w746031 W 𝔭 s a β γ v) (hv' : w746031 W 𝔭 s a β γ (-v)) :
    w746031 W 𝔭 s a α γ (u * v) := fun Z h => by
  obtain ⟨c₁, e₁⟩ := w573381 Z h
  obtain ⟨c₂, e₂⟩ := hu _ c₁
  obtain ⟨c₃, e₃⟩ := hv' _ c₂
  obtain ⟨c₄, e₄⟩ := hu' _ c₃
  rw [← w588424 hαβ w223819 hαγ]
  exact ⟨c₄, e₄.trans (e₃.trans (e₂.trans e₁))⟩

theorem w195657 {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (w713276 : α ≠ γ) (hE : W.v155653 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.v490912 i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : w004246 (fun j => a (α, j)) fun j => a (γ, j)) :
    w746031 W 𝔭 s a α γ 𝔭.v490912 ∧ w746031 W 𝔭 s a α γ (-𝔭.v490912) := by
  have habs : ∀ i, |(𝔭.v490912 i : ℝ)| = 𝔭.v490912 i := fun i => abs_of_nonneg (by exact_mod_cast w688543 𝔭 i)
  have step : ∀ Z, R.v490046 Z s → W.ν 𝔭 (W.K (w381272 α γ 𝔭.v490912 Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z h => hE Z s α γ a w713276 h rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z h => ⟨w425288 h w713276 (by simpa only [habs] using hu), step Z h⟩, fun Z h => ?_⟩
  have h' : R.v490046 (w381272 α γ (-𝔭.v490912) Z) s :=
    w425288 h w713276 (by simpa only [Pi.neg_apply, Int.cast_neg, abs_neg, habs] using hu)
  exact ⟨h', by rw [← step _ h', w377642 w713276]⟩

theorem w568756 {𝔖 r z} (hl : W.w348885 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    w746031 W 𝔭 s a (e 0) (e (k + 1)) (𝔭.v490912 ^ (k + 1)) ∧ w746031 W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.v490912 ^ (k + 1)) := by
  have step : ∀ k < r, w746031 W 𝔭 s a (e k) (e (k + 1)) 𝔭.v490912 ∧ w746031 W 𝔭 s a (e k) (e (k + 1)) (-𝔭.v490912) := by
    intro k hk
    refine w195657 hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact w194017 _ _
  induction k with
  | zero => simpa only [zero_add, pow_one] using step 0 hk
  | succ k ih =>
    obtain ⟨p, p'⟩ := ih (by omega)
    obtain ⟨q, q'⟩ := step (k + 1) hk
    have h₁ := he 0 (k + 1) (by omega) (by omega)
    have h₂ := he (k + 1) (k + 1 + 1) (by omega) (by omega)
    have h₃ := he 0 (k + 1 + 1) (by omega) (by omega)
    rw [pow_succ _ (k + 1), ← neg_mul]
    exact ⟨p.v827096 h₁ h₂ h₃ p' q q', p'.v827096 h₁ h₂ h₃ (by rwa [neg_neg]) q q'⟩
end w065918

theorem w174995 {W : w678855 R} {𝔭 : v921748} {𝔖 r z} (hl : W.w348885 𝔭 𝔖 r z) (k : ℕ) (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.v490912 i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, w508728.eventually_ge_atTop 1] with i h₁ h₂ w513829
    have h0 : (0 : ℝ) ≤ 𝔭.v490912 i := by exact_mod_cast w688543 𝔭 i
    have h₃ : 𝔭.v490912 i * Real.exp (z (k + 1) i) ≤ Real.exp (z k i) := by
      refine le_trans ?_ h₂
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) w513829
    rw [pow_succ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans h₁

end w357961.w075803.w707443
