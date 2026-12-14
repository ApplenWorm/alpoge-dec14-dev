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
  unfold w913560.w098372 at h ⊢
  refine h.mono' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [hu] with i hi
  refine measureReal_mono fun ω hω => ?_
  simp only [Set.mem_setOf_eq, w908549, Int.cast_mul, abs_mul] at hω ⊢
  nlinarith [abs_nonneg (u i : ℝ)]
def w381272 [DecidableEq σ] (α γ : σ) (u : v998482) (Z : σ → w453644) : σ → w453644 :=
  update Z α (Z α + u • Z γ)

section w065918
variable [DecidableEq σ] {α β γ : σ}

theorem w377642 (w713276 : α ≠ γ) (u : v998482) (Z : σ → w453644) :
    w381272 α γ u (w381272 α γ (-u) Z) = Z := by
  simp [w381272, w713276.symm]
theorem w588424 (hαβ : α ≠ β) (w223819 : β ≠ γ) (hαγ : α ≠ γ) (u v : v998482)
    (Z : σ → w453644) :
    w381272 α β (-u) (w381272 β γ (-v) (w381272 α β u (w381272 β γ v Z))) = w381272 α γ (u * v) Z := by
  funext δ i ω
  simp only [w381272, update_apply, hαβ, w223819, hαγ, hαβ.symm, w223819.symm, hαγ.symm, if_false]
  split_ifs <;> subst_vars <;> simp <;> ring
variable [Fintype σ]

theorem w425288 {Z : σ → w453644} {s} (h : R.v490046 Z s) (w713276 : α ≠ γ) {u : v998482}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (s γ i) ≤ Real.exp (s α i)) :
    R.v490046 (w381272 α γ u Z) s := by
  refine (w189246 h α (fun i v => u i * v γ) (fun i x y e => by
    simp only [e γ w713276.symm]) ⟨1, w937337 (h.w905906 γ).v746011 u ?_⟩).1
  filter_upwards [hu, R.w508728.eventually_gt_atTop 0] with i hi hj
  rw [one_mul, le_div_iff₀ hj]
  linarith
variable (W : w678855 R) (𝔭 : v921748) (s : σ → ℕ → ℝ) (a : σ × Fin R.n → ℝ≥0)

def w746031 (α γ : σ) (u : v998482) : Prop := ∀ Z : σ → w453644, R.v490046 Z s →
  R.v490046 (w381272 α γ u Z) s ∧ W.ν 𝔭 (W.K (w381272 α γ u Z) a) = W.ν 𝔭 (W.K Z a)

variable {W 𝔭 s a}

theorem w746031.v827096 (hαβ : α ≠ β) (w223819 : β ≠ γ) (hαγ : α ≠ γ) {u v : v998482}
    (hu : w746031 W 𝔭 s a α β u) (hu' : w746031 W 𝔭 s a α β (-u)) (w573381 : w746031 W 𝔭 s a β γ v)
    (hv' : w746031 W 𝔭 s a β γ (-v)) :
    w746031 W 𝔭 s a α γ (u * v) := by
  intro Z w512847
  obtain ⟨h1, e1⟩ := w573381 Z w512847
  obtain ⟨h2, e2⟩ := hu _ h1
  obtain ⟨h3, w694113⟩ := hv' _ h2
  obtain ⟨h4, w033666⟩ := hu' _ h3
  rw [← w588424 hαβ w223819 hαγ u v Z]
  exact ⟨h4, w033666.trans (w694113.trans (e2.trans e1))⟩
theorem w195657 {𝔖} (hs : ∀ δ, s δ ∈ 𝔖) (w713276 : α ≠ γ) (hE : W.v155653 𝔭 𝔖 (s α) (s γ))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * 𝔭.v490912 i * Real.exp (s γ i) ≤ Real.exp (s α i))
    (ha : w004246 (fun j => a (α, j)) fun j => a (γ, j)) :
    w746031 W 𝔭 s a α γ 𝔭.v490912 ∧ w746031 W 𝔭 s a α γ (-𝔭.v490912) := by
  have hc : ∀ {Z : σ → w453644}, R.v490046 Z s → ∀ u : v998482, (u = 𝔭.v490912 ∨ u = -𝔭.v490912) →
      R.v490046 (w381272 α γ u Z) s := fun w512847 u hu' => w425288 w512847 w713276 (by
    filter_upwards [hu] with i hi
    rcases hu' with rfl | rfl <;> simpa [abs_of_nonneg, w688543] using hi)
  have key : ∀ Z, R.v490046 Z s → W.ν 𝔭 (W.K (w381272 α γ 𝔭.v490912 Z) a) = W.ν 𝔭 (W.K Z a) :=
    fun Z w512847 => hE Z s α γ a w713276 w512847 rfl rfl (fun δ _ _ => hs δ) ha
  refine ⟨fun Z w512847 => ⟨hc w512847 _ (.inl rfl), key Z w512847⟩, fun Z w512847 => ⟨hc w512847 _ (.inr rfl), ?_⟩⟩
  have := key _ (hc w512847 _ (.inr rfl))
  rwa [w377642 w713276, eq_comm] at this
theorem w568756 {𝔖 r z} (hl : W.w348885 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = wt R.n (r - k)) (k : ℕ) (hk : k < r) :
    w746031 W 𝔭 s a (e 0) (e (k + 1)) (𝔭.v490912 ^ (k + 1)) ∧
      w746031 W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.v490912 ^ (k + 1)) := by
  have st : ∀ k < r, w746031 W 𝔭 s a (e k) (e (k + 1)) 𝔭.v490912 ∧
      w746031 W 𝔭 s a (e k) (e (k + 1)) (-𝔭.v490912) := fun k hk => by
    refine w195657 hs (he _ _ (by omega) hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz (k + 1) hk]; exact ((hl.2 k hk).1)
    · rw [hz k hk.le, hz (k + 1) hk]; exact ((hl.2 k hk).2)
    · rw [ha k hk.le, ha (k + 1) hk, show r - k = r - (k + 1) + 1 by omega]
      exact w194017 _ _
  induction k with
  | zero => simpa using st 0 hk
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨h3, h4⟩ := st (k + 1) hk
    have d1 := he 0 (k + 1) (by omega) (by omega)
    have d2 := he (k + 1) (k + 2) (by omega) hk
    have d3 := he 0 (k + 2) (by omega) hk
    rw [pow_succ, ← neg_mul]
    exact ⟨h1.v827096 d1 d2 d3 h2 h3 h4, h2.v827096 d1 d2 d3 (by rwa [neg_neg]) h3 h4⟩
end w065918

theorem w174995 {W : w678855 R} {𝔭 : v921748} {𝔖 r z} (hl : W.w348885 𝔭 𝔖 r z) (k : ℕ)
    (hk : k ≤ r) :
    ∀ᶠ i in (R.U : Filter ℕ), (𝔭.v490912 i : ℝ) ^ k * Real.exp (z k i) ≤ Real.exp (z 0 i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    filter_upwards [ih (by omega), (hl.2 k hk).2, R.w508728.eventually_ge_atTop 1]
      with i h1 h2 h3
    have hm : (0 : ℝ) ≤ 𝔭.v490912 i := by exact_mod_cast w688543 𝔭 i
    rw [pow_succ, mul_assoc]
    refine (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hm k)).trans h1
    nlinarith [mul_nonneg (sub_nonneg.2 h3) (mul_nonneg hm (Real.exp_pos (z (k + 1) i)).le)]
end w357961.w075803.w707443
