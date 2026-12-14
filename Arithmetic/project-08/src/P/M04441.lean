module

public import P.M07581
public import P.M29879

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w152555
open w913560 w678855 w707443 L2

variable {R : w913560} {W : w678855 R} {w : ℕ → Fin R.n → ℝ≥0}

theorem w568756 (hw : ∀ i, w004246 (w (i + 1)) (w i)) {σ : Type} [Fintype σ] [DecidableEq σ] {𝔭 : v921748}
    {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z} (hl : W.w348885 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    w746031 W 𝔭 s a (e 0) (e (k + 1)) (𝔭.v490912 ^ (k + 1)) ∧ w746031 W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.v490912 ^ (k + 1)) := by
  have step : ∀ k < r, w746031 W 𝔭 s a (e k) (e (k + 1)) 𝔭.v490912 ∧ w746031 W 𝔭 s a (e k) (e (k + 1)) (-𝔭.v490912) := by
    intro k hk
    refine w195657 hs (he _ _ k.lt_succ_self hk) ?_ ?_ ?_
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).1
    · rw [hz k hk.le, hz _ hk]
      exact (hl.2 k hk).2
    · rw [ha k hk.le, ha _ hk, show r - k = r - (k + 1) + 1 by omega]
      exact hw _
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

def w667174 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := w (![r, 0] p.1) p.2

private def w473205 {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def w602434 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0

private def w022916 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => w667174 w r (α, p.2)) 0

private def v818318 (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem w911584 {𝔭 : v921748} {𝔖 r z} (hl : W.w348885 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, v818318 z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem w539517 (hw : ∀ i, w004246 (w (i + 1)) (w i)) {𝔭 : v921748} {𝔖 r z} (hr : 0 < r)
    (hl : W.w348885 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    w746031 W 𝔭 (v818318 z r m) (w022916 w r m + w602434 w r l) (.inl 0) (.inl 1) (𝔭.v490912 ^ r) := by
  have h := w568756 hw (a := w022916 w r m + w602434 w r l) hl (w911584 hl m) (w473205 r l) ?_ ?_ ?_
    (r - 1) (by omega)
  · rw [Nat.sub_add_cancel hr] at h
    simpa only [w473205, ite_true, hr.ne', ite_false, lt_irrefl, dite_false] using h.1
  · intro k k' hk hk'
    unfold w473205
    split_ifs <;> first | omega | simp [hk.ne]
  · intro k hk
    unfold w473205
    split_ifs with h₀ h₁
    · rw [h₀]
      rfl
    · rfl
    · rw [show k = r by omega]
      rfl
  · intro k hk
    funext j
    unfold w473205
    split_ifs with h₀ h₁
    · simp [w022916, w602434, w667174, h₀]
    · simp [w022916, w602434]
    · simp [w022916, w602434, w667174, show k = r by omega]

private theorem w880892 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → w453644} (h : w889322 R Z) (l l' : Fin m) :
    w530770 (W.K Z (w602434 w r l)) (W.K Z (w602434 w r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.w152492 h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ w713276 => by simp [w602434, w713276]) (by simp)]
  split_ifs with hl <;> simp [w602434, hl]

private theorem w421825 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → w453644} (h : w889322 R Z) :
    W.K Z (w022916 w r m) = W.K (Z ∘ .inl) (w667174 w r) :=
  W.w273594 Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [w022916])

theorem w902094 (hw : ∀ i, w004246 (w (i + 1)) (w i)) {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {𝔖} (hc : W.w451201 𝔭 𝔖) {r z}
    (hr : 0 < r) (hl : W.w348885 𝔭 𝔖 r z) {Z Y : w453644} (h : R.v490046 ![Z, Y] ![z 0, z r]) :
    R.v490046 ![Z + (𝔭.v490912 ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (w667174 w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.v490912 ^ r) • Y, Y] (w667174 w r)) := by
  have w427422 : ∀ m : ℕ, ∃ V : Fin m × Fin r → w453644, R.v490046 (Sum.elim ![Z, Y] V) (v818318 z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := w069119 h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have w542889 : ∀ {m : ℕ} (V : Fin m × Fin r → w453644),
      w381272 (.inl 0) (.inl 1) (𝔭.v490912 ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.v490912 ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := w427422 1
    exact w542889 V ▸ (w539517 hw hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.w220357 w233979 _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := w427422 (m + 1)
  have hV' := (w539517 hw hr hl 0 _ hV).1
  have hF := w889322.w845256 hV
  have hF' := w889322.w845256 hV'
  refine ⟨_, inferInstance, _, _, w022916 w r (m + 1), w022916 w r (m + 1), fun l => w602434 w r l.succ,
    fun l => w602434 w r l.succ, hF, hF', hc _ _ hV (w911584 hl _), hc _ _ hV' (w911584 hl _),
    w421825 hF, by rw [w421825 hF', w542889], fun l => W.w800217 hF hF' _ ?_, fun l => ?_, fun l l' w713276 => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [w381272]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [w593988.w803044, w880892 hF, ite_eq_left rfl]
  · exact (w880892 hF _ _).trans (ite_eq_right fun e => w713276 (Fin.succ_injective _ e))
  · rw [(w539517 hw hr hl l.succ _ hV).2, dist_self]

theorem w721423 {Z Y : w453644} (w512847 : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i)))) :
    R.w172008 Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => w859181 _ _) fun i => ?_
  have := w095889 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((w208564 (w512847 i)).prodMk (w208564 (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (w208564 (hY i))] at this

theorem w112894 {X Y : w453644} {x y} (hX : R.v322820 X x) (hY : R.v322820 Y y)
    (h : R.w172008 Y fun _ : Unit => X) : R.v490046 ![X, Y] ![x, y] := by
  have := (v490046.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

end w357961.w075803.w152555
