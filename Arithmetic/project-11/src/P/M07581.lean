module

public import P.M63356
public import P.M64188
import P.M29879

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803

namespace w678855
open w913560 w707443 L2
variable {R : w913560} (W : w678855 R)

private theorem w196662 {σ : Type} [Fintype σ] {Z : σ → w453644} (h : w889322 R Z) {m : ℕ} (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) :
    ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : w420173 W.X _ Γ), Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.w147854 Z h.1 h.2
  obtain ⟨c', h₁, h₂⟩ := c.w079297 fun o : Option (Fin m) => o.elim a b
  rw [← hc]
  exact ⟨_, c', Set.range_subset_iff.2 fun t => ⟨_, (h₁ t).symm⟩, h₂ none, fun l => h₂ (some l)⟩

theorem w220357 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → w453644) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), w889322 R Z ∧ w889322 R Z' ∧ W.v599355 𝔭 (Set.range (W.K Z)) ∧
      W.v599355 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧ (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, w225675 (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => w530770 (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.w350596 w233979 x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', w512847, hZ', hc, hc', rfl, rfl, hb, hN, ho, he⟩ := h m
  obtain ⟨Γ, c, s, ha, hy⟩ := W.w196662 w512847 a b
  obtain ⟨Γ', c', s', ha', hy'⟩ := W.w196662 hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho,
    ⟨Γ, Γ', c, c', s, s', ha, ha', fun l => ⟨hy l, (hy' l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  have := he l
  rwa [W.w648077 w512847, W.w648077 hZ', ← hb] at this

private def w667174 (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2

private theorem w361971 {X Y : w453644} {x y} (h : R.v490046 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (w667174 R.n r)) (W.ζ r X) ≤ R.n * √W.w020316 := by
  have hF := w889322.w845256 h
  have hζ : W.ζ r X = W.K ![X, Y] fun p => top R.n (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.w028864 hF 0 (top R.n r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [top]
  have hκ := W.w664480.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.w526279 hF, mul_pow, Real.sq_sqrt (by unfold w020316; positivity)]
  simp only [w667174, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => w499516 R.n _) hκ).trans ?_
  have : 0 ≤ (R.n : ℝ) ^ 3 * W.κ := by positivity
  rw [Fin.sum_univ_two, w020316]
  linarith

private def w473205 {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def w602434 (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0

private def w022916 (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => w667174 n r (α, p.2)) 0

private def v818318 (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem w911584 {𝔭 : v921748} {𝔖 r z} (hl : W.w348885 𝔭 𝔖 r z) (m : ℕ) : ∀ δ, v818318 z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 r.zero_le).1, (hl.1 r le_rfl).1]
  · exact (hl.1 _ q.2.2.le).1

private theorem w539517 {𝔭 : v921748} {𝔖 r z} (hr : 0 < r) (hl : W.w348885 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    w746031 W 𝔭 (v818318 z r m) (w022916 R.n r m + w602434 R.n r l) (.inl 0) (.inl 1) (𝔭.v490912 ^ r) := by
  have h := w568756 (a := w022916 R.n r m + w602434 R.n r l) hl (W.w911584 hl m) (w473205 r l) ?_ ?_ ?_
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
    w530770 (W.K Z (w602434 R.n r l)) (W.K Z (w602434 R.n r l')) = if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.w152492 h, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Finset.sum_eq_single l (fun l'' _ w713276 => by simp [w602434, w713276]) (by simp)]
  split_ifs with hl <;> simp [w602434, hl]

private theorem w421825 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → w453644} (h : w889322 R Z) :
    W.K Z (w022916 R.n r m) = W.K (Z ∘ .inl) (w667174 R.n r) :=
  W.w273594 Z Function.Embedding.inl _ h.1 h.2 (by rintro ⟨α | q, j⟩ hp <;> simp_all [w022916])

private theorem w902094 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {𝔖} (hc : W.w451201 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.w348885 𝔭 𝔖 r z) {Z Y : w453644} (h : R.v490046 ![Z, Y] ![z 0, z r]) :
    R.v490046 ![Z + (𝔭.v490912 ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (w667174 R.n r)) = W.ν 𝔭 (W.K ![Z + (𝔭.v490912 ^ r) • Y, Y] (w667174 R.n r)) := by
  have w427422 : ∀ m : ℕ, ∃ V : Fin m × Fin r → w453644, R.v490046 (Sum.elim ![Z, Y] V) (v818318 z r m) := fun m => by
    obtain ⟨V, -, -, hV⟩ := w069119 h.1 (w := fun q : Fin m × Fin r => z q.2) fun q => (hl.1 _ q.2.2.le).2
    exact ⟨V, hV (fun α _ x => x α) _ h⟩
  have w542889 : ∀ {m : ℕ} (V : Fin m × Fin r → w453644),
      w381272 (.inl 0) (.inl 1) (𝔭.v490912 ^ r) (Sum.elim ![Z, Y] V) ∘ .inl = ![Z + (𝔭.v490912 ^ r) • Y, Y] := fun V => by
    funext α
    fin_cases α <;> rfl
  constructor
  · obtain ⟨V, hV⟩ := w427422 1
    exact w542889 V ▸ (W.w539517 hr hl 0 _ hV).1.comp Function.Embedding.inl
  refine dist_le_zero.1 (W.w220357 w233979 _ _ 0 √(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
    (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)
  obtain ⟨V, hV⟩ := w427422 (m + 1)
  have hV' := (W.w539517 hr hl 0 _ hV).1
  have hF := w889322.w845256 hV
  have hF' := w889322.w845256 hV'
  refine ⟨_, inferInstance, _, _, w022916 R.n r (m + 1), w022916 R.n r (m + 1), fun l => w602434 R.n r l.succ,
    fun l => w602434 R.n r l.succ, hF, hF', hc _ _ hV (W.w911584 hl _), hc _ _ hV' (W.w911584 hl _),
    W.w421825 hF, by rw [W.w421825 hF', w542889], fun l => W.w800217 hF hF' _ ?_, fun l => ?_, fun l l' w713276 => ?_,
    fun l => ?_⟩
  · rintro (α | q) ⟨j, hj⟩
    · exact absurd rfl hj
    · simp [w381272]
  · refine Real.le_sqrt_of_sq_le ?_
    rw [w593988.w803044, W.w880892 hF, ite_eq_left rfl]
  · exact (W.w880892 hF _ _).trans (ite_eq_right fun e => w713276 (Fin.succ_injective _ e))
  · rw [(W.w539517 hr hl l.succ _ hV).2, dist_self]

theorem w013516 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {𝔖} (hc : W.w451201 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.w348885 𝔭 𝔖 r z)
    {Z Y : w453644} (h : R.v490046 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.v490912 ^ r) • Y))) ≤ 2 * R.n * √W.w020316 := by
  obtain ⟨h', e⟩ := W.w902094 w233979 hc hr hl h
  have d := (W.w623901 𝔭 _ _ w233979).trans (W.w361971 h r)
  have d' := (W.w623901 𝔭 _ _ w233979).trans (W.w361971 h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.v490912 ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (w667174 R.n r)))]

private theorem w721423 {Z Y : w453644} (w512847 : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i)))) :
    R.w172008 Z fun _ : Unit => Y := by
  refine hi.mono (fun _ => w859181 _ _) fun i => ?_
  have := w095889 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete ((w208564 (w512847 i)).prodMk (w208564 (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (w208564 (hY i))] at this

private theorem w112894 {X Y : w453644} {x y} (hX : R.v322820 X x) (hY : R.v322820 Y y)
    (h : R.w172008 Y fun _ : Unit => X) : R.v490046 ![X, Y] ![x, y] := by
  have := (v490046.option hX hY h).comp ⟨![some (), none], by decide⟩
  convert this using 1 <;> funext a <;> fin_cases a <;> rfl

theorem v695098 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {𝔖} (hc : W.w451201 𝔭 𝔖) {r z} (hl : W.w348885 𝔭 𝔖 r z) {Z Y : w453644}
    (w512847 : R.v322820 Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i))))
    (hb : R.w098372 Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.v490912 ^ r) • Y))) ≤ 4 * R.n * √W.w020316 := by
  have small : R.w098372 ((𝔭.v490912 ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine w937337 hb _ ?_
    filter_upwards [w174995 hl r le_rfl, w016296.w171240] with i h w513829
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (w688543 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) w513829.le
  have hZ' : R.v322820 (Z + (𝔭.v490912 ^ r) • Y) (z 0) :=
    (w460051 w512847 (fun _ => hY) (w721423 (w512847.1 ()) hY hi) (fun i y => (𝔭.v490912 ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [W.w177956 w512847, W.w177956 hZ', Nat.cast_zero, w593988.zero_smul', w593988.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [w512847.1 (), hY]
  obtain ⟨T, hT, hind⟩ := w215328 l (hl.1 r le_rfl).2
  have hTi := w413729 (R := R) (hT.1 ()) l hind
  obtain ⟨hT', w632190⟩ := w460051 hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.v490046 ![Z, T + Y] ![z 0, z r] :=
    w112894 w512847 hT' (w632190.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.v490046 ![Z + (𝔭.v490912 ^ r) • Y, T] ![z 0, z r] :=
    w112894 hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.v490912 ^ r) i * x 1)
  have d₁ := W.w013516 w233979 hc hr hl c₁
  have d₂ := W.w013516 w233979 hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.v490912 ^ r) • Y)))
    (W.ν 𝔭 (W.ζ r (Z + (𝔭.v490912 ^ r) • Y + (𝔭.v490912 ^ r) • T)))]
end w678855

end w357961.w075803
