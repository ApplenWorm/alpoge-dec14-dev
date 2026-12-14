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

private theorem w196662 {σ : Type} [Fintype σ] {Z : σ → w453644} (h : w889322 R Z) {m : ℕ}
    (a : σ × Fin R.n → ℝ≥0)
    (b : Fin m → σ × Fin R.n → ℝ≥0) :
    ∃ (Γ : Option (Fin m) → Option (Fin m) → ℝ) (c : w420173 W.X _ Γ),
      Set.range c.comb ⊆ Set.range (W.K Z) ∧
      c.comb (Pi.single none 1) = W.K Z a ∧ ∀ l, c.comb (Pi.single (some l) 1) = W.K Z (b l) := by
  classical
  obtain ⟨c, hc⟩ := W.w147854 Z h.1 h.2
  obtain ⟨c', hc', hs⟩ := c.w079297 fun o : Option (Fin m) => o.elim a b
  refine ⟨_, c', ?_, (hs none).trans (congrFun hc a),
    fun l => (hs (some l)).trans (congrFun hc (b l))⟩
  rintro _ ⟨w, rfl⟩
  exact ⟨_, (congrFun hc _).symm.trans (hc' w).symm⟩
theorem w220357 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) (x x' : W.X) (e N : ℝ)
    (h : ∀ m : ℕ, ∃ (σ : Type) (_ : Fintype σ) (Z Z' : σ → w453644) (a a' : σ × Fin R.n → ℝ≥0)
      (b b' : Fin m → σ × Fin R.n → ℝ≥0), w889322 R Z ∧ w889322 R Z' ∧ W.v599355 𝔭 (Set.range (W.K Z)) ∧
      W.v599355 𝔭 (Set.range (W.K Z')) ∧ W.K Z a = x ∧ W.K Z' a' = x' ∧
      (∀ l, W.K Z (b l) = W.K Z' (b' l)) ∧
      (∀ l, w225675 (W.K Z (b l)) ≤ N) ∧ Pairwise (fun l l' => w530770 (W.K Z (b l)) (W.K Z (b l')) = 0) ∧
      ∀ l, dist (W.ν 𝔭 (W.K Z (a + b l))) (W.ν 𝔭 (W.K Z' (a' + b' l))) ≤ e) :
    dist (W.ν 𝔭 x) (W.ν 𝔭 x') ≤ e := by
  refine W.w350596 w233979 x x' e N fun m => ?_
  obtain ⟨σ, _, Z, Z', a, a', b, b', w512847, hZ', hc, hc', rfl, rfl, hb, hN, ho, hd⟩ := h m
  obtain ⟨Γ, c, w234599, hca, hcb⟩ := W.w196662 w512847 a b
  obtain ⟨Γ', c', w338353, w466561, w787745⟩ := W.w196662 hZ' a' b'
  refine ⟨fun l => W.K Z (b l), _, _, hc, hc', hN, ho, ⟨Γ, Γ', c, c', w234599, w338353, hca, w466561,
    fun l => ⟨hcb l, (w787745 l).trans (hb l).symm⟩⟩, fun l => ?_⟩
  simpa only [W.w648077 w512847, W.w648077 hZ', hb l] using hd l
private def w667174 (n r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 := wt n (![r, 0] p.1) p.2

private theorem w361971 {X Y : w453644} {x y} (h : R.v490046 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (w667174 R.n r)) (W.ζ r X) ≤ R.n * √W.w020316 := by
  have hF := w889322.w845256 h
  have := W.w664480
  have t₀ := mul_le_mul_of_nonneg_right (w499516 R.n r) W.w664480.le
  have t₁ := mul_le_mul_of_nonneg_right (w499516 R.n 0) W.w664480.le
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [show W.ζ r X = _ from (W.w028864 hF 0 (top R.n r)).symm, W.w526279 hF, Fin.sum_univ_two,
    mul_pow, Real.sq_sqrt (by unfold w020316; positivity), w020316]
  simp [w667174, top, Finset.sum_mul, mul_assoc] at t₀ t₁ ⊢
  nlinarith [mul_nonneg (pow_nonneg (Nat.cast_nonneg R.n : (0 : ℝ) ≤ R.n) 3) W.w664480.le]
private def w473205 {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def w602434 (n r : ℕ) {m : ℕ} (l : Fin m) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then wt n (r - q.2) p.2 else 0

private def w022916 (n r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim (fun α => w667174 n r (α, p.2)) 0

private def v818318 (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem w911584 {𝔭 : v921748} {𝔖 r z} (hl : W.w348885 𝔭 𝔖 r z) (m : ℕ) :
    ∀ δ, v818318 z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 (Nat.zero_le r)).1, (hl.1 r le_rfl).1]
  · exact (hl.1 q.2 q.2.2.le).1
private theorem w539517 {𝔭 : v921748} {𝔖 r z} (hr : 0 < r) (hl : W.w348885 𝔭 𝔖 r z) {m : ℕ}
    (l : Fin m) :
    w746031 W 𝔭 (v818318 z r m) (w022916 R.n r m + w602434 R.n r l) (.inl 0) (.inl 1) (𝔭.v490912 ^ r) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have key := w707443.w568756 (a := w022916 R.n (k + 1) m + w602434 R.n (k + 1) l) hl
    (W.w911584 hl m) (w473205 (k + 1) l) (fun _ _ _ _ e => by
      simp only [w473205] at e; split_ifs at e <;> (try simp_all [Fin.ext_iff]) <;> omega)
    (fun k' _ => by unfold w473205; split_ifs <;> simp_all [v818318] <;> congr 1 <;> omega)
    (fun k' _ => by
      funext j; unfold w473205; split_ifs <;> simp_all [w022916, w602434, w667174] <;> congr 1 <;> omega)
    k k.lt_succ_self
  simpa [w473205] using key.1
private theorem w880892 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → w453644} (h : w889322 R Z) (l l' : Fin m) :
    w530770 (W.K Z (w602434 R.n r l)) (W.K Z (w602434 R.n r l')) =
      if l = l' then ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.w152492 h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [w602434, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, NNReal.coe_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single l (fun x _ hx => by simp [hx]) (by simp)]
  by_cases hll : l = l'
  · subst hll
    simp
  · simp [hll]
private theorem w421825 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → w453644} (h : w889322 R Z) :
    W.K Z (w022916 R.n r m) = W.K (Z ∘ .inl) (w667174 R.n r) := by
  refine (W.w273594 Z Function.Embedding.inl _ h.1 h.2 ?_).trans rfl
  rintro ⟨α | q, j⟩ hp
  · exact absurd ⟨α, rfl⟩ hp
  · rfl
private theorem w902094 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {𝔖} (hc : W.w451201 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.w348885 𝔭 𝔖 r z) {Z Y : w453644} (h : R.v490046 ![Z, Y] ![z 0, z r]) :
    R.v490046 ![Z + (𝔭.v490912 ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (w667174 R.n r)) = W.ν 𝔭 (W.K ![Z + (𝔭.v490912 ^ r) • Y, Y] (w667174 R.n r)) := by
  have w800729 {m} (V : Fin m × Fin r → w453644) :
      w707443.w381272 (.inl 0) (.inl 1) (𝔭.v490912 ^ r) (Sum.elim ![Z, Y] V) =
        Sum.elim ![Z + (𝔭.v490912 ^ r) • Y, Y] V := by
    ext (α | q) : 1
    · fin_cases α <;> simp [w707443.w381272]
    · simp [w707443.w381272]
  have build m : ∃ V : Fin (m + 1) × Fin r → w453644, R.v490046 (Sum.elim ![Z, Y] V) (v818318 z r _) ∧
      R.v490046 (Sum.elim ![Z + (𝔭.v490912 ^ r) • Y, Y] V) (v818318 z r (m + 1)) := by
    obtain ⟨V, -, -, hV⟩ := w069119 h.1 (w := fun q : Fin (m + 1) × Fin r => z q.2)
      fun q => (hl.1 q.2 q.2.2.le).2
    have hV := hV (fun γ _ x => x γ) ![z 0, z r] h
    exact ⟨V, hV, w800729 V ▸ (W.w539517 hr hl (Fin.last m) _ hV).1⟩
  refine ⟨(build 0).choose_spec.2.comp Function.Embedding.inl, dist_le_zero.1 (W.w220357 w233979 _ _ 0
    √(∑ k : Fin r, ∑ j, ∑ j', (wt R.n (r - k) j : ℝ) * wt R.n (r - k) j' *
      ((min (j : ℕ) j' + 1) * W.κ)) fun m => ?_)⟩
  obtain ⟨V, hV, hV'⟩ := build m
  have hF := w889322.w845256 hV
  have hF' := w889322.w845256 hV'
  refine ⟨_, inferInstance, _, _, _, _, fun l => w602434 R.n r l.castSucc, _, hF, hF',
    hc _ _ hV (W.w911584 hl _), hc _ _ hV' (W.w911584 hl _), W.w421825 hF, W.w421825 hF',
    fun l => W.w800217 hF hF' _ fun α ⟨_, hj⟩ => by cases α; exacts [(hj rfl).elim, rfl],
    fun l => Real.le_sqrt_of_sq_le ((w593988.w803044 _).trans ((W.w880892 hF _ _).trans
      (if_pos rfl))).le,
    fun l l' hll => (W.w880892 hF _ _).trans (if_neg ((Fin.castSucc_injective _).ne hll)),
    fun l => ?_⟩
  rw [← w800729 V, (W.w539517 hr hl l.castSucc _ hV).2, dist_self]
theorem w013516 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {𝔖} (hc : W.w451201 𝔭 𝔖) {r z} (hr : 0 < r)
    (hl : W.w348885 𝔭 𝔖 r z) {Z Y : w453644} (h : R.v490046 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.v490912 ^ r) • Y))) ≤ 2 * R.n * √W.w020316 := by
  obtain ⟨h', he⟩ := W.w902094 w233979 hc hr hl h
  have := add_le_add ((W.w623901 𝔭 _ _ w233979).trans ((dist_comm _ _).trans_le (W.w361971 h r)))
    ((W.w623901 𝔭 _ _ w233979).trans (W.w361971 h' r))
  rw [← he] at this
  exact (dist_triangle _ _ _).trans (this.trans_eq (by ring))
private theorem w721423 {Z Y : w453644} (w512847 : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i =>
      w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i)))) :
    R.w172008 Z fun _ : Unit => Y := by
  refine w045432.mono hi (fun _ => w859181 _ _) fun i => ?_
  have := w095889 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i)))
    (Prod.map id fun y (_ : Unit) => y)
  rwa [Measure.map_map Measurable.of_discrete
      ((w208564 (w512847 i)).prodMk (w208564 (hY i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (w208564 (hY i))] at this
private theorem w112894 {X Y : w453644} {x y} (hX : R.v322820 X x) (hY : R.v322820 Y y)
    (h : R.w172008 Y fun _ : Unit => X) : R.v490046 ![X, Y] ![x, y] := by
  have c := v490046.option (V := fun _ : Unit => X) hX hY h
  let e : Fin 2 ↪ Option Unit :=
    ⟨![some (), none], fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all⟩
  convert c.comp e using 1 <;> funext α <;> fin_cases α <;> rfl
theorem v695098 {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {𝔖} (hc : W.w451201 𝔭 𝔖) {r z} (hl : W.w348885 𝔭 𝔖 r z)
    {Z Y : w453644} (w512847 : R.v322820 Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i => w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i))))
    (hb : R.w098372 Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.ζ r Z)) (W.ν 𝔭 (W.ζ r (Z + (𝔭.v490912 ^ r) • Y))) ≤ 4 * R.n * √W.w020316 := by
  have w672429 i : Loc (Z i) := w512847.1 () i
  have w670618 : ∀ᶠ i in (R.U : Filter ℕ),
      |((𝔭.v490912 ^ r) i : ℝ)| * (Real.exp (z r i) / R.J i) ≤ 1 * Real.exp (z 0 i) / R.J i := by
    filter_upwards [w707443.w174995 hl r le_rfl, w508728.eventually_ge_atTop 0]
      with i h₁ w513829
    rw [Pi.pow_apply, Int.cast_pow, abs_pow,
      abs_of_nonneg (by exact_mod_cast w707443.w688543 𝔭 i), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h₁ w513829
  have hZ' : R.v322820 (Z + (𝔭.v490912 ^ r) • Y) (z 0) :=
    (w460051 w512847 (V := fun _ : Unit => Y) (fun _ => hY) (w721423 w672429 hY hi)
      (fun i v => (𝔭.v490912 ^ r) i * v ()) ⟨1, w707443.w937337 hb _ w670618⟩).1
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [Nat.cast_zero, W.w177956 w512847 0, W.w177956 hZ' 0, w593988.zero_smul', dist_self]
    positivity
  have w965019 : ∀ α i, Loc (![Z, Y] α i) := Fin.forall_fin_two.2 ⟨w672429, hY⟩
  obtain ⟨X, hX, w598021⟩ := w215328 w965019 (hl.1 r le_rfl).2
  have w090455 : R.w172008 X ![Z, Y] := w413729 (hX.1 ()) w965019 w598021
  obtain ⟨hXY, w001648⟩ : R.v322820 (X + Y) (z r) ∧ R.w172008 (X + Y) ![Z, Y] :=
    w460051 hX w965019 w090455 (fun _ v => v 1) ⟨1, by simpa using hb⟩
  have d₁ := W.w013516 w233979 hc hr hl
    (w112894 hZ' hX (w090455.comp (hX.1 ()) w965019 fun _ i v => v 0 + (𝔭.v490912 ^ r) i * v 1))
  have d₂ := W.w013516 w233979 hc hr hl
    (w112894 w512847 hXY (w001648.comp (hXY.1 ()) w965019 fun _ _ v => v 0))
  rw [smul_add, ← add_assoc, add_right_comm] at d₂
  exact ((dist_triangle_right _ _ _).trans (add_le_add d₂ d₁)).trans_eq (by ring)
end w678855

end w357961.w075803
