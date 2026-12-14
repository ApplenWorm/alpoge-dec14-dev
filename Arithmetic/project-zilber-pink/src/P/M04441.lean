module

public import P.M07581
public import P.M29879

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace w357961.w075803.w152555
open w913560 w678855 w707443 L2

variable {R : w913560} {W : w678855 R} {w : ℕ → Fin R.n → ℝ≥0}

theorem w568756 (hw : ∀ i, w004246 (w (i + 1)) (w i)) {σ : Type} [Fintype σ]
    [DecidableEq σ] {𝔭 : v921748} {s : σ → ℕ → ℝ} {a : σ × Fin R.n → ℝ≥0} {𝔖 r z}
    (hl : W.w348885 𝔭 𝔖 r z) (hs : ∀ δ, s δ ∈ 𝔖) (e : ℕ → σ)
    (he : ∀ k k', k < k' → k' ≤ r → e k ≠ e k') (hz : ∀ k ≤ r, s (e k) = z k)
    (ha : ∀ k ≤ r, (fun j => a (e k, j)) = w (r - k)) (k : ℕ) (hk : k < r) :
    w746031 W 𝔭 s a (e 0) (e (k + 1)) (𝔭.v490912 ^ (k + 1)) ∧
      w746031 W 𝔭 s a (e 0) (e (k + 1)) (-𝔭.v490912 ^ (k + 1)) := by
  have step : ∀ j < r, w746031 W 𝔭 s a (e j) (e (j + 1)) 𝔭.v490912 ∧
      w746031 W 𝔭 s a (e j) (e (j + 1)) (-𝔭.v490912) := fun j hj => by
    have hi := hw (r - (j + 1))
    rw [show r - (j + 1) + 1 = r - j by omega, ← ha j hj.le, ← ha _ hj] at hi
    exact w195657 hs (he j _ (by omega) hj) (by rw [hz j hj.le, hz _ hj]; exact (hl.2 j hj).1)
      (by rw [hz j hj.le, hz _ hj]; exact (hl.2 j hj).2) hi
  induction k with
  | zero => simpa using step 0 hk
  | succ k ih =>
    obtain ⟨hu, hu'⟩ := ih (by omega)
    obtain ⟨w573381, hv'⟩ := step (k + 1) hk
    have h0 := he 0 (k + 1) (by omega) (by omega)
    have h1 := he (k + 1) (k + 2) (by omega) hk
    have h2 := he 0 (k + 2) (by omega) hk
    exact ⟨by simpa [← pow_succ] using w746031.v827096 h0 h1 h2 hu hu' w573381 hv',
      by simpa [← pow_succ] using w746031.v827096 h0 h1 h2 hu hu' hv' (by rwa [neg_neg])⟩

def w667174 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) (p : Fin 2 × Fin n) : ℝ≥0 :=
  w (![r, 0] p.1) p.2

private def w473205 {m : ℕ} (r : ℕ) (l : Fin m) (k : ℕ) : Fin 2 ⊕ Fin m × Fin r :=
  if k = 0 then .inl 0 else if h : k < r then .inr (l, ⟨k, h⟩) else .inl 1

private def w602434 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r : ℕ) {m : ℕ} (l : Fin m)
    (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) : ℝ≥0 :=
  p.1.elim 0 fun q => if q.1 = l then w (r - q.2) p.2 else 0

private def w022916 {n : ℕ} (w : ℕ → Fin n → ℝ≥0) (r m : ℕ) (p : (Fin 2 ⊕ Fin m × Fin r) × Fin n) :
    ℝ≥0 :=
  p.1.elim (fun α => w667174 w r (α, p.2)) 0

private def v818318 (z : ℕ → ℕ → ℝ) (r m : ℕ) : Fin 2 ⊕ Fin m × Fin r → ℕ → ℝ :=
  Sum.elim ![z 0, z r] fun q => z q.2

private theorem w911584 {𝔭 : v921748} {𝔖 r z} (hl : W.w348885 𝔭 𝔖 r z) (m : ℕ) :
    ∀ δ, v818318 z r m δ ∈ 𝔖 := by
  rintro (α | q)
  · fin_cases α
    exacts [(hl.1 0 (Nat.zero_le _)).1, (hl.1 r le_rfl).1]
  · exact (hl.1 q.2 q.2.2.le).1

private theorem w539517 (hw : ∀ i, w004246 (w (i + 1)) (w i)) {𝔭 : v921748} {𝔖 r z}
    (hr : 0 < r) (hl : W.w348885 𝔭 𝔖 r z) {m : ℕ} (l : Fin m) :
    w746031 W 𝔭 (v818318 z r m) (w022916 w r m + w602434 w r l) (.inl 0) (.inl 1) (𝔭.v490912 ^ r) := by
  have he : ∀ k k', k < k' → k' ≤ r → w473205 r l k ≠ w473205 r l k' := fun k k' _ _ => by
    unfold w473205; split_ifs <;> simp <;> omega
  have key := w568756 (a := w022916 w r m + w602434 w r l) hw hl (w911584 hl m) (w473205 r l)
    he
    (fun k hk => by unfold w473205; split_ifs <;> simp [v818318, *]; congr; omega)
    (fun k hk => by
      funext j; unfold w473205
      by_cases w532320 : k = 0
      · simp [w532320, w022916, w602434, w667174]
      by_cases w370123 : k < r
      · simp [w532320, w370123, w022916, w602434]
      obtain rfl : k = r := by omega
      simp [w022916, w602434, w667174, hr.ne'])
    (r - 1) (by omega)
  rw [Nat.sub_add_cancel hr] at key
  simpa [w473205, hr.ne'] using key.1

private theorem w880892 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → w453644} (h : w889322 R Z)
    (l l' : Fin m) : w530770 (W.K Z (w602434 w r l)) (W.K Z (w602434 w r l')) = if l = l' then
      ∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
        (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ) else 0 := by
  rw [W.w152492 h, Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp only [w602434, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, NNReal.coe_zero, zero_mul,
    Finset.sum_const_zero, zero_add]
  split_ifs with hll
  · subst hll
    rw [Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
    simp
  · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero
      fun j _ => Finset.sum_eq_zero fun j' _ => ?_
    by_cases hb : b = l
    · subst hb; simp [hll]
    · simp [hb]

private theorem w421825 {r m : ℕ} {Z : Fin 2 ⊕ Fin m × Fin r → w453644} (h : w889322 R Z) :
    W.K Z (w022916 w r m) = W.K (Z ∘ .inl) (w667174 w r) := by
  rw [W.w273594 Z Function.Embedding.inl (w022916 w r m) h.1 h.2]
  · rfl
  · rintro ⟨α | q, j⟩ hp
    · exact absurd ⟨α, rfl⟩ hp
    · rfl

theorem w902094 (hw : ∀ i, w004246 (w (i + 1)) (w i)) {𝔭 : v921748} (w233979 : 𝔭.v364617 R) {𝔖}
    (hc : W.w451201 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.w348885 𝔭 𝔖 r z) {Z Y : w453644}
    (h : R.v490046 ![Z, Y] ![z 0, z r]) :
    R.v490046 ![Z + (𝔭.v490912 ^ r) • Y, Y] ![z 0, z r] ∧
    W.ν 𝔭 (W.K ![Z, Y] (w667174 w r)) = W.ν 𝔭 (W.K ![Z + (𝔭.v490912 ^ r) • Y, Y] (w667174 w r)) := by
  have w641148 : ∀ m : ℕ, ∃ V : Fin m × Fin r → w453644,
      R.v490046 (Sum.elim ![Z, Y] V) (v818318 z r m) ∧
      (R.v490046 ![Z + (𝔭.v490912 ^ r) • Y, Y] ![z 0, z r] →
        R.v490046 (Sum.elim ![Z + (𝔭.v490912 ^ r) • Y, Y] V) (v818318 z r m)) := by
    intro m
    obtain ⟨V, -, -, hV⟩ := R.w069119 h.1 (w := fun q : Fin m × Fin r => z q.2)
      fun q => (hl.1 q.2 q.2.2.le).2
    refine ⟨V, hV (fun γ _ v => v γ) ![z 0, z r] h, fun h' => ?_⟩
    have hf : (fun (γ : Fin 2) i ω => ![Z i ω + 𝔭.v490912 i ^ r * Y i ω, Y i ω] γ) =
        ![Z + (𝔭.v490912 ^ r) • Y, Y] := by
      funext γ i ω; fin_cases γ <;> simp
    have := hV (fun γ i v => ![v 0 + 𝔭.v490912 i ^ r * v 1, v 1] γ) ![z 0, z r] (by
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; rw [hf]; exact h')
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
    rwa [hf] at this
  have w229758 : ∀ {m : ℕ} (V : Fin m × Fin r → w453644),
      w381272 (.inl 0) (.inl 1) (𝔭.v490912 ^ r) (Sum.elim ![Z, Y] V) =
        Sum.elim ![Z + (𝔭.v490912 ^ r) • Y, Y] V := by
    intro m V
    funext α
    rcases α with α | q
    · fin_cases α <;> simp [w381272, Function.update]
    · simp [w381272]
  have w651147 : R.v490046 ![Z + (𝔭.v490912 ^ r) • Y, Y] ![z 0, z r] := by
    obtain ⟨V, hV, -⟩ := w641148 1
    have := ((w539517 hw hr hl (m := 1) 0) _ hV).1
    rw [w229758] at this
    exact this.comp Function.Embedding.inl
  refine ⟨w651147, dist_le_zero.mp ?_⟩
  refine W.w220357 w233979 _ _ 0 (√(∑ k : Fin r, ∑ j : Fin R.n, ∑ j' : Fin R.n,
      (w (r - k) j : ℝ) * w (r - k) j' * ((min (j : ℕ) j' + 1) * W.κ))) fun m => ?_
  obtain ⟨V, hV, hV'⟩ := w641148 m
  have hV' := hV' w651147
  have hF := w889322.w845256 hV
  have hF' := w889322.w845256 hV'
  refine ⟨Fin 2 ⊕ Fin m × Fin r, inferInstance, _, _, w022916 w r m, w022916 w r m,
    fun l => w602434 w r l, fun l => w602434 w r l, hF, hF', hc _ _ hV (w911584 hl m),
    hc _ _ hV' (w911584 hl m), by rw [w421825 hF]; rfl, by rw [w421825 hF']; rfl, fun l => ?_,
    fun l => ?_, fun l l' hll => ?_, fun l => ?_⟩
  · refine W.w800217 hF hF' _ fun α hα => ?_
    rcases α with α | q
    · simp [w602434] at hα
    · rfl
  · beta_reduce
    calc w225675 (W.K _ (w602434 w r l)) = √(w225675 (W.K _ (w602434 w r l)) ^ 2) :=
          (Real.sqrt_sq dist_nonneg).symm
      _ ≤ _ := by rw [w593988.w803044, w880892 hF]; simp
  · simp only [w880892 hF, hll, ite_false]
  · rw [← w229758, ((w539517 hw hr hl l) _ hV).2, dist_self]

theorem w721423 {Z Y : w453644} (w512847 : ∀ i, Loc (Z i)) (hY : ∀ i, Loc (Y i))
    (hi : R.w045432 fun i =>
      w514042 (w682678.map fun ω => (Z i ω, Y i ω)) ((w682678.map (Z i)).prod (w682678.map (Y i)))) :
    R.w172008 Z fun _ : Unit => Y := by
  have w766448 : ∀ {Γ : Type} [MeasurableSpace Γ] [Countable Γ] [MeasurableSingletonClass Γ]
      (f : w131897 → Γ), Loc f → Measurable f := fun f hf => measurable_to_countable' fun x =>
    w357961.w080701.w063112.w794093 (hf.comp fun g => g = x)
  unfold w913560.w172008
  refine hi.mono (fun i => w859181 _ _) fun i => ?_
  have hZ' := w766448 _ (w512847 i)
  have hY' := w766448 _ (hY i)
  have hg : Measurable fun y : ℤ => fun _ : Unit => y :=
    measurable_pi_iff.mpr fun _ => measurable_id
  have e1 : w682678.map (fun ω => (Z i ω, fun _ : Unit => Y i ω)) =
      (w682678.map fun ω => (Z i ω, Y i ω)).map (Prod.map id fun y _ => y) := by
    rw [Measure.map_map (measurable_id.prodMap hg) (hZ'.prodMk hY')]; rfl
  have e2 : (w682678.map (Z i)).prod (w682678.map fun ω (_ : Unit) => Y i ω) =
      ((w682678.map (Z i)).prod (w682678.map (Y i))).map (Prod.map id fun y _ => y) := by
    rw [← Measure.map_prod_map _ _ measurable_id hg, Measure.map_id, Measure.map_map hg hY']; rfl
  beta_reduce
  rw [e1, e2]
  exact w095889 _ _ (Prod.map (id : ℤ → ℤ) fun (y : ℤ) (_ : Unit) => y)

theorem w112894 {X Y : w453644} {x y} (hX : R.v322820 X x) (hY : R.v322820 Y y)
    (h : R.w172008 Y fun _ : Unit => X) : R.v490046 ![X, Y] ![x, y] := by
  have hC := hX.option hY h
  let e : Fin 2 ↪ Option Unit := ⟨![some (), none], by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp_all⟩
  convert hC.comp e using 1 <;> funext i <;> fin_cases i <;> rfl

end w357961.w075803.w152555
