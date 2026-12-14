import P.M99558

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.G
open w357961 w357961.w075803
open w357961.w560388 (w689164 w213904 w816080)

namespace w450174
variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

theorem w503276 {l : ι} (hl : 0 < dep l) : ∃ β : w036615 dep, w036615.v153197 β = l := ⟨⟨(l, 0), hl⟩, rfl⟩

theorem v011365 (β : w036615 dep) : (Pi.single β 1 : w036615 dep → ℝ≥0) ≠ 0 := by
  intro h
  have := congrFun h β
  simp at this

theorem w510542 (hd : ∀ l, 0 < dep l) {ω : ι → ℝ≥0} {l : ι} (hl : ω l ≠ 0) :
    (fun β : w036615 dep => ω (w036615.v153197 β)) ≠ 0 := by
  obtain ⟨β, hβ⟩ := w503276 (dep := dep) (hd l)
  intro h
  have := congrFun h β
  simp only [Pi.zero_apply] at this
  rw [hβ] at this
  exact hl this

theorem w358274 [Nonempty ι] (hd : ∀ l, 0 < dep l) : (Finset.univ : Finset (w036615 dep)).toList ≠ [] := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  obtain ⟨β, -⟩ := w503276 (dep := dep) (hd l)
  intro h
  have : β ∈ (Finset.univ : Finset (w036615 dep)).toList := Finset.mem_toList.2 (Finset.mem_univ β)
  rw [h] at this
  simp at this

theorem w430026 {R : w913560} {τ : ι → ℝ≥0} (hτ : ∀ l, 0 < τ l) : v732368 R τ 0 := by
  intro l
  refine ⟨⟨0, Filter.Eventually.of_forall fun i => by simp⟩, ?_⟩
  have e : (fun i => Real.log (max 1 |(((0 : ι → v998482) l i : ℤ) : ℝ)|)) = fun _ => 0 := by
    funext i
    simp
  rw [e]
  have e' : R.v115716 (fun _ => (0 : ℝ)) = 0 := by
    simp only [w913560.v115716, w913560.v054060, zero_div]
    exact tendsto_const_nhds.limUnder_eq
  rw [e']
  exact_mod_cast hτ l

section All
variable (s : w816080) {R : w913560} {τ : ι → ℝ≥0}

theorem w994405 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : v732368 R τ 0) :
    (w816080.M dep s (V := ι → v998482)).v783589 fun a => v732368 R τ a.y ∧ a.v010796 := by
  have w713276 := w358274 (dep := dep) hd
  unfold w816080.M
  split
  · rename_i h
    exact absurd h w713276
  · rename_i β l h
    refine (w689164.w681540 _ _ _).2 ⟨⟨⟨h0, Or.inl (v011365 _)⟩, h0, Or.inr (v011365 _)⟩, ?_⟩
    refine List.forall_mem_map.2 fun β' _ => ?_
    exact ⟨⟨h0, Or.inl (v011365 β')⟩, h0, Or.inr (v011365 β')⟩

theorem w467936 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : v732368 R τ 0) :
    (w816080.v129527 dep s (V := ι → v998482)).v783589 fun a => v732368 R τ a.y ∧ a.v010796 := by
  obtain ⟨l⟩ := ‹Nonempty ι›
  refine ⟨w994405 s hd h0, (w689164.w103885 _ _ _).2 ⟨⟨h0, Or.inr ?_⟩, ?_⟩⟩
  · exact w510542 (ω := 1) (l := l) hd one_ne_zero
  · exact List.forall_mem_map.2 fun β _ => ⟨h0, Or.inl (v011365 β)⟩

theorem w873776 [Nonempty ι] (hd : ∀ l, 0 < dep l) (h0 : v732368 R τ 0) {V : Type} {Y : V → ι → v998482}
    (hY : ∀ v, v732368 R τ (Y v)) {k : ℕ} {a : w667447 ι V} (ha : a.v364617 k) :
    (w816080.S dep s (w984794 Y a)).v783589 fun a => v732368 R τ a.y ∧ a.v010796 := by
  cases a with
  | t z T θ =>
    obtain ⟨⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨w994405 s hd h0, hY z, Or.inl ?_⟩, w467936 s hd h0⟩
    exact w510542 (ω := fun l => if l ∈ T then 1 else 0) (l := l) hd (by simp [hl])
  | c ω γ =>
    obtain ⟨-, ⟨l, hl⟩, -⟩ := ha
    refine ⟨⟨w994405 s hd h0, h0, Or.inr ?_⟩, w467936 s hd h0⟩
    exact w510542 (l := l) hd (lt_of_lt_of_le one_half_pos hl).ne'

end All

section Map
variable (s : w816080) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
include hf

theorem w227515 : (w816080.M dep s (V := V)).map (v995607.map f) = w816080.M dep s := by
  unfold w816080.M
  generalize (Finset.univ : Finset (w036615 dep)).toList = L
  cases L with
  | nil => simp only [w689164.map, w689164.w927662, v995607.map, hf]
  | cons β l =>
    simp only [w689164.map, w689164.w707566, List.map_map, Function.comp_def, w689164.w198461, w689164.w927662, v995607.map,
      w816080.w142726, w816080.w907786, hf]
    rfl

theorem w716813 : (w816080.v129527 dep s (V := V)).map (v995607.map f) = w816080.v129527 dep s := by
  have hM := w227515 (dep := dep) s f hf
  simp only [w689164.map] at hM
  simp only [w816080.v129527, w689164.map, w689164.w198461, hM]
  simp only [w689164.w362030, List.map_map, Function.comp_def, w689164.w927662, v995607.map, w816080.w907786, w816080.v036057, hf]

theorem w075415 (b : w667447 ι V) : (w816080.S dep s b).map (v995607.map f) = w816080.S dep s (w984794 f b) := by
  have hM := w227515 (dep := dep) s f hf
  have hO := w716813 (dep := dep) s f hf
  simp only [w689164.map] at hM hO
  cases b with
  | t z T θ =>
    simp only [w816080.S, w984794, w689164.map, w689164.w730700, w689164.w198461, hM, hO]
    rfl
  | c ω γ =>
    simp only [w816080.S, w984794, w689164.map, w689164.w730700, w689164.w198461, hM, hO]
    simp only [w689164.w927662, v995607.map, w816080.v036057, hf]

end Map

theorem v444590 (s : w816080) {U V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) (Y : U → V)
    (x : w689164 (w667447 ι U)) :
    (x.v011456 fun a => w816080.S dep s (w984794 Y a)).map (v995607.map f) =
      x.v011456 fun a => w816080.S dep s (w984794 (fun v => f (Y v)) a) := by
  rw [w689164.map, w689164.w426254]
  refine congrArg (w689164.v011456 · x) (funext fun a => ?_)
  have e : w984794 (fun v => f (Y v)) a = w984794 f (w984794 Y a) := by cases a <;> rfl
  rw [e, ← w075415 s f hf]
  rfl

theorem w021514 (i m : ℕ) : w783352 i m (0 : ι → v998482) = 0 := by
  funext l
  simp [w783352]

theorem w803536 {X : w213904} {R : w913560} {τ : ι → ℝ≥0} (W : w671627 dep X R τ) (s : w816080) [Nonempty ι]
    (hd : ∀ l, 0 < dep l) (h0 : v732368 R τ 0) {V : Type} {Y : V → ι → v998482} (hY : ∀ v, v732368 R τ (Y v)) {k : ℕ}
    {q : w689164 (w667447 ι V) × w689164 (w667447 ι V)} (hq : q.1.v783589 (w667447.v364617 k) ∧ q.2.v783589 (w667447.v364617 k)) {δ : ℝ}
    (hδ : 0 < δ) :
    ∀ᶠ p in R.w113581, |w919496.rel (W.eval s Y q.1) (W.eval s Y q.2) -
      w919496.rel (w634623 s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.1)
        (w634623 s (W.ζ p) (W.E p) (W.σ p) (fun v l => Y v l p.1) q.2)| ≤ δ := by
  have w418967 := W.red (q.1.v011456 fun a => w816080.S dep s (w984794 Y a)) (q.2.v011456 fun a => w816080.S dep s (w984794 Y a))
    (hq.1.v011456 fun _ ha => w873776 s hd h0 hY ha) (hq.2.v011456 fun _ ha => w873776 s hd h0 hY ha)
  filter_upwards [Metric.tendsto_nhds.1 w418967 δ hδ] with p hp
  rw [v444590 s _ (w021514 _ _), v444590 s _ (w021514 _ _), Real.dist_eq, abs_sub_comm] at hp
  exact hp.le

end w450174

open w450174 in
theorem w764223 (X : w213904) : w097485 X := by
  intro hD R ι _ _ dep τ W k V Y 𝒲 η w713276 w578199 hτ hY w222601 hη
  have hd : ∀ l, 0 < dep l := fun l => (w578199 l).1
  have h0 : v732368 R τ 0 := w430026 hτ
  obtain ⟨s, v₀, σ₀, hv₀, w675730⟩ := hD dep R.n k 𝒲 (η / 2) w713276 w578199 w222601 (half_pos hη)
  refine ⟨s, ?_⟩
  have w418967 := (eventually_all_finite 𝒲.finite_toSet).2 fun q hq =>
    w803536 W s hd h0 hY (w222601 q hq) (mul_pos (half_pos hη) hv₀)
  filter_upwards [w418967, W.ex, W.w641148.eventually_ge_atTop σ₀, W.small 1] with p hp hex w619423 w740289
  obtain ⟨hℓ, w337904⟩ := w675730 p.2 (W.W p.2) (W.ζ p) (W.σ p) (W.E p) (fun v l => Y v l p.1) hex.1 hex.2 w619423
    (by simpa using w740289)
  refine ⟨_, hv₀.trans_le hℓ, fun q hq => ?_⟩
  refine (abs_sub_le _ _ _).trans ((add_le_add (hp q hq) (w337904 q hq)).trans ?_)
  nlinarith [mul_le_mul_of_nonneg_left hℓ (half_pos hη).le]
