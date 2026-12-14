module
public import P.M29132
public import P.M98904

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

noncomputable section

namespace w357961.w560388
open w075803

variable {X : w213904} {D : w453802} {R : w913560} {τ : Fin 7 → ℝ≥0}

private theorem w200358 {n : ℕ} (hn : 0 < n) (l : Fin 7) : ∃ β : w036615 n, β.v153197 = l := by
  by_cases h : l = 6
  · exact ⟨none, h ▸ rfl⟩
  · refine ⟨some (⟨l, ?_⟩, ⟨0, hn⟩), Fin.ext rfl⟩
    have : (l : ℕ) ≠ 6 := fun e => h (Fin.ext e)
    omega

private theorem w021075 {n : ℕ} {t : w036615 n → ℝ≥0} (β : w036615 n) (h : t β ≠ 0) : t ≠ 0 :=
  fun e => h (by simp [e])

private theorem w994405 (s : w816080) (h0 : w668408 R τ 0) :
    (s.M (V := w300491 v998482) R.n).v783589 fun a => w668408 R τ a.y ∧ a.v010796 := by
  simp only [w816080.M, w689164.w681540, w689164.w902125, List.mem_map]
  refine ⟨⟨h0, Or.inl (w021075 none (by simp [w816080.w907786]))⟩, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨⟨h0, Or.inl (w021075 β (by simp [w816080.w907786]))⟩, h0, Or.inr (w021075 β (by simp))⟩

private theorem w467936 (s : w816080) (h0 : w668408 R τ 0) :
    (s.v129527 (V := w300491 v998482) R.n).v783589 fun a => w668408 R τ a.y ∧ a.v010796 := by
  refine ⟨w994405 s h0, ?_⟩
  simp only [w689164.w103885, w689164.w902125, List.mem_map]
  refine ⟨⟨h0, Or.inr (w021075 none (by simp [w816080.v036057]))⟩, ?_⟩
  rintro _ ⟨β, -, rfl⟩
  exact ⟨h0, Or.inl (w021075 β (by simp [w816080.w907786]))⟩

theorem w816080.w873776 (s : w816080) (h0 : w668408 R τ 0) (hn : 0 < R.n) {x : w667447 (w300491 v998482)} (hx : x.v364617 ∧ x.w668408 R τ) :
    (s.S R.n x).v783589 fun a => w668408 R τ a.y ∧ a.v010796 := by
  obtain ⟨w112801, hadm⟩ := hx
  cases x with
  | t z T θ =>
    obtain ⟨l, hl⟩ := w112801.1
    obtain ⟨β, hβ⟩ := w200358 hn l
    refine ⟨⟨w994405 s h0, hadm, Or.inl (w021075 β ?_)⟩, w467936 s h0⟩
    simp [w816080.w305471, hβ, hl]
  | c ω γ =>
    obtain ⟨l, hl⟩ := w112801.2.1
    obtain ⟨β, hβ⟩ := w200358 hn l
    refine ⟨⟨w994405 s h0, h0, Or.inr (w021075 β ?_)⟩, w467936 s h0⟩
    have : ω l ≠ 0 := fun e => by simp [e] at hl
    simpa [w816080.v036057, hβ] using this

private theorem w227515 (s : w816080) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) :
    (s.M (V := V) n).map (v995607.map f) = s.M n := by
  simp [w816080.M, w689164.map, w689164.w707566, w689164.w198461, w689164.w927662, List.map_map, Function.comp_def,
    v995607.map, w816080.w907786, hf]

private theorem w716813 (s : w816080) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0) :
    (s.v129527 (V := V) n).map (v995607.map f) = s.v129527 n := by
  rw [w816080.v129527, w816080.v129527, w689164.map, w689164.w198461, ← w689164.map, w227515 s n f hf]
  simp [w689164.w362030, w689164.w927662, List.map_map, Function.comp_def, v995607.map, w816080.w907786,
    w816080.v036057, hf]

private theorem w075415 (s : w816080) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
    (a : w667447 V) : (s.S n a).map (v995607.map f) = s.S n (a.map f) := by
  have hM := w227515 s n f hf
  have hO := w716813 s n f hf
  simp only [w689164.map] at hM hO
  cases a <;>
    simp only [w816080.S, w667447.map, w689164.map, w689164.w730700, w689164.w198461, w689164.w927662, hM, hO] <;>
    simp [v995607.map, w816080.w305471, w816080.v036057, hf]

theorem w816080.w765876 (s : w816080) (n : ℕ) {V V' : Type} [Zero V] [Zero V'] (f : V → V') (hf : f 0 = 0)
    (x : w689164 (w667447 V)) : (x.v011456 (s.S n)).map (v995607.map f) = (x.map (w667447.map f)).v011456 (s.S n) := by
  rw [w689164.map, w689164.map, w689164.w426254, w689164.w426254]
  congr 1
  funext a
  rw [w689164.w927662, ← w689164.map, w075415 s n f hf]

private theorem w021514 (i m : ℕ) : v163401 i m 0 = 0 := by
  funext l
  simp [v163401]

private theorem w944629 (W : w380013 X R τ) (s : w816080) (hn : 0 < R.n) (h0 : w668408 R τ 0) {q : w051766 (w300491 v998482)}
    (hq : (q.1.v783589 fun x => x.v364617 ∧ x.w668408 R τ) ∧ q.2.v783589 fun x => x.v364617 ∧ x.w668408 R τ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ p in R.w113581, |w919496.rel (W.ev s q.1) (W.ev s q.2) -
      w919496.rel (((q.1.map (w667447.map (v163401 p.1 _))).v011456 (s.S R.n)).eval (w616971 (W.ζ p) (W.E p) (W.σ p)))
        (((q.2.map (w667447.map (v163401 p.1 _))).v011456 (s.S R.n)).eval (w616971 (W.ζ p) (W.E p) (W.σ p)))| ≤ δ := by
  have w264725 : ∀ x : w689164 (w667447 (w300491 v998482)), x.v783589 (fun x => x.v364617 ∧ x.w668408 R τ) →
      (x.v011456 (s.S R.n)).v783589 fun a => w668408 R τ a.y ∧ a.v010796 :=
    fun x hx => w689164.v783589.v011456 (fun _ ha => s.w873776 h0 hn ha) hx
  filter_upwards [Metric.tendsto_nhds.1 (W.red _ _ (w264725 _ hq.1) (w264725 _ hq.2)) δ hδ] with p hp
  rw [Real.dist_eq, w816080.w765876 s R.n _ (w021514 p.1 _), w816080.w765876 s R.n _ (w021514 p.1 _)] at hp
  rw [abs_sub_comm]
  exact hp.le

theorem w380013.approx (W : w380013 X R τ) (hD : w664789 X D) (hn : 0 < R.n) (h0 : w668408 R τ 0) (𝒲 : List (w051766 (w300491 v998482)))
    (w222601 : ∀ q ∈ 𝒲, (q.1.v783589 fun x => x.v364617 ∧ x.w668408 R τ) ∧ q.2.v783589 fun x => x.v364617 ∧ x.w668408 R τ) {η : ℝ} (hη : 0 < η) :
    ∃ s : w816080, ∀ᶠ p in R.w113581, ∃ ℓ > 0, ∀ q ∈ 𝒲,
      |w919496.rel (W.ev s q.1) (W.ev s q.2) - ℓ * D p.2 R.n (s.N * W.σ p)
        (q.1.map (w667447.map (v163401 p.1 _))) (q.2.map (w667447.map (v163401 p.1 _)))| ≤ η * ℓ := by
  obtain ⟨s, v₀, σ₀, hv₀, hs⟩ := hD R.n 𝒲 (η / 2) hn
    (fun q hq => ⟨(w222601 q hq).1.mono fun _ h => h.1, (w222601 q hq).2.mono fun _ h => h.1⟩) (half_pos hη)
  refine ⟨s, ?_⟩
  have hδ : 0 < η * v₀ / 2 := by positivity
  have w752278 := (Filter.eventually_all_finite 𝒲.finite_toSet).2
    fun q hq => w944629 W s hn h0 (w222601 q hq) hδ
  have key : ∀ {a b c ℓ : ℝ}, v₀ ≤ ℓ → |a - b| ≤ η * v₀ / 2 → |b - c| ≤ η / 2 * ℓ → |a - c| ≤ η * ℓ := by
    intro a b c ℓ hℓ hab hbc
    have := abs_sub_le a b c
    have := mul_le_mul_of_nonneg_left hℓ hη.le
    linarith
  filter_upwards [W.ex, W.w641148.eventually_ge_atTop σ₀, W.small 1, w752278] with p hex w619423 w740289 hp
  obtain ⟨w573381, hq⟩ :=
    hs p.2 (W.W p.2) (W.ζ p) (W.σ p) (W.E p) (v163401 p.1 _) hex.1 hex.2 w619423 (by simpa using w740289)
  exact ⟨_, hv₀.trans_le w573381, fun q hq' => key w573381 (hp q hq') (hq q hq')⟩

end w357961.w560388
