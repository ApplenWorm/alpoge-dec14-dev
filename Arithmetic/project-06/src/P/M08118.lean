import P.M64578

open Filter Topology
noncomputable section
namespace w439130.w906888.w731238
open w357961 w357961.w560388

private theorem w078826 {α : Type} {L : Type*} [Lattice L] {g h : α → L} (hgh : ∀ a, g a ≤ h a)
    (x : w689164 α) : x.eval g ≤ x.eval h := by
  induction x with
  | atom a => exact hgh a
  | sup x y hx hy => exact sup_le_sup hx hy
  | inf x y hx hy => exact inf_le_inf hx hy

private theorem w385133 {L : Type*} [Lattice L] [w919496 L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊔ a') - val (b ⊔ b') ≤ (val a - val b) + (val a' - val b') := by
  have := w919496.w472769 (inf_le_inf h h')
  linarith [w919496.w391512 a a', w919496.w391512 b b']

private theorem w181751 {L : Type*} [Lattice L] [w919496 L] {a b a' b' : L} (h : b ≤ a) (h' : b' ≤ a') :
    val (a ⊓ a') - val (b ⊓ b') ≤ (val a - val b) + (val a' - val b') := by
  have := w919496.w472769 (sup_le_sup h h')
  linarith [w919496.w391512 a a', w919496.w391512 b b']

private theorem w234148 {L : Type*} [Lattice L] [w919496 L] (op : L → L → L)
    (mono : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → op b b' ≤ op a a')
    (bound : ∀ {a b a' b' : L}, b ≤ a → b' ≤ a' → val (op a a') - val (op b b') ≤ (val a - val b) + (val a' - val b'))
    {u v : ℝ → L} {u₀ v₀ : L} (w407711 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), u₀ ≤ u ε) (hv₀ : ∀ᶠ ε in 𝓝[>] (0 : ℝ), v₀ ≤ v ε)
    (hu : Tendsto (fun ε => val (u ε)) (𝓝[>] 0) (𝓝 (val u₀)))
    (w573381 : Tendsto (fun ε => val (v ε)) (𝓝[>] 0) (𝓝 (val v₀))) :
    Tendsto (fun ε => val (op (u ε) (v ε))) (𝓝[>] 0) (𝓝 (val (op u₀ v₀))) := by
  have w974735 := (tendsto_const_nhds (x := val (op u₀ v₀))).add ((hu.sub_const (val u₀)).add (w573381.sub_const (val v₀)))
  simp only [sub_self, add_zero] at w974735
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w974735 ?_ ?_
  · filter_upwards [w407711, hv₀] with ε h h' using w919496.w472769 (mono h h')
  · filter_upwards [w407711, hv₀] with ε h h'
    linarith [bound h h']

private theorem w534992 {L : Type*} [w694147 L] (y : w560912 L) (c : ℝ) :
    Tendsto (fun ε => val (y.step (c - ε))) (𝓝[>] 0) (𝓝 (val (y.step c))) := by
  have : Nonempty (Set.Iio c) := ⟨⟨c - 1, by simp⟩⟩
  have w690108 : IsGLB (Set.range fun b : Set.Iio c => val (y.step b)) (val (y.step c)) := by
    have h := w694147.w213685 (y.anti.comp_monotone (fun _ _ h => h : Monotone ((↑) : Set.Iio c → ℝ))).directed_ge
    rwa [Function.comp_def, iInf_subtype'', ← y.left c] at h
  refine tendsto_order.2 ⟨fun a' ha' => ?_, fun a' ha' => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact ha'.trans_le (w919496.w472769 (y.anti (by linarith)))
  · obtain ⟨_, ⟨⟨b, hb⟩, rfl⟩, -, hlt⟩ := w690108.exists_between ha'
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 (Set.mem_Iio.1 hb))] with ε hε
    exact (w919496.w472769 (y.anti (show b ≤ c - ε by linarith [hε.2]))).trans_lt hlt

theorem w966967 : w229659 := by
  intro α L _ x f b
  have low : ∀ z : w689164 α, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      z.eval (fun a => (f a).step (b a)) ≤ z.eval (fun a => (f a).step (b a - ε)) := fun z => by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact w078826 (fun a => (f a).anti (by linarith)) z
  induction x with
  | atom a => exact w534992 (f a) (b a)
  | sup x y hx hy => exact w234148 (· ⊔ ·) sup_le_sup w385133 (low x) (low y) hx hy
  | inf x y hx hy => exact w234148 (· ⊓ ·) inf_le_inf w181751 (low x) (low y) hx hy

end w439130.w906888.w731238
