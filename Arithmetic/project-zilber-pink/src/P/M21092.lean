module
public import P.M63356
public import P.M64188

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators

namespace w357961.w075803

theorem w913560.v490046.w987027 {R : w913560} {σ : Type} [Fintype σ] {Z : σ → w453644} {z} (h : R.v490046 Z z) {α γ : σ}
    (w713276 : α ≠ γ) {u : v998482}
    (hu : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |(u i : ℝ)| * Real.exp (z γ i) ≤ Real.exp (z α i)) :
    R.v322820 (Z α + u • Z γ) (z α) := by
  classical
  have small : R.w098372 (fun i ω => u i * Z γ i ω) fun i => 1 * Real.exp (z α i) / R.J i := by
    refine (h.w905906 γ).v746011.mono' (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
    filter_upwards [hu, w913560.w508728.eventually_gt_atTop 0] with i hi w513829
    refine MeasureTheory.measureReal_mono fun ω (hω : _ < _) => ?_
    rw [one_mul, Int.cast_mul, abs_mul, div_lt_iff₀ w513829] at hω
    have key : R.J i * |(u i : ℝ)| * Real.exp (z γ i) < R.J i * |(u i : ℝ)| * |(Z γ i ω : ℝ)| := by linarith
    exact lt_of_mul_lt_mul_left key (by positivity)
  obtain ⟨w024166, -⟩ := w913560.w189246 h α (fun i x => u i * x γ)
    (fun i _ _ hxy => congrArg (u i * ·) (hxy γ w713276.symm)) ⟨1, small⟩
  have hs := w024166.w905906 α
  rw [Function.update_self] at hs
  exact hs

namespace w678855
variable {R : w913560} (W : w678855 R) {𝔭 : v921748} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → w453644}

def w760516 (𝔭 : v921748) (x z : W.X) : Prop := ∀ p, W.w427330 𝔭 x p + W.w427330 𝔭 z p ≤ W.w427330 𝔭 (x ⊞ z) p

theorem w156190 (w233979 : 𝔭.v364617 R) {x z : W.X} {ς : ℝ≥0} (w772462 : 0 < ς) (h : W.w760516 𝔭 x (ς • z)) :
    W.v811181 𝔭 z x ≤ ς * (w225675 z ^ 2 / 2) := by
  have hs := h (W.ν 𝔭 x)
  rw [W.w110835 𝔭 ς z _ w233979] at hs
  have hx : W.w427330 𝔭 x (W.ν 𝔭 x) = w225675 x ^ 2 := by simpa using W.w352727 w233979 1 x
  have up := W.w091637 w233979 (x ⊞ ς • z) (W.ν 𝔭 x) (W.ν 𝔭 0)
  rw [W.w462505 𝔭 _ w233979, sub_zero, W.w791263 𝔭 x w233979] at up
  have sq : w225675 (x ⊞ ς • z) ^ 2 = w225675 x ^ 2 + ς ^ 2 * w225675 z ^ 2 + 2 * (ς * w530770 x z) := by
    rw [w593988.w803044, w593988.w666272, ← w593988.w803044, ← w593988.w803044, w593988.w889675, w593988.w760490,
      mul_pow]
  have am : w225675 (x ⊞ ς • z) * w225675 x ≤ w225675 x ^ 2 + ς * w530770 x z + ς ^ 2 * w225675 z ^ 2 / 2 := by
    nlinarith [sq_nonneg (w225675 (x ⊞ ς • z) - w225675 x)]
  have split : W.w427330 𝔭 z (W.ν 𝔭 x) = W.v811181 𝔭 z x + w530770 x z := by
    rw [v811181]
    ring
  rw [hx, split] at hs
  have key : (ς : ℝ) * W.v811181 𝔭 z x ≤ ς * (ς * (w225675 z ^ 2 / 2)) := by nlinarith
  exact le_of_mul_le_mul_left key (NNReal.coe_pos.2 w772462)

theorem w315813 (w233979 : 𝔭.v364617 R) (w512847 : w889322 R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.w760516 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.w760516 𝔭 (W.K Z a) (W.K Z b) := by
  intro p
  have hb := W.w139259 w233979
  have hK := W.w006044 w512847
  have w039392 : ∀ f : (σ × Fin R.n → ℝ≥0) × (σ × Fin R.n → ℝ≥0) → W.X, Continuous f →
      Continuous fun q => W.w427330 𝔭 (f q) p := fun f hf => hb.comp (hf.prodMk continuous_const)
  have cont : Continuous fun q : (σ × Fin R.n → ℝ≥0) × (σ × Fin R.n → ℝ≥0) =>
      W.w427330 𝔭 (W.K Z q.1) p + W.w427330 𝔭 (W.K Z q.2) p - W.w427330 𝔭 (W.K Z (q.1 + q.2)) p :=
    ((w039392 _ (hK.comp continuous_fst)).add (w039392 _ (hK.comp continuous_snd))).sub
      (w039392 _ (hK.comp (continuous_fst.add continuous_snd)))
  have sub : T ×ˢ T ⊆
      {q | W.w427330 𝔭 (W.K Z q.1) p + W.w427330 𝔭 (W.K Z q.2) p - W.w427330 𝔭 (W.K Z (q.1 + q.2)) p ≤ 0} :=
    fun q hq => by
      have := h q.1 hq.1 q.2 hq.2 p
      rw [← W.w648077 w512847] at this
      exact sub_nonpos.2 this
  have mem := (isClosed_le cont continuous_const).closure_subset_iff.2 sub ((hT.prod hT) (a, b))
  have := sub_nonpos.1 mem
  rwa [W.w648077 w512847] at this

theorem w058152 (w233979 : 𝔭.v364617 R) (w512847 : w889322 R Z) (h : ∀ a b, W.w760516 𝔭 (W.K Z a) (W.K Z b)) :
    W.v599355 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.w522736 w233979 _ _)
  have bound : ∀ ς : ℝ≥0, 0 < ς → W.v811181 𝔭 (W.K Z b) (W.K Z a) ≤ ς * (w225675 (W.K Z b) ^ 2 / 2) :=
    fun ς w772462 =>
    W.w156190 w233979 w772462 (by rw [← W.w340089 w512847]; exact h a (ς • b))
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (w225675 (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) := by
    refine ((by fun_prop : Continuous fun ς : ℝ≥0 => (ς : ℝ) * (w225675 (W.K Z b) ^ 2 / 2)).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun ς w772462 => bound ς w772462)

theorem w033341 (w233979 : 𝔭.v364617 R) {g : w675311} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.v599355 𝔭 (Set.range (W.K Z))) : W.v599355 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg a, ← hg b, W.w254240 w233979]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

private theorem w909767 (w512847 : w889322 R Z) (e : τ ≃ σ) (c : τ × Fin R.n → ℝ≥0) :
    W.K (Z ∘ e) c = W.K Z fun p => c (e.symm p.1, p.2) := by
  rw [← W.w460050 w512847 e]
  exact congrArg (W.K (Z ∘ e)) (funext fun p => by simp)

theorem w265937 (w512847 : w889322 R Z) (e : τ ≃ σ) (h : W.v599355 𝔭 (Set.range (W.K Z))) :
    W.v599355 𝔭 (Set.range (W.K (Z ∘ e))) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [W.w909767 w512847, W.w909767 w512847]
  exact h _ ⟨_, rfl⟩ _ ⟨_, rfl⟩

theorem w993305 (w233979 : 𝔭.v364617 R) {z} (w512847 : R.v490046 Z z) (hZ' : R.v490046 Z' z)
    (h : W.v599355 𝔭 (Set.range (W.K Z))) : W.v599355 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.v308409 w512847.1 hZ'.1 (w512847.w456177 hZ')
  exact W.w033341 w233979 (fun a => hg (fun δ _ v => v δ) (fun δ => ⟨z δ, w512847.w905906 δ⟩) a) h

theorem w788477 {Z : Fin 2 → w453644} {z} (w512847 : R.v490046 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : w889322 R ![Z 0 + Z 1, Z 0] := by
  have h₁ : R.v322820 (Z 0 + (1 : v998482) • Z 1) (z 0) :=
    w512847.w987027 (by decide) (hz.mono fun i hi => by simpa using hi)
  have f₁ := (w889322.w845256 w512847).w381272 (α := 0) (γ := 1) (by decide) (β := 1) (χ := 1) (R.w058786 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by convert h₁ using 1; funext i ω; simp⟩
  have f₂ := f₁.w381272 (α := 1) (γ := 0) (by decide) (β := -1) (χ := 1) (R.w058786 (-1))
    (.of_forall fun _ => by simp) ⟨z 0, by
      convert w512847.w905906 0 using 1
      funext i ω
      simp [Function.update]⟩
  convert f₂ using 1
  funext k
  fin_cases k <;> funext i ω <;> simp [Function.update]

theorem w755599 (w233979 : 𝔭.v364617 R) {Z Z' : Fin 2 → w453644} {z} (w512847 : R.v490046 Z z) (hZ' : R.v490046 Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.v599355 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.v599355 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.v308409 w512847.1 hZ'.1 (w512847.w456177 hZ')
  let f : Fin 2 → ℕ → (Fin 2 → ℤ) → ℤ := fun δ _ v => ![v 0 + v 1, v 0] δ
  have e : ∀ Y : Fin 2 → w453644, (fun δ i ω => f δ i fun β => Y β i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext δ i ω
    fin_cases δ <;> rfl
  have hf : ∀ δ, ∃ y, R.v322820 (fun i ω => f δ i fun β => Z β i ω) y := fun δ => by
    have := (w788477 w512847 hz).1 δ
    rw [← e Z] at this
    exact this
  refine W.w033341 w233979 (g := g) (fun a => ?_) h
  have := hg f hf a
  rwa [e Z, e Z'] at this

section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : v998482}

def w408019 (𝔭 : v921748) (u : v998482) (Z : σ → w453644) (α γ : σ) : Prop :=
  ∀ a, w004246 (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)

theorem w889322.v795797 (w512847 : w889322 R Z) (w713276 : α ≠ γ) (hs : ∃ y, R.v322820 (Z α + u • Z γ) y) :
    w889322 R (Function.update Z α (Z α + u • Z γ)) := by
  have e : (1 : v998482) • Z α + u • Z γ = Z α + u • Z γ := by
    funext i ω
    simp
  have := w512847.w381272 w713276 (β := 1) (χ := u) (R.w058786 1) (.of_forall fun _ => one_ne_zero)
    (by rw [e]; exact hs)
  rwa [e] at this

omit [DecidableEq σ] in
theorem w679757 (w512847 : w889322 R Z) (hZ' : w889322 R Z') (a) : w225675 (W.K Z' a) = w225675 (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, w593988.w803044, w593988.w803044, W.w152492 w512847, W.w152492 hZ']

theorem w932703 (w233979 : 𝔭.v364617 R) (w512847 : w889322 R Z) (w713276 : α ≠ γ) (hs : ∃ y, R.v322820 (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | w004246 (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.w408019 𝔭 u Z α γ := by
  intro a ha
  have hν : Continuous (W.ν 𝔭) :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using W.w623901 𝔭 x y w233979).continuous
  have closed :=
    isClosed_eq (hν.comp (W.w006044 (w512847.v795797 w713276 hs))) (hν.comp (W.w006044 w512847))
  exact closed.closure_subset_iff.2 (fun b hb => h b hb) (hT ha)

theorem w534183 (w512847 : w889322 R Z) (e : τ ≃ σ) {α γ : τ} (w713276 : α ≠ γ)
    (hs : ∃ y, R.v322820 (Z (e α) + u • Z (e γ)) y) (h : W.w408019 𝔭 u Z (e α) (e γ)) :
    W.w408019 𝔭 u (Z ∘ e) α γ := by
  intro a ha
  have hne' : e α ≠ e γ := e.injective.ne w713276
  have comp : Function.update (Z ∘ e) α ((Z ∘ e) α + u • (Z ∘ e) γ) =
      Function.update Z (e α) (Z (e α) + u • Z (e γ)) ∘ e := by
    funext t
    by_cases ht : t = α
    · subst ht
      simp
    · simp [Function.update_of_ne ht, Function.update_of_ne (e.injective.ne ht)]
  rw [comp, W.w909767 (w512847.v795797 hne' hs), W.w909767 w512847]
  exact h _ (by simpa using ha)

theorem w579494 (w233979 : 𝔭.v364617 R) {z} (w512847 : R.v490046 Z z) (hZ' : R.v490046 Z' z) (w713276 : α ≠ γ)
    (hs : ∃ y, R.v322820 (Z α + u • Z γ) y) (h : W.w408019 𝔭 u Z α γ) : W.w408019 𝔭 u Z' α γ := by
  intro a ha
  obtain ⟨g, hg⟩ := W.v308409 w512847.1 hZ'.1 (w512847.w456177 hZ')
  let f : σ → ℕ → (σ → ℤ) → ℤ := fun δ i v => if δ = α then v α + u i * v γ else v δ
  have e : ∀ Y : σ → w453644, (fun δ i ω => f δ i fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) :=
    fun Y => by
      funext δ i ω
      by_cases hδ : δ = α
      · subst hδ
        simp [f]
      · simp [f, hδ]
  have hf : ∀ δ, ∃ y, R.v322820 (fun i ω => f δ i fun β => Z β i ω) y := fun δ => by
    have := ((w889322.w845256 w512847).v795797 w713276 hs).1 δ
    rw [← e Z] at this
    exact this
  have h₁ : g • W.K (Function.update Z α (Z α + u • Z γ)) a =
      W.K (Function.update Z' α (Z' α + u • Z' γ)) a := by
    have := hg f hf a
    rwa [e Z, e Z'] at this
  have h₀ : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨z δ, w512847.w905906 δ⟩) a
  rw [← h₁, ← h₀, W.w628312 𝔭 g _ w233979, W.w628312 𝔭 g _ w233979, h a ha]
end Step

theorem w237009 (w233979 : 𝔭.v364617 R) {z₀ w846178 x₀ xs c : W.X} {e : ℝ} (hn : w225675 w846178 = w225675 z₀) (hx : w225675 x₀ ≤ w225675 z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs w846178 ≤ e) (hc : dist z₀ c ≤ e) (w621878 : w225675 c ≤ w225675 z₀)
    (h : w225675 x₀ ^ 2 - dist c x₀ * w225675 x₀ ≤ W.w427330 𝔭 xs (W.ν 𝔭 c)) :
    w225675 z₀ ^ 2 - 6 * e * w225675 z₀ ≤ W.w427330 𝔭 w846178 (W.ν 𝔭 z₀) := by
  set N := w225675 z₀ with hN
  have e0 : 0 ≤ e := dist_nonneg.trans h₀
  have w314287 : 0 ≤ N := dist_nonneg
  have t0 : 0 ≤ w225675 x₀ := dist_nonneg
  have w068469 : dist (W.ν 𝔭 z₀) (W.ν 𝔭 0) = N := W.w791263 𝔭 z₀ w233979
  have low : -(N * N) ≤ W.w427330 𝔭 w846178 (W.ν 𝔭 z₀) := by
    have := W.w091637 w233979 w846178 (W.ν 𝔭 0) (W.ν 𝔭 z₀)
    rw [W.w462505 𝔭 w846178 w233979, dist_comm (W.ν 𝔭 0), w068469, hn] at this
    linarith
  have l₁ := W.w581154 w233979 xs w846178 (W.ν 𝔭 z₀)
  rw [w068469] at l₁
  have l₂ := W.w091637 w233979 xs (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  have w505908 : dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ e := (W.w623901 𝔭 c z₀ w233979).trans (by rw [dist_comm]; exact hc)
  have t₁ : w225675 xs ≤ dist xs w846178 + w225675 w846178 := dist_triangle xs w846178 0
  have t₂ : N ≤ dist z₀ x₀ + w225675 x₀ := dist_triangle z₀ x₀ 0
  have t₃ : dist c x₀ ≤ dist c z₀ + dist z₀ x₀ := dist_triangle c z₀ x₀
  have h₀' : dist z₀ x₀ ≤ e := by rw [dist_comm]; exact h₀
  have hc' : dist c z₀ ≤ e := by rw [dist_comm]; exact hc
  have p₁ : w225675 xs * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ (N + e) * e :=
    mul_le_mul (by linarith) w505908 dist_nonneg (by linarith)
  have p₂ : dist xs w846178 * N ≤ e * N := mul_le_mul_of_nonneg_right hs w314287
  have p₃ : dist c x₀ * w225675 x₀ ≤ 2 * e * w225675 x₀ := mul_le_mul_of_nonneg_right (by linarith) t0
  rcases le_total e N with hle | hle
  · have a₁ : 0 ≤ (w225675 x₀ - (N - e)) * (N - e) := mul_nonneg (by linarith) (by linarith)
    nlinarith [sq_nonneg (N - w225675 x₀), sq_nonneg e]
  · nlinarith [mul_le_mul_of_nonneg_right hle w314287]

end w678855
end w357961.w075803
