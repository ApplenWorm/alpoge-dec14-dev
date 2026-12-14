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
  refine (w913560.w460051 (h.w905906 α) (V := Z ∘ fun _ : Unit => γ) (fun _ => h.1 γ) (h.w393140 α _ fun _ => w713276.symm)
    (fun i v => u i * v ()) ⟨1, ?_⟩).1
  refine w913560.w045432.mono' (h.w905906 γ).v746011 (.of_forall fun _ => MeasureTheory.measureReal_nonneg) ?_
  filter_upwards [hu, w913560.w508728.eventually_gt_atTop 0] with i hi w513829
  refine MeasureTheory.measureReal_mono fun ω hω => ?_
  rw [Set.mem_ofPred_eq, ← not_le] at hω ⊢
  refine fun small => hω ?_
  rw [Int.cast_mul, abs_mul, one_mul, le_div_iff₀' w513829, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_left small (by positivity)).trans hi

namespace w678855
variable {R : w913560} (W : w678855 R) {𝔭 : v921748} {σ τ : Type} [Fintype σ] [Fintype τ] {Z Z' : σ → w453644}

def w760516 (𝔭 : v921748) (x z : W.X) : Prop := ∀ p, W.w427330 𝔭 x p + W.w427330 𝔭 z p ≤ W.w427330 𝔭 (x ⊞ z) p

theorem w156190 (w233979 : 𝔭.v364617 R) {x z : W.X} {ς : ℝ≥0} (w772462 : 0 < ς) (h : W.w760516 𝔭 x (ς • z)) :
    W.v811181 𝔭 z x ≤ ς * (w225675 z ^ 2 / 2) := by
  have col := h (W.ν 𝔭 x)
  have self := W.w352727 w233979 1 x
  have w994276 := W.w091637 w233979 (x ⊞ ς • z) (W.ν 𝔭 x) (W.ν 𝔭 0)
  have norm := w593988.w666272 x (ς • z)
  rw [one_smul, NNReal.coe_one, one_mul] at self
  rw [W.w462505 _ _ w233979, W.w791263 _ _ w233979] at w994276
  rw [← w593988.w803044, ← w593988.w803044, ← w593988.w803044, w593988.w889675, w593988.w760490] at norm
  rw [W.w110835 _ _ _ _ w233979, self] at col
  refine le_of_mul_le_mul_left ?_ (NNReal.coe_pos.2 w772462)
  rw [v811181]
  nlinarith [sq_nonneg (w225675 (x ⊞ ς • z) - w225675 x)]

theorem w315813 (w233979 : 𝔭.v364617 R) (w512847 : w889322 R Z) {T : Set (σ × Fin R.n → ℝ≥0)} (hT : Dense T)
    (h : ∀ a ∈ T, ∀ b ∈ T, W.w760516 𝔭 (W.K Z a) (W.K Z b)) (a b) : W.w760516 𝔭 (W.K Z a) (W.K Z b) := fun p => by
  have w427330 : Continuous fun x => W.w427330 𝔭 x p := (W.w139259 w233979).comp (continuous_id.prodMk continuous_const)
  have fst := (W.w006044 w512847).comp (continuous_fst (Y := σ × Fin R.n → ℝ≥0))
  have snd := (W.w006044 w512847).comp (continuous_snd (X := σ × Fin R.n → ℝ≥0))
  exact closure_minimal (fun c hc => h c.1 hc.1 c.2 hc.2 p)
    (isClosed_le ((w427330.comp fst).add (w427330.comp snd)) (w427330.comp (w593988.w327532.comp (fst.prodMk snd))))
    (hT.prod hT (a, b))

theorem w058152 (w233979 : 𝔭.v364617 R) (w512847 : w889322 R Z) (h : ∀ a b, W.w760516 𝔭 (W.K Z a) (W.K Z b)) :
    W.v599355 𝔭 (Set.range (W.K Z)) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  refine le_antisymm ?_ (W.w522736 w233979 _ _)
  have lim : Tendsto (fun ς : ℝ≥0 => (ς : ℝ) * (w225675 (W.K Z b) ^ 2 / 2)) (𝓝[>] 0) (𝓝 0) :=
    ((NNReal.continuous_coe.mul continuous_const).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ς w772462 => W.w156190 w233979 w772462 ?_)
  rw [← W.w340089 w512847]
  exact h _ _

theorem w033341 (w233979 : 𝔭.v364617 R) {g : w675311} (hg : ∀ a, g • W.K Z a = W.K Z' a)
    (h : W.v599355 𝔭 (Set.range (W.K Z))) : W.v599355 𝔭 (Set.range (W.K Z')) := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  rw [← hg, ← hg, W.w254240 w233979]
  exact h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩

theorem w265937 (w512847 : w889322 R Z) (e : τ ≃ σ) (h : W.v599355 𝔭 (Set.range (W.K Z))) :
    W.v599355 𝔭 (Set.range (W.K (Z ∘ e))) := by
  have sub : Set.range (W.K (Z ∘ e)) ⊆ Set.range (W.K Z) := by
    rintro _ ⟨a, rfl⟩
    exact ⟨fun p => a (e.symm p.1, p.2), by simpa using (W.w460050 w512847 e fun p => a (e.symm p.1, p.2)).symm⟩
  exact fun x hx z hz => h x (sub hx) z (sub hz)

theorem w993305 (w233979 : 𝔭.v364617 R) {z} (w512847 : R.v490046 Z z) (hZ' : R.v490046 Z' z)
    (h : W.v599355 𝔭 (Set.range (W.K Z))) : W.v599355 𝔭 (Set.range (W.K Z')) := by
  obtain ⟨g, hg⟩ := W.v308409 w512847.1 hZ'.1 (w512847.w456177 hZ')
  exact W.w033341 w233979 (hg (fun α _ v => v α) fun α => ⟨_, w512847.w905906 α⟩) h

theorem w788477 {Z : Fin 2 → w453644} {z} (w512847 : R.v490046 Z z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i)) : w889322 R ![Z 0 + Z 1, Z 0] := by
  have size : R.v322820 (Z 0 + (1 : v998482) • Z 1) (z 0) := w512847.w987027 zero_ne_one (by simpa using hz)
  have w381272 := (w889322.w845256 w512847).w381272 (α := 1) (γ := 0) one_ne_zero (β := 1) (χ := 1) (w913560.w058786 1)
    (.of_forall fun _ => one_ne_zero) ⟨z 0, by rwa [add_comm, one_smul _ (Z 0)]⟩
  convert w381272.comp (Equiv.swap 0 1).toEmbedding using 1
  funext α
  fin_cases α <;> simp [add_comm]

theorem w755599 (w233979 : 𝔭.v364617 R) {Z Z' : Fin 2 → w453644} {z} (w512847 : R.v490046 Z z) (hZ' : R.v490046 Z' z)
    (hz : ∀ᶠ i in (R.U : Filter ℕ), R.J i * Real.exp (z 1 i) ≤ Real.exp (z 0 i))
    (h : W.v599355 𝔭 (Set.range (W.K ![Z 0 + Z 1, Z 0]))) : W.v599355 𝔭 (Set.range (W.K ![Z' 0 + Z' 1, Z' 0])) := by
  obtain ⟨g, hg⟩ := W.v308409 w512847.1 hZ'.1 (w512847.w456177 hZ')
  have form : ∀ Y : Fin 2 → w453644, (fun γ i ω => ![fun _ v => v 0 + v 1, fun _ (v : Fin 2 → ℤ) => v 0] γ i
      fun α => Y α i ω) = ![Y 0 + Y 1, Y 0] := fun Y => by
    funext γ
    fin_cases γ <;> rfl
  have move := hg ![fun _ v => v 0 + v 1, fun _ v => v 0] (by
    simpa only [fun γ => congrFun (form Z) γ] using (w788477 w512847 hz).1)
  rw [form, form] at move
  exact W.w033341 w233979 move h

section Step
variable [DecidableEq σ] [DecidableEq τ] {α γ : σ} {u : v998482}

def w408019 (𝔭 : v921748) (u : v998482) (Z : σ → w453644) (α γ : σ) : Prop :=
  ∀ a, w004246 (fun j => a (α, j)) (fun j => a (γ, j)) →
    W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)

theorem w889322.v795797 (w512847 : w889322 R Z) (w713276 : α ≠ γ) (hs : ∃ y, R.v322820 (Z α + u • Z γ) y) :
    w889322 R (Function.update Z α (Z α + u • Z γ)) := by
  simpa only [one_smul] using w512847.w381272 w713276 (β := 1) (χ := u) (w913560.w058786 1) (.of_forall fun _ => one_ne_zero)
    (by simpa only [one_smul] using hs)

omit [DecidableEq σ] in
theorem w679757 (w512847 : w889322 R Z) (hZ' : w889322 R Z') (a) : w225675 (W.K Z' a) = w225675 (W.K Z a) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, w593988.w803044, w593988.w803044, W.w152492 w512847, W.w152492 hZ']

theorem w932703 (w233979 : 𝔭.v364617 R) (w512847 : w889322 R Z) (w713276 : α ≠ γ) (hs : ∃ y, R.v322820 (Z α + u • Z γ) y)
    {T : Set (σ × Fin R.n → ℝ≥0)} (hT : {a | w004246 (fun j => a (α, j)) fun j => a (γ, j)} ⊆ closure T)
    (h : ∀ a ∈ T, W.ν 𝔭 (W.K (Function.update Z α (Z α + u • Z γ)) a) = W.ν 𝔭 (W.K Z a)) :
    W.w408019 𝔭 u Z α γ := fun _ ha => by
  have ν : Continuous (W.ν 𝔭) := (LipschitzWith.mk_one fun x y => W.w623901 𝔭 x y w233979).continuous
  exact closure_minimal h
    (isClosed_eq (ν.comp (W.w006044 (w512847.v795797 w713276 hs))) (ν.comp (W.w006044 w512847))) (hT ha)

theorem w534183 (w512847 : w889322 R Z) (e : τ ≃ σ) {α γ : τ} (w713276 : α ≠ γ)
    (hs : ∃ y, R.v322820 (Z (e α) + u • Z (e γ)) y) (h : W.w408019 𝔭 u Z (e α) (e γ)) :
    W.w408019 𝔭 u (Z ∘ e) α γ := fun a ha => by
  have step := h (fun p => a (e.symm p.1, p.2)) (by simpa using ha)
  rw [← W.w460050 w512847 e, ← W.w460050 (w512847.v795797 (e.injective.ne w713276) hs) e,
    Function.update_comp_eq_of_injective _ e.injective] at step
  simpa using step

theorem w579494 (w233979 : 𝔭.v364617 R) {z} (w512847 : R.v490046 Z z) (hZ' : R.v490046 Z' z) (w713276 : α ≠ γ)
    (hs : ∃ y, R.v322820 (Z α + u • Z γ) y) (h : W.w408019 𝔭 u Z α γ) : W.w408019 𝔭 u Z' α γ := fun a ha => by
  obtain ⟨g, hg⟩ := W.v308409 w512847.1 hZ'.1 (w512847.w456177 hZ')
  have form : ∀ Y : σ → w453644, (fun δ i ω => (fun δ i (v : σ → ℤ) => if δ = α then v α + u i * v γ else v δ) δ i
      fun β => Y β i ω) = Function.update Y α (Y α + u • Y γ) := fun Y => by
    funext δ i ω
    by_cases hδ : δ = α <;> simp [hδ]
  have move := hg (fun δ i v => if δ = α then v α + u i * v γ else v δ) (by
    simpa only [← form Z] using ((w889322.w845256 w512847).v795797 w713276 hs).1) a
  have w118672 : g • W.K Z a = W.K Z' a := hg (fun δ _ v => v δ) (fun δ => ⟨_, w512847.w905906 δ⟩) a
  rw [form, form] at move
  rw [← move, ← w118672, W.w628312 _ _ _ w233979, W.w628312 _ _ _ w233979, h a ha]
end Step

theorem w237009 (w233979 : 𝔭.v364617 R) {z₀ w846178 x₀ xs c : W.X} {e : ℝ} (hn : w225675 w846178 = w225675 z₀) (hx : w225675 x₀ ≤ w225675 z₀)
    (h₀ : dist x₀ z₀ ≤ e) (hs : dist xs w846178 ≤ e) (hc : dist z₀ c ≤ e) (w621878 : w225675 c ≤ w225675 z₀)
    (h : w225675 x₀ ^ 2 - dist c x₀ * w225675 x₀ ≤ W.w427330 𝔭 xs (W.ν 𝔭 c)) :
    w225675 z₀ ^ 2 - 6 * e * w225675 z₀ ≤ W.w427330 𝔭 w846178 (W.ν 𝔭 z₀) := by
  have he : 0 ≤ e := dist_nonneg.trans hc
  have hz : 0 ≤ w225675 z₀ := dist_nonneg
  have low : w225675 z₀ - e ≤ w225675 x₀ := by
    linarith [dist_triangle_left z₀ 0 x₀]
  have w305471 : dist c x₀ * w225675 x₀ ≤ 2 * e * w225675 z₀ :=
    mul_le_mul (by linarith [dist_triangle_left c x₀ z₀, dist_comm x₀ z₀]) hx dist_nonneg (by positivity)
  have w354970 := W.w581154 w233979 xs w846178 (W.ν 𝔭 c)
  have point := W.w091637 w233979 w846178 (W.ν 𝔭 c) (W.ν 𝔭 z₀)
  rw [W.w791263 _ _ w233979] at w354970
  rw [hn] at point
  have e₁ : dist xs w846178 * w225675 c ≤ e * w225675 z₀ := mul_le_mul hs w621878 dist_nonneg he
  have e₂ : w225675 z₀ * dist (W.ν 𝔭 c) (W.ν 𝔭 z₀) ≤ w225675 z₀ * e :=
    mul_le_mul_of_nonneg_left ((W.w623901 𝔭 c z₀ w233979).trans ((dist_comm c z₀).trans_le hc)) hz
  nlinarith [sq_nonneg (w225675 x₀ - w225675 z₀), mul_le_mul_of_nonneg_left low hz]

end w678855
end w357961.w075803
