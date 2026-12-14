module
public import P.M12412
public import P.M93377
public import P.M89899
public import P.M59696
public import P.M51497

@[expose] public section

noncomputable section
namespace w439130.v875870.w753611
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328
  w439130.V.w052580 w667230

variable {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ}

private theorem w263136 {G : ℕ → ℕ} (hG : w767388 G) (hS : v074912.v602443 G) {n : ℕ}
    {K F : Type} [Field K] [CharZero K] [Field F] {y : Fin n → K} (hy : AlgebraicIndependent ℚ y)
    {z : v294081 K F} {g : ℕ} (hz : w845992 (G g) y z) {a b : K} (ha : w854558 g y a)
    (hb : w854558 g y b) (ha0 : a ≠ 0) (w055743 : b ≠ 0) :
    a / b ∈ z.A ∧ z.val (a / b) = z.val a / z.val b := by
  obtain ⟨w772803, -, -, -⟩ := v422543 hG hS hy hz ha ha0
  obtain ⟨-, w203463, hbv, -⟩ := v422543 hG hS hy hz hb w055743
  rw [div_eq_mul_inv]
  exact ⟨z.A.mul_mem w772803 w203463, by rw [v939105 z w772803 w203463, hbv, div_eq_mul_inv]⟩

private theorem w556477 {G : ℕ → ℕ} (hG : w767388 G) (g : ℕ) :
    g ≤ w983284 G g ∧ G (G g) ≤ w983284 G g ∧ G (G (G g)) ≤ w983284 G g ∧
      G g ≤ G (w983284 G g) := by
  obtain ⟨h1, h2, -⟩ := w169921 hG (fun _ _ => 0) g 0
  have h3 := w424165 hG (G (G g))
  exact ⟨by omega, by omega, h2, hG.1 (by omega)⟩

theorem w453219 (w205450 : w893318) (hFE : w179014) (hCF : w127531)
    {G : ℕ → ℕ} (hG : w767388 G) (hS : v074912.v602443 G) (w732912 : w460461 G) {g : ℕ}
    (𝒜 : V.v420879 q s) (h𝒜 : 𝒜.v074912 g) (w107538 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (w197245 : ∀ a b, w107538 b (𝒜.τ a) = if a = b then 1 else 0) {K : V.v211053} {φ κ : V.K}
    {i : Fin (q + 1)} (hK : K.w943873 (φ • v633096 𝒜.τ)) (hφ : w854558 g 𝒜.τ φ)
    (hκ : 𝒜.w148481 g K i κ) (hU : ∃ x, x ∈ (𝒜.U i).1) {F : Type} [Field F] [NumberField F]
    (z : v294081 V.K F) (hz : w845992 (G (w983284 G g)) 𝒜.τ z) (w : w877358 F)
    (hb : ∀ j, w.norm (z.val (𝒜.t i j)) ≤ w.bound (v038148 (w983284 G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, w854558 (G (w983284 G g)) 𝒜.τ (u l)) ∧
      (w300384 𝒜 w107538).w965591 u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ)) ≤
        Real.log (w.norm (z.val ((w300384 𝒜 w107538).w965591 u))) - w625083 w (z.val ∘ u) +
          Real.log (w.bound (v038148 (G (w983284 G g)))) := by
  obtain ⟨hg1, w633919, -, w048693⟩ := w556477 hG g
  have w018247 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have w336326 : κ ≠ 0 := w049252 hU hκ.1
  have hsize : w854558 (G (G g)) 𝒜.τ (κ / φ) :=
    (w730892 hG hS 𝒜.independent hκ.2 hφ hφ).1
  have w107972 :=
    (w263136 hG hS 𝒜.independent (w584223 w048693 hz) hκ.2 hφ w336326 w018247).2
  obtain ⟨u, hu, w513829, hle⟩ :=
    w732912 (w983284 G g) (w300384 𝒜 w107538) (w247776 𝒜) s (𝒜.t i) (κ / φ)
    (w413701 h𝒜 (w169921 hG (fun _ _ => 0) g 0).1 w107538)
    (w401419 𝒜 w107538 w197245)
    (le_trans (by have := h𝒜.1; omega) hg1) (fun j => w968506 hg1 (h𝒜.2 i j))
    (w968506 w633919 hsize)
    (fun O hO => w863058 hFE w205450 hCF 𝒜 w107538 w197245 hK hκ.1 hU O hO) F z w
    hz hb
  refine ⟨u, hu, w513829, ?_⟩
  rw [← w107972]
  exact hle

theorem w319655 {G : ℕ → ℕ} (hG : w767388 G) (hS : v074912.v602443 G) (w050874 : w668134 G)
    (w786050 : w780227 G) {g : ℕ} (𝒜 : V.v420879 q s) (h𝒜 : 𝒜.v074912 g)
    (w107538 : Basis (Fin V.dim) V.K (Derivation ℚ V.K V.K))
    (w197245 : ∀ a b, w107538 b (𝒜.τ a) = if a = b then 1 else 0)
    {K D : V.v211053} {φ κ h : V.K} {i : Fin (q + 1)} (hK : K.w943873 (φ • v633096 𝒜.τ))
    (hφ : w854558 g 𝒜.τ φ) (hκ : 𝒜.w148481 g K i κ) (hU : ∃ x, x ∈ (𝒜.U i).1)
    (hD : D.w417471)
    (hh : 𝒜.w148481 g D i h) {F : Type} [Field F] [NumberField F] (z : v294081 V.K F)
    (hz : w845992 (G (w983284 G g)) 𝒜.τ z) (w : w877358 F)
    (hb : ∀ j, w.norm (z.val (𝒜.t i j)) ≤ w.bound (v038148 (w983284 G g))) :
    ∃ u : Fin V.dim → V.K, (∀ l, w854558 (w983284 G g) 𝒜.τ (u l)) ∧
      (w300384 𝒜 w107538).w965591 u ≠ 0 ∧
      -Real.log (w.norm (z.val κ / z.val φ * z.val h)) ≤
        Real.log (w.norm (z.val ((w300384 𝒜 w107538).w965591 u))) +
          Real.log (w.bound (v038148 (G (w983284 G g)))) := by
  obtain ⟨hg1, w633919, w851069, w048693⟩ := w556477 hG g
  have w018247 : φ ≠ 0 := fun h0 => hK.1 (by rw [h0, zero_smul])
  have w336326 : κ ≠ 0 := w049252 hU hκ.1
  have w767044 : h ≠ 0 := w049252 hU hh.1
  have w931373 := w584223 w048693 hz
  have hsize : w854558 (G (G (G g))) 𝒜.τ (κ / φ * h) :=
    (w730892 hG hS 𝒜.independent hκ.2 hφ hh.2).2
  obtain ⟨w004919, hq⟩ := w263136 hG hS 𝒜.independent w931373 hκ.2 hφ w336326 w018247
  obtain ⟨w147219, -, -, -⟩ := v422543 hG hS 𝒜.independent w931373 hh.2 w767044
  have w107972 : z.val (κ / φ * h) = z.val κ / z.val φ * z.val h := by
    rw [v939105 z w004919 w147219, hq]
  have hfr : w849446 (w983284 G g) 𝒜.τ w107538 (𝒜.t i) (κ / φ * h) :=
    w548642 (by have := w424165 hG (G g); omega)
      (w050874 g k V q s 𝒜 w107538 K D φ κ h i h𝒜 w197245 hU hK hκ.1 hD hh)
  obtain ⟨u, hu, w513829, hle⟩ :=
    w786050 (w983284 G g) (w300384 𝒜 w107538) (w247776 𝒜) s (𝒜.t i) (κ / φ * h)
    (w413701 h𝒜 (w169921 hG (fun _ _ => 0) g 0).1 w107538)
    (w401419 𝒜 w107538 w197245)
    (le_trans (by have := h𝒜.1; omega) hg1) (fun j => w968506 hg1 (h𝒜.2 i j))
    (w968506 w851069 hsize) hfr F z w hz hb
  refine ⟨u, hu, w513829, ?_⟩
  rw [← w107972]
  exact hle

end w439130.v875870.w753611
