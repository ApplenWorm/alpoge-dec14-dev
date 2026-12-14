module
public import P.M72557

@[expose] public section

noncomputable section
namespace w439130.v875870.w753611
open w351061 NumberField Height Module w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w214750.v518328 w439130.V.w052580 w667230

theorem w211533 {e e' : ℕ} (h : e ≤ e') {σ F : Type} [CommRing F] {t : σ → F} (ht : w536890 e t) :
    w536890 e' t := by
  obtain ⟨H, hH, ⟨hd, hs⟩, w573381⟩ := ht
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right (by norm_num) h)⟩, w573381⟩

theorem w968506 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : w854558 g y x) : w854558 g' y x :=
  w211533 h hx

theorem w584223 {e e' : ℕ} (h : e ≤ e') {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : v294081 K F}
    (hz : w845992 e' y z) : w845992 e y z :=
  fun f hf => hz f (w968506 h hf)

theorem w666759 {k : Type} [Field k] [NumberField k] {V : w667230 k} {q s : ℕ} {𝒜 : V.v420879 q s} {g g' : ℕ}
    (h : g ≤ g') (h𝒜 : 𝒜.v074912 g) : 𝒜.v074912 g' :=
  ⟨h𝒜.1.trans h, fun i j => w968506 h (h𝒜.2 i j)⟩

theorem w548642 {K ι : Type} [Field K] [CharZero K] {n : ℕ} {g g' : ℕ} (h : g ≤ g') {τ : Fin n → K}
    {w107538 : Fin n → Derivation ℚ K K} {t : ι → K} {b : K} (hb : w849446 g τ w107538 t b) : w849446 g' τ w107538 t b := by
  intro O hO
  obtain ⟨u, hu, w573381⟩ := hb O hO
  exact ⟨u, fun i => w968506 h (hu i), w573381⟩

theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b + 1 ≤ G b :=
  ((by omega : b + 1 ≤ b + 2).trans (Nat.le_self_pow (by omega) _)).trans (hG.2 b)

private theorem v994837 {K F : Type} [Field K] [Field F] (z : v294081 K F) {c : K} (h : c ∈ z.A) :
    z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

theorem v939105 {K F : Type} [Field K] [Field F] (z : v294081 K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [v994837 z ha, v994837 z hb, v994837 z (mul_mem ha hb), ← map_mul]
  rfl

theorem v422543 {G : ℕ → ℕ} (hG : w767388 G) (hS : v074912.v602443 G) {n : ℕ} {K F : Type} [Field K] [CharZero K]
    [Field F] {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {z : v294081 K F} {g : ℕ} (hz : w845992 (G g) y z)
    {c : K} (hc : w854558 g y c) (h0 : c ≠ 0) :
    c ∈ z.A ∧ c⁻¹ ∈ z.A ∧ z.val c⁻¹ = (z.val c)⁻¹ ∧ z.val c ≠ 0 := by
  have hci : w854558 (G g) y c⁻¹ :=
    ((hS.1 ⟨K, Fin n, y, hy⟩ g c c hc hc).2.2.2.1 :)
  have w672386 : c ∈ z.A := hz c (w968506 ((Nat.le_succ g).trans (w424165 hG g)) hc)
  have w230230 : c⁻¹ ∈ z.A := hz _ hci
  have h1 : z.val c * z.val c⁻¹ = 1 := by
    rw [← v939105 z w672386 w230230, mul_inv_cancel₀ h0]
    rw [v994837 z (one_mem _)]
    exact map_one z.φ
  exact ⟨w672386, w230230, (inv_eq_of_mul_eq_one_right h1).symm, left_ne_zero_of_mul_eq_one h1⟩

theorem w730892 {G : ℕ → ℕ} (hG : w767388 G) (hS : v074912.v602443 G) {n : ℕ} {K : Type} [Field K] [CharZero K]
    {y : Fin n → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} {κ φ h : K} (hκ : w854558 g y κ)
    (hφ : w854558 g y φ) (hh : w854558 g y h) :
    w854558 (G (G g)) y (κ / φ) ∧ w854558 (G (G (G g))) y (κ / φ * h) := by
  let E : w198150 := ⟨K, Fin n, y, hy⟩
  have hg : g ≤ G g := (Nat.le_succ g).trans (w424165 hG g)
  have w048693 : G g ≤ G (G g) := (Nat.le_succ _).trans (w424165 hG _)
  have w096076 : w854558 (G g) y φ⁻¹ := ((hS.1 E g φ φ hφ hφ).2.2.2.1 :)
  have w157548 : w854558 (G (G g)) y (κ / φ) := by
    rw [div_eq_mul_inv]
    exact ((hS.1 E (G g) κ φ⁻¹ (w968506 hg hκ) w096076).2.1 :)
  exact ⟨w157548, ((hS.1 E (G (G g)) (κ / φ) h w157548 (w968506 (hg.trans w048693) hh)).2.1 :)⟩

end w439130.v875870.w753611
