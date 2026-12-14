module
public import P.M72557
public import P.M35996

@[expose] public section

noncomputable section
namespace w439130.v875870.w474686
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750

variable {τ K F : Type} [Field K] [Field F] (z : v294081 K F)

private theorem w238608 {c : K} (h : c ∈ z.A) : z.val c = z.φ ⟨c, h⟩ :=
  dite_eq_left_of_eq_true (eq_true h)

private theorem w179941 : z.val 1 = 1 := by rw [w238608 z (one_mem _)]; exact map_one z.φ

private theorem w566193 : z.val 0 = 0 := by rw [w238608 z (zero_mem _)]; exact map_zero z.φ

theorem w544671 {e g : ℕ} {y : τ → K} (hz : w845992 e y z) (hg : g ≤ e) {c : K} (hc : w854558 g y c) :
    c ∈ z.A := by
  obtain ⟨H, hH, ⟨hd, hs⟩, w573381⟩ := hc
  exact hz c ⟨H, hH, ⟨hd.trans hg, hs.trans (Nat.pow_le_pow_right (by norm_num) hg)⟩, w573381⟩

theorem v854966 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a + c) = z.val a + z.val c := by
  rw [w238608 z ha, w238608 z hc, w238608 z (add_mem ha hc), ← map_add]; rfl

theorem v939105 {a c : K} (ha : a ∈ z.A) (hc : c ∈ z.A) : z.val (a * c) = z.val a * z.val c := by
  rw [w238608 z ha, w238608 z hc, w238608 z (mul_mem ha hc), ← map_mul]; rfl

theorem v855644 {a : K} (ha : a ∈ z.A) (m : ℕ) : z.val (a ^ m) = z.val a ^ m := by
  rw [w238608 z ha, w238608 z (pow_mem ha m), ← map_pow]; rfl

theorem v122144 {a : K} (ha : a ∈ z.A) (ha' : a⁻¹ ∈ z.A) (h0 : a ≠ 0) : z.val a⁻¹ = (z.val a)⁻¹ ∧ z.val a ≠ 0 := by
  have h : z.val a * z.val a⁻¹ = 1 := by rw [← v939105 z ha ha', mul_inv_cancel₀ h0, w179941]
  exact ⟨(inv_eq_of_mul_eq_one_right h).symm, left_ne_zero_of_mul_eq_one h⟩

theorem w921950 {σ : Type} {ξ : σ → K} (hξ : ∀ i, ξ i ∈ z.A) (p : MvPolynomial σ ℤ) :
    z.val (aeval ξ p) = aeval (z.val ∘ ξ) p := by
  let w714578 : σ → z.A := fun i => ⟨ξ i, hξ i⟩
  have h1 : aeval ξ p = z.A.subtype (aeval w714578 p) := by
    simp only [aeval_def]
    rw [eval₂_comp_left, RingHom.ext_int (z.A.subtype.comp (algebraMap ℤ z.A)) (algebraMap ℤ K)]
    rfl
  have hmem : aeval ξ p ∈ z.A := by rw [h1]; exact (aeval w714578 p).2
  have h2 : (⟨aeval ξ p, hmem⟩ : z.A) = aeval w714578 p := Subtype.ext h1
  have h3 : (⇑z.φ ∘ w714578) = z.val ∘ ξ := funext fun i => (w238608 z (hξ i)).symm
  rw [w238608 z hmem, h2]
  simp only [aeval_def]
  rw [eval₂_comp_left, RingHom.ext_int (z.φ.comp (algebraMap ℤ z.A)) (algebraMap ℤ F), h3]

theorem w998336 {σ : Type} {ξ : σ → K} (hξ : ∀ i, ξ i ∈ z.A) : w440010 ξ (z.val ∘ ξ) := by
  intro f hf
  rw [← w921950 z hξ f, hf, w566193]

end w439130.v875870.w474686
