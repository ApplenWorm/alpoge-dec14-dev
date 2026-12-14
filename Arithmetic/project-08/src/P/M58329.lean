module
public import P.M78556

@[expose] public section

namespace w439130.v262029.v131027

open w351061 w387988 NumberField Real Module UpperHalfPlane
open scoped MatrixGroups ModularForm Classical

namespace w724388

private def w008360 (m : ℕ) : ℕ := 2 ^ m

private lemma w908621 (m : ℕ) (h : 5 ≤ m) : 20 ≤ w008360 m :=
  (by norm_num : 20 ≤ 2 ^ 5).trans (Nat.pow_le_pow_right (by norm_num) h)

private lemma w914192 : 20 ≤ w336002 := w908621 (2 ^ 160) (by norm_num)

private lemma w919379 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    w082244 ρ S (fun y => c * φ y) x = c * w082244 ρ S φ x := by
  simp only [w082244, w849359, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

private lemma w249738 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (S : Finset SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    w082244 ρ S (fun y => φ y * c) x = w082244 ρ S φ x * c := by
  simp only [w082244, w849359, Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun y _ => ?_
  ring

end w724388

open w724388 in
theorem w560788 : w724388 := by
  intro w147444 w791746 w596324 w670835 w649938 w251088 w555251 w124840 w840653 hMod hInt w272167 w839021
    F _ _ W p n s k _ κ ρ H ι τ μ f ζ hΔ w285666 hType hκ hρ hμ hf hζ w779677 w713276
  have w739633 : 20 ≤ p := w914192.trans w285666
  obtain ⟨L, _, _, _, w699161, z, hcyc, w119278, hz⟩ := w147444 F p ρ H ι f ζ hρ hζ w779677
  have w990265 : (fun y => ι (f y)) = fun y => μ ^ k * w349535 κ s τ y := funext hf
  have w721131 : w068380 W p s k κ ρ (Finset.univ.filter (· ∈ H)) z := by
    refine ⟨w699161, τ, μ, ?_, fun x => ?_⟩
    · rw [w119278, w119278]
      exact hμ
    · rw [hz x, w990265, w919379]
  obtain ⟨x, hx⟩ : ∃ x, w082244 ρ (Finset.univ.filter (· ∈ H)) (w453003 κ τ) x ≠ 0 := by
    by_contra h
    push Not at h
    exact w713276 (funext h)
  have hzx : z x ≠ 0 := by
    intro h0
    have h1 := hz x
    rw [h0, map_zero, w990265, w919379] at h1
    have h2 : w082244 ρ (Finset.univ.filter (· ∈ H)) (w349535 κ s τ) x =
        w082244 ρ (Finset.univ.filter (· ∈ H)) (w453003 κ τ) x * ModularForm.eta τ ^ s :=
      w249738 ρ _ _ _ x
    rw [h2] at h1
    exact mul_ne_zero (pow_ne_zero _ hμ.1) (mul_ne_zero hx (pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)))
      h1.symm
  have w674138 := w596324 hInt (w791746 hMod (w649938 hMod))
  have w926984 := w670835 hMod w272167 w839021 (w649938 hMod) w251088 w555251 w124840 w840653
  exact ⟨L, inferInstance, inferInstance, inferInstance, z x, hcyc, hzx,
    fun w => w674138 F W p n s k κ ρ _ L z hΔ w739633 hType hκ hρ hcyc w721131 w x,
    fun σ => w926984 F W p n s k κ ρ _ L z hΔ w285666 hType hκ hρ w721131 σ x⟩

end w439130.v262029.v131027
