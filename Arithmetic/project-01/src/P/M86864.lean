import P.M05467
import P.M18308
import P.M47933
import P.M59062
import P.M26454
import P.M81183
import P.M08154
import P.M10893
import P.M87741

namespace w439130.w276051.w635382
open w439130.V.w618655 w439130.V.w214750 w439130.w276051.w991617

theorem w900544 {e e' : ℕ → ℕ} (h : w291154 e e) (le : ∀ g, e g ≤ e' g) : w291154 e' e' :=
  fun g σ ν _ _ _ _ ρ h₁ h₂ F _ _ h₃ x v h₄ => (h g σ ν ρ h₁ h₂ F h₃ x v h₄).imp
    (fun ⟨H, h₀, hB, hH⟩ => ⟨H, h₀, ⟨hB.1.trans (le g), hB.2.trans (Nat.pow_le_pow_right two_pos (le g))⟩, hH⟩)
    fun k a b ha hb => (k a b ha hb).trans (add_le_add le_rfl (Nat.cast_le.2 (le g)))

theorem w902838 {K : ℕ → ℕ} (h : w767388 K) (g : ℕ) : V.w121505.w642877 g ≤ K^[99 ^ 1] g :=
  have a : 10 ^ 8 * (g + 1) ^ 3 ≤ K^[5] g := h.v904578 (h.up ((by norm_num : 10 ^ 8 ≤ 10 ^ 9).trans (h.w001703 g))
    (by omega)) (h.v049081 (h.v707039 (h.w016201 2 g) (w574652 h (by omega) le_rfl))
      (w574652 h (by omega) (by omega)))
  h.up (h.w089393 (h.w089393 (h.w089393 (h.w089393 (h.w089393 a))))) (by omega)

theorem w738248 {K : ℕ → ℕ} (h : w767388 K) : v879065.w016661 K^[99 ^ 2] :=
  v879065.w686724 _ _ (h.w059522 1 fun _ => le_rfl) (w140429 _ _ (h.w059522 0 fun _ => le_rfl))
    (w900544 V.w121505.w293031.1 (w902838 h))

theorem w290733 {K : ℕ → ℕ} (h : w767388 K) : w104254 (w126701 K) :=
  v262029.w374723.w410618.w197519 v262029.w374723.w410618.w458826 V.v878938.w448752 _ _
    (h.w059522 2 fun b => h.w111181 (by norm_num) b) (w738248 h)
    (w798481.w441173 _ _ (h.w059522 1 fun _ => le_rfl))
    (w798481.w044061 _ _ (h.w059522 1 fun _ => le_rfl))

end w439130.w276051.w635382
