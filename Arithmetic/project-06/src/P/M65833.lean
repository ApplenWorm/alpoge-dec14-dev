module
public import P.M89751
public import P.M90049
public import P.M88644
public import P.M94691

@[expose] public section

noncomputable section
namespace w439130.w777336
open MvPolynomial w439130.V w439130.V.w618655 w439130.v875870 w439130.w534333 w439130.w056610.w637777

namespace w881213

theorem w468220 {a g g' : ℕ} {K : Type} [Field K] [CharZero K] {n : ℕ} {z : Fin n → K} (h : g ≤ g')
    (hz : w589514 a g z) : w589514 a g' z := by
  obtain ⟨hi, hn, s, hs, w, hw, hgen⟩ := hz
  exact ⟨hi, hn, s, hs, w, fun l => w968506 h (hw l), hgen⟩

end w881213

open w439130.w534333.w881213 in
theorem w172954 : w881213 := by
  intro w045178 w184031 a G G' w878374 w845122 hSA g K _ _ O n z D c w477261 hD hz hc hcs w144612 w254445
  have hG : w733139 a G := w878374.1
  obtain ⟨H, w152520, w954584, w528251⟩ := hcs
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = optionEquivLeft ℤ (Fin n) H := ⟨_, rfl⟩
  have w307765 : Q ≠ 0 := by
    rw [hQ]
    exact fun h => w152520 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, w808703, -⟩ := w951798 (Fin n) (Fin n) g g 0 0
  have w080625 : v992012 g Q.trailingCoeff := hQ ▸ (w808703 H w954584).2 _
  have hc0 : Q.trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp w307765
  have w798831 := w832260 hz hc w144612 (hQ ▸ (w632158 z c H).symm.trans w528251)
  obtain ⟨p, i, hpb, -, w710571, hpu⟩ := w045178 K O n g z Q.trailingCoeff hz hc0 w080625 w798831
  obtain ⟨-, -, -, -, -, -, -, -, hpd, -⟩ := w951798 (Fin n) (Fin n) (g * g + g) (g * g + g) p 0
  obtain ⟨z', hz'⟩ : ∃ z', z' = Function.update z i (aeval z p) := ⟨_, rfl⟩
  have w083319 : v511422 D z' = aeval z (pderiv i p) := by rw [hz', (w184031 K n D z).1 hD i, v201910 hD]
  have w813916 : O.valuation (v511422 D z') = 1 := w083319 ▸ hpu
  have w751416 : v511422 D z' ≠ 0 := fun h => by rw [h, map_zero] at w813916; exact zero_ne_one w813916
  obtain ⟨w148015, D', hD', hchain⟩ := (w184031 K n D z').2 w751416
  obtain ⟨g₁, hg₁⟩ : ∃ g₁, g₁ = 2 * (g * g + g) + 3 := ⟨_, rfl⟩
  have w567135 : g₁ ≤ G g := by
    have h4 : 4 * (g * g + g + g + 1) ≤ G g :=
      hG.w522362 (i := 0) (show g ≤ a + g by omega) (show g ≤ a + g by omega)
    omega
  have w873896 : g₁ ≤ G' g := w567135.trans (show G^[1] g ≤ G' g from w878374.le (by norm_num) le_rfl)
  have w619423 : G (G (G g₁)) ≤ G' g :=
    (hG.mono (hG.mono (hG.mono w567135))).trans (show G^[4] g ≤ G' g from w878374.le (by norm_num) le_rfl)
  have hpz : w854558 g₁ z (aeval z p) := w968506 (by omega) (w297648 z hpb)
  have w441784 : w854558 g₁ z (aeval z (pderiv i p)) := w968506 (by omega) (w297648 z (hpd hpb i))
  have w721131 : ∀ l, w854558 g₁ z (z l) := fun l => w968506 (by omega) (w254019 z l)
  have w730278 : ∀ l, w854558 g₁ z (z' l) := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using hpz
    · simpa [hz', Function.update_apply, hl] using w721131 l
  have w376300 : ∀ l, z' l ∈ O := by
    intro l
    rcases eq_or_ne l i with rfl | hl
    · simpa [hz'] using w713358 hz p
    · simpa [hz', Function.update_apply, hl] using hz.2 l
  obtain ⟨w487726, w795422⟩ := w845122 g₁ K n z z' (w881213.w468220 (by omega) w477261) w148015 w730278
  have w493664 : ∀ x ∈ O, w854558 (G (G g₁)) z' x → ∀ j, D' j x ∈ O := by
    intro x hx hxs j
    have hxz : w854558 (G (G (G g₁))) z x := (w795422 (G (G g₁)) (hG.w016201 2 g₁) x).2 hxs
    have w023342 : ∀ l, Function.update z' j x l ∈ O ∧ w854558 (G' g) z (Function.update z' j x l) := by
      intro l
      rcases eq_or_ne l j with rfl | hl
      · simpa using ⟨hx, w968506 w619423 hxz⟩
      · simpa [Function.update_apply, hl] using ⟨w376300 l, w968506 w873896 (w730278 l)⟩
    have hmem : v511422 D (Function.update z' j x) ∈ O := w604350 D fun l k => w254445 _ (w023342 l).1 (w023342 l).2 k
    have hinv : (v511422 D z')⁻¹ ∈ O := (O.valuation_le_one_iff _).mp (by rw [map_inv₀, w813916, inv_one])
    have h3 : D' j x = v511422 D (Function.update z' j x) * (v511422 D z')⁻¹ := by
      rw [← (w184031 K n D' z').1 hD' j x, hchain, mul_inv_cancel_right₀ w751416]
    rw [h3]
    exact mul_mem hmem hinv
  have w684042 : O.valuation (z' i) < 1 := by simpa [hz'] using w710571
  obtain ⟨O', w157548, hstab, hdom⟩ := hSA (G g₁) K O n z' D' i w487726 hD' ⟨hz.1, w376300⟩ w684042 w493664
  have hto : ∀ x, w854558 g₁ z x → w854558 (G g₁) z' x := fun x hx => (w795422 g₁ le_rfl x).1 hx
  refine ⟨O', w157548, fun j x hx => ?_, fun x hx => hdom x (hto x (w968506 (by omega) hx))⟩
  have w251112 : ∀ l, z l ∈ O' := fun l => (hdom (z l) (hto _ (w721131 l))).1 (hz.2 l)
  have w023342 : ∀ l, Function.update z j x l ∈ O' := by
    intro l
    rcases eq_or_ne l j with rfl | hl
    · simpa using hx
    · simpa [Function.update_apply, hl] using w251112 l
  have hmem : v511422 D' (Function.update z j x) ∈ O' := w604350 D' fun l k => hstab k _ (w023342 l)
  have w028842 : v511422 D z' ∈ O' := by rw [w083319]; exact (hdom _ (hto _ w441784)).1 (w713358 hz _)
  rw [← (w184031 K n D z).1 hD j x, hchain]
  exact mul_mem hmem w028842

end w439130.w777336
