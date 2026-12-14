module

public import P.M30288
import P.M69925
import P.M04281
import P.M58270

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace w357961.v174784

open w826812 in
theorem w872582 (I : Finset w656522) (E : Finset ℝ) (J : w473935 w656522) (w081924 : w597304 I E J)
    (hdiag : w700316 I E J) (P : Finset ℕ) (hP : ∀ ℓ ∈ P, ℓ.Prime) (q : ℕ → w473935 w656522)
    (hq : ∀ ℓ ∈ P, w079664 I E (q ℓ) J ℓ ∧ w807630 I E (q ℓ) ∧ w306711 I E (q ℓ))
    (w254445 : w679511 I E J P q) :
    ∃ Δ : ℕ → w473935 w656522, (∀ ℓ ∈ P, w079664 I E (Δ ℓ) J ℓ ∧ w597304 I E (Δ ℓ) ∧ w700316 I E (Δ ℓ)) ∧
      w679511 I E J P Δ := by
  classical
  have hm : ∀ ℓ ∈ P, w676393 I E (q ℓ) := fun ℓ h => (hq ℓ h).1.mono
  set W : ℝ := ∑ ℓ : P, Real.log ((ℓ : ℕ) : ℝ)
  have hW : W = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ : ℕ => Real.log ℓ
  have hw : ∀ ℓ : P, 0 < Real.log ((ℓ : ℕ) : ℝ) := fun ℓ =>
    Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  obtain ⟨D, hD, hB⟩ := w053218 (B := w831979 w081924 hdiag W) hw
    (fun ℓ => w511759 (q ℓ))
    (fun ℓ a b => a.v777704 fun hs => b.v777704 fun hs' => by
      simpa only [w019671, w287319 (hm ℓ ℓ.2)] using (hq ℓ ℓ.2).2.1 _ _ hs hs')
    (fun ℓ a => a.v777704 fun hs => by
      simpa only [w019671, w287319 (hm ℓ ℓ.2)] using (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => a.v777704 fun hs => by
      obtain ⟨x, β, hx, hrel⟩ := w826812.w859952 hs
      refine ⟨w826812.v500975 (w120854 hx β), ∑ j, β j,
        ⟨⟨w120854 hx β⟩, rfl, w814187 hdiag hx β⟩, fun ℓ => ?_, fun ℓ => hrel _ (hm ℓ ℓ.2)⟩
      rw [w287319 (hm ℓ ℓ.2)]
      exact ((hq ℓ ℓ.2).1.le _ (w120854 hx β)).trans_eq (hdiag x β hx))
    (fun x hx => by
      obtain ⟨a, ha, h⟩ := hx
      rw [ha]
      exact (w578240.1 w254445 a.s a.valid x.2 (hW ▸ h)).trans_eq ((sum_coe_sort P _).symm.trans
        (sum_congr rfl fun ℓ _ => by rw [w287319 (hm ℓ ℓ.2)])))
  let D' : ℕ → w263970 I E →+ ℝ := fun ℓ => if h : ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD' : ∀ ℓ (h : ℓ ∈ P), D' ℓ = D ⟨ℓ, h⟩ := fun ℓ h => dite_eq_left h
  have hΔ : ∀ ℓ ∈ P, ∀ a b c, v667774 (w511759 (q ℓ)) a b c → D' ℓ a ≤ D' ℓ b + c := fun ℓ h =>
    hD' ℓ h ▸ hD ⟨ℓ, h⟩
  have hS : w679511 I E J P fun ℓ => w188526 (D' ℓ) := w578240.2 fun s hs r hr =>
    (hB (w826812.v500975 hs, r) ⟨⟨hs⟩, rfl, hW ▸ hr⟩).trans_eq ((sum_congr rfl fun ℓ _ => by
      rw [w074346 _ hs, hD' ℓ ℓ.2]).trans (sum_coe_sort P fun ℓ => Real.log ℓ * w188526 (D' ℓ) s))
  refine ⟨_, fun ℓ h => ⟨w631929 (hΔ ℓ h) (hq ℓ h).1 (hq ℓ h).2.1, w114916 _,
    fun x β hx => ?_⟩, hS⟩
  have hd := w120854 hx β
  refine w583979 hw (t := fun ℓ : P => w188526 (D' ℓ) (w911996.v930599 x β)) (fun ℓ => ?_) ?_ ⟨ℓ, h⟩
  · exact ((w291948 (hΔ ℓ ℓ.2) (hm ℓ ℓ.2) (hq ℓ ℓ.2).2.1 hd).trans
      ((hq ℓ ℓ.2).1.le _ hd)).trans_eq (hdiag x β hx)
  · exact (w578240.1 hS _ hd (W * ∑ j, β j) (hW ▸ w814187 hdiag hx β)).trans_eq
      (sum_coe_sort P _).symm

end w357961.v174784
