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
    (hq : ∀ ℓ ∈ P, w079664 I E (q ℓ) J ℓ ∧ w807630 I E (q ℓ) ∧ w306711 I E (q ℓ)) (w254445 : w679511 I E J P q) :
    ∃ Δ : ℕ → w473935 w656522, (∀ ℓ ∈ P, w079664 I E (Δ ℓ) J ℓ ∧ w597304 I E (Δ ℓ) ∧ w700316 I E (Δ ℓ)) ∧
      w679511 I E J P Δ := by
  classical
  have hw : ∀ ℓ : P, 0 < Real.log (ℓ : ℕ) := fun ℓ => Real.log_pos (by exact_mod_cast (hP ℓ ℓ.2).one_lt)
  have hW : ∑ ℓ : P, Real.log (ℓ : ℕ) = ∑ ℓ ∈ P, Real.log ℓ := sum_coe_sort P fun ℓ => Real.log ℓ
  have hmono : ∀ ℓ : P, w676393 I E (q ℓ) := fun ℓ => (hq ℓ ℓ.2).1.mono
  have w375690 : ∀ {ρ : Type} [Fintype ρ] [DecidableEq ρ] {x : ρ → w142571 w656522} (hx : ∀ j, v349236 I E (x j)) (β : ρ → ℝ),
      (w826812.v500975 (w120854 hx β), (∑ ℓ : P, Real.log (ℓ : ℕ)) * ∑ j, β j) ∈
        w831979 w081924 hdiag (∑ ℓ ∈ P, Real.log ℓ) ∧ ∀ ℓ : P, q ℓ (w911996.v930599 x β) ≤ ∑ j, β j := fun hx β =>
    ⟨⟨⟨w120854 hx β⟩, rfl, hW ▸ w814187 hdiag hx β⟩,
      fun ℓ => ((hq ℓ ℓ.2).1.le _ (w120854 hx β)).trans_eq (hdiag _ β hx)⟩
  obtain ⟨D, hrel, hB⟩ := w053218 (B := w831979 w081924 hdiag (∑ ℓ ∈ P, Real.log ℓ)) hw
    (fun ℓ => w511759 (q ℓ))
    (fun ℓ a b => a.v777704 fun hs => b.v777704 fun ht => by
      rw [w019671, w287319 (hmono ℓ), w287319 (hmono ℓ), w287319 (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.1 _ _ hs ht)
    (fun ℓ a => a.v777704 fun hs => by
      rw [w019671, w287319 (hmono ℓ), w287319 (hmono ℓ)]
      exact (hq ℓ ℓ.2).2.2 _ hs)
    (fun a => a.v777704 fun hs => by
      obtain ⟨x, β, hx, h⟩ := w826812.w859952 hs
      exact ⟨_, _, (w375690 hx β).1, fun ℓ => (w287319 (hmono ℓ) _).trans_le ((w375690 hx β).2 ℓ),
        fun ℓ => h _ (hmono ℓ)⟩)
    (by
      rintro ⟨_, r⟩ ⟨a, rfl, h⟩
      refine (w578240.1 w254445 _ a.valid r h).trans_eq ?_
      rw [← sum_coe_sort P]
      exact sum_congr rfl fun ℓ _ => by rw [w287319 (hmono ℓ)])
  let D' : ℕ → w263970 I E →+ ℝ := fun ℓ => if h : ℓ ∈ P then D ⟨ℓ, h⟩ else 0
  have hD : ∀ ℓ : P, D' ℓ = D ℓ := fun ℓ => dite_eq_left ℓ.2
  refine ⟨fun ℓ => w188526 (D' ℓ), fun ℓ hℓ => ?_, w578240.2 fun s hs r hr => ?_⟩
  · beta_reduce
    rw [hD ⟨ℓ, hℓ⟩]
    refine ⟨w631929 (hrel _) (hq ℓ hℓ).1 (hq ℓ hℓ).2.1, w114916 _, fun x β hx => ?_⟩
    refine (w074346 _ (w120854 hx β)).trans (w583979 hw (fun ℓ => ?_) (hB _ (w375690 hx β).1) _)
    rw [← w074346 (D ℓ) (w120854 hx β)]
    exact (w291948 (hrel ℓ) (hmono ℓ) (hq ℓ ℓ.2).2.1 (w120854 hx β)).trans ((w375690 hx β).2 ℓ)
  · refine (hB (w826812.v500975 hs, r) ⟨⟨hs⟩, rfl, hr⟩).trans_eq ?_
    rw [← sum_coe_sort P]
    exact sum_congr rfl fun ℓ _ => by rw [hD, w074346 _ hs]

end w357961.v174784
