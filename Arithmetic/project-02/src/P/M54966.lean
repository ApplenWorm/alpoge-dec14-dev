import P.M14858
import P.M54676

noncomputable section

namespace w439130.w902588.w526801

open Module Finset
open scoped NNReal Classical

theorem w213462 : w541177 := by
  intro hS hA hB hK L _ S G e ζ lam D β hβ
  obtain ⟨-, -, -, w965006, w357076, -, -⟩ := hS L S
  obtain ⟨-, -, w456038, w475049, w303567, w824431, w353047, -⟩ := hK L S G e ζ lam D
  have hn := (mem_filter.1 hβ).1
  obtain ⟨w573381, hfe⟩ := (w357076 D.w093986 β hn).2 hβ
  obtain ⟨w044520, w713276, hff, hγ⟩ := w965006 β hn w573381
  have hw := (hγ _ (S.w093545.2 w044520)).2 (.inr rfl)
  have hd : S.d (S.w224517 β).1 = 0 := (D.w093986.2 _ (S.w093545.2 hn)).2 (by
    rw [S.w460929]; exact (mem_filter.1 hβ).2)
  have hPQ : S.w224517 β ≠ S.w224517 (S.w278090 β) := fun h => w713276 (S.w818513 h).symm
  have e1 := D.edge β hn
  have e2 := D.edge _ w044520
  have w802905 := fun k => w456038 k β
  have w538570 := fun k => w456038 k (S.w278090 β)
  have w179563 := fun k => (w456038 k (S.w224517 β)).1
  have kf : ∀ (k : ℕ), ∀ β ∈ S.w076362, (G.π ^ k) β ∈ S.w076362 ∧ S.w278090 ((G.π ^ k) β) = (G.π ^ k) (S.w278090 β) := by
    intro k
    induction k with
    | zero => exact fun β h => ⟨h, rfl⟩
    | succ k ih =>
      intro β h
      rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← (ih β h).2]
      exact ⟨(w475049 _).2.2 (ih β h).1, w303567 _ (ih β h).1⟩
  rcases hP : S.w224517 β with ⟨w, P⟩
  rcases hQ : S.w224517 (S.w278090 β) with ⟨w', Q⟩
  rw [hP] at e1 hd
  rw [hQ] at e2
  rw [hP, hQ] at hw hPQ
  obtain rfl : w' = w := hw
  have hg := (D.w093986.1 w').2 hd
  have hB' := (hB L (S.K w') (S.X w') P Q hg fun h => hPQ (h ▸ rfl)).1
  have inj : ∀ {A B : w877358 L (S.K w')}, (⟨w', A⟩ : S.w931005) = ⟨w', B⟩ → A = B := fun h => by simpa using h
  refine ⟨fun k φ φ' h h1 h2 => ?_, fun φ h h1 => ?_⟩
  · have h' : (G.π ^ k) (S.w278090 β) = S.w278090 β := by rw [← (kf k β hβ).2, h]
    have p1 := (w802905 k).2
    have p2 := (w538570 k).2
    have w042049 := w179563 k
    rw [h] at p1
    rw [h'] at p2
    rw [p1, hP] at w042049
    obtain ⟨ψ, hψ⟩ := w824431 k w' w042049.symm
    rw [hP, hψ.2.2] at p1
    rw [hQ, hψ.2.2] at p2
    have w747348 := (hB' ψ).1 (inj p1) (inj p2)
    have a1 := e1 k φ ψ h h1 hψ
    have a2 := e2 k φ' ψ h' h2 hψ
    rw [mul_add, pow_add, ← a1, ← a2]
    linear_combination (-(w645499 φ β.2 * w645499 φ' (S.w278090 β).2)) * w747348
  · have h' : G.π (S.w278090 β) = β := by rw [← w303567 β hβ, h, hff]
    have p1 := (w802905 1).2
    have p2 := (w538570 1).2
    have w042049 := w179563 1
    rw [show (G.π ^ 1) β = S.w278090 β from h] at p1
    rw [show (G.π ^ 1) (S.w278090 β) = β from h'] at p2
    rw [p1, hP, hQ] at w042049
    obtain ⟨ψ, hψ⟩ := w824431 1 w' w042049.symm
    rw [hP, hQ, hψ.2.2] at p1 p2
    have h2 := (w353047 1 w' ψ hψ).2.1 2
    rw [(hB' ψ).2 (inj p1) (inj p2)] at    h2
    have a1 := e1 2 φ 1 (by rw [pow_two,   Equiv.Perm.mul_apply, h, h']) h1 h2
    rw [((hA L _ (S.X w')).1 P).2, mul_one] at a1
    rw [a1, ← h, (D.len β hn).2, two_mul]

end w439130.w902588.w526801
