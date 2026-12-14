import P.M00775
import P.M29515

open MvPolynomial Finsupp
noncomputable section
namespace w439130.w846084
open w357961.w560388.w846893

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r n : ℕ} {q : Ideal (v129527 K (w158898 r n))}

private theorem w630711 {θ : ℝ} {A B : v129527 K (w158898 r n)} (hA : w379328 p q θ A) (hB : w379328 p q θ B) :
    w379328 p q θ (A + B) := fun I hI => by
  rw [map_add]
  exact q.add_mem (hA I hI) (hB I hI)

private theorem w732395 {s t : ℝ} {A B : v129527 K (w158898 r n)} (hA : w379328 p q s A) (hB : w379328 p q t B) :
    w379328 p q (s + t) (A * B) := by
  classical
  intro I hI
  rw [w079083]
  refine Ideal.sum_mem _ fun x hx => ?_
  have w795580 : v957260 p 1 x.1 + v957260 p 1 x.2 = v957260 p 1 I := by
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, w763942]
  by_cases h₁ : v957260 p 1 x.1 ≤ s
  · exact Ideal.mul_mem_right _ _ (hA _ h₁)
  · exact Ideal.mul_mem_left _ _ (hB _ (by linarith))

theorem w547751 : w247159 := by
  intro p _ K _ r n q Q R c δ ρ hρ hq hR
  have base : ∀ A ∈ w652669 p c Q, w379328 p q δ A := fun A hA I hI =>
    hq (w846084.w531450 (by linarith) Q (w846084.w850731 hA I))
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hρ
  induction k generalizing R with
  | zero => simpa using base R (by simpa using hR)
  | succ k ih =>
    rw [pow_succ] at hR
    have h : w379328 p q ((k + 1 : ℕ) * δ + δ) R :=
      Submodule.mul_induction_on hR (fun a ha b hb => w732395 (ih a (Nat.succ_pos k) ha) (base b hb))
        fun x y hx hy => w630711 hx hy
    convert h using 2
    push_cast
    ring

end w439130.w846084
