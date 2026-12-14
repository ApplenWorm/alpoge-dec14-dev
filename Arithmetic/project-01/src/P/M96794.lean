import P.M10298
import P.M07522
set_option autoImplicit false

noncomputable section
namespace w249175.P
open Matrix w092529
open Fintype (card)

theorem w553945 (hk : w678707) : w488579 := by
  intro ι T _ _ x L k l b w183258 w144888 inj hl w277002 lb hζ w655519 hL hb
  choose P hP e using fun p : Fin (l * card ι + 1) × ι × Fin l => w676138 w144888 hL hb hl.pos lb p.1 p.2.1 (inv_mem (pow_mem w655519 p.2.2.1))
  refine ⟨_, fun j => P ((Fintype.equivFin _).symm j), ?_, fun j => hP _, fun a => ?_⟩
  · rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm (card ι), pow_succ', sq]
    exact Nat.mul_le_mul_left _ ((Nat.le_succ _).trans (Nat.le_mul_self _))
  · obtain ⟨c, i, r, w575353, h1, h2, h3⟩ := v044035 w144888 hk inj hl w277002 lb hζ a
    have pr : IsPrimitiveRoot (w183258 ^ r.1) l := hζ.pow_of_coprime _ ((hl.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt w575353 r.2)).symm)
    have s : ∀ m : ℕ, a + b + m • b = a + (m + 1) • b := fun m => by rw [succ_nsmul', add_assoc]
    refine ⟨Fintype.equivFin _ (c, i, r), _, w183258 ^ r.1, h2, pr, ?_, ?_, h3⟩
    · simp only [Equiv.symm_apply_apply]
      exact e (c, i, r) a h1
    · have := e (c, i, r) (a + b) fun m => by rw [s]; exact h1 _
      simp only [s] at this
      rw [w905812 (pr.ne_zero hl.ne_zero) pr.pow_eq_one (fun m => x (a + m • b) i / lam ι c ⬝ᵥ x (a + m • b)) (by rw [lb, zero_nsmul])] at this
      simp only [Equiv.symm_apply_apply]
      exact this

end w249175.P
