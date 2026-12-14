import P.M73633
import P.M03049

set_option autoImplicit false
noncomputable section
namespace w581521.v405338.w542701
open Matrix w581521.L w399838.K
open w581521.w234091.w475849 hiding v468098

theorem w581994 {n : ℕ} (T : Set (w295602 n ℤ)) (h : ∀ b : w295602 n ℚ, (∀ t ∈ T, b ⬝ᵥ w684624 t = 0) → b = 0) : ∃ A : w427199 n ℤ, (∀ i, A i ∈ T) ∧ A.det ≠ 0 := by
  obtain ⟨s, a, e, i⟩ := exists_linearIndependent ℚ (w684624 '' T)
  have t : ⊤ ≤ Submodule.span ℚ (Set.range (Subtype.val : s → _)) := top_le_iff.2 (by_contra fun n => by
    obtain ⟨f, w085608, l⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 n)
    rw [Subtype.range_val, e] at l
    refine w085608 ((Pi.basisFun ℚ _).ext (congrFun (h _ fun t m => Eq.trans ?_ (l (Submodule.subset_span ⟨t, m, rfl⟩)))))
    rw [← congrArg f ((Pi.basisFun ℚ _).sum_repr (w684624 t)), map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, mul_comm]; rfl)
  let ε := (Pi.basisFun ℚ (Fin n)).indexEquiv (Module.Basis.mk i t)
  choose A m k using fun j => a (ε j).2
  have u : IsUnit ((Int.castRingHom ℚ).mapMatrix (of A)) := linearIndependent_rows_iff_isUnit.1
    ((funext k : (fun j => w684624 (A j)) = _) ▸ i.comp ε ε.injective : LinearIndependent ℚ fun j => w684624 (A j))
  exact ⟨of A, m, fun z => ((isUnit_iff_isUnit_det _).1 u).ne_zero (by rw [← RingHom.map_det, z, map_zero])⟩
theorem w279251 : w399838.G.w447751 := fun D D' E e _ R w774495 l G x s n => by
  obtain ⟨a, la, ha⟩ := w156264 w774495 l
  obtain ⟨S, s1, s2⟩ := ha.v036057 G x s
  have dt : ∀ u v t, w234091.v780494 e u v ⬝ᵥ w684624 t = u ⬝ᵥ w684624 (t ∘ e ∘ .inl) + v ⬝ᵥ w684624 (t ∘ e ∘ .inr) := fun u v t =>
    (comp_equiv_symm_dotProduct ..).trans (Fintype.sum_sum_type _)
  obtain ⟨A, a1, a2⟩ := w581994 ((· ∘ e ∘ .inr) '' S) fun v h => n v ((s2 _).2 fun t m => by
    rw [dt, zero_dotProduct, zero_add]; exact h _ ⟨t, m, rfl⟩)
  refine ⟨A.det.natAbs, Int.natAbs_pos.2 a2, ?_, fun u v m => ?_⟩
  · have d := det_le (A := A) (abv := AbsoluteValue.abs) (x := (((x + 2) ^ a : ℕ) : ℤ)) fun i j => by
      obtain ⟨t, m, r⟩ := a1 i
      rw [← r]
      exact s1 t m _
    rw [AbsoluteValue.abs_apply, Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at d
    have c := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_fin] at c
    have : w219439 (v940888 0 (w953814 w774495)) D'.n 0 := ⟨le_trans (by omega) (lt_ack_right 6 R).le⟩
    have : w219439 (v940888 0 (w953814 w774495)) a 0 := ⟨la⟩
    refine le_trans ?_ (Nat.pow_le_pow_right (by omega) ((o097893 _ (D'.n.factorial + a * D'.n) 99).trans (w918306 w774495)))
    rw [pow_add, pow_mul]
    exact le_trans (by exact_mod_cast d) (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le)
  choose r hr using fun i => show ∃ r : ℤ, v ⬝ᵥ w684624 (A i) = r by
    obtain ⟨t, p, r⟩ := a1 i
    rw [← r]
    exact ⟨-(u ⬝ᵥ t ∘ e ∘ .inl), (eq_neg_of_add_eq_zero_right ((dt ..).symm.trans ((s2 _).1 m t p))).trans (by simp [dotProduct, w684624])⟩
  have q := congrArg (fun B => (Int.castRingHom ℚ).mapMatrix B *ᵥ v) (adjugate_mul A)
  simp only [map_mul, map_zsmul, map_one, ← mulVec_mulVec, smul_mulVec, one_mulVec] at q
  rw [show (Int.castRingHom ℚ).mapMatrix A *ᵥ v = w684624 r from funext fun i => (dotProduct_comm ..).trans (hr i)] at q
  refine ⟨A.det.sign • A.adjugate *ᵥ r, ?_⟩
  rw [← Int.cast_natCast, ← Int.sign_mul_self_eq_natAbs, Int.cast_smul_eq_zsmul, mul_smul, ← q]
  exact funext fun i => by simp [w684624, mulVec, dotProduct]

end w581521.v405338.w542701
