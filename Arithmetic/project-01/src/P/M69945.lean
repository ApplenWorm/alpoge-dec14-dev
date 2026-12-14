import P.M77845
import P.M02511
import P.M48846
import P.M42647

namespace w595962

open Matrix NumberField Module w814108 w217432 w357067 w357067.w664428 w892023

theorem w370119 {h : ℕ} (Ω : Matrix (Fin h) (Fin h) ℂ) (v) :
    v ∈ v610481 (w102873 Ω) ↔ ∃ m : _ → ℤ, v = w841060 Ω *ᵥ fun i => (m i : ℂ) := by
  let s : Fin (h * 4) ≃ Fin h × Fin 4 := finProdFinEquiv.symm
  let c := (s.sumCongr s).trans (Equiv.sumProdDistrib _ _ _).symm
  have e : fromCols (w102873 Ω) 1 = (w841060 Ω).submatrix id c := by
    ext a b
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective a
    rcases b with b | b <;> obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective b <;>
      simp [c, s, w102873, w393395, w841060, blockDiagonal_apply, blockDiagonal'_apply, one_apply, ← ite_and,
        and_comm, -finProdFinEquiv_symm_apply]
  refine (c.arrowCongr (Equiv.refl ℤ)).exists_congr fun m => ?_
  change (fromCols (w102873 Ω) 1 *ᵥ fun i => (m i : ℂ)) = v ↔ _
  rw [e, submatrix_mulVec_equiv, eq_comm]
  rfl

theorem w979857 {n b M : ℕ} (hM : M ≠ 0) (w376869 : 8 ∣ M) (hn : n ≤ b) (hb : M ≤ b) :
    w668437 n fun {g} Λ => ∀ (W : Matrix (Fin g) (Fin g) ℂ) (T : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)),
      w242173.K.w421579 W → (∀ z, z ∈ v610481 W ↔ T z ∈ Λ) → ∃ (L : w870640) (_ : NumberField L) (z : w644027 g M L), z.Ω = W ∧
        finrank ℚ L ≤ w032286 b ∧
          Real.log |(discr L : ℝ)| ≤ (w352827 (w032286 b) * (n * n.factorial + n + 1) : ℕ) := by
  rintro K _ A σ U t u hK hA good x W T hW w502884
  obtain ⟨S, out, size⟩ := w455671 K n
  obtain ⟨e, ε, _, _, X, ρ, k, rfl, -, q⟩ := w235966 (A := w321856 A) (g := w807688.dim A) (u := u)
    (N := LinearMap.toMatrix' T.toLinearMap) rfl ⟨x.1, x.2, x.3, x.4⟩ hW
    (by rw [LinearMap.det_toMatrix']; exact T.isUnit_det'.ne_zero) one_ne_zero
    (fun z o => ((w502884 z).2 (by rwa [LinearMap.toMatrix'_mulVec] at o)).imp fun _ => Eq.symm)
    fun a => by rw [one_smul, LinearMap.toMatrix'_mulVec]; exact (w502884 _).1 ⟨a, rfl⟩
  obtain ⟨L, _, y, e, deg, w739387⟩ := w360514 (hK.1.trans hn) (hA.trans hn) hM hb w376869
    (fun w hw γ i => i.elim fun E _ => good w E (out w hw E) γ i) (k.v482476 one_ne_zero q) (by omega) one_ne_zero
    (by omega) fun _ => k.w384715 one_ne_zero q
  exact ⟨L, inferInstance, y, e, deg, w739387.trans (w275916 hK size).2⟩

theorem w907763 (h : w520561) : w853788 := by
  obtain ⟨H, hH, h⟩ := h
  have := w020505
  refine ⟨fun s => w422190 (H s + s) * (H s * (H s).factorial + H s + 1), by fun_prop,
    fun n M hM w376869 K _ A σ U t u hK hA good x => ?_⟩
  obtain ⟨Ω, factor, k⟩ := h (n + M) K A σ U t u ⟨hK.1.trans le_self_add, hK.2.trans le_self_add⟩
    (hA.trans le_self_add) (fun w E c => good w E (by omega)) x
  obtain ⟨Λ, p, T, hT⟩ := k _ (w979857 (b := H (n + M) + (n + M)) hM w376869 le_self_add (by omega))
  refine ⟨Ω, factor, fun W ⟨hW, N, hN, w502884⟩ => ?_⟩
  obtain ⟨L, _, z, e, deg, w739387⟩ := p W ((N.toLinearEquiv' (N.invertibleOfIsUnitDet hN.isUnit)).trans T.symm)
    hW fun z => by
      rw [w502884, ← w370119, ← hT, LinearEquiv.trans_apply, T.apply_symm_apply]
      rfl
  exact ⟨L, inferInstance, z, e, (deg.trans (Nat.le_add_right _ _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)),
    w739387.trans (Nat.cast_le.2 (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)))⟩

end w595962
