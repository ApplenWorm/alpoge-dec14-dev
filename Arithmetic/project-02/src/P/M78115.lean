import P.M72197

namespace w439130.w705092.v256363
open Equiv

variable {d : ℕ} {V : Type} [DecidableEq V]

private lemma w843024 [Fintype V] (hw : w014962) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (g h : Order.v895175 (d + 2)) : v809484 ε v h = v809484 ε v g * v809484 ε (v380217 ε v g) (g⁻¹ * h) := by
  have := ((hw d V ε v).2.2.2.2 g).1 (g⁻¹ * h)
  rw [mul_inv_cancel_left] at this
  exact this.2

private lemma w894487 [Fintype V] (hw : w014962) {ε ε' : Fin (d + 2) → Sym2 V}
    {φ : MulAut (Order.v895175 (d + 2))} (hφ : w891620 φ ε ε') (v : V) (g h : Order.v895175 (d + 2)) :
    v809484 ε' v (φ g) = v809484 ε' v (φ h) ↔ v809484 ε v g = v809484 ε v h := by
  have key := (hφ.2 (v380217 ε v g) (g⁻¹ * h)).2.1
  rw [w843024 hw ε' v (φ g) (φ h), w843024 hw ε v g h, (hφ.2 v g).1,
    ← map_inv, ← map_mul]
  simpa using key

private lemma w192876 (ε : Fin d → Sym2 V) : w891620 1 ε ε := by
  refine ⟨rfl, fun v g => ⟨rfl, Iff.rfl, fun h => rfl⟩⟩

private lemma w006381 {ε ε' : Fin d → Sym2 V} {φ : MulAut (Order.v895175 d)}
    (hφ : w891620 φ ε ε') : w891620 φ⁻¹ ε' ε := by
  refine ⟨?_, fun v g => ?_⟩
  · conv_lhs => rw [← hφ.1]
    exact φ.symm_apply_apply _
  · have e := hφ.2 v (φ⁻¹ g)
    have hg : φ (φ⁻¹ g) = g := φ.apply_symm_apply g
    rw [hg] at e
    refine ⟨e.1.symm, e.2.1.symm, fun h => ?_⟩
    have e' := e.2.2 (φ⁻¹ h)
    rw [show φ (φ⁻¹ h) = h from φ.apply_symm_apply h] at e'
    exact e'.symm

private lemma w094877 {ε ε' ε'' : Fin d → Sym2 V} {φ ψ : MulAut (Order.v895175 d)}
    (hφ : w891620 φ ε ε') (hψ : w891620 ψ ε' ε'') : w891620 (ψ * φ) ε ε'' := by
  refine ⟨?_, fun v g => ?_⟩
  · change ψ (φ _) = _
    rw [hφ.1, hψ.1]
  · change v380217 ε'' v (ψ (φ g)) = _ ∧ (v809484 ε'' v (ψ (φ g)) = 1 ↔ _) ∧
      ∀ h, Order.w939607 Order.w077945 (v809484 ε'' v (ψ (φ g))) (v809484 ε'' v (ψ (φ h))) = _
    refine ⟨((hψ.2 v (φ g)).1).trans (hφ.2 v g).1,
      ((hψ.2 v (φ g)).2.1).trans (hφ.2 v g).2.1, fun h => ?_⟩
    exact ((hψ.2 v (φ g)).2.2 (φ h)).trans ((hφ.2 v g).2.2 h)

private lemma w348148 {e e' : Sym2 V} (he : ¬e.IsDiag) (h : v388146 e' = v388146 e) : e' = e := by
  induction e with | h p q => ?_
  induction e' with | h x y => ?_
  have hpq : p ≠ q := fun c => he (Sym2.mk_isDiag_iff.mpr c)
  change swap x y = swap p q at h
  have hxy : x ≠ y := by
    rintro rfl
    rw [swap_self] at h
    apply hpq
    simpa using congrArg (fun σ : Perm V => σ p) h
  have hx : swap p q x ≠ x := by
    rw [← h, swap_apply_left]
    exact hxy.symm
  have hy : swap p q y ≠ y := by
    rw [← h, swap_apply_right]
    exact hxy
  rw [swap_apply_ne_self_iff] at hx hy
  rcases hx.2 with rfl | rfl <;> rcases hy.2 with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hxy

theorem w624634 : w157616 := by
  intro hw d V _ _ ε
  refine ⟨w192876 ε, fun φ ε' hφ => ⟨w006381 hφ, fun ψ ε'' hψ => w094877 hφ hψ,
    fun v g => ⟨fun h => w894487 hw hφ v g h, ?_⟩⟩, fun ε' hd hf => ?_⟩
  · refine forall_congr' fun n => not_congr ?_
    have hc : φ (Order.v394181 .univ ^ n) = Order.v394181 .univ ^ n := by rw [map_zpow, hφ.1]
    have e := w894487 hw hφ v g (Order.v394181 .univ ^ n)
    rwa [hc] at e
  · funext i
    exact w348148 (hd i) (hf i)

end w439130.w705092.v256363
