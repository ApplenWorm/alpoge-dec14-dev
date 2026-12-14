import P.M78420

set_option autoImplicit false
noncomputable section
namespace w581521.L
open Matrix Complex Finset Topology
open NormedSpace (exp)
variable {n : ℕ} {D : w063846} {y b : w295602 D.n ℝ} {w : w295602 D.n ℂ}

theorem w221325 : N.w701412 := fun D y h H m => by
  have p := w915505 h
  obtain ⟨c⟩ := w240553 (w396750 p) (((w925571 p).1 m).sym p)
  obtain ⟨t, t1, o, k⟩ := spec p ((w925571 p).1 m) c
  let σ : Fin t.card ≃ t := Fin.revPerm.trans (t.orderIsoOfFin rfl).toEquiv
  have o' : w835098 D.L y fun i => c.E (σ i) *ᵥ y := ⟨fun i j => ⟨(o.w067924 _ _).1, fun d => (o.w067924 _ _).2 (σ.injective.ne d)⟩, fun i => by
    rw [σ.sum_comp fun a => c.E a *ᵥ y + w178655 D.L y *ᵥ c.E a *ᵥ y]; exact o.w433116 _, fun i => o.sl2 _⟩
  exact ⟨_, _, fun i => σ i, fun i j d => (t.orderIsoOfFin rfl).strictMono (Fin.rev_lt_rev.2 d), fun i => t1 _ (σ i).2,
    ⟨o'.w067924, o'.w433116, o'.sl2, o'.v509967 p⟩, k.trans ((σ.sum_comp _).symm.trans (sum_congr rfl fun i _ => by
      rw [v054026, smul_smul, mul_comm]; rfl))⟩


end w581521.L
