import P.M32420
import P.M38759
import P.M21288
set_option autoImplicit false

namespace w740347.w196953
open Submodule
theorem v401834 (k : Type) [Field k] [CharZero k] : J.TM k := fun L _ K _ _ _ _ _ _ v θ o h c hc => by
  have := charZero_of_injective_algebraMap (algebraMap k L).injective
  have e : ∀ c, Val.v231836 (fun _ : Unit => θ) c ∈ (1 : Submodule v.valuationSubring L).comap (LinearMap.proj (φ := fun _ : Unit => L) ()) ↔
      v (θ c / c) ≤ 1 := fun c => Submodule.mem_one.trans ⟨fun ⟨y, e⟩ => (congrArg v e).ge.trans y.2, fun h => ⟨⟨_, h⟩, rfl⟩⟩
  exact (e c).1 (Val.w050328 (fun m => show v _ ≤ 1 by simpa only [map_inv₀ (algebraMap k L), map_natCast] using o (m : k)⁻¹)
    (fun a => (e _).2 (h a)) hc)
theorem w555825 : v579169 := fun _ _ _ _ _ _ O _ z _ _ f d =>
  have := f.fin
  (J.w448361 (v401834 ℚ) O.valuation f.dual f.ind (fun c => (O.valuation_le_one_iff _).2 (d.1 c)) d.2.1 d.2.2 z).imp_right
    fun h m => h fun j => (O.valuation_le_one_iff _).2 (m j)
variable {ν : w536022} {k Ω Y R : Type} [Field k] [Field Ω] [Field Y] [Field R] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra k Ω]
  [Algebra k Y] [Algebra k R] {S : w224615 ν Ω Y R} [CharZero k]
theorem w224615.v364617.w375114 (h : S.v364617 k) {i n a : ℕ} {g : R} (l : ν.κ + 1 ≤ a) (m : g ∈ S.V ^ i * S.E n a) : w393421 Y g ∈ S.P ^ (i + a) := by
  obtain ⟨_, _, _⟩ := h.tow
  have := h.w731930
  obtain ⟨⟨D₁, f1⟩, ⟨D₀, w085608⟩, D, f, w271445, e⟩ := h.fr
  have := f1.sep
  have := f.sep
  refine J.bound (v401834 k) f1.dual w085608.dual h.top (z := S.z) rfl f.dual (x := S.x) (V := S.V) (P := S.P) rfl rfl h.w730905 h.int.1 S.φ w271445 h.w455305.1
    h.w455305.2.2.2 fun B w747348 w583709 w462446 => w583709 i a (mul_le_mul_right (?_ : S.E n a ≤ B a) _ m)
  rw [Fintype.card_fin] at w747348
  have w277002 : ∀ a, ν.κ + 1 ≤ a → S.V ^ (a - (ν.κ + 1)) ≤ B a := fun a l g m => by
    have := w583709 _ _ (mul_mem_mul m w747348)
    rwa [mul_one, Nat.sub_add_cancel l] at this
  clear m
  induction n generalizing a with
  | zero => exact w277002 a l
  | succ n ih =>
    refine sup_le (w277002 a l) (map_le_iff_le_comap.2 fun g m => ?_)
    show S.τ (S.lam⁻¹ ^ a * g) ∈ B a
    rw [e]
    exact w462446 a g (ih (l.trans (Nat.le_mul_of_pos_right _ (two_pos.trans_le h.two))) m)
theorem w224615.v364617.den (h : S.v364617 k) : ∃ e, ∃ Δ ∈ S.V ^ e, Δ ≠ 0 ∧
    ∀ n a, ν.κ + 1 ≤ a → ∀ g ∈ S.E n a, Δ * g ∈ S.V ^ (e + a - (ν.κ + 1)) := by
  obtain ⟨N, p, q, r⟩ := h.v054026 (i := 0) (ρ := 1) (Submodule.one_le.1 (pow_zero S.V).ge) one_ne_zero
  refine ⟨_, N, h.mono (Nat.le_add_right _ (ν.κ + 1)) (pow_le_pow_left' h.w730905 _ p), q, fun n a l g m => ?_⟩
  obtain ⟨θ, s, t⟩ := r g a fun j => by
    rw [add_comm, mul_comm]
    exact h.w375114 l (mul_mem_mul (h.bas.2.2 j) m)
  rwa [t, one_mul, Nat.add_right_comm, Nat.add_sub_cancel]
end w740347.w196953
