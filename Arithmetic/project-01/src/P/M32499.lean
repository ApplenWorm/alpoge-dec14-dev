import P.M45289
import P.M55046
set_option autoImplicit false

namespace w675311.E
open w513889

theorem w340247 : v119115 → w990209 → w818824 := fun _ e => by
  have ad := fun {f g} a b => ((e.w382273 f g).2 a b).1
  have mu := fun {f g} a b => ((e.w382273 f g).2 a b).2.1
  have w613781 := fun {f g} a b => ((e.w382273 f g).2 a b).2.2.1
  have i : Computable fun σ : ℕ => σ := Computable.id
  refine ⟨fun σ => σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)), mu ((e.w382273 _ _).2 i i).2.2.2
    (mu (w613781 (ad i (.const 1)) i) (ad (mu (mu i i) (w613781 (ad (ad i i) (.const 2)) i)) (.const 1))), fun σ => ⟨?_, ?_⟩⟩
  · have := σ.factorial_pos
    positivity
  intro k T p q h m K _ _ y τ z t π w v w553964 o s _ w573381
  have d : k.factorial ∣ σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) :=
    (Nat.factorial_dvd_factorial (by omega)).mul_right _
  have nm := v952775 s
  beta_reduce
  generalize σ.factorial * ((σ + 1) ^ σ * (σ * σ * (σ + σ + 2) ^ σ + 1)) = c at d nm ⊢
  have w579066 : w 0 ≤ 1 := by simp
  refine ⟨fun w321856 Λ w905631 hl => ⟨fun hw => ?_, fun hw => ?_⟩, fun w321856 hw c1 hy hl => ?_⟩
  · obtain ⟨j, hj⟩ := (e.w570071 _ _ K k h _ _ _ w w321856 fun _ => w579066).2 hw
    refine (v447657 (w573381 j) (fun L => (one_mul _).symm.trans_le (v308409 (Nat.cast_nonneg _) (hj (o, L) w579066))) hl).trans
      (mul_le_mul_of_nonneg_right ?_ (pow_nonneg (zero_le_one.trans w905631) m))
    rw [Fintype.card_unique]
    exact_mod_cast nm
  · obtain ⟨j, hj⟩ := (e.w570071 _ _ K k h _ _ _ w w321856 fun _ => w579066).1 hw
    rw [← mul_assoc]
    refine v217460 hw (w573381 j) (zero_le_one.trans w905631) (fun L => ?_) fun i l => .inr (hl i l)
    rw [mul_assoc, map_mul]
    exact v308409 zero_le_one (((w269440 hw d).trans (hj (o, L) w579066)).trans_eq (one_mul _).symm)
  · obtain ⟨j, hj⟩ := (e.w570071 _ _ K k h _ _ _ w w321856 hy).1 hw
    have one := fun u => (c1.ge.trans (w269440 hw d)).trans (hj u w579066)
    refine (v217460 hw (w573381 j) zero_le_one (fun L => (one_mul _).symm.trans_le
      (v308409 zero_le_one ((one (.inl (o, L))).trans_eq (one_mul _).symm))) fun i l => ?_).trans_eq (one_pow m)
    refine or_iff_not_imp_left.2 fun n => hl i l ?_
    have a : 1 ≤ w (w407273 (t j l) (z l)) := one (.inr (.inl l))
    have b : 1 ≤ w (w407273 (t j l) (z l)⁻¹) := one (.inr (.inr l))
    simp only [w407273, n, if_false, map_inv₀] at a b
    exact le_antisymm ((one_le_inv₀ (one_pos.trans_le a)).1 b) a

end w675311.E
