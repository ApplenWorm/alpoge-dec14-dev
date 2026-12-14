import P.M32477
import P.M45682
set_option autoImplicit false

namespace w675311.D
open MvPolynomial w341306.w092512 Matrix
attribute [local irreducible] w141595 w547636 w770926

theorem w905634 : w591775 → w065285 → w627304 := by
  intro o w684822 s N n d a b K Ω _ _ _ _ _ T F F' g O σ e a0 f f' eg hT I w341183 ord
  have := IsAlgClosure.isAlgClosed (R := K) (K := Ω)
  have := w080348.v510590 O
  have up : ∀ G : w572068 s N K, w932775 n d a b T G → ∃ (u : Kˣ) (p : GL (Fin N) Ω), v182749 σ p = p ∧ w294144 d (C (algebraMap K Ω u) * w547636 p.val (map (algebraMap K Ω) G)) ∧
      w279385 n d a b O (C (algebraMap K Ω u) * w547636 p.val (map (algebraMap K Ω) G)) := fun G k => by
    obtain ⟨u, γ, q⟩ := k.2 (O.comap (algebraMap K Ω)) hT
    have m := (((o.w149801 s N n d a b K _).1 (((o.w149801 s N n d a b K G).1 k.1).1 γ).1).2.1 u).1.w248965
    have e1 : map (algebraMap K Ω) (C (u : K) * w547636 γ.val G) = C (algebraMap K Ω u) * w547636 (GeneralLinearGroup.map (algebraMap K Ω) γ).val (map (algebraMap K Ω) G) := by
      rw [map_mul, map_C, ((o.w547636 s N K G).2.2.2.2.2.1 Ω (algebraMap K Ω)).1]
      rfl
    refine ⟨u, GeneralLinearGroup.map (algebraMap K Ω) γ, Units.ext (Matrix.ext fun i j => σ.commutes _), ?_⟩
    rw [← e1]
    exact ⟨((o.w547636 s N K _).2.2.2.2.2.1 Ω (algebraMap K Ω)).2.2.2.2 d m, ((o.w043282 s N n d a b K _ _ m).2.2 q).2.2 Ω O rfl⟩
  obtain ⟨u, p, sp, m, q⟩ := up F f
  obtain ⟨u', p', w609610, m', q'⟩ := up F' f'
  have w109557 : 0 < (s + 1) * d := Nat.mul_pos s.succ_pos f.1.pos
  obtain ⟨l, w627752⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (u' / u)) w109557
  have w702372 : l ≠ 0 := ne_zero_pow w109557.ne' (w627752.trans_ne ((_root_.map_ne_zero _).2 (div_ne_zero u'.ne_zero u.ne_zero)))
  obtain ⟨h, h1, h2⟩ := w080348.w942729 (p⁻¹ * g * p') w702372
  refine w080348.v537254 (fun A c => w684822 N e Ω O A c w341183) I w702372 w109557.ne' w627752 sp w609610 h1 h2 ((o.w356663 s N n d a b Ω O _ 1 h a0 f.1.pos m q ?_).2 rfl) ord
  rw [Units.val_one, map_one, one_mul, h1, ((o.w547636 s N Ω _).2.2.2.1 d m).2.1, (o.w547636 s N Ω _).2.2.1, (o.w547636 s N Ω _).2.1, ← Units.val_mul, mul_assoc p⁻¹, mul_inv_cancel_left,
    Units.val_mul, ← (o.w547636 s N Ω _).2.1, ← eg, ← mul_assoc, ← map_mul, w627752, ← map_mul, div_mul_cancel₀ _ u.ne_zero]
  exact ((o.w043282 s N n d a b Ω O _ m').2.2 q').1

end w675311.D
