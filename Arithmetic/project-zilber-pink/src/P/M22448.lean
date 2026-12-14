import P.M82182
import P.M43987

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w632733.H.w339835
open Matrix W
theorem w611809 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (jac : w412175) {n : ℕ} (w755921 : ∃ c ≤ w608293, w399838.w447439.w236842 (fun h : w660818 => h n) c) :
    ∃ c ≤ w399838.A 2 w608293, w399838.w447439.w236842 (fun h : w957857 => h n) c := by
  obtain ⟨c, s₀, H⟩ := w755921
  replace H := fun D => H D
  refine ⟨3 * c + 1, w399838.w693945.ad w774495 (w399838.w693945.v665522 w774495 (w399838.w693945.w220534 w774495 (by decide)) s₀) (w399838.w693945.w220534 w774495 (by decide)), fun D D' r r' M M' w w' z z' Δ β β' lam w952561 B N ν l m m' k k' b w314287 w095620 e e' a a' => ?_⟩
  by_cases l' : D'.n ≤ n
  swap
  · refine ⟨1, one_ne_zero, ⟨isIntegral_one, fun σ => ?_⟩, fun α h => (l' (h.2.1.trans_le l)).elim⟩
    rw [map_one, norm_one, ← Nat.cast_mul]
    exact Real.one_le_exp (by have := Real.log_natCast_nonneg (N * ν); positivity)
  have w450000 : ∀ D : w063846, 0 < (w825663 D.L ℤ).det.natAbs := fun D =>
    Int.natAbs_pos.2 (Int.cast_ne_zero.1 ((Int.cast_det _).trans_ne (L.w084195 (R := ℚ) D.mem)))
  have w097175 : ∀ {D : w063846} {r M w} {z : _ → Fin r → ℂ} {β lam}, w156585 D M w z β lam ((Δ + 2) ^ (3 * c + 1)) B →
      w156585 D M w z β lam ((Δ + 2) ^ c) B := fun ⟨a, b, S, s, t⟩ =>
    ⟨a, b, S, ⟨s.1, fun k q => s.2 k (q.trans (Nat.pow_le_pow_right (by omega) (by omega)))⟩, t⟩
  have L1 := mul_pos (pow_pos w314287 2) (w450000 D')
  have le := w006725 c b w314287 w095620 (w450000 D) (w450000 D') (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k))
    (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le k'))
  obtain ⟨d, d0, hd, h⟩ := H D D' r r' M M' w w' z z' Δ β β' lam w952561 B _ ν l l' m m' b L1 w095620 e e' (w097175 a) (w097175 a')
  obtain ⟨d', w761428, hd', h'⟩ := H D' D r' r M' M w' w z' z Δ β' β w952561 lam B _ ν l' l m' m b (mul_pos (pow_pos L1 2) (w450000 D)) w095620 e' e
    (w097175 a') (w097175 a)
  refine ⟨d * d', mul_ne_zero d0 w761428, w713040 hd hd' le, fun α i w807418 c1 c2 => ?_⟩
  obtain ⟨α', i', w573091, w674330, w399631⟩ := w786551 i w807418 L1
  obtain ⟨J, t⟩ := w175453 jac i w807418 w314287 a.1 a'.1
  obtain ⟨J', t'⟩ := w175453 jac i' w573091 L1 a'.1 a.1
  obtain ⟨ρ, hρ⟩ := IsAlgClosed.exists_pow_nat_eq (w952561 ^ w / lam ^ w') e'.pos.2.2.2.1
  have w915672 := w431470 c2 t'.on.1 t'.on.2
  simp only [w531089 w674330] at w915672
  obtain ⟨φ, f, g⟩ := t.w499379.2.1
  exact ⟨fun y => ρ * J y ^ w, ⟨fun x => ρ * φ x ^ w, (f.pow w).const_mul ρ, fun y u => congrArg (ρ * · ^ w) (g y u)⟩,
    w293136 (J' := fun y => J' (w039537 α y)) (h _ J t c1) (fun j => w148198 (h' _ J' t' w915672 j) le_rfl t.on.1 fun y _ => by rw [w531089 w399631])
      hd hd' le a.2.1 a'.2.1 hρ (w177947 t t' (w531089 w399631) e' a'.1)⟩
end w581521.w632733.H.w339835
