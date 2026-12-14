import P.M51263
import P.M89270
import P.M71153
import P.M63363
import P.M44838
import P.M09368
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.M
open Matrix Filter Topology w581521.L w581521.E w581521.E.w590302 MeasureTheory RealInnerProductSpace
open W (w997872 w093127 w039537 w056596 w739545)
open w810138.w250134.w036596 (w497977)
open H.w068517 (w831684)
theorem w871685 (w595371 : w738794) (gp : v508713) (num : w386569) (w991054 : w349292) (w857745 : w569026.w260610) (tr : w975152) (w357546 : w584338) (w293067 : w399838.w930260.w883958) (w079641 : w810138.v972529) (w283685 : v692238)
    (w110666 : w416950) (w907786 : w073949) (w481399 : w536955) : w727830 := by
  intro D₀ y₀ t₀ cut n
  obtain ⟨s₀, -, w524655, w253539⟩ := cut.w996675
  obtain ⟨r, hr, w256766, Z₀, T₀, hz⟩ := w345640 w524655
  obtain ⟨w915672, w910061⟩ := w688866 T₀ hz
  obtain ⟨d, w456816⟩ := w569026.w708367.w615464 num w481399 s₀ w253539 n
  obtain ⟨c1, -, num⟩ := num n
  obtain ⟨c2, w991054⟩ := w991054 n
  obtain ⟨w905775, w907786⟩ := w907786 n
  have := Fact.mk gp
  obtain ⟨c, hc⟩ := w095464 n r d c1 c2 w915672 w905775
  refine ⟨c, (), trivial, fun D ι X t sp le b _ Z h hh w420966 => ?_⟩
  obtain ⟨Z', ν, T, n1, w570428, w074350, w809400⟩ := w910061 D ι X b
  replace w456816 := w456816 D ι X sp le b
  replace w991054 := w991054 D X le sp b.2.2.2.2.1 3
  obtain ⟨p, m, v1, v2, v3⟩ := w907786 D X le sp b.2.2.2.2.1
  have hu := fun α => w326063 (r := r) (α := α) (by omega) fun α q => w857745 D α q sp
  replace hc := hc (X + Z + 2) (by omega)
  generalize w039537 ι y₀ = y at w456816 w420966 ⊢
  have hy := w456816.1
  have nn : ∀ v, 0 ≤ w770535 D y v := fun v => (w915505 hy).2.posSemidef.dotProduct_mulVec_nonneg v
  try dsimp only at hc
  generalize hW : (X + Z + 2 + (X + Z + 2) ^ d) ^ c2 = W at hc
  generalize hE : 16 * c1 * W + 2 + 16 * (X + Z + 2) = E at hc
  generalize hY : 2 * ((2 * ((2 * n ^ 4 * (1 + w905775) ^ c1 * E + 1) * (1 + w905775) ^ c1) + 1) ^ n) ^ n * (X + Z + 2) ^ w905775 = Y at hc
  have op : ∀ x ∈ D.X, ∀ x' ∈ D.X, v974390 D x' x ≤ w905775 ^ 2 → ∀ v, 0 ≤ w770535 D x' v → w770535 D x v ≤ ((1 + w905775) ^ c1 : ℕ) ^ 2 * w770535 D x' v :=
    fun x a x' b l v p => ((num D le x a x' b).2.2.2.1 v).trans (mul_le_mul_of_nonneg_right (le_trans (by
      have := Real.sqrt_le_iff.2 ⟨Nat.cast_nonneg w905775, l⟩
      push_cast; gcongr) (le_self_pow₀ (by exact_mod_cast Nat.one_le_pow _ _ (by omega)) two_ne_zero)) p)
  have w398810 : ∀ (Z' : ℕ) x, w739545 D Z' x → X + Z' + 2 ≤ X + Z + 2 + (X + Z + 2) ^ d → ∀ γ ∈ D.w499190 3, γ ≠ 1 →
      1 ≤ W * v974390 D x (v089970 γ x) := fun Z' x a l γ m n => (((w991054 Z' x a).2 γ m n dvd_rfl).1).trans (mul_le_mul_of_nonneg_right
    (by rw [← hW]; exact_mod_cast Nat.pow_le_pow_left l c2) ((w915505 a.1).2.posSemidef.dotProduct_mulVec_nonneg _))
  obtain ⟨α, a1, g, a2, a3, w560602⟩ := w019375 (w232697 w293067 w079641) w283685 w110666 sp w256766 T n1 w570428 w074350 hu hy ⟨h, hh⟩ (c := w905775) (V := (X + Z + 2) ^ w905775)
    (R := (1 + w905775) ^ c1) (E := E) (W := W) (num D le y hy y hy).2.2.2.2.2.2.1 (by omega) (fun g l => by
      have gy := (v905798 g).2 y hy
      refine ⟨fun v => ?_, fun v => ?_⟩
      · have := op y hy _ gy (((w595371 D y hy).2.2.1 _ gy).2.2.1 ▸ l) (g.1 *ᵥ v)
        rw [w610732] at this
        exact this (nn v)
      exact (w399875.w497977.w366369 (v905798 g).1 y v).ge.trans (op _ gy y hy l v (nn v)))
    (fun x e => e.elim (fun e => e ▸ w398810 _ y w456816 (by
      have : (X + 2) ^ d ≤ (X + Z + 2) ^ d := by gcongr; omega
      omega)) fun e => e ▸ w398810 Z _ w420966 (by omega)) v1 v2 (fun s => (v3 s).trans (by push_cast; gcongr; simp))
    (j := Nat.log 2 Y + 1) (lt_of_le_of_lt (by
      rw [← hY]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pow_le_pow (pow_le_pow (by gcongr) (by omega) le)
        (Nat.one_le_pow _ _ (by omega)) le))) (Nat.lt_pow_succ_log_self one_lt_two Y))
  refine ⟨α, ⟨w998394 a1, hu α a1, (w142815 a1 (Nat.succ_ne_zero _) (a3.trans ?_)).imp fun q h => ⟨h.1, h.2.1.trans hc, h.2.2⟩⟩, fun v => ?_⟩
  · have : ((2 ^ w915672) ^ 4) ^ (Nat.log 2 Y + 1 + 1) * (X + 2) ^ w915672 ≤ (4 * Y) ^ (w915672 * 4) * (X + Z + 2) ^ w915672 := by
      have := Nat.pow_log_le_self 2 (show Y ≠ 0 by rw [← hY]; positivity)
      rw [← pow_mul 2, pow_right_comm]
      gcongr <;> omega
    rw [Nat.cast_succ]
    exact add_le_add_left ((w809400 g _ a2).trans (by exact_mod_cast this)) 1
  have w926895 : (16 * Z + 1 : ℝ) ≤ E := by exact_mod_cast (by omega : 16 * Z + 1 ≤ E)
  have w752523 : (0 : ℝ) ≤ Z := Nat.cast_nonneg Z
  refine (mul_le_mul_of_nonneg_left (w560602 v) w752523).trans (mul_assoc _ _ (w770535 D y v) ▸ mul_le_of_le_one_left (nn v) ?_)
  rw [div_pow, mul_div_assoc', div_le_one (pow_pos (by linarith) 2)]
  nlinarith
end w581521.w926680.M
