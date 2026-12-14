import P.M55320
import P.M86550
import P.M86627

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w612598.Q
open Matrix Complex w581521.Z.v080436
open w692049 (w962158)
open W (w039537 w748115 v699051 v441415 w134706 v413262 Le v033979 v200799 w381933 w289150 v426578)
open w926680 (v782114)
open W.w703024 (w255593)
open w209888 (w271790 w169845)
open w581521.w632733.T
variable {D₀ D : w063846} {S : w911996} {n c : ℕ} {r : w063846 → ℕ → ℕ} {z : ∀ D M, w295602 D.n ℝ → Fin (r D M) → ℂ}
theorem w411885 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w130284 : v783488.w832119) (s0 : v699051 D₀) (_ : c ≤ w608293) (kl : (w825663 D₀.L ℤ).det.natAbs ≤ w399838.A 6 w608293)
    (w882505 : w399838.v683949.w471342 S D₀ ((w399838.v683949.w451517 D₀ + 5) ^ c) w608293 (z D₀ 3)) (h : w399838.v683949.w653217 S D₀ (n + D₀.n) c r z) : ∃ c ≤ w399838.A 30 w608293, w399838.v683949.w754807 S D₀ n c := by
  replace h := fun D ι X a b c d => h D ι X 3 a b c three_pos dvd_rfl d
  obtain ⟨c₀, -⟩ := w130284 D₀
  have w277002 := w610298 (D := D₀)
  obtain ⟨w₀, e0, z0, -⟩ := (h D₀ 1 _ s0 (by omega) w277002 (by omega)).1
  obtain ⟨ρ, d₀, k, _, w873201, d0, -, w450000, t0, -⟩ := w882505 _ e0
  obtain ⟨b, _, hb⟩ : ∃ b ≤ w608293, (w608293 : ℝ) ≤ b := ⟨_, le_rfl, le_rfl⟩
  clear w882505
  generalize (w825663 D₀.L ℤ).det.natAbs = a at w277002 e0 kl
  have : w₀ ≤ w399838.A 9 w608293 := (le_self_add.trans e0.pos.2.2.2.2).trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  have w857491 : ∀ (X : ℕ) (L : ℝ), 0 ≤ L → ((k + w₀ + b : ℕ) + 1) * ((X + (a + 3) : ℕ) + L + 2) ^ c ≤
      (X + L + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X L l =>
    le_of_eq_of_le (by push_cast; ring) (w596892 (le_add_of_nonneg_left (by positivity)) (a + 3) _ c)
  have w153357 : ∀ X : ℕ, (k + w₀ + b + 1) * (X + (a + 3) + 2) ^ c ≤ (X + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X => by
    have := w857491 X 0 le_rfl
    rw [add_zero, add_zero] at this
    exact_mod_cast this
  refine ⟨k + w₀ + b + (a + 3 + 1) * c, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun D ι X s l w910061 => ?_⟩
  obtain ⟨⟨w, e1, w617143, ch⟩, h3⟩ := h D ι (X + (a + 3)) s (by omega) (w651009 w910061 (by omega) (by omega)) (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D₀ 1 3 s0 (w651009 w277002 (by omega) (by omega)) three_pos dvd_rfl (by omega)
  refine ⟨_, w, _, w470739 e1 ((Nat.le_mul_of_pos_left _ (by omega)).trans (w153357 X)), w617143, fun Ξ q => ?_, w₁ * k, w₂ * w₀,
    le_trans (by nlinarith [Nat.zero_le (w₁ * (w₀ + b + 1)), Nat.zero_le (w₂ * (k + b + 1))])
      ((Nat.mul_le_mul_left _ lw).trans (w153357 X)), fun N α w465181 dα w314287 => ?_⟩
  · have w702372 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact (ch Ξ q).imp fun _ => .imp fun _ => .imp fun _ => .imp fun _ a => ⟨w961937 a.1 ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (w857491 X _ w702372)), a.2⟩
  obtain ⟨d, d1, -, h3⟩ := h3 N w314287
  obtain ⟨j, hj, t1, t2⟩ := h3 α (w651009 w465181 le_rfl (by omega)) dα
  have w702372 := Real.log_natCast_nonneg N
  refine ⟨⟨w465181.2.2.1, w465181.2.2.2.1⟩, mul_pos p1 w450000, mul_pos p2 z0.1, by positivity,
    fun x => d₀ ^ w₂ * (ρ ^ w₂ * (d * j x ^ w₁)) ^ k, (w964983.P.w733708 c₀).2 (((((((w964983.P.w733708 c₀).1 hj).pow w₁).const_mul
      d).const_mul _).pow k).const_mul _), fun x q => mul_ne_zero (pow_ne_zero _ d0)
        (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ w873201) (mul_ne_zero d1 (pow_ne_zero _ fun e => ?_)))),
    fun i => w339806 (w028082 (t1 i) t0 w450000 z0.1) (le_trans ?_ (w857491 X _ w702372)) fun x _ => ?_⟩
  · obtain ⟨i, n⟩ := Function.ne_iff.1 (w848586 e0 q)
    have := (w954638 (t2 i) q).2 (.refl ℂ)
    rw [e, zero_smul, show (RingEquiv.refl ℂ) ∘ (0 : Fin (r D 3) → ℂ) = 0 from rfl, norm_zero, zero_pow p1.ne', mul_zero] at this
    exact mul_ne_zero d1 (pow_ne_zero _ n) (norm_le_zero_iff.1 this)
  · have : (w₂ : ℝ) ≤ ((X + (a + 3) : ℕ) + Real.log N + 2) ^ c := le_trans (by exact_mod_cast le_add_self.trans lw)
      (pow_le_pow_left₀ (a := ((X + (a + 3) : ℕ) : ℝ) + 2) (by positivity) (by linarith) c)
    generalize (((X + (a + 3) : ℕ) : ℝ) + Real.log N + 2) ^ c = T at this
    push_cast
    linarith [mul_le_mul_of_nonneg_left hb w₂.cast_nonneg, mul_le_mul_of_nonneg_right this b.cast_nonneg,
      mul_nonneg (by positivity : (0 : ℝ) ≤ w₀ + 1) (w₂.cast_nonneg.trans this)]
  · simp only [Pi.smul_apply, smul_eq_mul]
    ring
theorem w218121 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w130284 : v783488.w832119) (s0 : v699051 D) (_ : c ≤ w608293) (kl : (w825663 D.L ℤ).det.natAbs ≤ w399838.A 6 w608293)
    (w882505 : w399838.v683949.w471342 S D ((w399838.v683949.w451517 D + 5) ^ c) w608293 (z D 3)) (h : w399838.v683949.w653217 S D (n + D.n) c r z) : ∃ c ≤ w399838.A 30 w608293, w399838.v683949.w692142 S D c := by
  obtain ⟨c₀, -⟩ := w130284 D
  have w277002 := w610298 (D := D)
  obtain ⟨⟨w, e0, -⟩, h3⟩ := h D 1 _ 3 s0 (by omega) w277002 three_pos dvd_rfl (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D 1 3 s0 w277002 three_pos dvd_rfl (by omega)
  obtain ⟨ρ, d₀, k, _, w873201, d0, w833574, w450000, t0⟩ := w882505 w e0
  obtain ⟨-, -, -, w579066, w702372⟩ := e0.pos
  obtain ⟨ρ₁, e1⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w₂) p1
  have : w ≤ w399838.A 9 w608293 := (le_self_add.trans w702372).trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  have : w₁ ≤ w399838.A 9 w608293 := (le_self_add.trans lw).trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  have : w₂ ≤ w399838.A 9 w608293 := (le_add_self.trans lw).trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  have : w608293 ≤ w608293 := le_rfl
  have kw := mul_pos w450000 w579066
  refine ⟨(k + w + (w * w₁ + k * w * w₂)) * ((w₁ + w₂ + (w + k * w)) * (w * w608293 + 1)) + (w + w * w₁ * k + k * w * w₂ * w) +
    ((w825663 D.L ℤ).det.natAbs + 3 + 1) * c, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, w, w * w₁ * k, k * w * w₂ * w, w579066, by positivity, by positivity,
    le_add_self.trans le_self_add, fun N w314287 => ?_⟩
  obtain ⟨d, d1, w225860, h3⟩ := h3 N w314287
  have l1 := Real.log_natCast_nonneg N
  have f := w596892 (t := Real.log N + 2) (by linarith) ((w825663 D.L ℤ).det.natAbs + 3) ((k + w + (w * w₁ + k * w * w₂)) *
    ((w₁ + w₂ + (w + k * w)) * (w * w608293 + 1)) + (w + w * w₁ * k + k * w * w₂ * w)) c
  rw [add_assoc _ (Real.log N), add_comm _ (Real.log N + 2)] at w225860 h3
  have u : 1 ≤ (Real.log N + 2 + ((w825663 D.L ℤ).det.natAbs + 3 : ℕ)) ^ c := one_le_pow₀ (le_add_of_le_of_nonneg (by linarith) (Nat.cast_nonneg _))
  generalize (Real.log N + 2 + ((w825663 D.L ℤ).det.natAbs + 3 : ℕ)) ^ c = T at f w225860 h3 u
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (w * w608293 + 1) * T := ⟨_, rfl⟩
  have w247127 : (1 : ℝ) ≤ w := Nat.one_le_cast.2 w579066
  have w669257 : (w608293 : ℝ) ≤ w * w608293 := le_mul_of_one_le_left w608293.cast_nonneg w247127
  have w971503 : (w * w608293 : ℝ) ≤ B := hB ▸ (le_add_of_nonneg_right zero_le_one).trans (le_mul_of_one_le_right (by positivity) u)
  have w643057 : T ≤ B := hB ▸ le_mul_of_one_le_left (by linarith) (le_add_of_nonneg_left (by positivity))
  have w858269 : 0 ≤ B := by linarith
  have w101995 : (w608293 : ℝ) ≤ (w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B := (w669257.trans w971503).trans (le_add_of_nonneg_of_le (by positivity)
    (le_mul_of_one_le_left w858269 (Nat.one_le_cast.2 (by omega))))
  have w617143 := W.w249835.mono (W.w249835.pow w833574 w) w971503
  have w020316 := W.w249835.mono w225860 w643057
  have w209388 := W.w249835.mul (W.w249835.pow w617143 (w₁ + w₂)) (W.w249835.pow w020316 (w + k * w))
  have w574720 := W.w249835.mono w833574 w101995
  replace f := le_trans (a := (k + w : ℕ) * ((w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B) + (w * w₁ + k * w * w₂ : ℕ) *
    ((w₁ + w₂ : ℕ) * B + (w + k * w : ℕ) * B)) (by
      rw [Nat.cast_add (_ * _) (w + _ + _), add_assoc, add_mul]
      exact le_add_of_le_of_nonneg (le_of_eq (by rw [hB]; push_cast; ring)) (by positivity)) f
  refine ⟨_, mul_ne_zero (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ d0)) (pow_ne_zero _ d1))) (pow_ne_zero _ d0),
    W.w249835.mono (W.w249835.mul (W.w249835.pow w209388 _) (W.w249835.pow w574720 _)) f, fun α b dα => ?_⟩
  obtain ⟨j, hj, t⟩ := h3 α b dα
  have t1 : v033979 D.X B (d₀ ^ w) w (k * w) (fun y i => (S.C D).θ 3 (w039537 α y) i ^ w) fun y => ρ • z D 3 (w039537 α y) :=
    ⟨fun i => w339806 (w315758 (w255593 _ _ Unit _ _ 0 _ _ _ _ 0 w579066 (t0.2 i)).2.2.1 b.2.2.2.1) w971503 fun _ _ => (mul_pow _ _ _).symm,
      fun i => w339806 (w315758 (w255593 _ _ Unit _ _ 0 _ _ _ _ 0 w579066 (t0.1 i)).2.1 b.2.2.2.1) w971503 fun _ _ => by rw [mul_pow, pow_mul]⟩
  have t2 := w435160 t1 (σ := fun y => (ρ₁ / ρ * j y) ^ k) (τ := fun y => ρ₁ / ρ * j y) fun _ => (pow_mul _ _ _).symm
  rw [show (fun y => (ρ₁ / ρ * j y) • ρ • z D 3 (w039537 α y)) = fun y => ρ₁ • j y • z D 3 (w039537 α y) from funext fun y => by
    rw [smul_smul, smul_smul, mul_right_comm, div_mul_cancel₀ _ w873201]] at t2
  exact ⟨_, (w964983.P.w733708 c₀).2 ((((w964983.P.w733708 c₀).1 hj).const_mul (ρ₁ / ρ)).pow k), w782024 (w064513 (w064513 t2
    (w435160 (w782024 t w643057) (σ := fun _ => ρ₁) (τ := fun _ => ρ) fun _ => e1) w617143 w020316 w579066 kw p1 p2) (w782024 t0 w101995) w209388 w574720
      (mul_pos w579066 p1) (mul_pos kw p2) w450000 w579066) f⟩
theorem w666122 (h : w399838.v683949.w692142 S D c) : w399838.v683949.w897115 S D (c + (0 + 1) * c) := fun y q η α N w512593 p hm w807418 => by
  obtain ⟨e, w, w', e0, w579066, -, l, h⟩ := h
  obtain ⟨d, d0, -, h⟩ := h N w807418.1
  have dα := w377220 w807418.1 (w039603.1 w807418).2.2.1
  obtain ⟨j, -, t⟩ := h α (w189003 (w366866 hm w807418.2.1) w807418.1 dα) dα
  have w702372 := Real.log_natCast_nonneg N
  obtain ⟨n0, s, s0, hs⟩ := w745798 t d0 w579066 (by positivity) q p
  obtain ⟨τ, a⟩ := IsAlgClosed.exists_pow_nat_eq (s * j y) e0
  obtain ⟨i₀, n1⟩ := Function.ne_iff.1 n0
  refine ⟨(w462446 _).model.ne _ (hm.2 y q), τ, ne_zero_pow e0.ne' (a.trans_ne (mul_ne_zero s0 (left_ne_zero_of_mul n1))), fun i =>
    w938261 e0 (by positivity) ?_⟩
  rw [mul_pow, a, mul_assoc]
  refine W.w249835.mono (hs i) (le_trans ?_ (w596892 (by linarith) 0 c c))
  rw [Nat.cast_zero, add_zero, add_one_mul, add_comm]
  exact add_le_add (mul_le_mul (Nat.cast_le.2 (by omega)) (le_trans (by linarith) (le_self_pow₀ (by linarith) (by omega))) w512593
    c.cast_nonneg) (pow_le_pow_left₀ (by linarith) (by linarith) c)
theorem _root_.w399838.v683949.w574703 (w130284 : v783488.w832119) (S : w911996) : w399838.v683949.w265044 S := by
  rintro D n w608293 ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ w774495 sz ⟨c, l, r, z, h, w882505⟩
  have k := w218121 w774495 w130284 s0 l (w399838.w693945.w957665 w774495 sz) w882505 h
  exact ⟨w411885 w774495 w130284 s0 l (w399838.w693945.w957665 w774495 sz) w882505 h, k, k.elim fun c ⟨_, a⟩ => ⟨_, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, w666122 a⟩⟩
end w581521.w612598.Q
