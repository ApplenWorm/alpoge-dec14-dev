import P.M78336
import P.M20025
import P.M36557
set_option autoImplicit false
noncomputable section

namespace w581521.w612598.Q
open Matrix Complex w581521.Z.v080436
open w692049 (w962158)
open W (w039537 w748115 v699051 v441415 w134706 v413262 Le v033979 v200799 w381933 w289150 v426578)
open w926680 (v782114)
open W.w703024 (w255593)
open w209888 (w271790 w169845)
variable {D₀ D : w063846} {κ κ' : Type} [Fintype κ] [Fintype κ'] {B B' : ℝ}

variable (S : w911996) (R : ∀ D : w063846, ℕ → (w295602 D.n ℝ → Fin (v426578 D + 1) → ℂ) → MvPolynomial (Fin (v426578 D + 1)) ℂ → Prop)
theorem w550093 (w130284 : v783488.w832119) (w882505 : w490898) (cr : v782114 D₀) (al : w851393 (S.C D₀)) (h : ∀ n, ∃ (c : ℕ) (r : w063846 → ℕ → ℕ)
    (z : ∀ D M, w295602 D.n ℝ → Fin (r D M) → ℂ), ∀ D ι X, v699051 D → D.n ≤ n → w748115 D₀ D ι X X → 3 ≤ X →
    (∃ w, v200799 D 3 w (z D 3) ((X + 2) ^ c) ∧ w381933 D 3 w ((S.C D).θ 3) (z D 3) ∧ ∀ Ξ : Finset _, ↑Ξ ⊆ D.X →
      ∃ s 𝔇, w289150 D (z D 3) Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ R D w s 𝔇) ∧
    ∀ D' ι' M', v699051 D' → w748115 D₀ D' ι' X X → 0 < M' → 3 ∣ M' → M' ≤ X → ∃ w w' : ℕ, 0 < w ∧ 0 < w' ∧ w + w' ≤ (X + 2) ^ c ∧
      ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧ w134706 ((X + Real.log N + 2) ^ c) d ∧ ∀ α, w748115 D' D α N X → (∀ i k, (α i k).den ∣ N) →
        ∃ j, D'.w750543 j ∧ v033979 D'.X ((X + Real.log N + 2) ^ c) d w w' (fun y => j y • z D 3 (w039537 α y)) (z D' M')) (n : ℕ) :
    ∃ c : ℕ, ∀ D ι (X : ℕ), v699051 D → D.n ≤ n → w748115 D₀ D ι X X →
      ∃ (r w : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ), v200799 D 3 w z ((X + 2) ^ c) ∧ w381933 D 3 w ((S.C D).θ 3) z ∧
        (∀ Ξ : Finset _, ↑Ξ ⊆ D.X → ∃ s 𝔇, w289150 D z Ξ ((X + Real.log (1 + Ξ.card) + 2) ^ c) s 𝔇 ∧ R D w s 𝔇) ∧
        ∃ w₁ w₂ : ℕ, w₁ + w₂ ≤ (X + 2) ^ c ∧ ∀ (N : ℕ) α, w748115 D₀ D α N X → (∀ i k, (α i k).den ∣ N) → 0 < N →
          w497977 ((S.C D₀).θ 3) z α w₁ w₂ ((X + Real.log N + 2) ^ c) := by
  obtain ⟨c, r, z, h⟩ := h (n + D₀.n)
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ := cr
  obtain ⟨c₀, -⟩ := w130284 D₀
  have w277002 := w610298 (D := D₀)
  obtain ⟨w₀, e0, z0, -⟩ := (h D₀ 1 _ s0 (by omega) w277002 (by omega)).1
  obtain ⟨ρ, d₀, k, B₀, w873201, d0, w450000, t0, -⟩ := w882505 D₀ _ _ _ _ _ al e0 z0
  obtain ⟨b, hb⟩ := exists_nat_ge B₀
  generalize (w825663 D₀.L ℤ).det.natAbs = a at w277002 e0
  have w857491 : ∀ (X : ℕ) (L : ℝ), 0 ≤ L → ((k + w₀ + b : ℕ) + 1) * ((X + (a + 3) : ℕ) + L + 2) ^ c ≤
      (X + L + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X L l =>
    le_of_eq_of_le (by push_cast; ring) (w596892 (le_add_of_nonneg_left (by positivity)) (a + 3) _ c)
  have w153357 : ∀ X : ℕ, (k + w₀ + b + 1) * (X + (a + 3) + 2) ^ c ≤ (X + 2) ^ (k + w₀ + b + (a + 3 + 1) * c) := fun X => by
    have := w857491 X 0 le_rfl
    rw [add_zero, add_zero] at this
    exact_mod_cast this
  refine ⟨k + w₀ + b + (a + 3 + 1) * c, fun D ι X s l w910061 => ?_⟩
  obtain ⟨⟨w, e1, w617143, ch⟩, h3⟩ := h D ι (X + (a + 3)) s (by omega) (w651009 w910061 (by omega) (by omega)) (by omega)
  obtain ⟨w₁, w₂, p1, p2, lw, h3⟩ := h3 D₀ 1 3 s0 (w651009 w277002 (by omega) (by omega)) three_pos dvd_rfl (by omega)
  refine ⟨_, w, _, w470739 e1 ((Nat.le_mul_of_pos_left _ (by omega)).trans (w153357 X)), w617143, fun Ξ q => ?_, w₁ * k, w₂ * w₀,
    le_trans (by nlinarith [Nat.zero_le (w₁ * (w₀ + b + 1)), Nat.zero_le (w₂ * (k + b + 1))])
      ((Nat.mul_le_mul_left _ lw).trans (w153357 X)), fun N α w465181 dα w314287 => ?_⟩
  · have w702372 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    exact (ch Ξ q).imp fun _ => .imp fun _ a => ⟨w961937 a.1 ((le_mul_of_one_le_left (by positivity)
      (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans (w857491 X _ w702372)), a.2⟩
  obtain ⟨d, d1, -, h3⟩ := h3 N w314287
  obtain ⟨j, hj, t1, t2⟩ := h3 α (w651009 w465181 le_rfl (by omega)) dα
  have w702372 := Real.log_natCast_nonneg N
  refine ⟨⟨w465181.2.2.1, w465181.2.2.2.1⟩, mul_pos p1 w450000, mul_pos p2 z0.1, by positivity,
    fun x => d₀ ^ w₂ * (ρ ^ w₂ * (d * j x ^ w₁)) ^ k, (w964983.P.w733708 c₀).2 (((((((w964983.P.w733708 c₀).1 hj).pow w₁).const_mul
      d).const_mul _).pow k).const_mul _), fun x q => mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 d0.ne'))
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

theorem w744099 (w130284 : v783488.w832119) (w882505 : w490898) (h : w632733.w926431 S) : w873567.w265044 S := fun D₀ cr al n =>
  (w550093 S (fun D w s 𝔇 => ∃ β h, w873567.w850611 D 3 w s 𝔇 β h) w130284 w882505 cr al (fun n => (h D₀ cr n).imp fun _ => .imp fun _ => .imp
    fun _ h D ι X a b c d => (h D ι X 3 a b c three_pos dvd_rfl d).imp_left (.imp fun _ e => ⟨e.1, e.2.1, fun Ξ q =>
      let ⟨s, 𝔇, β, g, u, v⟩ := e.2.2 Ξ q; ⟨s, 𝔇, u, β, g, v⟩⟩)) n).imp fun _ h D ι X a b c =>
    let ⟨r, w, z, e1, e2, w694113, w033666⟩ := h D ι X a b c
    ⟨r, w, z, e1, e2, fun Ξ q => let ⟨s, 𝔇, u, β, g, v⟩ := w694113 Ξ q; ⟨s, 𝔇, β, g, u, v⟩, w033666⟩

theorem w827231 (w130284 : v783488.w832119) : w116076 S := fun _ w882505 pl h => by
  have w574703 : w265044 S := fun D₀ cr al n => (w550093 S (fun _ _ _ _ => True) w130284 w882505 cr al (fun n => (h D₀ cr n).imp fun _ => .imp
    fun _ => .imp fun _ h D ι X a b c d => let ⟨⟨w, e1, e2⟩, w694113, w033666⟩ := h D ι X 3 a b c three_pos dvd_rfl d
      ⟨⟨w, e1, e2, fun Ξ q => (w694113 Ξ q).imp fun _ => .imp fun _ u => ⟨u, trivial⟩⟩, w033666⟩) n).imp fun _ h D ι X a b c =>
    let ⟨r, w, z, e1, e2, w694113, w033666⟩ := h D ι X a b c
    ⟨r, w, z, e1, e2, fun Ξ q => (w694113 Ξ q).imp fun _ => .imp fun _ u => u.1, w033666⟩
  refine ⟨w574703, fun D cr => ?_⟩
  by_cases al : w851393 (S.C D)
  swap
  · exact ⟨0, fun y q η _ _ _ p => (al ⟨y, q, η, p⟩).elim⟩
  obtain ⟨c, h⟩ := w574703 D cr al D.n
  obtain ⟨_, _, _, _, _, _, _, _, ⟨⟨s0, -⟩, -⟩, -⟩ := cr
  obtain ⟨r, w, z, e0, z0, -, w₁, w₂, -, h⟩ := h D 1 _ s0 le_rfl w610298
  obtain ⟨ρ, d, k, B₀, w873201, d0, w450000, -, t0⟩ := w882505 D _ _ _ _ _ al e0 z0
  obtain ⟨b, hb⟩ := exists_nat_ge B₀
  refine ⟨b + k + k * w₂ + ((w825663 D.L ℤ).det.natAbs + 3 + 1) * (c + 1), fun y q η α N w512593 p hm w807418 => ?_⟩
  have dα := w377220 w807418.1 (w039603.1 w807418).2.2.1
  have m := hm.2 y q
  obtain ⟨-, s, s0, hs⟩ := (pl _ _ _ _ _ _ _ _ _ _ (h N α (w189003 (w366866 hm w807418.2.1) w807418.1 dα) dα w807418.1)).1 y q η w512593 (w848586 e0 m) p
  obtain ⟨t, e⟩ := IsAlgClosed.exists_pow_nat_eq ((s / ρ) ^ k * d) z0.1
  have w702372 := Real.log_natCast_nonneg N
  refine ⟨(w462446 _).model.ne _ m, t, ne_zero_pow z0.1.ne' (e.trans_ne (mul_ne_zero (pow_ne_zero _ (div_ne_zero s0 w873201))
    (Nat.cast_ne_zero.2 d0.ne'))), fun i => w938261 z0.1 (by positivity) ?_⟩
  rw [mul_pow, e, mul_assoc]
  refine W.w249835.mono (w046543 (w954638 (t0 i) m) fun i => by
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ w873201]; exact hs i) (le_trans ?_ (w596892 (by linarith) _ _ _))
  generalize (w825663 D.L ℤ).det.natAbs + 3 = a
  have a0 : (0 : ℝ) ≤ a := a.cast_nonneg
  have u1 : 1 ≤ η + Real.log N + 2 + a := by linarith
  have w780697 := (pow_le_pow_left₀ (by positivity) (show a + Real.log N + 2 ≤ η + Real.log N + 2 + a by linarith) c).trans
    (pow_le_pow_right₀ u1 c.le_succ)
  have w991243 := le_self_pow₀ u1 c.succ_ne_zero
  generalize (η + Real.log N + 2 + a) ^ (c + 1) = T at w780697 w991243 ⊢
  push_cast
  linarith [mul_le_mul_of_nonneg_left w780697 k.cast_nonneg, le_mul_of_one_le_right b.cast_nonneg (u1.trans w991243),
    mul_le_mul_of_nonneg_left (show η ≤ T by linarith) (by positivity : (0 : ℝ) ≤ k * w₂)]

end w581521.w612598.Q
