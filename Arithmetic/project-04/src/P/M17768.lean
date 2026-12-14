import P.M61470

set_option autoImplicit false
noncomputable section
namespace w258468.w670519.C
open IntermediateField Set Submodule w258468.C
open w803620 (Box)
open Fintype (card)

theorem v952775 {n d m B t : ℕ} (w858269 : 0 < B) (t0 : 0 < t) (h : d ≤ n) (h' : m ≤ (d + 3) * B) : 2 * (1 + (n + 1) * (2 * (t + (2 * t + 1) * m * d + 1) + 1)) ≤ 32 * (n + 3) ^ 3 * B * t := by
  obtain ⟨X, hX⟩ : ∃ X, X = (n + 3) * B * (n + 3) * t := ⟨_, rfl⟩
  have a : t ≤ X := hX ▸ Nat.le_mul_of_pos_left t (by positivity)
  have b : (2 * t + 1) * m * d ≤ 3 * X := (Nat.mul_le_mul (Nat.mul_le_mul (show 2 * t + 1 ≤ 3 * t by omega) (h'.trans (Nat.mul_le_mul_right B (Nat.add_le_add_right h 3))))
    (show d ≤ n + 3 by omega)).trans_eq (by rw [hX]; ring)
  have c : (n + 1) * (2 * (t + (2 * t + 1) * m * d + 1) + 1) ≤ (n + 3) * (11 * X) := Nat.mul_le_mul (by omega) (by omega)
  have e : 0 < (n + 3) * X := Nat.mul_pos (by omega) (by omega)
  rw [show 32 * (n + 3) ^ 3 * B * t = 32 * ((n + 3) * X) by rw [hX]; ring]
  rw [show (n + 3) * (11 * X) = 11 * ((n + 3) * X) by ring] at c
  omega

theorem v122109 (w676138 : w803620.w846000) (w075181 : w803620.w230998) (w907786 : w258468.C.w329354) (w847778 : w258468.C.w280370) (fib : w258468.C.w811979) (w500014 : w258468.C.w485410) (w646030 : w258468.C.w554994) : w258468.C.w018890 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E w001209 ty w864189 _ μ l F _ _ _ _ w733864 w320304 m0 w379032 lw d B t w N w983202 w627172 w807418 w858269 hp w579066 wt w279451
  have mul := fun c c' => ((w907786 k K M σ z D y E w001209 ty w864189 μ l w379032 lw).1 c c').2
  replace w847778 := fun (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] => w847778 k K M σ z D y E w001209 ty w864189 μ l F w733864 w320304 m0 w379032 lw
  have mono : ∀ c c', c ≤ c' → v844034 D μ y c ≤ v844034 D μ y c' := fun c c' h => span_mono fun f ⟨a, p, q⟩ => ⟨a, p.trans h, q⟩
  have w857491 : ∀ c j, v844034 D μ y c ^ (j + 1) ≤ v844034 D μ y ((j + 1) * c) := fun c j => by
    induction j with
    | zero => rw [zero_add, pow_one, one_mul]
    | succ j ih =>
      rw [pow_succ, add_one_mul (j + 1)]
      exact (mul_le_mul' ih le_rfl).trans (mul _ _)
  have up : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] (U U' : Submodule k M) N, U ≤ U' → Box k F (U : Set M) N → Box k F (U' : Set M) N :=
    fun F _ _ _ _ U U' N h b => ((w075181 k F M U N).2 b).2.1 1 one_ne_zero _ fun u m => (one_mul u).symm ▸ h m
  have sc : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] (c c' N N' j : ℕ), 0 < j → N' ≤ j * N → j * c ≤ c' → Box k F (v844034 D μ y c : Set M) N →
      Box k F (v844034 D μ y c' : Set M) N' := fun F _ _ _ _ c c' N N' j w271445 h h' b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero w271445.ne'
    exact up F _ _ N' ((w857491 c j).trans (mono _ _ h')) (((w075181 k F M _ N).2 b).1 _ N' h)
  have t0 : 0 < t := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at wt; omega
  obtain ⟨c1, c2⟩ := w847778 F (2 * t) w w579066 (sc F w _ N _ (2 * t) (by omega) (by rw [mul_assoc]; omega) le_rfl w279451)
  rcases d with _ | d
  · have : Algebra.IsAlgebraic F M := trdeg_eq_zero_iff.1 (w627172.trans Nat.cast_zero)
    obtain ⟨m, a, b⟩ := w500014 k K M σ z D y E w001209 ty w864189 μ _ m0 (c1 fun a => IntermediateField.mem_bot.1 (w983202 a (this.isAlgebraic a)))
    exact ⟨m, a.trans (le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1)) (v952775 (d := 0) (m := 0) w858269 t0 w807418 (Nat.zero_le _))), b⟩
  obtain ⟨w₀, q, b, f, m, p0, p1, p2, w042049, w182631⟩ := fib k K M σ z D y E w001209 ty w864189 μ l F w733864 w320304 m0 w379032 lw d B (hp d rfl) w807418 w627172
  obtain ⟨w', c2⟩ := c2 _ _ b f w₀ m p0 p2 w182631
  obtain ⟨θ, w010263, c2⟩ := c2 ((d + 1) * (w' + 1))
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have fg : w803620.v021549 F M := w864189.fg.imp fun S h => adjoin_eq_top_of_adjoin_eq_top k h
  obtain ⟨D', w900527, -⟩ := (w676138 F M fg _ f w042049).1
  have w747348 := w646030 F M fg _ f D' w900527 (w * (w' + 1)) _ θ w010263 (by rwa [Fintype.card_fin, mul_left_comm])
  have w583709 := sc F w (t * (w' + 1) * w) N (w * (w' + 1)) (t * (w' + 1)) (by positivity) ((Nat.mul_le_mul_right _ wt).trans_eq (mul_right_comm _ _ _)) le_rfl w279451
  have w462446 := up M _ _ _ (mul _ _) (((w075181 k F M _ _).2 w583709).2.2 M _ w747348)
  have e : w' ≤ w * (w' + 1) := (Nat.le_succ w').trans (Nat.le_mul_of_pos_left _ w579066)
  obtain ⟨m', a, c⟩ := w500014 k K M σ z D y E w001209 ty w864189 μ _ m0 ((w847778 M (2 * (t + (2 * t + 1) * m * (d + 1) + 1)) (w * (w' + 1)) (by positivity)
    (sc M _ _ _ _ 2 two_pos le_rfl ((Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.add_le_add_left e _) _)).trans_eq (by ring)) w462446)).1 Function.surjective_id)
  exact ⟨m', a.trans (v952775 w858269 t0 w807418 p1), c⟩
end w258468.w670519.C
