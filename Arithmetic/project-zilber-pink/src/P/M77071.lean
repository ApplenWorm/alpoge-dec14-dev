import P.M01942
import P.M55320

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 3000
namespace w399838.v683949
open w581521

theorem w056818 {S : w911996} {D : w063846} {n R : ℕ} (h : w930344 S D n R) : w015360 S D n R := by
  obtain ⟨c, l, r, z, hz, -⟩ := h
  refine ⟨c, l, r, z, fun D ι X M a b c d e f => ?_⟩
  obtain ⟨⟨w, h1, h2, h3⟩, h4⟩ := hz D ι X M a b c d e f
  exact ⟨⟨w, h1, h2⟩, fun Ξ w943557 => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ w943557; ⟨s, 𝔇, h5⟩, h4⟩
theorem w955566 {R : ℕ} (b : w524132 R) : (ack 6)^[T.v836415 8] R ≤ ack 8 R := by
  have t : ∀ c, (ack 6)^[c] R ≤ ack 7 (R + c) := fun c => by
    induction c with
    | zero => exact (lt_ack_right 7 R).le
    | succ c h => rw [Function.iterate_succ_apply', ← add_assoc, ack_succ_succ]; exact ack_mono_right 6 h
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (n := R) (by unfold w524132 at b; omega)
  have p : T.v836415 8 ≤ 2 ^ r := le_trans (by norm_num [T.v836415]) (Nat.pow_le_pow_right two_pos (show 2700 ≤ r by unfold w524132 at b; omega))
  have q := @Nat.lt_two_pow_self r
  rw [ack_succ_succ]
  refine (t _).trans (ack_mono_right 7 (le_trans ?_ (ack_mono_left r (show 3 ≤ 7 + 1 by decide))))
  generalize T.v836415 8 = x at p
  show _ ≤ ack 3 r
  rw [ack_three, pow_add]; omega
theorem v537254 (ty : w209888.w101737) (el : w209888.w220970) (w110666 : E.w416950) (w485162 : F.w814132) (aut : w810138.F.w781405) (cn : w964983.w731612) (up : w209888.w782148) (w357546 : w209888.w399240)
    (fr : w021657) {F : ℕ → ℕ} (g : w265480 F) (w670006 : ∀ R, ack 8 R ≤ F R) {S : w911996} {D D' : w063846} {R : ℕ} (cr : w926680.v782114 D) (a : w094225 D R) (b : w094225 D' R)
    (w456816 : ∀ n R', R ≤ R' → D.n ≤ n → n ≤ R' → w015360 S D n (F R')) :
    ∃ n ≤ F R, ∀ j R', R ≤ R' → j ≤ R' → w597595 (w733626 F R') (w803234 D D' n j) := by
  let _ : T.Sc := ⟨ack 6, ack_mono_right 6, fun _ => le_rfl⟩
  let _ : T.v686540 w063846 := ⟨fun X => .v376620 (w094225 X)⟩
  have : X.w094225 := ⟨fun X R (h : ∃ r ≤ R, w094225 X r) => h.elim fun _ h => ⟨h.2.sz.1.trans h.1, fun i j k =>
    (Int.natCast_natAbs _).ge.trans (Nat.cast_le.2 ((h.2.sz.2 i j k).trans h.1))⟩⟩
  have e : ∀ R', R ≤ R' → T.w779882 (T.v836415 8) R' ≤ F R' := fun R' l => (w955566 (le_trans a.w641148 l)).trans (w670006 R')
  have i : ∀ x, x ≤ F x := fun x => (lt_ack_right 8 x).le.trans (w670006 x)
  obtain ⟨c₁, l, h⟩ := (w608183.w231855 ty (fun X => .v376620 (el X) fun R (h : ∃ r ≤ R, w094225 X r) => h.elim fun _ h =>
      h.2.w777923.imp fun _ x => ⟨x.1.trans (h.1.trans (T.w214441 _ _)), x.2⟩)
    (w608183.Ab.w500848 cn up w357546 fun n s => ⟨n * n * s + n + (n.factorial + 2 * n + (1 + n ^ 2 + 3 * n ^ 2)), (fr n).2.2.2.2 s⟩) w110666 w485162 aut S
    D D' cr).v651521 (R := R) ⟨⟨R, le_rfl, a⟩, R, le_rfl, b⟩
  obtain ⟨c, k, r, z, w⟩ := w456816 (max D.n c₁) (F R) (i R) (le_max_left _ _) (max_le (a.sz.1.trans (i R)) (le_trans l (e R le_rfl)))
  obtain ⟨n, l, h⟩ := (h c r z fun D ι Y M s k => w D ι Y M s (k.trans (le_max_right _ _))).v651521 (R := R) ⟨⟨R, le_rfl, a⟩, R, le_rfl, b⟩
  refine ⟨n, le_trans l (e R le_rfl), fun j R' p q => ?_⟩
  have u := (i R').trans (i _)
  exact ((h j).v651521 (R := F (F R')) ⟨⟨⟨⟨R, p.trans u, a⟩, R, p.trans u, b⟩, k.trans (g.mono (g.mono p))⟩, q.trans u⟩).imp fun c x =>
    ⟨le_trans x.1 ((e _ (p.trans u)).trans (Function.monotone_iterate_of_id_le i (by decide : 3 ≤ 99) R')), x.2⟩
end w399838.v683949
