import P.M84120
import P.M92866
import P.M99076
import P.M26330
import P.M06210

set_option autoImplicit false
set_option exponentiation.threshold 999
noncomputable section
namespace w399838.w814828
open w581521 w581521.w380013 w581521.w438664 w399838.Y w475972
@[reducible] def w322294 (R₀ : ℕ) : w028937 where
  F x := ack 6 (x + R₀)
  mono _ _ h := ack_mono_right 6 (Nat.add_le_add_right h _)
  le x := ack_mono_right 6 (x.le_add_right _)
  w191519 a := ⟨(w399838.C.w294455 · a), w882135.w919117⟩
  w287158 D := .v376620 fun R => w926680.v782114 D → ∃ c ≤ R, w327415 D c
  lc S D := .v376620 (w231743 S D)
  w797567 _ _ _ := fun ⟨_, l, h⟩ => ⟨let ⟨_, _, h, _⟩ := h.env; h.2.1.trans l, w859732 h.w882505 l⟩
variable {R₀ R : ℕ}
theorem w056814 (j : ℕ) (h : R₀ ≤ R) : A j R₀ ≤ A j R := (ack_mono_right 6 : Monotone (ack 6)).iterate j h
theorem top {P : ℕ → Prop} (h : ∃ c ≤ R₀, P c) : letI := w322294 R₀; w213904 .top (v836415 1) w943200 P :=
  letI := w322294 R₀
  let ⟨c, a, b⟩ := h
  .intro c (b := ⟨fun R _ => (a.trans ((R₀.le_add_left R).trans (lt_ack_right 6 _).le)).trans (w894628 (j := 1) (by decide) le_rfl)⟩) b
theorem v706521 (o : v790910) (a : w693945.v523025 R₀) : @w947202 (w322294 R₀) :=
  letI := w322294 R₀
  { env := fun S D s => by
      obtain ⟨⟨g, c, ζ⟩, u, h⟩ := (w024830 (S := (w859874 S D).v873474 (w943200 D)) (k := v836415 1) (F := fun x => (w943200 x.1).v873474 ((w943200 x.2.1).v873474 (w943200 x.2.2)))
        (P := fun x : w837581 D (S.C D) × ℕ × ℂ => IsAlgebraic ℚ x.2.2 ∧ ∀ (p : ℕ) [Fact p.Prime] (v : w692049.w793557 p), x.2.1 < p → w293723.w686899 v →
          v.σ x.2.2 = x.2.2 → ∃ e : w579524 D (S.C D) p, e.v = v ∧ e.tow837581 = x.1) 0 (let ⟨g, c, ζ, h⟩ := w926113 o S D s; ⟨(g, c, ζ), h⟩)
        fun R _ ⟨⟨R', l, i⟩, _⟩ => let ⟨g, ζ, u, v, w⟩ := i.env; let u := w882135.w673024 u l
          ⟨(g, R', ζ), ⟨⟨u.2.2.1, u.2.2.2.1, u.2.2.2.2.1, u.2.2.2.2.2.1, fun a => u.2.2.2.2.2.2 _ a.2⟩, l, w859732 v l⟩, w882135.w039467 v, w⟩).ex
      exact .intro g (b := ⟨fun R s => (u.le R s).1⟩) (.intro c (b := ⟨fun R s => (u.le R s).2.1⟩) (.intro ζ (b := ⟨fun R s => (u.le R s).2.2⟩) h))
    w750059 := fun S D c => v132842 0 (w884637 o S D c) fun _ _ ⟨⟨_, l, i⟩, _⟩ => (i.w190975 c).1.imp fun _ h => ⟨h.1.trans l, h.2⟩
    w657456 := fun D c => v132842 0 (w418878 o D c) fun _ _ ⟨_, _, l, i⟩ => (i c).imp fun _ h => ⟨h.1.trans l, h.2⟩
    ch := top a.2.1
    hd := top a.2.2
    w500984 := fun D C s K N g d J f => v132842 7 (w681231 o D C s K N g d J f) fun R b ⟨c, t, u, v, w⟩ =>
      ⟨_, le_rfl, w500984 (w658096.w715738 w399838.K.v783589.w180934) D C s K N g R f b c t d J u v w⟩
    gen := fun {D C} s {K N} g f ζ z => w059283 5 (w806956.gen (w389081 o) g z) fun R b ⟨c, t, u, v⟩ =>
      let ⟨n, l, h⟩ := w658096.gen w399838.K.v783589.v818239 (w658096.w715738 w399838.K.v783589.w180934) D C s K N g R f b c t ζ u v; ⟨n, w693945.v381367 l, _, le_rfl, h⟩
    hb := fun S D s t => v132842 30 (w339443 o S D s t) fun _ _ ⟨⟨R, l, i⟩, _⟩ => (w872332 (w140835 o) (w275763 o) (w089755 o)
      (w341051 o) (w186991 o) (w804863 o) (w985906 o) S D R s t i).imp fun _ h => ⟨h.1.trans (w056814 _ l), h.2⟩
    cn := w710869.w351724
    w557745 := w710869.w119533 (w362496 o) (w308728 o) (w961175 o) (w710869.w480758 (w833577 o))
    ce := w710869.w264250 (w362496 o) (w308728 o) }
theorem w844177 {h : ℕ} (b : w524132 R) (e : h ≤ 99 := by decide) : letI := w322294 R; w779882 (v836415 h) R ≤ ack 8 R := by
  letI := w322294 R
  have t : ∀ x, 2 ^ (x + 2) ≤ ack 3 x := fun x => by have := Nat.two_pow_pos x; rw [ack_three, pow_add, pow_add]; omega
  have a : ∀ k, w779882 k R ≤ A (2 * k) R := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k i =>
      have := w214441 k R
      have := @Nat.lt_two_pow_self (w779882 k R)
      rw [w779882, Function.iterate_succ_apply', mul_add, w693945.w160126, w693945.w160126]
      exact ack_mono_right 6 (le_trans (by rw [pow_add]; unfold w779882 at *; omega) ((t _).trans (ack_le_ack (by decide) i)))
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' ((by decide : 1 ≤ 65536).trans b)
  have c : v836415 h ≤ 2 ^ (r - 1) := ((Nat.pow_le_pow_left (show Nat.pow 10 100 ≤ 2 ^ 400 by decide) h).trans_eq (pow_mul 2 400 h).symm).trans
    (Nat.pow_le_pow_right two_pos (by unfold w524132 at b; omega))
  have d := @Nat.lt_two_pow_self r
  have f : 2 ^ (r - 1) ≤ 2 ^ r := Nat.pow_le_pow_right two_pos (r.sub_le 1)
  rw [ack_succ_succ 7]
  exact (a _).trans ((J.w424496 6 _ _).trans (ack_mono_right 7 (le_trans (by rw [pow_add]; omega) ((t r).trans (ack_mono_left r (by decide))))))
theorem exit : w196070 := fun w S D R r₀ _ s i r2 l => by
  letI := w322294 R
  have o : v790910 := ⟨w.w733844, w.ch⟩
  haveI := v706521 o i.abs
  have x : ((w859874 S D).v873474 ((w943200 D).v873474 (w943200 r₀))).p R :=
    ⟨⟨R, le_rfl, i⟩, ⟨⟨R, le_rfl, let ⟨_, _, h, _⟩ := i.env; h.1⟩, R, le_rfl, fun c => (i.w190975 c).2.1⟩, l⟩
  refine ⟨?_, fun t => ?_⟩
  · obtain ⟨c, h⟩ := (w416541 o S D s r₀ r2).w570199
    obtain ⟨c', a, h⟩ := h.v651521 x
    obtain ⟨ζ, b, h⟩ := h.v651521 x
    exact ⟨c, c', a.trans (w844177 i.abs.1), ζ, w859732 b (w844177 i.abs.1), h⟩
  · obtain ⟨c, h⟩ := (w525580 o S (w957435 o) D s t r₀ r2).w570199
    obtain ⟨c', a, h⟩ := h.v651521 x
    exact ⟨c, c', a.trans (w844177 i.abs.1), h⟩
end w399838.w814828
