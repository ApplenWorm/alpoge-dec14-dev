import P.M80517
import P.M83926
import P.M94070
import P.M17472
import P.M64651
import P.M71428
import P.M14002
import P.M86627

set_option autoImplicit false
noncomputable section
namespace w399838.v683949
open w581521 w693945 w764516 Matrix
open J (v124077)
section
variable (F : ℕ → ℕ) (S : w911996)
def w943318 := w276988.w139441 F fun D _ b => w094225 D b ∧ w365036 D b ∧ w597595 b (w694372 (1 + D.n + D.n))
def w566050 : Prop := ∀ D n R, w424436.v782114 R D → n ≤ R → w597595 (F R) (w754807 S D n) ∧ w597595 (F R) (w692142 S D) ∧ w597595 (F R) (w897115 S D)
def w960160 := X.w497402 F (w828467 S)
def w910317 := X.w497402 F (w739612 S)
def w962573 : Prop := ∀ D n R, w424436.v782114 R D → n ≤ R → w597595 (F R) (w191720 S D n)
end
variable {F : ℕ → ℕ} {S : w911996} {D : w063846} {R a b j n : ℕ} {P : ℕ → Prop}
theorem w597595.up (h : w597595 a P) (l : a ≤ b) : w597595 b P := h.imp fun _ h => ⟨h.1.trans l, h.2⟩
theorem w597595.v512875 (g : w265480 F) (i k : ℕ) (h : w597595 (A j (F^[i] R)) P) (l : j + 9 * i ≤ 9 * k := by decide) : w597595 (F^[k] R) P :=
  h.up (st' g i k le_rfl l)
theorem w318681 (g : w265480 F) (R i k : ℕ) (l : i ≤ k := by decide) : F^[i] R ≤ F^[k] R := J.w844177 g l R
theorem w040329 (h : w424436.v782114 R D) : w224615 D R := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.w996675.2.2.1.1
theorem w599384 (h : w424436.v782114 R D) : W.v699051 D := let ⟨_, _, _, _, _, _, _, _, d⟩ := h; d.w996675.1.cut.w996675.1
theorem w646542 (nm : w451509 F S) (s : w224615 D R) (l : F R ≤ b) : w922881 S D b := by
  obtain ⟨r, ⟨k, w265582, -, w450000, f, -, u⟩, -⟩ := nm.nm D 3 R s ⟨three_pos, dvd_rfl, le_trans (by decide) s.1⟩
  exact ⟨r.trans l, k, w265582.trans l, w450000, fun j h => ⟨u j h, fun ⟨P, p, e⟩ => w632733.K.w212795 (w926680.J.w029398 f p) e⟩⟩
theorem w930344.w456816 (h : w930344 S D n R) : w015360 S D n R := let ⟨c, l, r, z, h, _⟩ := h
  ⟨c, l, r, z, fun D ι X M a b c d e f => let ⟨⟨w, h1, h2, h3⟩, h4⟩ := h D ι X M a b c d e f
    ⟨⟨w, h1, h2⟩, fun Ξ q => let ⟨s, 𝔇, _, _, h5, _⟩ := h3 Ξ q; ⟨s, 𝔇, h5⟩, h4⟩⟩
theorem w781172 (el : w161089) (s : w224615 D R) : w597595 (A 11 R) (w694372 (1 + D.n + D.n)) := by
  have w774495 := s.1
  have := s.2.1.1
  exact v687841 (el _ (A 2 R) (w641148 w774495) (by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w693945.ad w774495 | apply mu w774495 | apply w857491 w774495 | apply w249014 w774495))
theorem w734067 (el : w161089) (eq : w220970) (s : w224615 D R) : w597595 (A 41 R) (w598314 D) :=
  v687841 (eq D _ (w641148 s.1) (w385090 (w899648 s (v381367 le_rfl))) (w781172 el s))

theorem w063075 (el : w161089) (eq : w220970) (g : w265480 F) : w276988.w220970 (w733626 F) := fun D R b s l x m a h u => by
  obtain ⟨c, _, e⟩ := w734067 el eq s
  obtain ⟨G, q, μ, v⟩ := (e x m a R h).1 u
  have w774495 := s.1
  have : R ≤ R := le_rfl
  have y : (R + 2) ^ c ≤ b := (st' (j := 42) g 0 99 (show _ ≤ A 42 R from by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w693945.ad w774495 | apply v665522 w774495 | apply w857491 w774495 | apply w249014 w774495)).trans l
  exact ⟨G, q, μ, ⟨v.sz.1, v.sz.2.1, fun p w => ⟨(v.sz.2.2 p w).1.trans y, fun i => ((v.sz.2.2 p w).2 i).trans (Int.ofNat_le.2 y)⟩⟩,
    v.w324956, v.aut⟩
theorem w833574 (w942729 : w651187.w349564) (el : w161089) (ke : w220639) (pi : w102403) (eq : w220970) (g : w265480 F) (w293067 : w299075 F) (pt : w458504 F) : w943318 (w733626 F) :=
  fun D R b s l => by
  have l1 := (w318681 g R 1 99).trans l
  have s1 := w899648 s (v124077 g R)
  exact ⟨⟨s1.1.trans l1, w385090 (w899648 s1 l1), w293067 D R b s l1, (w597595.v512875 g 0 99 (w942729 D R s.1 (w385090 s))).up l,
    (w597595.v512875 g 1 99 (pi ke D _ s1.1 (w385090 s1) (pt D R _ s le_rfl))).up l, (w597595.v512875 g 0 99 (w734067 el eq s)).up l⟩, pt D R b s l1,
    (w597595.v512875 g 0 99 (w781172 el s)).up l⟩
theorem w673213 (g : w265480 F) (ws : X.w930344 F S) (c : w424436.v782114 R D) (l : n ≤ R) : w930344 S D (n + D.n) (F^[2] R) :=
  ws D _ _ (c.mono (v124077 g R)) le_add_self (st' (j := 1) g 0 1 (w693945.ad (j := 0) (w040329 c).1 l (w040329 c).2.1.1))
theorem w757750 (w882505 : w490898 S) (w574703 : w265044 S) (g : w265480 F) (nm : w451509 F S) (w398963 : X.w411425 F) (ws : X.w930344 F S) (sp : w561525.w221024 F) : w566050 (w733626 F) S :=
  fun D n R c l => by
  have s := w040329 c
  have s2 := w899648 s (w318681 g R 0 2)
  have w924829 : A 20 (F^[2] R) ≤ F^[5] R := st' g 2 5 le_rfl
  have w550863 := w899648 s (v381367 (j := 16) (w318681 g R 0 7))
  have z := w882505 D _ _ (A 7 (F^[7] R)) s2.1 (w385090 s2) (w646542 nm s (w318681 g R 1 2)) (w597595.up (w398963 _ R s.1 s.2.1.1) (w318681 g R 1 2)) (w673213 g ws c l)
    (v381367 (w924829.trans (w318681 g R 5 7))) fun y h => w592880 g nm sp (w899648 s (w318681 g R 0 5)) (w569026.w708367.w871686 h w924829)
  rw [w400815] at z
  obtain ⟨a1, a2, a3⟩ := w574703 D n _ c.w570199 w550863.1 (w385090 w550863) z
  exact ⟨w597595.v512875 g 7 99 (v687841 (i := 46) a1), w597595.v512875 g 7 99 (v687841 (i := 46) a2), w597595.v512875 g 7 99 (v687841 (i := 56) a3)⟩
theorem w666504 (w574703 : w566050 F S) : X.w094902 F S := fun D R c => (w574703 D 0 R c R.zero_le).2.1
theorem w750059 (fr : w021657) (h : w933428 S) (g : w265480 F) (nm : w451509 F S) (w408590 : w458101 S F) (w574703 : w566050 F S) : X.w933428 (w733626 F) S := fun D R c =>
  have s := w899648 (w040329 c) (v124077 g R)
  w597595.v512875 g 1 99 (h fr D _ s.1 s.2.1.1 (w646542 nm (w040329 c) le_rfl) (w408590 D R _ (w040329 c) le_rfl) (w574703 D 0 R c R.zero_le).2.2)
theorem w657456 (w109143 : w810138.F.w781405) (ch : w365313) (w733006 : w548538) (tr : w493627) (ta : w795634) (h : w238320 S) (g : w265480 F) (w833574 : w943318 F) (ws : X.w930344 F S) :
    X.w238320 (w733626 F) := fun D R c => by
  have s := w040329 c
  have w774495 := s.1
  have := s.2.1.1
  have := w957665 w774495 (w385090 s)
  obtain ⟨d1, -, d2⟩ := w833574 D R _ s le_rfl
  obtain ⟨n, l, t⟩ := ta ch D R (F^[6] R) (w599384 c) w774495 ‹_› (w318681 g R 0 6) (w597595.v512875 g 1 6 (tr w733006 D _ d1 d2))
    ⟨_, st' (j := 9) g 0 6 (show _ ≤ A 9 R from by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w693945.ad w774495 | apply v665522 w774495 | apply w857491 w774495 | apply w249014 w774495), w608183.w952730 D (w599384 c)⟩ fun f _ =>
      ⟨w597595.up (w608183.w119390.w890531 f) (st' (j := 13) g 0 6 (show _ ≤ A 13 R from by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w693945.ad w774495 | apply v665522 w774495 | apply w857491 w774495 | apply w249014 w774495)),
        w597595.up (w608183.w421579.w912281 w109143 w608183.w421579.w755547 D (w599384 c) f) (st' (j := 13) g 0 6 (show _ ≤ A 13 R from by repeat' first | exact v381367 ‹_› | exact up ‹_› | exact w220534 w774495 (by decide) | with_reducible first | apply w693945.ad w774495 | apply v665522 w774495 | apply w857491 w774495 | apply w249014 w774495))⟩
  have w092168 := w899648 s (w318681 g R 0 9)
  exact w597595.v512875 g 9 99 (h D n _ c.w570199 w092168.1 (w385090 w092168) (l.trans (w318681 g R 6 9)) (w597595.v512875 g 6 9 t)
    (w673213 g ws (c.mono (w318681 g R 0 7)) (l.trans (w318681 g R 6 7))).w456816)
theorem w264421 (fr : w021657) (dg : w262085 S) (w627172 : w069435 S) (h : w209483 S) (g : w265480 F) (nm : w451509 F S) (w833574 : w943318 F) (ws : X.w930344 F S)
    (w942729 : X.w933428 F S) : w960160 (w733626 F) S := fun D R c =>
  have s := w040329 c
  have d := (w833574 D R _ s le_rfl).1
  w597595.v512875 g 6 99 (h fr D _ (w833574 D R _ s (w318681 g R 1 6)).1 (w646542 nm s (w318681 g R 1 6))
    (w597595.v512875 g 1 6 (dg fr D _ c.w570199 d (ws D _ R c le_rfl s.2.1.1).w456816)) (w597595.up (w942729 D R c) (w318681 g R 1 6)) (w597595.v512875 g 1 6 (w627172 D _ d)))
theorem v939934 (ke : w220639) (h : w007594 S) (g : w265480 F) (w833574 : w943318 F) (w456816 : w960160 F S) (pt : w566877 S F) : w910317 (w733626 F) S := fun D R c =>
  w597595.v512875 g 1 99 (h ke D _ (w833574 D R _ (w040329 c) le_rfl).1 (w456816 D R c) (pt D R _ (w040329 c) le_rfl))
theorem w232229 (w273546 : w098713 S) (h : w448263 S) (g : w265480 F) (nu : X.w181703 F) (ch : X.w786125 F) (ta : X.w484133 F) (w574703 : w566050 F S) : w962573 (w733626 F) S :=
  fun D n R c l =>
  have b := (w040329 c).1
  have s := w899648 (w040329 c) (w318681 g R 0 8)
  w597595.v512875 g 8 99 (h D n _ c.w570199 s.1 s.2.1.1 ((w574703 D n R c l).1.up (w318681 g R 1 8)) (w597595.v512875 g 1 8 (w273546 n _ (b.trans (v124077 g R))
    (l.trans (v124077 g R)) (nu n R b l) (ch n R b l) (ta n R b l))) ((w574703 D n R c l).2.2.up (w318681 g R 1 8)))
end w399838.v683949
