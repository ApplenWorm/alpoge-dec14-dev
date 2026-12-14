import P.M55320
import P.M71708

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.w632733.T
open Matrix w581521.w612598.Q w581521.w632733.K
open W (w039537 w093127 w748115 v699051 v441415 w134706 v413262 v033979 v200799 w241030 w467740 w213904 w921278 w137743 w156585)
open w926680 (w925012 Span w300119)
open w569026.w708367 (w278755 v481606 w871686)
open W.w703024 (w255593)
section
variable (D₀ : w063846) (y₀ : w295602 D₀.n ℝ) (t₀ : Fin 2 → w427199 D₀.n ℚ) (n w₀ : ℕ)
def w972918 := w399838.w693945.w265926 fun h : w569026.w873392 ∧ w926680.w230289 D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n
def w453748 (c : ℕ) := w399838.w693945.w265926 (fun h : w926680.w303248 ∧ 0 < w₀ ∧ w926680.v468098 D₀ y₀ t₀ => h.1 w₀ h.2.1 D₀ y₀ t₀ h.2.2 n) c ()
def w948362 (c : ℕ) := w399838.w693945.w265926 (fun h : w926680.w176990 ∧ w926680.v468098 D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n) c ()
def w012582 (c : ℕ) := w399838.w693945.w265926 (fun h : w569026.w799556 ∧ w926680.v468098 D₀ y₀ t₀ => h.1 D₀ y₀ t₀ h.2 n) c ()
def w911778 := w399838.w693945.w236842 fun h : W.w111948 => h n
def w047042 := w399838.w693945.w236842 fun h : w831040 => h n
def w328275 := w399838.w693945.w236842 fun h : W.w957857 => h n
def w105823 := w399838.w693945.w236842 fun h : w926680.w999565 => h n
def w423396 := w399838.w693945.w236842 fun h : w569026.w557881 => h n
variable {D₀}
def w651550 := w399838.w693945.w236842 fun h : w924622 t₀ n w₀ => h
def w879703 := w399838.w693945.w236842 fun h : w056819 t₀ n => h
def w431302 := w399838.w693945.w236842 fun h : w446238 t₀ n w₀ => h
def w219080 := w399838.w693945.w236842 fun h : w018871 t₀ n w₀ => h
def w359827 := w399838.w693945.w236842 fun h : w106687 t₀ n w₀ => h
def w475455 := w399838.w693945.w236842 fun h : w325772 t₀ n w₀ => h
end
theorem w662703 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {C a : ℕ} (p : C + 6 ≤ w608293) (q : a ≤ w608293) (k : ℕ) : ∃ c ≤ w399838.A (2 * k + 3) w608293, ∀ (X : ℕ) (L : ℝ), 0 ≤ L → (v562041 C (X + a + ⌈L⌉₊) k : ℝ) ≤ (X + L + 2) ^ c := by
  induction k with
  | zero => exact ⟨0 + (a + 1) * 1, show _ ≤ w399838.A 3 w608293 from by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun X L l => le_trans (by
      rw [v562041]; push_cast; linarith [Nat.ceil_lt_add_one l]) (w596892 (t := X + L + 2) (le_add_of_nonneg_left (by positivity)) a 0 1)⟩
  | succ k ih =>
    obtain ⟨c, u₀, h⟩ := ih
    refine ⟨(7 + c) * (C + 6), w399838.w693945.v665522 (j := 2 * k + 3 + 1) w774495 (w399838.w693945.ad w774495 (w399838.w693945.w220534 w774495 (by decide)) u₀) (w399838.w693945.v381367 p), fun X L l => ?_⟩
    have t : (2 : ℝ) ≤ X + L + 2 := le_add_of_nonneg_left (by positivity)
    have u := one_le_pow₀ (n := c) (one_le_two.trans t)
    have v := mul_le_mul_of_nonneg_right (w058720 t 7) (zero_le_one.trans u)
    rw [v562041, pow_mul, pow_add _ 7]
    push_cast at v ⊢
    exact pow_le_pow_left₀ (by positivity) (by linarith [h X L l]) _
end w581521.w632733.T
namespace w581521.w632733.T
open Matrix w581521.w612598.Q w581521.w632733.K
open W (w039537 w748115 v699051 w134706 v413262 v033979 v200799 w241030 w213904 w156585 w381933 Int v658437 w411425 w111948 v426578)
open w926680 (w230289 v468098)
open w926680.J (w484330 w182496 w441847)
variable {D₀ : w063846} {y₀ : w295602 D₀.n ℝ} {t₀ : Fin 2 → w427199 D₀.n ℚ} {n w₀ : ℕ}
theorem w137994 {w608293 : ℕ} (h : ∃ c ≤ w608293, w972918 D₀ y₀ t₀ n c w₀) : ∃ c ≤ w608293, w651550 t₀ n w₀ c := by
  obtain ⟨c, p, -, h⟩ := h
  refine ⟨c, p, fun D ι X t M ⟨a1, a2, a3, w560602, m0, w894543, _⟩ w B d => ?_⟩
  obtain ⟨r, z, k, v, li, sp, l, nz, q⟩ := h D ι X t a1 a2 a3 w560602 M w B m0 w894543 d
  exact ⟨r, z, ⟨li, sp⟩, k, l, v, w484330.1 nz.1, nz.2, fun y ⟨f, a, b, c⟩ u u' =>
    w306998 (q f y a b c u u') (le_of_eq (by norm_cast))⟩
theorem w641119 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w059037 : w363655) (_ : n ≤ w608293) (h : ∃ c ≤ w608293, w948362 D₀ y₀ t₀ n c) : ∃ c ≤ w399838.A 5 w608293, w879703 t₀ n c := by
  obtain ⟨c, _, -, h⟩ := h
  refine ⟨c + n ^ 2, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun s q D ι t M ⟨a1, a2, a3, w560602, m0, _, l, _⟩ P ⟨k, w265582, v, f, nz, p⟩ => ⟨{y | w662836 D t (s 2) y ∧ v y ≠ 0},
    ⟨fun y o => o.1.choose_spec.2.2.1.1, fun j w526082 g fg z => w979629 w059037 fg.1.1 f.1.1 nz (h D ι _ t a1 a2 a3 w560602 _ _ _ (s 2) _
      (w441847 L.w229411 m0) ?_ (w182496 (w186267 fg f)) fun l' y a b c => ?_)⟩, fun y o => ⟨o.1.choose_spec.2.2.2.1, p y o.1 o.2⟩⟩⟩
  · have := Nat.pow_le_pow_left a2 2
    have := q.p 0 1 (a := M) (c := D.n ^ 2) (by omega)
    have := q.v153197 0 1
    exact q.p 1 2 (by omega)
  · by_cases e : v y = 0
    exacts [mul_eq_zero_of_right _ e, mul_eq_zero_of_left (z y ⟨⟨l', a, b, c⟩, e⟩) _]
theorem w119844 {w608293 : ℕ} (h : ∃ c ≤ w608293, w453748 D₀ y₀ t₀ n w₀ c) (zp : w924622 t₀ n w₀) : ∃ c ≤ w608293, w431302 t₀ n w₀ c := by
  obtain ⟨c, p, -, h⟩ := h
  refine ⟨c, p, fun s q D ι t M a => ?_⟩
  obtain ⟨a1, a2, a3, w560602, m0, w894543, l, -⟩ := id a
  obtain ⟨w, d, e⟩ := h D ι _ t a1 a2 a3 w560602 M m0 w894543
  have e' : ∀ r (z : w295602 D.n ℝ → Fin r → ℂ), w328365 D M w z → v200799 D M w z (s 1) := fun r z b =>
    w470739 (e r z b.1 b.2) (q.p 0 1 (by omega))
  obtain ⟨r, z, b, -⟩ := zp.choose_spec D ι _ t M a w 0 d
  exact ⟨w, d, le_self_add.trans (e' r z b).pos.2.2.2.2, e'⟩
theorem w011408 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w059037 : w363655) (zp : ∃ c ≤ w608293, w651550 t₀ n w₀ c) (w302158 : ∃ c ≤ w608293, w879703 t₀ n c) : ∃ c ≤ w399838.A 5 w608293, w219080 t₀ n w₀ c := by
  obtain ⟨c, _, zp⟩ := zp
  obtain ⟨C, _, w302158⟩ := w302158
  refine ⟨c + C, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun s q D ι t M a w P d l nz p => ?_⟩
  have w234606 := a.2.2.2.2.2.2.1
  have := q.v153197 0 1
  have := q.v153197 1 2
  have := q.v153197 2 3
  have := q.v153197 3 5
  obtain ⟨r, u, b, z⟩ := zp D ι _ t M a w (s 5) d
  have := q.p 1 2 (a := s 0 + M + w + 2) (c := c) (by omega)
  obtain ⟨S, h1, h2⟩ := w302158 _ (q.v156606 3).w807418 D ι t M (a.mono (show s 0 ≤ s 3 by omega)) _ ((p.v873474 w059037 z).v817128 dvd_rfl le_rfl
    (show _ ≤ s 3 by omega) fun _ _ => id)
  refine ⟨r, u, S, b, h1, fun y m => ⟨(h2 y m).2.1, w306998 ((h2 y m).2.2 fun o => ?_) (Nat.cast_le.2 (q.p 5 6 (by omega)))⟩⟩
  obtain ⟨f, f1, f2⟩ := nz y (h1.1 m)
  obtain ⟨x, e⟩ := b.2.2 f f1
  exact f2 ((e y (h1.1 m)).trans (by rw [o, dotProduct_zero]))
theorem w516680 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w059037 : w363655) (h : ∃ c ≤ w608293, w399838.v683949.w138125 n c) (zp : w924622 t₀ n w₀) (em : ∃ c ≤ w608293, w431302 t₀ n w₀ c)
    (w916375 : ∃ c ≤ w608293, w219080 t₀ n w₀ c) : ∃ c ≤ w399838.A 5 w608293, w359827 t₀ n w₀ c := by
  obtain ⟨c, _, h⟩ := h
  obtain ⟨C, _, em⟩ := em
  obtain ⟨C', _, w916375⟩ := w916375
  refine ⟨c + C + C', by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun s q D ι t M a k k' m m' A b M' Δ w450000 d l fa w779527 w069117 ia p => ?_⟩
  have w234606 := a.2.2.2.2.2.2.1
  have := q.v153197 0 1
  have := q.v153197 1 6
  obtain ⟨w, w080424, -, e⟩ := em s q.w807418 D ι t M a
  obtain ⟨r, z, w007793, -⟩ := zp.choose_spec D ι _ t M a w 0 w080424
  obtain ⟨r', u, S, bu, w302158, hp⟩ := w916375 s q.w807418 D ι t M a (k * k') _ (d.mul_left k) (q.m 0 1 (by omega) (by omega)) (w309826 w779527 w069117 k) p
  obtain ⟨d, ρ, d0, hz, w731930⟩ := h D r M w z (s 1) a.2.1 (by omega) (e r z w007793) k k' m m' r' A b u S (s 6) (Nat.cast_nonneg _) w450000
    w779527.pos.2.2.2.1 (by omega) (w764517 w302158 (q.p 1 3 (by omega))) fa (fun i => w414554 (w779527.w357546 i) w069117) bu.1 bu.iff
    (fun i => ⟨ia _ (bu.2.1 i), w779527.int M k _ a.2.2.2.2.1 (by rw [mul_comm]; exact bu.2.1 i)⟩) (w781930 w059037 w779527)
    (fun _ => w848586 w779527) fun y m => ⟨(hp y m).1.1, (hp y m).1.2, (hp y m).2⟩
  have : ((s 1 : ℝ) + s 6 + 2) ^ c ≤ s 7 := by exact_mod_cast q.p 6 7 (a := s 1 + s 6 + 2) (by omega)
  exact ⟨d, ρ, d0, W.w249835.mono hz this, w782024 w731930 this⟩
theorem w607572 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w059037 : w363655) (h : ∃ c ≤ w608293, w911778 n c) (w916375 : ∃ c ≤ w608293, w219080 t₀ n w₀ c) : ∃ c ≤ w399838.A 5 w608293, w475455 t₀ n w₀ c := by
  obtain ⟨c, _, h⟩ := h
  obtain ⟨C, _, w916375⟩ := w916375
  refine ⟨c + C, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun s q D ι t M a w r z d e p => ?_⟩
  obtain ⟨β, b⟩ := (w059037 D).1
  have w807418 : v426578 D ≤ s 0 := le_trans (by simpa using b.1.fintype_card_le_finrank) (a.2.1.trans a.2.2.2.2.2.2.2)
  have lw := le_self_add.trans e.pos.2.2.2.2
  have := q.v153197 0 6
  obtain ⟨r', u, S, bu, w302158, hp⟩ := w916375 s q.w807418 D ι t M a (w * (w * (v426578 D + 1) + 1)) _ (d.mul_right _)
    (calc _ ≤ s 0 * (s 0 * (s 0 + 1) + 1) := by gcongr
      _ ≤ (s 0 + 1) ^ 3 := Nat.le.intro (k := 2 * s 0 ^ 2 + 2 * s 0 + 1) (by ring)
      _ ≤ _ := q.p 0 1 (by omega)) (by rw [mul_comm]; exact w309826 e dvd_rfl _) p
  obtain ⟨lam, h⟩ := h D r M w z (s 0) a.2.1 a.2.2.2.2.2.2.1 e r' u β (s 3) S (s 6) (Nat.cast_nonneg _) b (q.p 0 3 (by omega)) w302158
    bu.1 bu.iff hp
  exact ⟨β, lam, w082755 h le_rfl (by exact_mod_cast q.p 6 7 (a := s 0 + s 6 + 2) (by omega))⟩
theorem w337517 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {S : w911996} (w059037 : w363655) (w846178 : w926680.w486546 S) (b₀ : w926680.w524132 D₀) (zp : ∃ c ≤ w608293, w651550 t₀ n w₀ c) {C₁ : ℕ} (_ : C₁ ≤ w608293)
    (w302158 : w879703 t₀ n C₁) (em : ∃ c ≤ w608293, w431302 t₀ n w₀ c) (w398963 : ∃ c ≤ w608293, w359827 t₀ n w₀ c) (lm : ∃ c ≤ w608293, w475455 t₀ n w₀ c) :
    ∃ C ≤ w399838.A 5 w608293, C₁ ≤ C ∧ w697402 t₀ n w₀ S C := by
  obtain ⟨c, _, zp⟩ := zp
  obtain ⟨C₂, _, em⟩ := em
  obtain ⟨C₃, _, w398963⟩ := w398963
  obtain ⟨C₄, _, lm⟩ := lm
  refine ⟨c + C₁ + C₂ + C₃ + C₄, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, by omega, fun D ι Y t M a => ?_⟩
  obtain ⟨r, q, rfl, ge⟩ : ∃ r, w599178 (c + C₁ + C₂ + C₃ + C₄) r ∧ r 0 = Y ∧
      ∀ s, w599178 (c + C₁ + C₂ + C₃ + C₄) s → Y ≤ s 0 → ∀ k, r k ≤ s k := ⟨v562041 _ Y, w130958, rfl, fun _ => w599178.v494659⟩
  have w234606 := a.2.2.2.2.2.2.1
  obtain ⟨w, d, lw, e⟩ := em r q.w807418 D ι t M a
  obtain ⟨m, z, b, p⟩ := zp D ι _ t M a w (r 7) d
  have w337609 := e m z b
  have w579066 := w337609.pos.2.2.2.1
  have := w337609.pos.2.2.2.2
  have := q.v153197 0 1
  have := q.v153197 1 2
  have := q.v153197 2 3
  have := q.v153197 2 4
  have := q.v153197 4 7
  have w475049 := q.p 1 2 (a := r 0 + M + w + 2) (c := c) (by omega)
  replace p : w117227 D t M (r 7) (r 2) fun y => v413262 (r 8) (z y) := p.v817128 dvd_rfl le_rfl w475049 fun y m h =>
    w306998 (h (w848586 w337609 m)) (Nat.cast_le.2 (q.p 7 8 (by omega)))
  have a2 := a.mono (show r 0 ≤ r 2 by omega)
  have key : ∀ s, w599178 (c + C₁ + C₂ + C₃ + C₄) s → r 0 ≤ s 0 → w117227 D t M (s 0) (r 2) fun y => v413262 (s 10) (z y) := fun s q' l => by
    have g := ge s q' l
    have := g 1
    have := q'.v153197 0 1
    have := q'.v153197 1 7
    have := q'.v153197 7 8
    have := q'.v153197 9 10
    have := q'.m 8 9 (a := w) (b := s 8) (by omega) (by omega)
    obtain ⟨m', z', b', p'⟩ := zp D ι _ t M a w (s 7) d
    have w206291 := e m' z' b'
    have := w206291.pos.2.2.2.2
    replace p' : w117227 D t M (s 7) (r 2) fun y => v413262 (s 8) (z' y) := p'.v817128 dvd_rfl le_rfl w475049 fun y m h =>
      w306998 (h (w848586 w206291 m)) (Nat.cast_le.2 (q'.p 7 8 (by omega)))
    obtain ⟨δ, ρ, δ0, -, w731930⟩ := w398963 _ (q.w392675 q' g 2 2).w807418 D ι t M a2 w w m m' z z' M _ w579066 d (show _ ≤ r 2 by omega) w337609.w357546 w206291 dvd_rfl
      (fun f => w337609.int M w f a.2.2.2.2.1) ((p.v873474 w059037 (p'.v817128 dvd_rfl (g 7) le_rfl fun _ _ => id)).v817128 dvd_rfl le_rfl
        (show _ ≤ r 3 by omega) fun y _ h => ⟨w306998 h.1 (Nat.cast_le.2 (g 8)), h.2⟩)
    exact p'.v817128 dvd_rfl (by omega) le_rfl fun y m h => w306998 (w637979 (w745798 (B := s 9) w731930 δ0 w579066 (by positivity) m h))
      (by exact_mod_cast (show s 9 + w * s 8 ≤ s 10 by omega))
  obtain ⟨A, h1, h2⟩ := w302158 _ (q.v156606 2).w807418 D ι t M a2 _ (p.v817128 dvd_rfl (show r 4 ≤ _ by omega) le_rfl fun _ _ => id)
  refine ⟨w, m, z, d, w846178 D M w m z _ A _ (w926680.J.w641148 b₀ a.2.2.1) w337609 b.2 (w764517 h1 (show _ ≤ r 2 by omega)) h2, fun s q' l => ?_⟩
  have k : ∀ i, w117227 D t M (s i) (s 2) fun y => v413262 (s (i + 10)) (z y) := fun i => (key _ (q'.v156606 i) (l.trans (by
    rcases i with _ | i
    exacts [le_rfl, le_trans (by omega) (q'.v153197 0 (i + 1))]))).v817128 dvd_rfl le_rfl (ge s q' l 2) fun _ _ => id
  have e1 := w470739 w337609 (ge s q' l 1)
  have := q'.v153197 0 1
  exact ⟨e1, lm _ (q'.w392675 q' (fun _ => le_rfl) 1 10).w807418 D ι t M (a.mono (show r 0 ≤ s 1 by omega)) w m z d e1 (k 6), k⟩
end w581521.w632733.T
namespace w581521.w632733.T
open Matrix w581521.w612598.Q w581521.w632733.K
open W (w039537 w748115 v699051 w134706 v413262 v033979 v200799 w213904 w275580 w957857 w289150)
open w926680 (v468098)
open w926680.J (w484330)
variable {D₀ : w063846} {y₀ : w295602 D₀.n ℝ} {t₀ : Fin 2 → w427199 D₀.n ℚ} {n w₀ C₀ : ℕ} {S : w911996}
theorem w807879 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w130284 : v783488.w832119) (w059037 : w363655) (w425014 : w275580 S) (hk : ∃ c ≤ w608293, w328275 n c) (w691979 : ∃ c ≤ w608293, w012582 D₀ y₀ t₀ n c)
    (w080424 : ∃ c ≤ w608293, w423396 n c) (cut : v468098 D₀ y₀ t₀) (w398963 : ∃ c ≤ w608293, w359827 t₀ n w₀ c) (_ : C₀ ≤ w608293) (w113447 : w697402 t₀ n w₀ S C₀) : ∃ C ≤ w399838.A 5 w608293, C₀ ≤ C ∧ ∀ s, w599178 C s → ∀ D ι t M w r (z : _ → Fin r → ℂ) D' ι' t' M' w' r' (z' : _ → Fin r' → ℂ)
      (E : w063846) p q, w691908 t₀ n D ι (s 0) t M → w161820 w₀ S C₀ D t M (s 0) w z → w691908 t₀ n D' ι' (s 0) t' M' →
      w161820 w₀ S C₀ D' t' M' (s 0) w' z' → 0 < D.n / D'.n → v699051 E → E.n = D.n → w748115 D' E p 1 (s 1) →
      (∀ w735378 y, w213904 E p t' w735378 → w662836 D' t' (s 11) y → w662836 E w735378 (s 12) (w039537 p y)) → 0 < q → q ≤ s 1 → ∃ m, 0 < m ∧ m ≤ s 2 ∧
        ∀ (N : ℕ) s', w599178 C s' → 0 < N → s 24 ≤ s' 0 → Real.log N ≤ s' 0 → ∃ d, d ≠ 0 ∧ w134706 (s' 5) d ∧ ∀ η, E.v463352 D η →
          (∀ i k, (η i k).den ∣ q * N) → ∃ j, D'.w750543 j ∧
            v033979 D'.X (s' 5) d (m * w') (m * (D.n / D'.n * w)) (fun y => j y • z (w039537 (η * p) y)) z' := by
  obtain ⟨c₁, x₁, hk⟩ := hk
  obtain ⟨c₂, x₂, -, w691979⟩ := w691979
  obtain ⟨c₃, x₃, w080424⟩ := w080424
  obtain ⟨C₁, x₄, w398963⟩ := w398963
  refine ⟨C₀ + C₁ + c₁ + c₂ + c₃, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, by omega, ?_⟩
  clear x₁ x₂ x₃ x₄
  intro s Q D ι t M w r z D' ι' t' M' w' r' z' E p q a g a' g' e0 w392112 en bp up q0 lq
  obtain ⟨-, w807418, w269210, -, -, -, w234606, ln⟩ := a
  obtain ⟨w609189, w573091, w007634, ex', w487082, -, w872806, -⟩ := a'
  have := Q.v153197 0 1
  have := Q.v153197 1 2
  have := Q.v153197 2 3
  have := Q.v153197 3 4
  have := Q.v153197 4 5
  have := Q.v153197 5 6
  have := Q.v153197 6 7
  have := Q.v153197 7 12
  have := Q.v153197 12 18
  have := Q.v153197 18 21
  have := Q.v153197 21 23
  have := Q.v153197 23 24
  have : 3 ≤ s 1 := le_trans (by norm_num) (Q.p 0 1 (a := 2) (c := 2) (by omega))
  have le := Nat.div_le_self D.n D'.n
  obtain ⟨w735378, w274113⟩ := w569026.w708367.w287569 D' E p 1 (s 1) t' w609189 w392112 bp fun i => (ex' i).2
  have w712124 : w691908 t₀ n E (p * ι') (s 1) w735378 3 := ⟨w392112, en.trans_le w807418, w651009 (w308493 w609189 w007634 bp) (by omega) le_rfl, fun i => ⟨by
    rw [← Matrix.mul_assoc, (w274113 i).1, Matrix.mul_assoc, (ex' i).1, Matrix.mul_assoc], (w274113 i).2⟩, three_pos, dvd_rfl, this, by omega⟩
  obtain ⟨w278660, w277091, w111714, -, w662950, w269027⟩ := w113447 E _ _ _ _ w712124
  obtain ⟨w038366, ⟨w463668, lE, LE⟩, pE⟩ := w269027 _ (Q.v156606 1).w807418 le_rfl
  obtain ⟨w121947, ⟨β, lam, w544176⟩, -⟩ := g.2.2 _ (Q.v156606 1).w807418 (show s 0 ≤ s 1 by omega)
  obtain ⟨w566682, -, w601328⟩ := g'.2.2 s Q.w807418 le_rfl
  obtain ⟨k, w265582, v, w600593, w733006, w573381⟩ : w117227 E w735378 3 (s 13) (s 3) fun y => v413262 (s 23) (w111714 y) := pE 12
  change v200799 E 3 w278660 w111714 (s 2) at w038366
  change v200799 D M w z (s 2) at w121947
  obtain ⟨A, iA, n746359⟩ := w691979 E _ _ w735378 w392112 w712124.2.1 w712124.2.2.1 w712124.2.2.2.1 (E.w499190 3) 1 k v ⟨le_rfl, by simp, by simp⟩ ⟨w484330.2 w600593, w733006⟩
  replace iA : w926680.w300119 E (s 4) A := ⟨iA.1, iA.2.1, w569026.w708367.w278755 iA.2.2 (Q.p 3 4 (by omega))⟩
  have w012955 := bp.2.2.2.2.1
  have w040448 := w269210.2.2.2.2.1
  have bp' : w748115 D' E (A * p) (s 4) (s 4) := w651009 (w308493 w392112 bp (w582123 iA.1 iA.2.2 w012955)) (by omega) (by omega)
  obtain ⟨q', j₁, w087246, w969268, hj, w271445, w357546, it⟩ := w080424 E D' (A * p) (s 4) w712124.2.1 w392112 w609189 bp'
    (w007634.2.2.2.2.1.trans (Int.ofNat_le.2 (by omega)))
  replace w969268 := w969268.trans (Q.p 4 5 (by omega))
  have w221971 : E.n / D'.n = D.n / D'.n := congrArg (· / D'.n) en
  simp only [w221971] at w357546 it
  generalize D.n / D'.n = e at e0 le w357546 it ⊢
  obtain ⟨-, -, -, w022068, w694726⟩ := w038366.pos
  obtain ⟨-, -, -, w579066, w950693⟩ := w121947.pos
  obtain ⟨-, -, -, w565384, w811684⟩ := w566682.pos
  have m1 := Q.m 5 6 (a := M') (b := 3 * q') (by omega) (by omega)
  have w066881 := Q.m 2 3 (a := e) (b := w278660) (by omega) (by omega)
  have w064955 : 0 < M' * (3 * q') := by positivity
  have y' := w007634.2.2.2.1 _ cut.w996675.2.2.2
  have sz : w117227 D' t' (3 * q') (s 11) (s 4) fun y => v413262 (s 23) (j₁ y ^ w278660 • w111714 (w039537 (A * p) y)) := ⟨e * k,
    Q.m 3 4 (by omega) (by omega), _, w357546 3 k v w600593, ⟨_, y', mul_ne_zero (pow_ne_zero _ (w271445 _ y')) (by
      rwa [w528135, ← w528135 p])⟩, fun y o nz => w017680 (w573381 _ (by
        rw [w528135]
        exact (up w735378 y w274113 o).v481252 iA w012955 (Q.m 12 13 (by omega) (by omega)) (
          calc _ ≤ s 12 * (s 12 * s 12) ^ 2 * s 12 := by gcongr <;> omega
            _ = s 12 ^ 6 := by ring
            _ ≤ _ := Q.p 12 13 (by omega))) (right_ne_zero_of_mul nz)) (pow_ne_zero _ (w271445 y o.choose_spec.2.2.1.1))⟩
  obtain ⟨d₁, ρ, w701588, w617143, w074002⟩ := w398963 _ (Q.w392675 Q (fun _ => le_rfl) 6 17).w807418 D' ι' t' (M' * (3 * q')) ⟨w609189, w573091,
    w651009 w007634 (show _ ≤ s 6 by omega) (show _ ≤ s 6 by omega), ex', w064955, (dvd_mul_right 3 q').mul_left _, m1,
      show _ ≤ s 6 by omega⟩ (e * w278660) w' w277091 r' (fun y => j₁ y ^ w278660 • w111714 (w039537 (A * p) y)) z' M' _ (mul_pos e0 w022068) g'.1
    (show _ ≤ s 6 by omega) (fun i => w414554 (w357546 3 w278660 _ (w038366.w357546 i)) (dvd_mul_left _ _)) w566682 (dvd_mul_right _ _)
    (fun f => it 3 w278660 w277091 w111714 _ _ w' f w038366 w064955) (((sz.v817128 (dvd_mul_left _ M') le_rfl le_rfl fun _ _ => id).v873474 w059037
      ((w601328 11).v817128 (dvd_mul_right _ _) le_rfl le_rfl fun _ _ => id)).v817128 dvd_rfl le_rfl (show _ ≤ s 7 by omega)
        fun y _ h => ⟨h.1, w306998 h.2 (Nat.cast_le.2 (show s 21 ≤ s 23 by omega))⟩)
  change w134706 (s 24) d₁ at w617143
  simp only [smul_smul] at w074002
  obtain ⟨w342685, w908207, w742504, dA⟩ := w569026.w708367.v532646 iA.1 w012955 iA.2.2
  replace w742504 := w742504.trans (Q.m 4 5 (by omega) (by omega))
  obtain ⟨ρ', w973590⟩ := IsAlgClosed.exists_pow_nat_eq (ρ ^ w) w022068
  obtain ⟨c', -⟩ := w130284 D'
  obtain ⟨w879939, -⟩ := w130284 E
  refine ⟨w278660, w022068, by omega, fun N s' Q' w314287 l1 w079641 => ?_⟩
  have w966260 : 0 < q * N * w342685 := by positivity
  obtain ⟨ν, w095620, w516829, co⟩ := w425014 D E r w277091 M 3 w w278660 z w111714 _ _ w966260 w121947 w038366 g.2.1 w662950
  obtain ⟨d₂, w068713, w020316, T1⟩ := hk D E r w277091 M 3 w w278660 z w111714 (s 2) β w463668 lam lE (s 18) _ ν w807418 (by omega) (by omega)
    (w040448.trans (Int.ofNat_le.2 (by omega))) (w012955.trans (Int.ofNat_le.2 (by omega))) (Nat.cast_nonneg _) w966260 w095620 w121947 w038366
    (w082755 w544176 (Q.p 2 5 (by omega)) le_rfl) (w082755 LE (Q.p 2 5 (by omega)) le_rfl)
  have := Q'.v153197 0 1
  have := Q'.v153197 1 2
  have := Q'.v153197 2 3
  have := Q'.v153197 4 5
  have lb : ((s 2 : ℝ) + s 18 + Real.log ((q * N * w342685 : ℕ) * ν) + 2) ^ c₁ ≤ s' 3 := by
    have w456038 := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le w040448)
    have w475049 := Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le w012955)
    generalize (w825663 D.L ℤ).det.natAbs = a at w516829 w456038
    generalize (w825663 E.L ℤ).det.natAbs = b at w516829 w475049
    have w747348 := Q.m 1 2 (a := a) (b := b) (by omega) (by omega)
    have w583709 := Q.m 2 3 (a := a * b) (b := M * 3) (by omega) (by omega)
    have w462446 := Q.p 0 1 (a := D.n) (c := 2) (by omega)
    have w553964 := w115411 (b := a * b * (M * 3)) (e := D.n ^ 2) w314287 q0 w908207 w095620 (w516829.trans_eq (by simp only [mul_assoc])) w079641
    generalize a * b * (M * 3) = c at w583709 w553964
    generalize D.n ^ 2 = f at w462446 w553964
    have w810668 := Q'.m 1 2 (a := 2 * (q + s' 0 + w342685) + c) (b := f) (by omega) (by omega)
    generalize (2 * (q + s' 0 + w342685) + c) * f = u at w810668 w553964
    have := Real.log_nonneg (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 w966260) (Nat.one_le_cast.2 w095620))
    exact (pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl w553964) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 2 3 (a := s 2 + s 18 + (q + s' 0 + w342685 + u) + 2) (by omega))
  have w166225 : (s 24 : ℝ) ≤ s' 3 := Nat.cast_le.2 (by omega)
  replace w617143 := W.w249835.mono w617143 w166225
  replace w020316 := W.w249835.mono w020316 lb
  have w635617 : ((w' + e * w278660 : ℕ) : ℝ) * s' 3 + (w278660 + w : ℕ) * s' 3 ≤ s' 5 := by
    have w747348 := Q'.m 3 4 (a := w' + e * w278660) (b := s' 3) (by omega) (by omega)
    have w583709 := Q'.m 3 4 (a := w278660 + w) (b := s' 3) (by omega) (by omega)
    exact_mod_cast (add_le_add w747348 w583709).trans (by omega)
  refine ⟨_, mul_ne_zero (pow_ne_zero _ w068713) (pow_ne_zero _ w701588), W.w249835.mono (W.w249835.mul (W.w249835.pow w020316 _) (W.w249835.pow w617143 _)) w635617,
    fun η w155595 w958949 => ?_⟩
  have i' := w808991 w155595 (w569026.w708367.w886663 iA.1)
  have d' := w312644 (mul_pos q0 w314287) w908207 w958949 dA
  obtain ⟨j, hj', T1⟩ := T1 _ i' d' (co _ i' d').1 (co _ i' d').2
  have w561525 := w435160 (σ := fun y => ρ' * j₁ y ^ w) (τ := fun y => ρ * j₁ y ^ w278660) (show v033979 D'.X _ d₂ w278660 w
    (fun y => j (w039537 (A * p) y) • z (w039537 (η * A⁻¹) (w039537 (A * p) y))) fun y => w111714 (w039537 (A * p) y) from
      ⟨fun i => w315758 (T1.1 i) bp'.2.2.2.1, fun i => w315758 (T1.2 i) bp'.2.2.2.1⟩) fun y => by
    rw [mul_pow, mul_pow, w973590, ← pow_mul, ← pow_mul, mul_comm w]
  have e1 : ∀ y, w039537 (η * A⁻¹) (w039537 (A * p) y) = w039537 (η * p) y := fun y => by
    rw [← w528135, Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ (Z.v080436.w823828 iA.1)]
  simp only [smul_smul, e1] at w561525
  rw [show w278660 * (e * w) = w * (e * w278660) by ring]
  exact ⟨_, (v549765 D').mul_mem ((v549765 D').smul_mem ((v549765 D').pow_mem hj w) ρ') (w083994 L.w764984 L.w926741 c' w879939
    (L.w381899 ⟨bp'.2.2.1, bp'.2.2.2.1⟩) bp'.2.2.2.1 hj'),
    w782024 (w064513 (w782024 w561525 lb) (w782024 w074002 w166225) w020316 w617143 w022068 w579066 w565384 (mul_pos e0 w022068)) w635617⟩
theorem w110880 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w130284 : v783488.w832119) (w059037 : w363655) (w846178 : w926680.w486546 S) (w425014 : w275580 S) (cut : v468098 D₀ y₀ t₀) (ln : n ≤ w608293) (d₀ : D₀.n ≤ n)
    (zp : ∃ c ≤ w608293, w972918 D₀ y₀ t₀ n c w₀) (em : ∃ c ≤ w608293, w453748 D₀ y₀ t₀ n w₀ c) (w302158 : ∃ c ≤ w608293, w948362 D₀ y₀ t₀ n c)
    (w691979 : ∃ c ≤ w608293, w012582 D₀ y₀ t₀ n c) (la : ∃ c ≤ w608293, w911778 n c) (ch : ∃ c ≤ w608293, w047042 n c) (hk : ∃ c ≤ w608293, w328275 n c)
    (re : ∃ c ≤ w608293, w399838.v683949.w138125 n c) (fa : ∃ c ≤ w608293, w105823 n c) (w080424 : ∃ c ≤ w608293, w423396 n c) : w399838.v683949.w930344 S D₀ n (w399838.A 99 w608293) := by
  classical
  replace zp := w137994 zp
  have w226452 : w924622 t₀ n w₀ := zp.imp fun _ h => h.2
  replace w302158 := w641119 w774495 w059037 ln w302158
  replace em := w119844 em w226452
  have w916375 := w399838.w693945.v687841 (i := 10) (w011408 (w399838.w693945.w641148 w774495) w059037 (w399838.w693945.w702372 zp) w302158)
  have w398963 := w399838.w693945.v687841 (i := 15) (w516680 (w399838.w693945.w641148 w774495) w059037 (w399838.w693945.w702372 re) w226452 (w399838.w693945.w702372 em) w916375)
  obtain ⟨w779472, xs, w302158⟩ := w302158
  obtain ⟨C₀, x₀, w222901, w113447⟩ := w399838.w693945.v687841 (i := 20) (w337517 (w399838.w693945.w641148 w774495) w059037 w846178 cut.w996675.2.1 (w399838.w693945.w702372 zp) (w399838.w693945.up xs) w302158 (w399838.w693945.w702372 em) w398963
    (w399838.w693945.v687841 (w607572 (w399838.w693945.w641148 w774495) w059037 (w399838.w693945.w702372 la) w916375)))
  obtain ⟨C₁, x₁, w329244, w374330⟩ := w399838.w693945.v687841 (i := 25) (w807879 (w399838.w693945.w641148 w774495) w130284 w059037 w425014 (w399838.w693945.w702372 hk) (w399838.w693945.w702372 w691979) (w399838.w693945.w702372 w080424) cut (w399838.w693945.w384715 w398963) x₀ w113447)
  obtain ⟨c₁, x₂, ch⟩ := ch
  obtain ⟨c₂, x₃, fa⟩ := fa
  choose r z hz using v918387 cut w113447
  obtain ⟨c, w972207, hc⟩ := w399838.w693945.v687841 (i := 99) (w662703 (C := C₁ + c₁ + c₂ + n) (w399838.w693945.w641148 (j := 30) w774495) (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495) (w399838.w693945.v381367 ln) 31)
  refine ⟨c, w972207, r, z, fun D ι X M w563522 w807418 w269210 M0 w654583 w234606 => ?_, fun Q₀ => ?_⟩
  swap
  · obtain ⟨ι₀, t, w, a, g⟩ := hz D₀ 3 1 _ cut.w996675.1 d₀ w610298 three_pos dvd_rfl le_add_self
    have q := w130958 (C := C₁ + c₁ + c₂ + n) (Y := w399838.v683949.w451517 D₀ + 3 + n + Q₀)
    have l := hc (w399838.v683949.w451517 D₀ + 3) Q₀ Q₀.cast_nonneg
    rw [Nat.ceil_natCast] at l
    replace l : v562041 (C₁ + c₁ + c₂ + n) (w399838.v683949.w451517 D₀ + 3 + n + Q₀) 31 ≤ (w399838.v683949.w451517 D₀ + Q₀ + 5) ^ c := Nat.cast_le.1 (l.trans_eq (by push_cast; ring))
    have s0 : v562041 (C₁ + c₁ + c₂ + n) (w399838.v683949.w451517 D₀ + 3 + n + Q₀) 0 = w399838.v683949.w451517 D₀ + 3 + n + Q₀ := rfl
    generalize v562041 (C₁ + c₁ + c₂ + n) (w399838.v683949.w451517 D₀ + 3 + n + Q₀) = s at q l s0
    have := q.v153197 0 2
    have := q.v153197 4 14
    have := q.v153197 14 31
    obtain ⟨k, w265582, v, f, nz, p⟩ := (g.2.2 s q.w807418 (le_self_add.trans s0.ge)).2.2 4
    obtain ⟨Ξ, h1, h2⟩ := w302158 _ (q.v156606 2).w807418 D₀ ι₀ t 3 (a.mono ((le_self_add.trans s0.ge).trans (show s 0 ≤ s 2 by omega)))
      (fun y => W.w467740 D₀ (s 4) y ∧ v413262 (s 14) (z D₀ 3 y)) ⟨k, w265582, v, f, nz, fun y o n => ⟨o.choose_spec.2.2, p y o n⟩⟩
    exact ⟨Ξ, w764517 h1 (show Q₀ ≤ s 2 by omega), fun y m => ⟨w569026.w708367.w871686 (h2 y m).2.1 (by omega),
      w306998 (h2 y m).2.2 (Nat.cast_le.2 (by omega))⟩⟩
  clear xs x₀ x₁ x₂ x₃ w972207 ln
  obtain ⟨s, Q, s0, w641148⟩ : ∃ s, w599178 (C₁ + c₁ + c₂ + n) s ∧ X + n = s 0 ∧ ∀ L : ℝ, 0 ≤ L → ∃ s', w599178 (C₁ + c₁ + c₂ + n) s' ∧
      s 24 ≤ s' 0 ∧ L ≤ s' 0 ∧ (s' 7 : ℝ) ≤ (X + L + 2) ^ c := ⟨v562041 _ (X + n), w130958, rfl, fun L l =>
    ⟨_, (w130958 (Y := X + n + ⌈L⌉₊)).v156606 24, w130958.v494659 le_self_add 24, (Nat.le_ceil L).trans (Nat.cast_le.2
      (le_trans (show _ ≤ 6 * (X + n + ⌈L⌉₊) + 2 by omega) (w130958.v153197 0 24))), hc X L l⟩⟩
  have := Q.v153197 0 1
  have := Q.v153197 1 2
  have := Q.v153197 2 3
  have := Q.v153197 3 4
  have := Q.v153197 4 11
  have := Q.v153197 11 17
  have := Q.v153197 17 24
  have nat : s 24 ≤ (X + 2) ^ c := by
    obtain ⟨s', Q', l1, -, w166225⟩ := w641148 0 le_rfl
    have := Q'.v153197 0 7
    rw [add_zero] at w166225
    exact le_trans (show _ ≤ s' 7 by omega) (by exact_mod_cast w166225)
  obtain ⟨ι₀, t, w, a, g⟩ := hz D M ι X w563522 w807418 w269210 M0 w654583 w234606
  rw [s0] at a g
  obtain ⟨w121947, ⟨β, lam, w544176⟩, -⟩ := g.2.2 s Q.w807418 le_rfl
  refine ⟨⟨w, w470739 w121947 (by omega), g.2.1, fun Ξ q => ?_⟩, fun D' ι' M' w609189 w007634 w487082 w221829 w872806 => ?_⟩
  · obtain ⟨σ, 𝔇, h1, ⟨h, h2⟩, -⟩ := ch D _ M w _ (s 1) w807418 (by omega) w121947 β lam (s 17) (Nat.cast_nonneg _)
      (w082755 w544176 (Q.p 1 4 (by omega)) le_rfl) Ξ q
    have w702372 : 0 ≤ Real.log (1 + Ξ.card) := Real.log_nonneg (le_add_of_nonneg_right (Nat.cast_nonneg _))
    obtain ⟨s', Q', l1, w079641, w166225⟩ := w641148 _ w702372
    exact ⟨σ, 𝔇, β, h, w961937 h1 (((pow_le_pow_left₀ (by positivity) (add_le_add (add_le_add le_rfl w079641) le_rfl) c₁).trans
      (by exact_mod_cast Q'.p 0 7 (a := s 1 + s 17 + s' 0 + 2) (by omega))).trans w166225), h2⟩
  by_cases w396367 : D'.n ≤ D.n
  swap
  · exact ⟨1, 1, one_pos, one_pos, by omega, fun N _ => ⟨1, one_ne_zero, W.w249835.mono W.w249835.v122109 (by
      have := Real.log_natCast_nonneg N; positivity), fun α b _ => (w396367 (b.2.1.symm.trans_le α.rank_le_height)).elim⟩⟩
  obtain ⟨ι₁, t', w', a', g'⟩ := hz D' M' ι' X w609189 (w396367.trans w807418) w007634 w487082 w221829 w872806
  rw [s0] at a' g'
  obtain ⟨-, -, -, w247127, lw⟩ := w121947.pos
  obtain ⟨-, -, -, w570230, lw'⟩ := (g'.2.2 s Q.w807418 le_rfl).1.pos
  obtain ⟨𝓓, q, _, cd, q0, lq, -, -, f1, f2⟩ := fa D D' X w807418 w563522 w609189 w007634.2.2.2.2.1
  have e0 : 0 < D.n / D'.n := Nat.div_pos w396367 (Nat.pos_of_ne_zero fun z => w609189.1 (funext fun i => (Fin.cast z i).elim0))
  have le := Nat.div_le_self D.n D'.n
  have w599009 := Q.p 11 12 (a := X + s 11 + 2) (c := c₂) (by omega)
  choose! m m0 lm hm using fun p (hp : p ∈ 𝓓) => w374330 s Q.w807418 D ι₀ t M w _ _ D' ι₁ t' M' w' _ _ p.1 p.2 q a g a' g' e0 (f2 p hp).1
    (f2 p hp).2.1 (w651009 (f2 p hp).2.2.1 le_rfl (Q.p 0 1 (by omega))) (fun w735378 y x ⟨l', w747348, w583709, w462446⟩ =>
      w662836.mono ((f2 p hp).2.2.2.1 t' w735378 _ l' y x w747348 w583709 w462446) w599009) q0 (lq.trans (Q.p 0 1 (by omega)))
  generalize D.n / D'.n = e at e0 le hm
  have p0 := Finset.prod_pos m0
  have lp := (Finset.prod_le_pow_card 𝓓 m _ lm).trans (Q.p 2 3 (by omega))
  have w269440 := fun p => Finset.dvd_prod_of_mem m (s := 𝓓) (a := p)
  generalize ∏ p ∈ 𝓓, m p = μ at p0 lp w269440
  have w747348 := Q.m 1 2 (a := e) (b := w) (by omega) (by omega)
  have w583709 := add_le_add (Q.m 3 4 (a := μ) (b := w') (by omega) (by omega)) (Q.m 3 4 (a := μ) (b := e * w) (by omega) (by omega))
  refine ⟨_, _, mul_pos p0 w570230, mul_pos p0 (mul_pos e0 w247127), w583709.trans (by omega), fun N w314287 => ?_⟩
  obtain ⟨s', Q', l1, w079641, w166225⟩ := w641148 _ (Real.log_natCast_nonneg N)
  choose! d d0 w833574 hd using fun p hp => hm p hp N s' Q'.w807418 w314287 l1 w079641
  have := Q'.v153197 0 5
  have := Q'.v153197 5 6
  have hT : ∀ T ⊆ 𝓓, w134706 (s' 6 - s' 5) (∏ p ∈ T, d p) := fun T i => W.w249835.mono (W.w249835.v227210 T d _ fun p m => w833574 p (i m)) (by
    have := Finset.card_le_card i
    rw [Finset.sum_const, nsmul_eq_mul, le_sub_iff_add_le, ← add_one_mul]
    exact_mod_cast Q'.m 5 6 (a := T.card + 1) (by omega) (by omega))
  have zp := W.w249835.mono (hT _ subset_rfl) (sub_le_self _ (Nat.cast_nonneg _))
  have w285968 : (μ : ℝ) * s' 6 ≤ _ := le_trans (by exact_mod_cast Q'.m 6 7 (a := μ) (by omega) (by omega)) w166225
  refine ⟨_, pow_ne_zero μ (Finset.prod_ne_zero_iff.2 d0), W.w249835.mono (W.w249835.pow zp μ) w285968, fun α b dα => ?_⟩
  obtain ⟨p, hp, η, w155595, rfl, w958949⟩ := f1 α N b dα
  obtain ⟨k, rfl⟩ := w269440 p hp
  refine (hd p hp η w155595 w958949).imp fun j T => ⟨T.1, ?_⟩
  have T1 := w208948 T.2 (hT _ (𝓓.erase_subset p)) (add_sub_cancel _ _).le
  rw [Finset.prod_erase_mul _ _ hp] at T1
  have w265582 := Nat.le_mul_of_pos_left k (m0 p hp)
  have w074002 := w208948 (w476123 T1 (Nat.pos_of_mul_pos_left p0)) (W.w249835.pow zp (m p * k - k))
    (le_of_eq_of_le (by rw [← add_mul, ← Nat.cast_add, Nat.add_sub_of_le w265582]) w285968)
  rwa [← pow_add, Nat.sub_add_cancel w265582, mul_right_comm (m p) w', mul_right_comm (m p) (e * w)] at w074002
end w581521.w632733.T
