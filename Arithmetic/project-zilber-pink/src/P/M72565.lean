import P.M86627
set_option autoImplicit false
noncomputable section

namespace w581521.w632733.T
open Matrix w581521.w612598.Q w581521.w632733.K
open W (w039537 w748115 v699051 w134706 v413262 v033979 v200799 w241030 w213904 w156585 w381933 Int v658437 w411425 w111948 v426578)
open w926680 (w230289 v468098)
open w926680.J (w484330 w182496 w441847)
variable {D₀ : w063846} {y₀ : w295602 D₀.n ℝ} (t₀ : Fin 2 → w427199 D₀.n ℚ) (n w₀ : ℕ)

def w691908 (D : w063846) (ι : Matrix (Fin D.n) (Fin D₀.n) ℚ) (X : ℕ) (t : Fin 2 → w427199 D.n ℚ) (M : ℕ) : Prop :=
  v699051 D ∧ D.n ≤ n ∧ w748115 D₀ D ι X X ∧ w213904 D ι t₀ t ∧ 0 < M ∧ 3 ∣ M ∧ M ≤ X ∧ n ≤ X
def w159674 (P : (ℕ → ℕ) → ∀ D : w063846, (Fin 2 → w427199 D.n ℚ) → ℕ → Prop) : Prop :=
  ∃ C, ∀ s, w599178 C s → ∀ D ι t M, w691908 t₀ n D ι (s 0) t M → P s D t M
def w924622 : Prop := ∃ c : ℕ, ∀ D ι X t M, w691908 t₀ n D ι X t M → ∀ w B, w₀ ∣ w → ∃ (r : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ), w328365 D M w z ∧
  w117227 D t M B ((X + M + w + 2) ^ c) fun y => z y ≠ 0 → v413262 ((X + M + w + B + 2) ^ c : ℕ) (z y)
def w056819 : Prop := w159674 t₀ n fun s D t M => ∀ P, w117227 D t M (s 2) (s 0) P → ∃ S, w241030 D M (s 0) S ∧ ∀ y ∈ S, D.sd y = 0 ∧ P y
def w446238 : Prop := w159674 t₀ n fun s D _ M => ∃ w, w₀ ∣ w ∧ w ≤ s 1 ∧ ∀ r (z : w295602 D.n ℝ → Fin r → ℂ), w328365 D M w z → v200799 D M w z (s 1)
def w018871 : Prop := w159674 t₀ n fun s D t M => ∀ w P, w₀ ∣ w → w ≤ s 1 → (∀ y ∈ D.X, ∃ f, D.w387038 M w f ∧ f y ≠ 0) →
  w117227 D t M (s 5) (s 1) P → ∃ (r : ℕ) (u : w295602 D.n ℝ → Fin r → ℂ) (S : _), w328365 D M w u ∧ w241030 D M (s 3) S ∧
    ∀ y ∈ S, P y ∧ v413262 (s 6) (u y)
def w106687 : Prop := w159674 t₀ n fun s D t M => ∀ (k k' m m' : ℕ) (a : w295602 D.n ℝ → Fin m → ℂ) (b : w295602 D.n ℝ → Fin m' → ℂ) M' Δ, 0 < k →
  w₀ ∣ k' → k + k' + m + m' ≤ s 0 → (∀ i, D.w387038 M k (a · i)) → v200799 D M' k' b Δ → M' ∣ M →
  (∀ f, D.w387038 M (k * k') f → Int D.X Set.univ k' f a) → w117227 D t M (s 5) (s 1) (fun y => v413262 (s 6) (a y) ∧ v413262 (s 6) (b y)) →
    ∃ d ρ : ℂ, d ≠ 0 ∧ w134706 (s 7) d ∧ v033979 D.X (s 7) d k' k (fun y => ρ • a y) b
def w325772 : Prop := w159674 t₀ n fun s D t M => ∀ w r (z : w295602 D.n ℝ → Fin r → ℂ), w₀ ∣ w → v200799 D M w z (s 0) →
  w117227 D t M (s 5) (s 1) (fun y => v413262 (s 6) (z y)) → ∃ β lam, w156585 D M w z β lam (s 3) (s 7)
def w161820 (S : w911996) (C : ℕ) (D : w063846) (t : Fin 2 → w427199 D.n ℚ) (M Y w : ℕ) {r : ℕ} (z : w295602 D.n ℝ → Fin r → ℂ) : Prop :=
  w₀ ∣ w ∧ w381933 D M w ((S.C D).θ M) z ∧ ∀ s, w599178 C s → Y ≤ s 0 → v200799 D M w z (s 1) ∧
    (∃ β lam, w156585 D M w z β lam (s 4) (s 17)) ∧ ∀ i, w117227 D t M (s i) (s 2) fun y => v413262 (s (i + 10)) (z y)
def w697402 (S : w911996) (C : ℕ) : Prop := ∀ D ι Y t M, w691908 t₀ n D ι Y t M → ∃ (w r : ℕ) (z : w295602 D.n ℝ → Fin r → ℂ), w161820 w₀ S C D t M Y w z
variable {t₀ n w₀}

theorem w691908.mono {D ι X X' t M} (h : w691908 t₀ n D ι X t M) (l : X ≤ X') : w691908 t₀ n D ι X' t M :=
  let ⟨a, b, c, d, e, f, g, i⟩ := h; ⟨a, b, w651009 c l l, d, e, f, g.trans l, i.trans l⟩
theorem w764899 (h : w569026.w873392) (c : w230289 D₀ y₀ t₀) (n : ℕ) : ∃ w₀, 0 < w₀ ∧ w924622 t₀ n w₀ := by
  obtain ⟨c, w₀, p, h⟩ := h D₀ y₀ t₀ c n
  refine ⟨w₀, p, c, fun D ι X t M ⟨a1, a2, a3, w560602, m0, w894543, _⟩ w B d => ?_⟩
  obtain ⟨r, z, k, v, li, sp, l, nz, q⟩ := h D ι X t a1 a2 a3 w560602 M w B m0 w894543 d
  exact ⟨r, z, ⟨li, sp⟩, k, l, v, w484330.1 nz.1, nz.2, fun y ⟨f, a, b, c⟩ u u' =>
    w306998 (q f y a b c u u') (le_of_eq (by norm_cast))⟩
theorem w398733 (w059037 : w363655) (h : w926680.w176990) (c : v468098 D₀ y₀ t₀) : w056819 t₀ n := by
  obtain ⟨c, _, -, h⟩ := h D₀ y₀ t₀ c n
  refine ⟨c + n ^ 2, fun s q D ι t M ⟨a1, a2, a3, w560602, m0, _, l, _⟩ P ⟨k, w265582, v, f, nz, p⟩ => ⟨{y | w662836 D t (s 2) y ∧ v y ≠ 0},
    ⟨fun y o => o.1.choose_spec.2.2.1.1, fun j w526082 g fg z => w979629 w059037 fg.1.1 f.1.1 nz (h D ι _ t a1 a2 a3 w560602 _ _ _ (s 2) _
      (w441847 L.w229411 m0) ?_ (w182496 (w186267 fg f)) fun l' y a b c => ?_)⟩, fun y o => ⟨o.1.choose_spec.2.2.2.1, p y o.1 o.2⟩⟩⟩
  · have := Nat.pow_le_pow_left a2 2
    have := q.p 0 1 (a := M) (c := D.n ^ 2) (by omega)
    have := q.v153197 0 1
    exact q.p 1 2 (by omega)
  · by_cases e : v y = 0
    exacts [mul_eq_zero_of_right _ e, mul_eq_zero_of_left (z y ⟨⟨l', a, b, c⟩, e⟩) _]
theorem w993342 (h : w926680.w303248) (c : v468098 D₀ y₀ t₀) (p : 0 < w₀) (zp : w924622 t₀ n w₀) : w446238 t₀ n w₀ := by
  obtain ⟨c, _, -, h⟩ := h w₀ p D₀ y₀ t₀ c n
  refine ⟨c, fun s q D ι t M a => ?_⟩
  obtain ⟨a1, a2, a3, w560602, m0, w894543, l, -⟩ := id a
  obtain ⟨w, d, e⟩ := h D ι _ t a1 a2 a3 w560602 M m0 w894543
  have e' : ∀ r (z : w295602 D.n ℝ → Fin r → ℂ), w328365 D M w z → v200799 D M w z (s 1) := fun r z b =>
    w470739 (e r z b.1 b.2) (q.p 0 1 (by omega))
  obtain ⟨r, z, b, -⟩ := zp.choose_spec D ι _ t M a w 0 d
  exact ⟨w, d, le_self_add.trans (e' r z b).pos.2.2.2.2, e'⟩
theorem w393592 (w059037 : w363655) (zp : w924622 t₀ n w₀) (w302158 : w056819 t₀ n) : w018871 t₀ n w₀ := by
  obtain ⟨c, zp⟩ := zp
  obtain ⟨C, w302158⟩ := w302158
  refine ⟨c + C, fun s q D ι t M a w P d l nz p => ?_⟩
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
theorem w309826 {D : w063846} {r M M' w Δ : ℕ} {z : w295602 D.n ℝ → Fin r → ℂ} (e : v200799 D M' w z Δ) (d : M' ∣ M) (k : ℕ) :
    ∀ y ∈ D.X, ∃ f, D.w387038 M (k * w) f ∧ f y ≠ 0 := fun _ m => (Function.ne_iff.1 (w848586 e m)).elim fun i n =>
  ⟨_, w638585 (w414554 (e.w357546 i) d) k, pow_ne_zero k n⟩
theorem w832098 (w059037 : w363655) (h : w411425) (zp : w924622 t₀ n w₀) (em : w446238 t₀ n w₀) (w916375 : w018871 t₀ n w₀) : w106687 t₀ n w₀ := by
  obtain ⟨c, h⟩ := h n
  obtain ⟨C, em⟩ := em
  obtain ⟨C', w916375⟩ := w916375
  refine ⟨c + C + C', fun s q D ι t M a k k' m m' A b M' Δ w450000 d l fa w779527 w069117 ia p => ?_⟩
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
theorem w492887 (w059037 : w363655) (h : w111948) (w916375 : w018871 t₀ n w₀) : w325772 t₀ n w₀ := by
  obtain ⟨c, h⟩ := h n
  obtain ⟨C, w916375⟩ := w916375
  refine ⟨c + C, fun s q D ι t M a w r z d e p => ?_⟩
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
theorem w951185 {S : w911996} (w059037 : w363655) (w846178 : w926680.w486546 S) (w774495 : w926680.w524132 D₀) (zp : w924622 t₀ n w₀) (w302158 : w056819 t₀ n) (em : w446238 t₀ n w₀)
    (w398963 : w106687 t₀ n w₀) (lm : w325772 t₀ n w₀) : ∃ C, w697402 t₀ n w₀ S C := by
  obtain ⟨c, zp⟩ := zp
  obtain ⟨C₁, w302158⟩ := w302158
  obtain ⟨C₂, em⟩ := em
  obtain ⟨C₃, w398963⟩ := w398963
  obtain ⟨C₄, lm⟩ := lm
  refine ⟨c + C₁ + C₂ + C₃ + C₄, fun D ι Y t M a => ?_⟩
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
  refine ⟨w, m, z, d, w846178 D M w m z _ A _ (w926680.J.w641148 w774495 a.2.2.1) w337609 b.2 (w764517 h1 (show _ ≤ r 2 by omega)) h2, fun s q' l => ?_⟩
  have k : ∀ i, w117227 D t M (s i) (s 2) fun y => v413262 (s (i + 10)) (z y) := fun i => (key _ (q'.v156606 i) (l.trans (by
    rcases i with _ | i
    exacts [le_rfl, le_trans (by omega) (q'.v153197 0 (i + 1))]))).v817128 dvd_rfl le_rfl (ge s q' l 2) fun _ _ => id
  have e1 := w470739 w337609 (ge s q' l 1)
  have := q'.v153197 0 1
  exact ⟨e1, lm _ (q'.w392675 q' (fun _ => le_rfl) 1 10).w807418 D ι t M (a.mono (show r 0 ≤ s 1 by omega)) w m z d e1 (k 6), k⟩

end w581521.w632733.T
