import P.M19882

noncomputable section
namespace w439130.v240138.w391727
open w563048.V IsLocalRing Polynomial IntermediateField Module
open scoped Classical Polynomial.Bivariate

variable {K L : Type} [Field K] [Field L] [Algebra K L] {x z : L}

theorem w772669 (P : v921748 K L) {a b : L} (ha : P.1 a < 1) (hb : P.1 b ≤ 1) : P.1 (a * b) < 1 := by
  rw [map_mul]; exact (mul_le_of_le_one_right' hb).trans_lt ha

theorem w232786 (P : v921748 K L) {a b : K} (ha : P.1 (x - algebraMap K L a) < 1) (hb : P.1 (z - algebraMap K L b) < 1)
    (H H' : K[X][Y]) :
    P.1 (aevalAeval x z (v608009 (C (X - C a) * H + (Y - C (C b)) * H')) - aevalAeval x z H) < 1 ∧
      P.1 (aevalAeval x z (derivative (C (X - C a) * H + (Y - C (C b)) * H')) - aevalAeval x z H') < 1 := by
  have hx := w308372 P ha
  have hz := w308372 P hb
  constructor
  · convert P.1.map_add_lt (w772669 P ha (v570682 P hx hz (w399664 H))) (w772669 P hb (v570682 P hx hz (w399664 H'))) using 2
    simp only [w846154, w739596, w889424, w911305, w952766, w285050]
    simp
    ring
  · convert P.1.map_add_lt (w772669 P ha (v570682 P hx hz (derivative H)))
      (w772669 P hb (v570682 P hx hz (derivative H'))) using 2
    simp
    ring

theorem w168609 (a b : K) (H H' : K[X][Y]) : aevalAeval x z (C (X - C a) * H + (Y - C (C b)) * H') =
    (x - algebraMap K L a) * aevalAeval x z H + (z - algebraMap K L b) * aevalAeval x z H' := by
  simp

theorem v925397 (P : v921748 K L) {a b : K} (ha : P.1 (x - algebraMap K L a) < 1) (hb : P.1 (z - algebraMap K L b) < 1)
    {p : K[X][Y]} (hp : P.1 (aevalAeval x z p) < 1) : ∃ H H' : K[X][Y], p = C (X - C a) * H + (Y - C (C b)) * H' := by
  obtain ⟨c, H, H', rfl⟩ := v393700 a b p
  have hx := w308372 P ha
  have hz := w308372 P hb
  have : c = 0 := by
    refine w820652 P ?_ (by simpa using hp)
    convert P.1.map_add_lt (w772669 P ha (v570682 P hx hz H)) (w772669 P hb (v570682 P hx hz H')) using 2
    simp
    ring
  exact ⟨H, H', by simp [this]⟩

theorem w620789 (P : v921748 K L) {a b : L} (h : P.1 (a - b) < 1) : P.1 a = 1 ↔ P.1 b = 1 :=
  ⟨fun e => (P.1.map_eq_of_sub_lt (((P.1.map_sub_swap _ _).trans_lt h).trans_eq e.symm)).trans e,
    fun e => (P.1.map_eq_of_sub_lt (h.trans_eq e.symm)).trans e⟩

def w882759 (A : Subring L) (P : v921748 K L) : Subring L where
  carrier := {y | ∃ s ∈ A, P.1 s = 1 ∧ s * y ∈ A}
  mul_mem' := fun ⟨s, hs, e, m⟩ ⟨t, ht, e', m'⟩ => ⟨s * t, mul_mem hs ht, by simp [e, e'], by
    convert mul_mem m m' using 1; ring⟩
  add_mem' := fun ⟨s, hs, e, m⟩ ⟨t, ht, e', m'⟩ => ⟨s * t, mul_mem hs ht, by simp [e, e'], by
    convert add_mem (mul_mem ht m) (mul_mem hs m') using 1; ring⟩
  one_mem' := ⟨1, one_mem _, by simp, by simp⟩
  zero_mem' := ⟨1, one_mem _, by simp, by simp⟩
  neg_mem' := fun ⟨s, hs, e, m⟩ => ⟨s, hs, e, by simpa using m⟩

theorem w536360 {A : Subring L} {P : v921748 K L} {y : L} (h : y ∈ A) : y ∈ w882759 A P := ⟨1, one_mem _, by simp, by simpa⟩

theorem w474423 {A : Subring L} {P : v921748 K L} {y : L} (h : y ∈ w882759 A P) (e : P.1 y = 1) : y⁻¹ ∈ w882759 A P := by
  obtain ⟨s, hs, e', m⟩ := h
  have : y ≠ 0 := fun z => by simp [z] at e
  exact ⟨_, m, by simp [e, e'], by rwa [mul_inv_cancel_right₀ this]⟩

theorem v863220 (P : v921748 K L) (O : Subring L) (le : ∀ a ∈ O, P.1 a ≤ 1) (inv : ∀ a ∈ O, P.1 a = 1 → a⁻¹ ∈ O) {s : L}
    (s0 : s ≠ 0) (hs : P.1 s < 1) (gen : ∀ a ∈ O, P.1 a < 1 → a / s ∈ O) (n : ℕ) :
    ∀ p ∈ O, ∀ q ∈ O, q ≠ 0 → P.v121985 q ≤ n → P.1 (p / q) ≤ 1 → p / q ∈ O := by
  induction n with
  | zero =>
    intro p hp q hq q0 o _
    rw [div_eq_mul_inv]
    exact mul_mem hp (inv q hq ((le q hq).eq_of_not_lt fun c => ((P.v456744 q0).2 c).not_ge (by simpa using o)))
  | succ n ih =>
    intro p hp q hq q0 o h
    rcases (le q hq).eq_or_lt with e | l
    · rw [div_eq_mul_inv]; exact mul_mem hp (inv q hq e)
    have lp : P.1 p < 1 := by
      have := w772669 P l h
      rwa [mul_div_cancel₀ _ q0] at this
    have e := P.v232594 (div_ne_zero q0 s0) s0
    rw [div_mul_cancel₀ _ s0] at e
    have := (P.v456744 s0).2 hs
    rw [← div_div_div_cancel_right₀ s0] at h ⊢
    exact ih _ (gen p hp lp) _ (gen q hq l) (div_ne_zero q0 s0) (by omega) h

variable [IsAlgClosed K] [w523590 K L]

theorem w832112 (P : v921748 K L) (A : Subring L) (le : ∀ a ∈ A, P.1 a ≤ 1) (hc : ∀ a, algebraMap K L a ∈ A)
    (hx : x ∈ A) (hz : z ∈ A) (tr : Transcendental K x) {G : K[X][Y]} (hG : aevalAeval x z G = 0)
    (w942729 : P.1 (aevalAeval x z (v608009 G)) = 1 ∨ P.1 (aevalAeval x z (derivative G)) = 1)
    (poly : ∀ a ∈ A, ∃ w ∈ A, P.1 w = 1 ∧ ∃ p : K[X][Y], w * a = aevalAeval x z p) {p q : L} (hp : p ∈ A) (hq : q ∈ A)
    (h : P.1 (p / q) ≤ 1) : p / q ∈ w882759 A P := by
  rcases eq_or_ne q 0 with rfl | q0
  · simp
  have ha := P.w350113 (le x hx)
  have hb := P.w350113 (le z hz)
  have mem : ∀ H : K[X][Y], aevalAeval x z H ∈ w882759 A P := fun H =>
    w536360 (w510790 (R := ⊤) (fun a _ => hc a) hx hz fun _ _ => trivial)
  have w118748 : x - algebraMap K L (P.ev x) ≠ 0 := fun e => w148549.1 tr ⟨_, (sub_eq_zero.1 e).symm⟩
  obtain ⟨s, s0, hs, m, m'⟩ : ∃ s ≠ 0, P.1 s < 1 ∧ (x - algebraMap K L (P.ev x)) / s ∈ w882759 A P ∧
      (z - algebraMap K L (P.ev z)) / s ∈ w882759 A P := by
    obtain ⟨H, H', rfl⟩ := v925397 P ha hb (p := G) (by simp [hG])
    obtain ⟨d, d'⟩ := w232786 P ha hb H H'
    rw [w620789 P d, w620789 P d'] at w942729
    rw [w168609] at hG
    rcases w942729 with e | e
    · have n : aevalAeval x z H ≠ 0 := fun c => by rw [c] at e; simp at e
      have w416359 : z - algebraMap K L (P.ev z) ≠ 0 := fun c => by
        rw [c, zero_mul, add_zero] at hG; exact mul_ne_zero w118748 n hG
      refine ⟨_, w416359, hb, ?_, by rw [div_self w416359]; exact one_mem _⟩
      convert neg_mem (mul_mem (mem H') (w474423 (mem H) e)) using 1
      field_simp
      linear_combination hG
    · have n : aevalAeval x z H' ≠ 0 := fun c => by rw [c] at e; simp at e
      refine ⟨_, w118748, ha, by rw [div_self w118748]; exact one_mem _, ?_⟩
      convert neg_mem (mul_mem (mem H) (w474423 (mem H') e)) using 1
      field_simp
      linear_combination hG
  refine v863220 P _ ?_ (fun a => w474423) s0 hs ?_ (P.v121985 q).toNat _ (w536360 hp) _ (w536360 hq) q0
    (Int.self_le_toNat _) h
  · rintro a ⟨t, -, e, ht⟩
    simpa [e] using le _ ht
  · rintro a ⟨t, ht, e, w630299⟩ l
    obtain ⟨w, hw, e', r, hr⟩ := poly _ w630299
    obtain ⟨H, H', rfl⟩ := v925397 P ha hb (p := r) (by rw [← hr]; simpa [e, e'] using l)
    rw [w168609] at hr
    have t0 : t ≠ 0 := fun c => by simp [c] at e
    have w579066 : w ≠ 0 := fun c => by simp [c] at e'
    convert mul_mem (mul_mem (add_mem (mul_mem m (mem H)) (mul_mem m' (mem H'))) (w474423 (w536360 hw) e'))
      (w474423 (w536360 ht) e) using 1
    field_simp
    linear_combination hr

theorem w817012 (P : v921748 K L) (hx : P.1 x ≤ 1) (hz : P.1 z ≤ 1) (tr : Transcendental K x) {G : K[X][Y]}
    (hG : ∀ p, aevalAeval x z p = 0 ↔ G ∣ p) (poly : ∀ y, P.1 y ≤ 1 → ∃ p q : K[X][Y],
      P.1 (aevalAeval x z q) = 1 ∧ aevalAeval x z q * y = aevalAeval x z p)
    (h : P.1 (aevalAeval x z (v608009 G)) < 1) (h' : P.1 (aevalAeval x z (derivative G)) < 1) : False := by
  have ha := P.w350113 hx
  have hb := P.w350113 hz
  have w118748 : x - algebraMap K L (P.ev x) ≠ 0 := fun e => w148549.1 tr ⟨_, (sub_eq_zero.1 e).symm⟩
  have w400965 := (hG G).2 dvd_rfl
  have key : ∀ H H' : K[X][Y], (x - algebraMap K L (P.ev x)) * aevalAeval x z H +
      (z - algebraMap K L (P.ev z)) * aevalAeval x z H' = 0 →
      P.1 (aevalAeval x z H) ≠ 1 ∧ P.1 (aevalAeval x z H') ≠ 1 := fun H H' e => by
    rw [← w168609, hG] at e
    obtain ⟨T, e⟩ := e
    obtain ⟨d, d'⟩ := w232786 P ha hb H H'
    rw [Ne, Ne, ← w620789 P d, ← w620789 P d', e, w846154, w889424, derivative_mul]
    simp only [map_add (aevalAeval x z), map_mul (aevalAeval x z), w400965, zero_mul, add_zero]
    exact ⟨(w772669 P h (v570682 P hx hz T)).ne, (w772669 P h' (v570682 P hx hz T)).ne⟩
  rcases le_total (P.1 (z - algebraMap K L (P.ev z))) (P.1 (x - algebraMap K L (P.ev x))) with l | l
  · obtain ⟨p, q, e, r⟩ := poly (-(z - algebraMap K L (P.ev z)) / (x - algebraMap K L (P.ev x)))
      (by rw [map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ l zero_le)
    exact (key p q (by rw [← r]; field_simp; ring)).2 e
  · have w416359 : z - algebraMap K L (P.ev z) ≠ 0 := fun c => w118748 (by simpa [c] using l)
    obtain ⟨p, q, e, r⟩ := poly (-(x - algebraMap K L (P.ev x)) / (z - algebraMap K L (P.ev z)))
      (by rw [map_div₀, Valuation.map_neg]; exact div_le_one_of_le₀ l zero_le)
    exact (key q p (by rw [← r]; field_simp; ring)).1 e

end w439130.v240138.w391727
