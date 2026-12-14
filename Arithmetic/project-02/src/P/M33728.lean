import P.M74323

noncomputable section
namespace w439130.v240138.w105062
open w563048.V IsLocalRing Polynomial IntermediateField Module w235297
open scoped Classical Polynomial.Bivariate
set_option linter.unusedSectionVars false

variable {K L : Type} [Field K] [IsAlgClosed K] [CharZero K] [Field L] [Algebra K L] [w523590 K L]
  {W : ValuationSubring K} [H : v479324 W] {f x y z : L} {U U' : ValuationSubring L} {b b' : v782116 L W} {V : v005280 L W}
  {m : ℕ} {Q : Fin m → v921748 K L} (ν : w984841 W f Q)

def w132905 (d : Derivation K L L) (x : L) (V : v005280 L W) (δ : Derivation (ResidueField W) V.v760515 V.v760515) : Prop :=
  δ ≠ 0 ∧ ∀ y ∈ V.V, d y / d x ∈ V.V ∧ V.v040221 (d y / d x) = δ (V.v040221 y)

theorem w248158 {d : Derivation K L L} (hd : d ≠ 0) (h : w492574 K V.V x) :
    ∃ δ, δ (V.v040221 x) = 1 ∧ w132905 d x V δ := by
  obtain ⟨δ, h1, h2⟩ := (H.h.derive K L W H.rat d hd V x h).2.2
  exact ⟨δ, h1, fun e => by simp [e] at h1, h2⟩

theorem only (hb : b.1 ∈ w037300 W f) (n : b ∉ ν.N) (hb' : b'.1 ∈ w037300 W f) (e : b'.v807956 f = b.v807956 f) : b' = b :=
  by_contra fun c => n (w063693 ν hb hb' e.symm (Ne.symm c)).1

theorem w325967 (hf : Transcendental K f) {P : v921748 K L} (e : v807956 W f (w404988 W P) = v807956 W f U) (h : x ∈ v807956 W f U) :
    P.1 x ≤ 1 ∧ P.ev x ∈ W := w935751.1 (w033326 hf (w667199 W P) (e ▸ h))

theorem w650588 (hf : Transcendental K f) (hr : f ∈ b.ring) {P : v921748 K L} (e : v807956 W f (w404988 W P) = b.v807956 f)
    (h : x ∈ b.v807956 f) : x - algebraMap K L (P.ev x) ∈ b.v807956 f ∧ P.1 (x - algebraMap K L (P.ev x)) < 1 ∧
      b.ring.valuation (x - algebraMap K L (P.ev x)) < 1 := by
  obtain ⟨h1, h2⟩ := w325967 hf e h
  have m := sub_mem h (w041859 hf (w324472 b) hr (w264471 h2))
  exact ⟨m, P.w350113 h1, w564741 hf (w667199 W P) (w324472 b) e (e ▸ m) (w217868 (P.w350113 h1))⟩

theorem w598812 (hb : b.1 ∈ w037300 W f) (n : b ∉ ν.N) {P : v921748 K L} (e : v807956 W f (w404988 W P) = b.v807956 f) {u : L}
    (hu : u ∈ b.v807956 f) (o : b.2.v121985 (b.1.v040221 u) = 1) (l : P.1 u < 1) (hx : x ∈ b.v807956 f) (l' : P.1 x < 1) :
    x / u ∈ b.v807956 f := by
  obtain ⟨w456038, w475049⟩ := ((H.h.w069986 K L W H.rat f m Q ν).2 b hb n P e).2 u hu o l
  refine H.h.locality K L W H.rat f ν.tr b.ring (w324472 b) (w675929 b f) _ (fun b' h1 h2 => ?_) fun P' h => ?_
  · obtain rfl := only ν hb n h1 h2
    rw [← v171196, map_div₀, b'.1.w341591.1 (w861821 o).1, div_one, v171196]
    exact (w696531.1 (w033326 ν.tr (w324472 b') hx)).1
  · rcases (w325967 ν.tr h hu).1.eq_or_lt with i | i
    · rw [map_div₀, i, div_one]; exact (w325967 ν.tr h hx).1
    · obtain rfl := w475049 P' h i
      exact w664590 w456038 l'

variable {a : W} {G h p : K[X][Y]} (c : w955881 f z b a G h) {d : Derivation K L L}
include c ν

theorem w137160 (y : L) (hy : y ∈ gen W.toSubring {f, z}) : b.ring.valuation y ≤ 1 :=
  v171196.2 (w033326 ν.tr (w324472 b) (w041859 ν.tr (w324472 b) c.v099498 (w048846 c.mem hy)))

theorem clear (hx : x ∈ b.v807956 f) :
    ∃ s ∈ gen W.toSubring {f, z}, b.ring.valuation s = 1 ∧ s * x ∈ gen W.toSubring {f, z} := by
  obtain ⟨s, h1, h2, h3⟩ := (w918562 ν.tr (w324472 b) c.v099498).1 hx
  exact ⟨_, c.denom s h1, by rw [map_mul, c.hunit, h2, one_mul], mul_assoc _ s x ▸ c.denom _ h3⟩

theorem w183710 (n : b ∉ ν.N) : b.ring.valuation (aevalAeval f z (v608009 G)) = 1 := by
  obtain ⟨P, e⟩ := (H.h.w354023 K L W H.rat f ν.tr b.ring (w324472 b) (w675929 b f)).2.1
  have l := w041859 ν.tr (w324472 b) c.v099498
  obtain ⟨f1, f2, w207706⟩ := w650588 ν.tr c.v099498 e (l w433468)
  obtain ⟨w617143, w020316, w209388⟩ := w650588 ν.tr c.v099498 e (l c.mem)
  have m := (w325967 ν.tr e (l c.mem)).2
  have o : b.2.v121985 (b.1.v040221 (z - algebraMap K L (P.ev z))) = 1 := by
    rw [w177018 (a := ⟨_, m⟩) (a' := 0) (w046100 ν.tr c.on c.mem) (w284075.1 w209388).2
      (by simpa using (w861821 c.one).2.2)]
    simpa using c.one
  have z0 : z - algebraMap K L (P.ev z) ≠ 0 := fun i => (w861821 o).1 (i ▸ b.1.w156057)
  obtain ⟨s, s1, s2, w624511⟩ := clear ν c (w598812 ν c.on n e w617143 o w020316 f1 f2)
  exact w452207 c.eqn _ (w137160 ν c) s1 w624511 (w325967 ν.tr e (l w433468)).2 m s2 w207706 w209388 (by field_simp)

theorem w678254 (hV : V ∈ w037300 W f) (hp : p ∈ w238084 W.toSubring) : aevalAeval f z p ∈ V.V :=
  w046100 ν.tr hV (w048846 c.mem (w510790 hp))

theorem w667993 (hV : V ∈ w037300 W f) {δ} (D : w132905 d x V δ) (hp : p ∈ w238084 W.toSubring) :
    δ (V.v040221 (aevalAeval f z p)) = V.v040221 (aevalAeval f z (v608009 p)) * δ (V.v040221 f) +
      V.v040221 (aevalAeval f z (derivative p)) * δ (V.v040221 z) := by
  obtain ⟨f1, f2⟩ := D.2 f hV.1
  obtain ⟨w617143, w020316⟩ := D.2 z (w046100 ν.tr hV c.mem)
  have m1 := w678254 ν c hV (w039688 hp)
  have w066881 := w678254 ν c hV (w928994 hp)
  rw [← (D.2 _ (w678254 ν c hV hp)).2, ← f2, ← w020316, ← V.w574632 m1 f1, ← V.w574632 w066881 w617143,
    ← V.w315292 (mul_mem m1 f1) (mul_mem w066881 w617143), v113546, add_div, mul_div_assoc, mul_div_assoc]

theorem w201967 (hV : V ∈ w037300 W f) {δ} (D : w132905 d x V δ) : V.v040221 (aevalAeval f z (v608009 G)) * δ (V.v040221 f) +
    V.v040221 (aevalAeval f z (derivative G)) * δ (V.v040221 z) = 0 := by
  rw [← w667993 ν c hV D c.eqn.mem, v485831 c.eqn, V.w156057, map_zero]

variable (f z b) in
omit c ν in
def w165243 (p : K[X][Y]) : ResidueField W := b.2.ev (b.1.v040221 (aevalAeval f z p))

theorem w306207 (hp : p ∈ w238084 W.toSubring) : w165243 f z b p = 0 ↔ b.ring.valuation (aevalAeval f z p) < 1 := by
  rw [w165243, b.2.w406644 (w957086 ν.tr c.v099498 (w048846 c.mem (w510790 hp))), w284075, and_iff_right (w678254 ν c c.on hp)]

theorem w265357 (hp : p ∈ w238084 W.toSubring) : w165243 f z b p ≠ 0 ↔ b.ring.valuation (aevalAeval f z p) = 1 := by
  rw [Ne, w306207 ν c hp, not_lt, (w137160 ν c _ (w510790 hp)).ge_iff_eq]

theorem v739766 (hd : d ≠ 0) (hb : b'.1 ∈ w037300 W f) (e : b.v807956 f = b'.v807956 f)
    (o : b'.2.v121985 (b'.1.v040221 (f - algebraMap K L a)) = 1) : ∃ σ, (b'.2.v121985 (b'.1.v040221 z) = 1 ↔ σ ≠ 0) ∧
    w165243 f z b (v608009 G) + w165243 f z b (derivative G) * σ = 0 ∧ (w165243 f z b (derivative G) = 0 →
      w165243 f z b (v608009 (v608009 G)) + w165243 f z b (v608009 (derivative G)) * σ +
        σ * (w165243 f z b (v608009 (derivative G)) + w165243 f z b (derivative (derivative G)) * σ) = 0 ∧
      (w165243 f z b (v608009 (derivative G)) + w165243 f z b (derivative (derivative G)) * σ ≠ 0 →
        b'.2.v121985 (b'.1.v040221 (aevalAeval f z (derivative G))) = 1)) := by
  obtain ⟨δ, d1, D⟩ := w248158 hd hb
  have r := w709432 ν.tr (w324472 b) (w324472 b') e c.v099498
  have u : b'.2.1 (δ b'.2.u) = 1 := by
    rw [← (w985506 D.1 _ o).2, w801061 hb.1, map_sub, d1]; simp
  have le {y} (hy : b'.2.1 y ≤ 1) : b'.2.1 (δ y) ≤ 1 := (w910817 δ _ hy).trans u.le
  have one {y} (hy : b'.2.1 y < 1) : b'.2.v121985 y = 1 ↔ b'.2.ev (δ y) ≠ 0 := by
    rw [v976526 D.1 _ hy, u, Ne, b'.2.w406644 (le hy.le), not_lt, (le hy.le).ge_iff_eq]
  have reg {p} (hp : p ∈ w238084 W.toSubring) := w957086 ν.tr r (w048846 c.mem (w510790 hp))
  have w133115 {p} (hp : p ∈ w238084 W.toSubring) : b'.2.ev (b'.1.v040221 (aevalAeval f z p)) = w165243 f z b p :=
    (w355225 ν.tr c.v099498 e (c.w840370 ν.tr hp)).symm
  have w617143 := le (w957086 ν.tr r c.mem)
  have mul {x y} (hx : b'.2.1 x ≤ 1) (hy : b'.2.1 y ≤ 1) : b'.2.1 (x * y) ≤ 1 := by
    rw [map_mul]; exact mul_le_one' hx hy
  have ch {p} (hp : p ∈ w238084 W.toSubring) : b'.2.ev (δ (b'.1.v040221 (aevalAeval f z p))) =
      w165243 f z b (v608009 p) + w165243 f z b (derivative p) * b'.2.ev (δ (b'.1.v040221 z)) := by
    rw [w667993 ν c hb D hp, d1, mul_one, b'.2.w265443 (reg (w039688 hp)) (mul (reg (w928994 hp)) w617143),
      b'.2.w254328 (reg (w928994 hp)) w617143, w133115 (w039688 hp), w133115 (w928994 hp)]
  have e0 : b'.2.ev 0 = 0 := b'.2.w362701 (by simp)
  have w315688 := w039688 c.eqn.mem
  have w188252 := w928994 c.eqn.mem
  refine ⟨b'.2.ev (δ (b'.1.v040221 z)), one (w284075.1 (w564741 ν.tr (w324472 b) (w324472 b') e
    (w041859 ν.tr (w324472 b) c.v099498 c.mem) c.w457074)).2, ?_, fun w253539 => ⟨?_, fun n => ?_⟩⟩
  · rw [← ch c.eqn.mem, v485831 c.eqn, b'.1.w156057, map_zero, e0]
  · have := congrArg (fun y => b'.2.ev (δ y)) (w201967 ν c hb D)
    simp only [d1, mul_one, map_add, δ.leibniz, smul_eq_mul, map_zero, e0] at this
    rwa [b'.2.w265443 (le (reg w315688)) (b'.2.1.map_add_le (mul (reg w188252) (le w617143)) (mul w617143 (le (reg w188252)))),
      b'.2.w265443 (mul (reg w188252) (le w617143)) (mul w617143 (le (reg w188252))), b'.2.w254328 (reg w188252) (le w617143),
      b'.2.w254328 w617143 (le (reg w188252)), w133115 w188252, w253539, zero_mul, zero_add, ch w315688, ch w188252, w954481] at this
  · rwa [one ((b'.2.w406644 (reg w188252)).1 ((w133115 w188252).trans w253539)), ch w188252]

theorem w854430 (hd : d ≠ 0) (n : b ∉ ν.N) (o : b.2.v121985 (b.1.v040221 (f - algebraMap K L a)) = 1) :
    b.ring.valuation (aevalAeval f z (derivative G)) = 1 := by
  obtain ⟨σ, -, k, -⟩ := v739766 ν c hd c.on rfl o
  exact (w265357 ν c (w928994 c.eqn.mem)).1 fun e => (w265357 ν c (w039688 c.eqn.mem)).2 (w183710 ν c n) (by
    simpa [e] using k)

theorem w992545 (o : b.2.v121985 (b.1.v040221 (f - algebraMap K L a)) = 1) (w253539 : w165243 f z b (derivative G) = 0) :
    w165243 f z b (derivative (derivative G)) ≠ 0 := by
  have m := sub_mem c.mem (one_mem _)
  obtain ⟨u, hu, μ, hμ, r, hr, e⟩ := w258714 ν a (mul_mem (mul_mem m c.mem) c.mem) fun b' w456038 w475049 => by
    have k := w602033 w475049
    have w617143 := w957086 ν.tr k c.mem
    have w020316 := w957086 ν.tr k m
    rw [b'.1.w574632 (w046100 ν.tr w456038 (mul_mem m c.mem)) (w046100 ν.tr w456038 c.mem),
      b'.1.w574632 (w046100 ν.tr w456038 m) (w046100 ν.tr w456038 c.mem), map_mul, map_mul]
    by_cases i : b.v807956 f = b'.v807956 f
    · rcases eq_or_ne b' b with rfl | ne
      · rw [(w861821 o).2.1, ← (w861821 c.one).2.1]
        exact mul_lt_of_lt_one_left (by simpa [zero_lt_iff] using (w861821 c.one).1)
          ((mul_le_of_le_one_left' w020316).trans_lt (w861821 c.one).2.2)
      · exact (mul_le_of_le_one_left' (mul_le_one' w020316 w617143)).trans_lt (c.two b' w456038 ne i).1
    · rw [c.unit' w456038 w475049 i, mul_one, mul_one, b'.1.w286203 (w046100 ν.tr w456038 c.mem) (one_mem _), b'.1.w668737]
      exact c.unit b' w456038 w475049 i
  have two : b.ring.valuation 2 = 1 := w095504.2 ⟨ofNat_mem _ 2, by
    rw [← one_add_one_eq_two, b.1.w315292 (one_mem _) (one_mem _), b.1.w668737, one_add_one_eq_two,
      ← map_ofNat (algebraMap (ResidueField W) _)]
    exact b.2.2.2 _ two_ne_zero⟩
  refine (w265357 ν c (w928994 (w928994 c.eqn.mem))).2 (w509929 c.eqn _ (w137160 ν c) (c.denom _ m) (c.denom _ hu)
    (c.denom _ hr) a.2 μ.2 ?_ c.lt c.w457074 ((w957299 (w324472 b)).2 hμ) (by linear_combination aevalAeval f z h * e)
    ((w306207 ν c (w928994 c.eqn.mem)).1 w253539))
  rw [map_mul, map_mul, two, c.hunit, Valuation.map_sub_swap, Valuation.map_one_sub_of_lt _ c.w457074, mul_one, mul_one]

theorem v272779 (hd : d ≠ 0) (n : b ∈ ν.N) : b.ring.valuation (aevalAeval f z (w494919 G)) = 1 ∧ ∀ b' : v782116 L W,
    b'.1 ∈ w037300 W f → b.v807956 f = b'.v807956 f → b'.2.v121985 (b'.1.v040221 (aevalAeval f z (derivative G))) = 1 ∧
      b'.2.v121985 (b'.1.v040221 (f - algebraMap K L a)) = 1 ∧ b' ∈ ν.N := by
  obtain ⟨b₂, n₂, ne, e⟩ := ν.pair b n
  obtain ⟨l, o₂, o⟩ := c.two b₂ (ν.on _ n₂) ne e.symm
  obtain ⟨σ, s0, s1, s2⟩ := v739766 ν c hd c.on rfl o
  obtain ⟨τ, t0, t1, t2⟩ := v739766 ν c hd (ν.on _ n₂) e.symm o₂
  replace s0 := s0.1 c.one
  obtain rfl : τ = 0 := by_contra fun i => l.ne ((w861821 (t0.2 i)).2.1.trans (w861821 o₂).2.1.symm)
  have w253539 : w165243 f z b (derivative G) = 0 := mul_right_cancel₀ s0 (by linear_combination s1 - t1)
  obtain ⟨s2, w624511⟩ := s2 w253539
  obtain ⟨t2, w823203⟩ := t2 w253539
  have w580876 := w992545 ν c o w253539
  have w351761 : w165243 f z b (v608009 (v608009 G)) = 0 := by simpa using t2
  have k : w165243 f z b (v608009 (derivative G)) + w165243 f z b (derivative (derivative G)) * σ = -w165243 f z b (v608009 (derivative G)) :=
    mul_right_cancel₀ s0 (by linear_combination s2 - w351761)
  have w037897 : w165243 f z b (v608009 (derivative G)) ≠ 0 := fun i => mul_ne_zero w580876 s0 (by simpa [i] using k)
  refine ⟨?_, fun b' h1 h2 => ?_⟩
  · have u := (w265357 ν c (w039688 (w928994 c.eqn.mem))).1 w037897
    have := small _ (w137160 ν c) ((w306207 ν c (w039688 (w039688 c.eqn.mem))).1 w351761) (w928994 (w928994 c.eqn.mem))
    rw [w494919, map_sub, map_mul, map_pow, Valuation.map_sub_eq_of_lt_right _ (by rwa [map_pow, u, one_pow]), map_pow, u,
      one_pow]
  · rcases (w063693 ν c.on (ν.on _ n₂) e.symm ne.symm).2 b' h1 h2 with rfl | rfl
    · exact ⟨w624511 (k ▸ neg_ne_zero.2 w037897), o, n⟩
    · exact ⟨w823203 (by simpa using w037897), o₂, n₂⟩

end w439130.v240138.w105062
