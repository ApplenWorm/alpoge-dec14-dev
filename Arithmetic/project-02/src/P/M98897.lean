import P.M40721
import P.M16529
import P.M19585

section

open w403962.w732699
namespace w595962

open Matrix

variable {g k m n : ℕ} {L : AddSubgroup (w882018 (Fin g))} {a a' a'' b b' l t : w882018 (Fin g)}

theorem w519803 (a b : w882018 (Fin g)) :
    w940000 (a + b) = w940000 a + w940000 b := by ext <;> simp [w940000]

theorem w487470 : w940000 (0 : w882018 (Fin g)) = 0 := by ext <;> simp [w940000]

theorem w610950 (c : ℚ) (a : w882018 (Fin g)) :
    w940000 (c • a) = (c : ℝ) • w940000 a := by ext <;> simp [w940000]

theorem w882731 (c : ℕ) (a : w882018 (Fin g)) :
    w940000 (c • a) = (c : ℝ) • w940000 a := by ext <;> simp [w940000]

theorem w456299 (b : v892385 (Fin g) m) :
    w940000 (w560311 b) = w680086 b := by
      ext <;> simp [w940000, w560311, w680086]

theorem w397331 (a b : w882018 (Fin g)) :
    w040172 (w940000 a) (w940000 b) = w126535 a b := by
      simp [w040172, w126535, w940000, dotProduct]

private theorem w349123 (a a' b : w882018 (Fin g)) :
    w126535 (a + a') b = w126535 a b + w126535 a' b := by
      simp [w126535]; ring

private theorem w713554 (a b b' : w882018 (Fin g)) :
    w126535 a (b + b') = w126535 a b + w126535 a b' := by
      simp [w126535]; ring

private theorem w476317 (c : ℚ) (a b : w882018 (Fin g)) :
    w126535 (c • a) b = c * w126535 a b := by simp [w126535]; ring

private theorem w295747 (c : ℚ) (a b : w882018 (Fin g)) :
    w126535 a (c • b) = c * w126535 a b := by simp [w126535]; ring

theorem w545593 (c : ℕ) (a b : w882018 (Fin g)) :
    w126535 (c • a) b = c * w126535 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, w476317]

theorem w436927 (c : ℕ) (a b : w882018 (Fin g)) :
    w126535 a (c • b) = c * w126535 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, w295747]

theorem w944183 (a b : w882018 (Fin g)) : w126535 a b = -w126535 b a := by
  simp [w126535, dotProduct_comm]

theorem w246012 (n₀ : n ≠ 0) (a : w882018 (Fin g)) : n • (n : ℚ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]

def w647555 (l : (Fin g → ℤ) × (Fin g → ℤ)) : w882018 (Fin g) :=
  (fun i => l.1 i, fun i => l.2 i)

theorem w135044 (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    w940000 (w647555 l) = w099752 l := by
  ext <;> simp [w940000, w099752, w647555]

theorem w441890 : a ∈ w429632 (Fin g) ↔ ∃ l, a = w647555 l := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), by ext <;> simp [w647555, ← hx, ← hy]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [w647555]⟩, fun i _ => ⟨l.2 i, by simp [w647555]⟩⟩

theorem w361434 (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    w647555 l ∈ w429632 (Fin g) :=
  w441890.2 ⟨l, rfl⟩

theorem w225778 : Function.Injective (w940000 : w882018 (Fin g) → w340506 (Fin g)) :=
    fun a b h => by
  ext i
  exacts [Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i),
    Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i)]

theorem w334296 (ha : a ∈ w429632 (Fin g)) (hb : b ∈ w429632 (Fin g)) :
    ∃ z : ℤ, w126535 a b = z := by
  obtain ⟨l, rfl⟩ := w441890.1 ha
  obtain ⟨l', rfl⟩ := w441890.1 hb
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [w126535, w647555, dotProduct]⟩

theorem w308471 (h : ∀ l ∈ w429632 (Fin g), ∃ z : ℤ, w126535 l a = z) :
    a ∈ w429632 (Fin g) := by
  obtain ⟨l, e⟩ :=
    w073633 (x := w940000 a) fun l =>
    (h _ (w361434 l)).imp fun z hz => by
    rw [← w135044, w397331, hz, Rat.cast_intCast]
  exact w441890.2 ⟨l, w225778 (by rw [e, w135044])⟩

theorem w840024 {x : w340506 (Fin g)} (h : w221534 x) :
    ∃ a, w940000 a = x := by
  obtain ⟨m, l, m₀, h⟩ := h
  exact ⟨(m : ℚ)⁻¹ • w647555 l, by
    rw [w610950, w135044, ← h, Rat.cast_inv, Rat.cast_natCast,
      inv_smul_smul₀ (Nat.cast_ne_zero.2 m₀)]⟩

theorem w044336 (a : w882018 (Fin g)) :
    ∃ n ≠ 0, n • a ∈ w429632 (Fin g) := by
  have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    obtain ⟨c, rfl⟩ := h
    exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by
    positivity, fun i _ => key _ _ ?_, fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem w996436 (h : m • a ∈ L) (hm : m ∣ n) : n • a ∈ L := by
  obtain ⟨c, rfl⟩ := hm
  rw [mul_comm, mul_smul]
  exact nsmul_mem h c

namespace w492574

variable {u v : AddMonoid.End (w882018 (Fin g) ⧸ L)}

theorem add (h : w492574 u n a a') (h' : w492574 u n b b') : w492574 u n (a + b) (a' + b') := by
  rw [w492574, smul_add, smul_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, map_add, h, h']

theorem v246168 (h : w492574 u n a a') (c : ℕ) : w492574 u n (c • a) (c • a') := by
  rw [w492574, smul_comm, smul_comm _ c, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul,
    map_nsmul, h]

theorem v327982 (h : w492574 u (n * m) a a') : w492574 u n ((m : ℚ)⁻¹ • a) ((m : ℚ)⁻¹ • a') := by
  rwa [w492574, smul_smul, smul_smul, ← mul_inv, ← Nat.cast_mul]

theorem mono (h : w492574 u n a a') (n₀ : n ≠ 0) (hm : m ∣ n) : w492574 u m a a' := by
  obtain ⟨c, rfl⟩ := hm
  simpa only [w246012 (right_ne_zero_of_mul n₀)] using h.v327982.v246168 c

theorem v305604 (h : w492574 u n a a') (h' : w492574 u n a a'') (n₀ : n ≠ 0) :
    ∃ l ∈ L, a'' = a' + n • l :=
  ⟨_, QuotientAddGroup.eq.1 (h.symm.trans h'), by
    rw [smul_add, smul_neg, w246012 n₀, w246012 n₀, add_neg_cancel_left]⟩

theorem v891801 (h : w492574 u n a a') (n₀ : n ≠ 0) (ha : m • a ∈ L) : m • a' ∈ L := by
  have e := (h.mono n₀ (one_dvd n)).v246168 m
  rw [w492574, Nat.cast_one, inv_one, one_smul, one_smul, (QuotientAddGroup.eq_zero_iff _).2 ha,
    map_zero] at e
  exact (QuotientAddGroup.eq_zero_iff _).1 e.symm

theorem v058612 (h : w492574 (v * u) n a a'') (h' : w492574 u n a a') : w492574 v n a' a'' := by
  rw [w492574, ← h', ← h]
  rfl

end w492574

namespace w544855

variable {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {σ : Γ}

variable (X) in
theorem w385762 (a : w882018 (Fin g)) : ∃ n ≠ 0, n • a ∈ X.lattice := by
  obtain ⟨n, n₀, h⟩ := w044336 a
  exact ⟨k * n, mul_ne_zero X.ne_zero n₀, by rw [mul_smul]; exact X.exponent _ h⟩

theorem w334296 (ha : a ∈ X.lattice) (hb : b ∈ X.lattice) : ∃ z : ℤ, w126535 a b = z :=
  w595962.w334296 (X.le ha) (X.le hb)

theorem w292467 (σ : Γ) (n₀ : n ≠ 0) (a : w882018 (Fin g)) :
    ∃ a', w492574 (X.action σ) n a a' := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (X.action σ ((n : ℚ)⁻¹ • a : w882018 (Fin g)))
  exact ⟨n • y, by rw [w492574, smul_comm, w246012 n₀, hy]⟩

theorem w492574.v873494 {m : ℕ} (n₀ : n ≠ 0) (hm : m ∣ n) (h : w492574 (X.action σ) n a a') :
    w492574 (X.action σ) m a a' :=
  h.mono n₀ hm

private theorem w102307 (h : w492574 (X.action σ) n a a') : w492574 (X.action σ⁻¹) n a' a :=
  w492574.v058612 (by rw [← map_mul, inv_mul_cancel, map_one]; rfl) h

theorem w351678 (σ : Γ) (n₀ : n ≠ 0) (a' : w882018 (Fin g)) :
    ∃ a, w492574 (X.action σ) n a a' ∧ ∀ m : ℕ, m • a' ∈ X.lattice → m • a ∈ X.lattice :=
  (w292467 σ⁻¹ n₀ a').imp fun _ h => ⟨by
    simpa only [inv_inv] using w102307 h, fun _ => h.v891801 n₀⟩

theorem w594212 {b b' : w882018 (Fin g)} (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (hb : n • b ∈ X.lattice)
    (h : w492574 (X.action σ) (2 * n) a a') (h' : w492574 (X.action σ) (2 * n) b b') :
    σ.1 (w244397 (w126535 a b : ℚ)) = w244397 (w126535 a' b' : ℚ) := by
  obtain ⟨m, m₀, e⟩ := X.pairing σ a b
  have n₁ : 2 * n ≠ 0 := by positivity
  have N₀ : 2 * n * m ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := w292467 (X := X) σ N₀ a
  obtain ⟨y, hy⟩ := w292467 (X := X) σ N₀ b
  rw [e x y (hx.mono N₀ (dvd_mul_left _ _)) (hy.mono N₀ (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.v305604 (hx.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨l', hl', rfl⟩ := h'.v305604 (hy.mono N₀ (dvd_mul_right _ _)) n₁
  obtain ⟨z₁, h₁⟩ := w334296 (h.v891801 n₁ ha) hl'
  obtain ⟨z₂, h₂⟩ := w334296 hl (h'.v891801 n₁ hb)
  obtain ⟨z₃, h₃⟩ := w334296 hl hl'
  refine w205253 (z₁ + z₂ + 2 * n * n * z₃) ?_
  rw [w545593] at h₁
  rw [w436927] at h₂
  simp only [w349123, w713554, w545593, w436927, h₃]
  norm_cast
  push_cast
  linear_combination 2 * h₁ + 2 * h₂

end w544855

end w595962

end

section

open w403962.w732699
namespace w595962

open Matrix

variable {g k q q' r n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (w882018 (Fin g))}
    {F F' F'' G G' : w340506 (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {σ τ : Γ} {a a' t t' : w882018 (Fin g)}

def w888744 (L : AddSubgroup (w882018 (Fin g))) (q : ℕ) (t : w882018 (Fin g)) : Prop :=
  ∀ l ∈ L, ∃ z : ℤ, q * w126535 t l = z

def w168773 (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (w882018 (Fin g))) (q : ℕ) :
    Submodule ℂ (w340506 (Fin g) → ℂ) where
  carrier := {F | w463289 Ω L q F}
  add_mem' h h' := ⟨h.1.add h'.1, fun l hl => funext fun x =>
    (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (h.2 l hl) x) (congrFun (h'.2 l hl) x))⟩
  zero_mem' := ⟨⟨0, differentiable_const 0, fun _ => (mul_zero _).symm⟩, fun _ _ => funext fun _ =>
    mul_zero _⟩
  smul_mem' c _ h := ⟨h.1.smul c, fun l hl => funext fun x =>
    (mul_left_comm _ _ _).trans (congrArg (c * ·) (congrFun (h.2 l hl) x))⟩

theorem w463289.mul (h : w463289 Ω L q F) (h' : w463289 Ω L q' G) :
    w463289 Ω L (q + q') (F * G) := by
  obtain ⟨⟨f, hf, e⟩, p⟩ := h
  obtain ⟨⟨f', hf', e'⟩, p'⟩ := h'
  refine ⟨⟨f * f', hf.mul hf', fun x => ?_⟩, fun l hl => funext fun x => ?_⟩
  · simp only [Pi.mul_apply, e, e', Nat.cast_add, Complex.ofReal_add, add_mul, w928827]
    ring
  · rw [Pi.mul_apply, ← congrFun (p l hl) x, ← congrFun (p' l hl) x]
    simp only [w360844, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, w928827]
    ring

theorem w463289.v414582 (w976298 : w021954 Ω) (h : w463289 Ω L q F)
    (ht : w888744 L q t) :
    w463289 Ω L q (w360844 q (w940000 t) F) := by
  refine ⟨h.1.w360844 w976298 _, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  conv_rhs => rw [← h.2 l hl]
  rw [w089151, w089151, add_comm,
    w397331, w397331, w944183 l]
  refine congrArg (· • _) (w205253 z ?_)
  have : (q : ℂ) * (w126535 t l : ℚ) = z := by exact_mod_cast hz
  push_cast
  linear_combination 2 * this

theorem w416337 (w663853 : w021954 Ω) {c : ℝ} (h : w547856 Ω c F)
    (z : ∀ a, F (w940000 a) = 0) : F = 0 := by
  exact h.v887515.ext_on w573691 continuous_zero fun x hx =>
    (w840024 hx).elim fun a e => e ▸ z a

theorem w554083 (w976298 : w021954 Ω) (r₀ : r ≠ 0) (t : w882018 (Fin g)) :
    v412643 Ω r t ≠ 0 := by
  refine fun e => w976298.w071314 (funext fun x => ?_)
  have := congrFun e ((r : ℝ)⁻¹ • (x - w940000 t))
  rw [v412643, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀), w360844, sub_add_cancel] at this
  exact (mul_eq_zero.1 this).resolve_left (w232323 _)

theorem w040034 {c : ℝ} (h : w547856 Ω c F) (s : ℝ) :
    w547856 Ω (s ^ 2 * c) fun x => F (s • x) := by
  obtain ⟨f, hf, e⟩ := h
  have cast (v : Fin g → ℝ) : w903786 (s • v) = (s : ℂ) • w903786 v :=
    funext fun i => by simp [w903786]
  refine ⟨fun z => f ((s : ℂ) • z), by fun_prop, fun x => ?_⟩
  have p : w635763 Ω (s • x) = (s : ℂ) • w635763 Ω x := by
    simp only [w635763, Prod.smul_fst, Prod.smul_snd, cast, mulVec_smul, smul_add]
  simp only [e, p, Prod.smul_fst, cast, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem w914908 (c s : ℝ) (b : w340506 (Fin g)) (F : w340506 (Fin g) → ℂ) :
    (w360844 (s ^ 2 * c) b fun x => F (s • x)) = fun x =>
      w360844 c (s • b) F (s • x) := by
  funext x
  rw [w360844, w360844, smul_add, w478646, w844390]
  congr 2
  push_cast
  ring

private theorem w206427 (a : w882018 (Fin g)) (G : w340506 (Fin g) → ℂ) :
    (w360844 (r ^ 2 : ℕ) (w940000 a) fun x => G ((r : ℝ) • x)) = fun x =>
      w360844 1 (w940000 (r • a)) G ((r : ℝ) • x) := by
  rw [w882731, ← w914908, mul_one, Nat.cast_pow]

private theorem w207475 (r₀ : r ≠ 0) (h : w547856 Ω (r ^ 2 : ℕ) F) :
    ∃ G, w547856 Ω 1 G ∧ F = fun x => G ((r : ℝ) • x) := by
  have z : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨fun x => F ((r : ℝ)⁻¹ • x), ?_, funext fun x => congrArg F (inv_smul_smul₀ z x).symm⟩
  simpa [z] using w040034 h (r : ℝ)⁻¹

private theorem w368155 (r₀ : r ≠ 0) (h : (fun x => F ((r : ℝ) • x)) = fun x =>
    G ((r : ℝ) • x)) :
    F = G :=
  funext fun x => by
    simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)] using congrFun h ((r : ℝ)⁻¹ • x)

theorem w508341 (a t : w882018 (Fin g)) :
    w360844 (r ^ 2 : ℕ) (w940000 a) (v412643 Ω r t) =
    w244397 (w126535 t (r • a) : ℚ) • v412643 Ω r (r • a + t) := by
  refine (w206427 a _).trans (funext fun x => ?_)
  simp [w089151, w397331, v412643, w519803]

theorem w065169 (w976298 : w021954 Ω) (r₀ : r ≠ 0) (h : w547856 Ω
    (r ^ 2 : ℕ) F) (e : ∀ a, r • a ∈ w429632 _ →
    w360844 (r ^ 2 : ℕ) (w940000 a) F = w244397 ((r • a).1 ⬝ᵥ (r • a).2 : ℚ) • F) :
      ∃ d : ℂ, F = d • v412643 Ω r 0 := by
  obtain ⟨G, hG, rfl⟩ := w207475 r₀ h
  refine (w976298.w856725 hG fun l => w368155 r₀ ?_).imp fun d hd =>
    funext fun x => by
    simp [hd, v412643, w360844, w487470, w040172, w244397]
  have := e ((r : ℚ)⁻¹ • w647555 l) ((w246012 r₀ _).symm ▸ w361434 l)
  rw [w206427, w246012 r₀, w135044] at this
  rw [this, ← w667545]
  exact congrArg (w244397 · • _) (by simp [w647555, dotProduct])

theorem w769616 (w976298 : w021954 Ω) (ha : r • a ∈ w429632 _)
    (t : w882018 (Fin g)) : w360844 (r ^ 2 : ℕ) (w940000 a) (v412643 Ω r t) =
    w244397 ((r • a).1 ⬝ᵥ (r • a).2 + 2 * w126535 t (r • a) : ℚ) • v412643 Ω r t := by
  obtain ⟨l, hl⟩ := w441890.1 ha
  have := w089151 1 (w940000 t) (w940000 (w647555 l))
    (w498431 Ω)
  rw [w135044, w976298.w065110, ← w135044,
    w001789, ← w667545, add_comm, ← w519803,
    w397331, w944183] at this
  rw [w508341, hl]
  funext x
  have e := congrFun this ((r : ℝ) • x)
  simp only [Pi.smul_apply, smul_eq_mul, v412643] at e ⊢
  rw [Rat.cast_add, w928827, show (((w647555 l).1 ⬝ᵥ (w647555 l).2 : ℚ) : ℂ) =
    (l.1 ⬝ᵥ l.2 : ℤ) by
    simp [w647555, dotProduct], mul_right_comm, e, mul_right_comm, ← w928827]
  congr 2
  push_cast
  ring

private theorem w223504 (w976298 : w021954 Ω) (hr : Even r)
    (ha : a ∈ w429632 _) (t : w882018 (Fin g)) :
    w360844 (r ^ 2 : ℕ) (w940000 a) (v412643 Ω r t) = w244397
      ((2 * (r * w126535 t a : ℚ) : ℝ) : ℂ) • v412643 Ω r t := by
  rw [w769616 w976298 (nsmul_mem ha r), w436927]
  obtain ⟨l, rfl⟩ := w441890.1 ha
  obtain ⟨s, rfl⟩ := hr
  refine congrArg (· • _) (w205253 (2 * s ^ 2 * (l.1 ⬝ᵥ l.2)) ?_)
  have : (((w647555 l).1 ⬝ᵥ (w647555 l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by
    simp [w647555, dotProduct]
  rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul,
    Int.cast_mul, ← this]
  push_cast
  ring

namespace w544855

theorem w276911 (hr : Even r) (ht : w888744 X.lattice r t) :
    w463289 X.Ω X.lattice (r ^ 2) (v412643 X.Ω r t) := by
  have := w040034 (X.w499241.w515119.w360844 X.w499241
    (w940000 t)) r
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  rw [w223504 X.w499241 hr (X.le hl), hz, w205253 (t := 0) z (by simp)]
  simp [w244397]

private theorem w904208 (r₀ : r ≠ 0) (h : w463289 X.Ω X.lattice (r ^ 2) fun x =>
    G ((r : ℝ) • x)) (l) :
    w360844 1 (((r * k : ℕ) : ℝ) • w099752 l) G = G := w368155 r₀ (by
  rw [← h.2 _ (X.exponent _ (w361434 l)), w206427, smul_smul, w882731,
    w135044])

theorem w454350 (r₀ : r ≠ 0) (hr : Even r) (h : w463289 X.Ω X.lattice (r ^ 2) F) :
    ∃ c : v892385 (Fin g) (r * k) → ℂ, (∀ b, ¬ w888744 X.lattice r (w560311 b) →
      c b = 0) ∧
      F = ∑ b, c b • v412643 X.Ω r (w560311 b) ∧ ∀ b,
        ∃ u : v892385 (Fin g) (r * k) → ℚ, ((r * k) ^ (2 * g) : ℕ) • c b •
        v412643 X.Ω r (w560311 b) = ∑ l,
          w244397 (u l) • w360844 (r ^ 2 : ℕ) (w940000 (k • w560311 l)) F := by
  obtain ⟨G, hG, rfl⟩ := w207475 r₀ h.1
  have := NeZero.mk (mul_ne_zero r₀ X.ne_zero)
  choose c hc using w783622 X.w499241 (hr.mul_right k) hG (w904208 r₀ h)
  have card : Fintype.card (v892385 (Fin g) (r * k)) = (r * k) ^ (2 * g) := by
    simp [two_mul, pow_add]
  have z : (((r * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0 := NeZero.ne _
  have vector (l : v892385 (Fin g) (r * k)) :
    r • k • w560311 l = w647555 (w881019 l) := w225778 (by
    rw [smul_smul, w882731, w456299,
      w881204, smul_inv_smul₀ (NeZero.ne _), w135044])
  have part (b) :
    ∃ u : v892385 (Fin g) (r * k) → ℚ, c b • v412643 X.Ω r (w560311 b) =
      ∑ l, w244397 (u l) • w360844 (r ^ 2 : ℕ) (w940000 (k • w560311 l))
        fun x => G ((r : ℝ) • x) := by
    refine ⟨fun l => -2 * w126535 (w560311 b) (w647555 (w881019 l)) +
      ((w881019 l).1 ⬝ᵥ (w881019 l).2 : ℤ), funext fun x =>
      (w456299 b ▸ congrFun (hc b).symm ((r : ℝ) • x) :).trans ?_⟩
    simp only [w377745, w007435, w206427, vector, ← w135044,
      ← w456299, w397331, Finset.sum_apply,
      Pi.smul_apply,
      smul_eq_mul, Rat.cast_add, w928827, Rat.cast_intCast, w667545, mul_assoc]
    simp
  refine ⟨fun b => (((r * k) ^ (2 * g) : ℕ) : ℂ)⁻¹ * c b, fun b nd =>
    mul_eq_zero_of_right _ (by_contra fun c₀ =>
    nd fun l hl => ?_), funext fun x => ?_, fun b => (part b).imp fun u e => ?_⟩
  · obtain ⟨u, e⟩ := part b
    have m : v412643 X.Ω r (w560311 b) ∈ w168773 X.Ω X.lattice (r ^ 2) :=
      (Submodule.smul_mem_iff _ c₀).1
      (e ▸ Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (h.v414582 X.w499241 fun y hy => by
        obtain ⟨z, hz⟩ := w595962.w334296 (w361434 (w881019 a)) (X.le hy)
        exact ⟨r * z, by rw [Int.cast_mul, ← hz, ← vector, w545593 r]; push_cast; ring⟩))
    obtain ⟨w, hw⟩ :=
      w739347 (smul_left_injective ℂ (w554083 X.w499241 r₀
      (w560311 b))
      (((w223504 X.w499241 hr (X.le hl) _).symm.trans (m.2 l hl)).trans
        (one_smul _ _).symm))
    exact ⟨w, by exact_mod_cast hw⟩
  · have := congrFun (w929528 (m := r * k) (F := G)) ((r : ℝ) • x)
    simp only [hc, card, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, v412643,
      w456299, mul_assoc, ← Finset.mul_sum, this,
      inv_mul_cancel_left₀ z]
  · rw [← e, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel_left₀ z]

theorem w803867 (r₀ : r ≠ 0) (hr : Even r) (h : w463289 X.Ω X.lattice (r ^ 2) F)
    (z : ∀ a, (r ^ 2 * k ^ 2) • a ∈ X.lattice → F (w940000 a) = 0) : F = 0 := by
  obtain ⟨G, hG, rfl⟩ := w207475 r₀ h.1
  have m₀ := mul_ne_zero r₀ X.ne_zero
  obtain rfl : G = 0 := by_contra fun G₀ => by
    obtain ⟨l, hl⟩ :=
      w884518.w163248 (k := 1) ⟨by simpa using hG, by simpa using w904208 r₀ h⟩
      X.w499241 (hr.mul_right k) m₀ (by simp) G₀
    have := z ((r : ℚ)⁻¹ • ((r * k : ℕ) : ℚ)⁻¹ • w647555 l) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k * r) by
        ring, mul_smul, mul_smul, w246012 r₀, w246012 m₀]
      exact X.exponent _ (w361434 l))
    beta_reduce at this
    rw [← w882731, w246012 r₀, w610950, w135044, Rat.cast_inv,
      Rat.cast_natCast] at this
    exact hl this
  rfl

end w544855

end w595962

end
