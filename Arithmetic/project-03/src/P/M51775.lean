import P.M82912
import P.M65890

namespace w595962

open w242173.K w123946 Matrix

variable {g k m n : ℕ} {L : AddSubgroup (w811617 (Fin g))} {a a' a'' b b' l t : w811617 (Fin g)}

theorem w519803 (a b : w811617 (Fin g)) : v382633 (a + b) = v382633 a + v382633 b := by ext <;> simp [v382633]

theorem w487470 : v382633 (0 : w811617 (Fin g)) = 0 := by ext <;> simp [v382633]

theorem w610950 (c : ℚ) (a : w811617 (Fin g)) : v382633 (c • a) = (c : ℝ) • v382633 a := by ext <;> simp [v382633]

theorem w882731 (c : ℕ) (a : w811617 (Fin g)) : v382633 (c • a) = (c : ℝ) • v382633 a := by ext <;> simp [v382633]

theorem w485553 (b : w529675 (Fin g) m) : v382633 (w837989 b) = v749107 b := by ext <;> simp [v382633, w837989, v749107]

theorem w591926 (a b : w811617 (Fin g)) : sym (v382633 a) (v382633 b) = w419095 a b := by simp [sym, w419095, v382633, dotProduct]

theorem w349123 (a a' b : w811617 (Fin g)) : w419095 (a + a') b = w419095 a b + w419095 a' b := by simp [w419095]; ring

theorem w713554 (a b b' : w811617 (Fin g)) : w419095 a (b + b') = w419095 a b + w419095 a b' := by simp [w419095]; ring

theorem w476317 (c : ℚ) (a b : w811617 (Fin g)) : w419095 (c • a) b = c * w419095 a b := by simp [w419095]; ring

theorem w295747 (c : ℚ) (a b : w811617 (Fin g)) : w419095 a (c • b) = c * w419095 a b := by simp [w419095]; ring

theorem w545593 (c : ℕ) (a b : w811617 (Fin g)) : w419095 (c • a) b = c * w419095 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, w476317]

theorem w436927 (c : ℕ) (a b : w811617 (Fin g)) : w419095 a (c • b) = c * w419095 a b := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, w295747]

theorem w944183 (a b : w811617 (Fin g)) : w419095 a b = -w419095 b a := by simp [w419095, dotProduct_comm]

theorem w246012 (n₀ : n ≠ 0) (a : w811617 (Fin g)) : n • (n : ℚ)⁻¹ • a = a := by
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]

def w647555 (l : (Fin g → ℤ) × (Fin g → ℤ)) : w811617 (Fin g) := (fun i => l.1 i, fun i => l.2 i)

theorem w135044 (l : (Fin g → ℤ) × (Fin g → ℤ)) : v382633 (w647555 l) = w502884 l := by
  ext <;> simp [v382633, w502884, w647555]

theorem w441890 : a ∈ w829584 (Fin g) ↔ ∃ l, a = w647555 l := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), by ext <;> simp [w647555, ← hx, ← hy]⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp [w647555]⟩, fun i _ => ⟨l.2 i, by simp [w647555]⟩⟩

theorem w361434 (l : (Fin g → ℤ) × (Fin g → ℤ)) : w647555 l ∈ w829584 (Fin g) :=
  w441890.2 ⟨l, rfl⟩

theorem w225778 : Function.Injective (v382633 : w811617 (Fin g) → V (Fin g)) := fun a b h => by
  ext i
  exacts [Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i),
    Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i)]

theorem w334296 (ha : a ∈ w829584 (Fin g)) (hb : b ∈ w829584 (Fin g)) : ∃ z : ℤ, w419095 a b = z := by
  obtain ⟨l, rfl⟩ := w441890.1 ha
  obtain ⟨l', rfl⟩ := w441890.1 hb
  exact ⟨l.1 ⬝ᵥ l'.2 - l.2 ⬝ᵥ l'.1, by simp [w419095, w647555, dotProduct]⟩

theorem w308471 (h : ∀ l ∈ w829584 (Fin g), ∃ z : ℤ, w419095 l a = z) : a ∈ w829584 (Fin g) := by
  obtain ⟨l, e⟩ := w376303 (x := v382633 a) fun l => (h _ (w361434 l)).imp fun z hz => by
    rw [← w135044, w591926, hz, Rat.cast_intCast]
  exact w441890.2 ⟨l, w225778 (by rw [e, w135044])⟩

theorem w840024 {x : V (Fin g)} (h : IsRat x) : ∃ a, v382633 a = x := by
  obtain ⟨m, l, m₀, h⟩ := h
  exact ⟨(m : ℚ)⁻¹ • w647555 l, by
    rw [w610950, w135044, ← h, Rat.cast_inv, Rat.cast_natCast, inv_smul_smul₀ (Nat.cast_ne_zero.2 m₀)]⟩

theorem w044336 (a : w811617 (Fin g)) : ∃ n ≠ 0, n • a ∈ w829584 (Fin g) := by
  have key (x : ℚ) (m : ℕ) (h : x.den ∣ m) : m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    obtain ⟨c, rfl⟩ := h
    exact ⟨c * x.num, by simp [mul_comm x.den, mul_assoc]⟩
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_, fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem w996436 (h : m • a ∈ L) (hm : m ∣ n) : n • a ∈ L := by
  obtain ⟨c, rfl⟩ := hm
  rw [mul_comm, mul_smul]
  exact nsmul_mem h c

namespace w492574
variable {u v : AddMonoid.End (w811617 (Fin g) ⧸ L)}

theorem add (h : w492574 u n a a') (h' : w492574 u n b b') : w492574 u n (a + b) (a' + b') := by
  rw [w492574, smul_add, smul_add, QuotientAddGroup.mk_add, QuotientAddGroup.mk_add, map_add, h, h']

theorem v246168 (h : w492574 u n a a') (c : ℕ) : w492574 u n (c • a) (c • a') := by
  rw [w492574, smul_comm, smul_comm _ c, QuotientAddGroup.mk_nsmul, QuotientAddGroup.mk_nsmul, map_nsmul, h]

theorem v327982 (h : w492574 u (n * m) a a') : w492574 u n ((m : ℚ)⁻¹ • a) ((m : ℚ)⁻¹ • a') := by
  rwa [w492574, smul_smul, smul_smul, ← mul_inv, ← Nat.cast_mul]

theorem mono (h : w492574 u n a a') (n₀ : n ≠ 0) (hm : m ∣ n) : w492574 u m a a' := by
  obtain ⟨c, rfl⟩ := hm
  simpa only [w246012 (right_ne_zero_of_mul n₀)] using h.v327982.v246168 c

theorem v305604 (h : w492574 u n a a') (h' : w492574 u n a a'') (n₀ : n ≠ 0) : ∃ l ∈ L, a'' = a' + n • l :=
  ⟨_, QuotientAddGroup.eq.1 (h.symm.trans h'), by
    rw [smul_add, smul_neg, w246012 n₀, w246012 n₀, add_neg_cancel_left]⟩

theorem v891801 (h : w492574 u n a a') (n₀ : n ≠ 0) (ha : m • a ∈ L) : m • a' ∈ L := by
  have e := (h.mono n₀ (one_dvd n)).v246168 m
  rw [w492574, Nat.cast_one, inv_one, one_smul, one_smul, (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero] at e
  exact (QuotientAddGroup.eq_zero_iff _).1 e.symm

theorem v058612 (h : w492574 (v * u) n a a'') (h' : w492574 u n a a') : w492574 v n a' a'' := by
  rw [w492574, ← h', ← h]
  rfl

end w492574

namespace w544855
variable {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {σ : Γ}

variable (X) in
theorem w385762 (a : w811617 (Fin g)) : ∃ n ≠ 0, n • a ∈ X.lattice := by
  obtain ⟨n, n₀, h⟩ := w044336 a
  exact ⟨k * n, mul_ne_zero X.ne_zero n₀, by rw [mul_smul]; exact X.exponent _ h⟩

theorem w334296 (ha : a ∈ X.lattice) (hb : b ∈ X.lattice) : ∃ z : ℤ, w419095 a b = z :=
  w595962.w334296 (X.le ha) (X.le hb)

theorem w292467 (σ : Γ) (n₀ : n ≠ 0) (a : w811617 (Fin g)) : ∃ a', w492574 (X.action σ) n a a' := by
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective (X.action σ ((n : ℚ)⁻¹ • a : w811617 (Fin g)))
  exact ⟨n • y, by rw [w492574, smul_comm, w246012 n₀, hy]⟩

theorem w492574.v873494 {m : ℕ} (n₀ : n ≠ 0) (hm : m ∣ n) (h : w492574 (X.action σ) n a a') : w492574 (X.action σ) m a a' :=
  h.mono n₀ hm

theorem w102307 (h : w492574 (X.action σ) n a a') : w492574 (X.action σ⁻¹) n a' a :=
  w492574.v058612 (by rw [← map_mul, inv_mul_cancel, map_one]; rfl) h

theorem w351678 (σ : Γ) (n₀ : n ≠ 0) (a' : w811617 (Fin g)) :
    ∃ a, w492574 (X.action σ) n a a' ∧ ∀ m : ℕ, m • a' ∈ X.lattice → m • a ∈ X.lattice :=
  (w292467 σ⁻¹ n₀ a').imp fun _ h => ⟨by simpa only [inv_inv] using w102307 h, fun _ => h.v891801 n₀⟩

theorem w594212 {b b' : w811617 (Fin g)} (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice) (hb : n • b ∈ X.lattice)
    (h : w492574 (X.action σ) (2 * n) a a') (h' : w492574 (X.action σ) (2 * n) b b') :
    σ.1 (ex (w419095 a b : ℚ)) = ex (w419095 a' b' : ℚ) := by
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
  refine w561525.w001669 (z₁ + z₂ + 2 * n * n * z₃) ?_
  rw [w545593] at h₁
  rw [w436927] at h₂
  simp only [w349123, w713554, w545593, w436927, h₃]
  norm_cast
  push_cast
  linear_combination 2 * h₁ + 2 * h₂

end w544855

end w595962
