import P.M12919

namespace w595962

open w242173.K w123946 Matrix

variable {g k q q' n N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (w811617 (Fin g))} {F F' F'' G G' : V (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {σ τ : Γ} {a a' t t' : w811617 (Fin g)}

def w700129 (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (w811617 (Fin g))) (q : ℕ) (F : V (Fin g) → ℂ) : Prop :=
  w750543 Ω q F ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ l ∈ L, v159054 q (v382633 (N • l)) F = F

theorem w463289.w506798 (h : w463289 Ω L q F) : w700129 Ω L q F :=
  ⟨h.1, 1, one_ne_zero, by simpa only [one_smul] using h.2⟩

theorem w700129.smul (h : w700129 Ω L q F) (c : ℂ) : w700129 Ω L q (c • F) :=
  ⟨h.1.smul c, h.2.imp fun _ h => ⟨h.1, fun l hl => funext fun x => by
    rw [Pi.smul_apply, ← congrFun (h.2 l hl) x]
    simp only [v159054, Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩⟩

theorem w700129.add (h : w700129 Ω L q F) (h' : w700129 Ω L q G) : w700129 Ω L q (F + G) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨M, M₀, e'⟩ := h'.2
  refine ⟨h.1.add h'.1, N * M, mul_ne_zero N₀ M₀, fun l hl => funext fun x => ?_⟩
  rw [Pi.add_apply, ← congrFun (e _ (nsmul_mem hl M)) x, ← congrFun (e' _ (nsmul_mem hl N)) x]
  simp only [v159054, Pi.add_apply, mul_add, smul_smul, mul_comm M]

theorem w700129.v563462 (h : w700129 Ω L q F) (c : ℕ) {d : ℕ} (d₀ : d ≠ 0)
    (hq : (q' : ℝ) = (c / d) ^ 2 * q) : w700129 Ω L q' fun x => F ((c / d : ℝ) • x) := by
  obtain ⟨N, N₀, e⟩ := h.2
  refine ⟨hq ▸ w040034 h.1 _, d * N, mul_ne_zero d₀ N₀, fun l hl => ?_⟩
  rw [hq, w717194, mul_smul, w882731, smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 d₀), ← w882731, smul_comm,
    e _ (nsmul_mem hl c)]

section
variable {s : RingAut ℂ} {u : AddMonoid.End (w811617 (Fin g) ⧸ L)}

theorem w276763.both (c : w276763 s u F F') (c' : w276763 s u G G') (a : w811617 (Fin g)) :
    ∃ n ≠ 0, ∀ a', w492574 u n a a' → s (F (v382633 a)) = F' (v382633 a') ∧ s (G (v382633 a)) = G' (v382633 a') := by
  obtain ⟨n, n₀, e⟩ := c a
  obtain ⟨m, m₀, e'⟩ := c' a
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' h => ⟨e a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
    e' a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))⟩⟩

theorem w276763.add (c : w276763 s u F F') (c' : w276763 s u G G') :
    w276763 s u (F + G) (F' + G') := fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.add_apply, map_add, (h.2 a' e).1, (h.2 a' e).2, Pi.add_apply]⟩

theorem w276763.smul (c : w276763 s u F F') (z : ℂ) : w276763 s u (z • F) (s z • F') :=
  fun a => (c a).imp fun _ h => ⟨h.1, fun a' e => by
    rw [Pi.smul_apply, smul_eq_mul, map_mul, h.2 a' e, Pi.smul_apply, smul_eq_mul]⟩

theorem w276763.v563462 (h : w276763 s u F F') (c : ℕ) {d : ℕ} (d₀ : d ≠ 0) :
    w276763 s u (fun x => F ((c / d : ℝ) • x)) fun x => F' ((c / d : ℝ) • x) := fun a => by
  obtain ⟨n, n₀, e⟩ := h (c • (d : ℚ)⁻¹ • a)
  refine ⟨n * d, mul_ne_zero n₀ d₀, fun a' h' => ?_⟩
  simpa only [w882731, w610950, Rat.cast_inv, Rat.cast_natCast, div_eq_mul_inv, mul_smul]
    using e _ (h'.v327982.v246168 c)

end

namespace w544855

theorem w529660 (c : w276763 σ.1 (X.action σ) F F') (c' : w276763 σ.1 (X.action σ) G G') :
    w276763 σ.1 (X.action σ) (F * G) (F' * G') := fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.mul_apply, map_mul, (h.2 a' e).1, (h.2 a' e).2, Pi.mul_apply]⟩

theorem w935880 (hN : ∀ l ∈ X.lattice, v159054 q (v382633 (N • l)) F = F) (ht : n • t ∈ X.lattice) {l}
    (hl : l ∈ X.lattice) : v159054 q (v382633 (t + (2 * n * N) • l)) F = v159054 q (v382633 t) F ∧
      ex ((q : ℝ) * sym (v382633 t) (v382633 ((2 * n * N) • l))) = 1 := by
  obtain ⟨z, hz⟩ := w334296 ht hl
  have e : sym (v382633 t) (v382633 ((2 * n * N) • l)) = 2 * N * z := by
    rw [w545593] at hz
    rw [w591926, w436927]
    norm_cast
    push_cast
    linear_combination 2 * N * hz
  refine ⟨?_, (w561525.w001669 (q * N * z) (by rw [e]; push_cast; ring)).trans w561525.w287139⟩
  conv_rhs => rw [← hN _ (nsmul_mem hl (2 * n)), w883849, smul_smul, mul_comm N, w561525.w129431, e]
  rw [w561525.w001669 (t := 0) (-(q * N * z)) (by push_cast; ring), w561525.w287139, one_smul, w519803]

theorem w321154 (h : w700129 X.Ω X.lattice q F) (t : w811617 (Fin g)) :
    w700129 X.Ω X.lattice q (v159054 q (v382633 t) F) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.w385762 t
  refine ⟨h.1.v159054 X.w499241 _, 2 * n * N, by positivity, fun l hl => ?_⟩
  rw [w883849, (w935880 e ht hl).2, one_smul, add_comm, ← w519803, (w935880 e ht hl).1]

theorem w362685 (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice, v159054 q (v382633 (N • l)) F' = F')
    (c : w276763 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (h : w492574 (X.action σ) (2 * n * N) a a') : σ.1 (F (v382633 a)) = F' (v382633 a') := by
  obtain ⟨m, m₀, e⟩ := c a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := w292467 (X := X) σ (mul_ne_zero n₁ m₀) a
  rw [e x (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.v305604 (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_right _ _)) n₁
  simpa [v159054, sym, w561525.w287139] using congrFun (w935880 hN (h.v891801 n₁ ha) hl).1 0

theorem w134051 (h' : w463289 X.Ω X.lattice q F') (c : w276763 σ.1 (X.action σ) F F') (n₀ : n ≠ 0)
    (ha : n • a ∈ X.lattice) (h : w492574 (X.action σ) (2 * n) a a') : σ.1 (F (v382633 a)) = F' (v382633 a') :=
  w362685 one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ha (by rwa [mul_one])

theorem w627640 (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice, v159054 q (v382633 (N • l)) F' = F')
    (c : w276763 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice)
    (h : w492574 (X.action σ) (2 * n * N) t t') : w276763 σ.1 (X.action σ) (v159054 q (v382633 t) F) (v159054 q (v382633 t') F') := by
  intro a
  obtain ⟨m, m₀, ha⟩ := X.w385762 a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  have M₀ : 2 * (n * m) * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := w292467 (X := X) σ M₀ t
  obtain ⟨l, hl, e⟩ := h.v305604 (hx.mono M₀ ⟨m, by ring⟩) n₁
  refine ⟨_, M₀, fun a' h' => ?_⟩
  have ha' := w996436 ha (dvd_mul_left m n)
  have ht' := w996436 ht (dvd_mul_right n m)
  have p := w594212 (mul_ne_zero n₀ m₀) (by rw [smul_comm]; exact nsmul_mem ht' q) ha'
    ((hx.mono M₀ (dvd_mul_right _ _)).v246168 q) (h'.mono M₀ (dvd_mul_right _ _))
  rw [← (w935880 hN (h.v891801 n₁ ht) hl).1, ← e, v159054, v159054, map_mul, ← w519803, ← w519803,
    w362685 N₀ hN c (mul_ne_zero n₀ m₀) (by rw [smul_add]; exact add_mem ha' ht') (h'.add hx)]
  simpa [w591926, w545593, -nsmul_eq_mul] using Or.inl p

theorem w862492 (h' : w463289 X.Ω X.lattice q F') (c : w276763 σ.1 (X.action σ) F F')
    (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice) (h : w492574 (X.action σ) (2 * n) t t') :
    w276763 σ.1 (X.action σ) (v159054 q (v382633 t) F) (v159054 q (v382633 t') F') :=
  w627640 one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ht (by rwa [mul_one])

theorem w757421 (h' : w700129 X.Ω X.lattice q F') (h'' : w700129 X.Ω X.lattice q F'')
    (c : w276763 σ.1 (X.action σ) F F') (c' : w276763 σ.1 (X.action σ) F F'') : F' = F'' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  obtain ⟨M, M₀, e'⟩ := h''.2
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine w416337 X.w499241 (h'.1.add (h''.1.smul _)) fun a' => ?_
  obtain ⟨n, n₀, ha⟩ := X.w385762 a'
  have n₁ : 2 * n * N * M ≠ 0 := by positivity
  obtain ⟨a, h, d⟩ := w351678 (X := X) σ n₁ a'
  simp [← w362685 N₀ e c n₀ (d n ha) (h.mono n₁ (dvd_mul_right _ _)),
    ← w362685 M₀ e' c' n₀ (d n ha) (h.mono n₁ ⟨N, by ring⟩)]

theorem w731617 (h' : w463289 X.Ω X.lattice q F') (h'' : w463289 X.Ω X.lattice q F'')
    (c : w276763 σ.1 (X.action σ) F F') (c' : w276763 σ.1 (X.action σ) F F'') : F' = F'' :=
  w757421 h'.w506798 h''.w506798 c c'

theorem w782884 (h : w463289 X.Ω X.lattice q F) (h' : w700129 X.Ω X.lattice q F')
    (c : w276763 σ.1 (X.action σ) F F') : w463289 X.Ω X.lattice q F' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  refine ⟨h'.1, fun l' hl => ?_⟩
  obtain ⟨l, m, d⟩ := w351678 (X := X) σ (n := 2 * 1 * N) (by positivity) l'
  have hl' := d 1 (by rwa [one_smul])
  have c' := w627640 N₀ e c one_ne_zero hl' m
  rw [h.2 l (by rwa [one_smul] at hl')] at c'
  exact w757421 (w321154 h' l') h' c' c

theorem w389976 (h : w463289 X.Ω X.lattice q F) : w276763 (1 : Γ).1 (X.action 1) F F := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.w385762 a
  refine ⟨2 * n * 1, by positivity, fun a' h' => ?_⟩
  obtain ⟨l, hl, rfl⟩ := w492574.v305604 (a' := a) (by rw [map_one]; rfl) h' (by positivity)
  simpa [v159054, sym, w561525.w287139] using congrFun (w935880 (N := 1) (by simpa only [one_smul] using h.2) ha hl).1.symm 0

theorem w293435 (h' : w463289 X.Ω X.lattice q F') (h'' : w463289 X.Ω X.lattice q F'')
    (c : w276763 σ.1 (X.action σ) F F') (c' : w276763 τ.1 (X.action τ) F' F'') :
    w276763 (τ * σ).1 (X.action (τ * σ)) F F'' := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.w385762 a
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨a', h⟩ := w292467 (X := X) σ n₁ a
  refine ⟨_, n₁, fun a'' e => ?_⟩
  rw [map_mul] at e
  rw [← w134051 h'' c' n₀ (h.v891801 n₁ ha) (e.v058612 h), ← w134051 h' c n₀ ha h]
  rfl

end w544855

end w595962
