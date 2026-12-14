import P.M98897

section

open w403962.w732699
namespace w595962

open Matrix

variable {g k q q' n N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (w882018 (Fin g))}
    {F F' F'' G G' : w340506 (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {σ τ : Γ} {a a' t t' : w882018 (Fin g)}

def w700129 (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (w882018 (Fin g))) (q : ℕ)
    (F : w340506 (Fin g) → ℂ) : Prop :=
  w547856 Ω q F ∧ ∃ N : ℕ, N ≠ 0 ∧ ∀ l ∈ L,
    w360844 q (w940000 (N • l)) F = F

theorem w463289.w506798 (h : w463289 Ω L q F) : w700129 Ω L q F :=
  ⟨h.1, 1, one_ne_zero, by simpa only [one_smul] using h.2⟩

theorem w700129.smul (h : w700129 Ω L q F) (c : ℂ) : w700129 Ω L q (c • F) :=
  ⟨h.1.smul c, h.2.imp fun _ h => ⟨h.1, fun l hl => funext fun x => by
    rw [Pi.smul_apply, ← congrFun (h.2 l hl) x]
    simp only [w360844, Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩⟩

theorem w700129.add (h : w700129 Ω L q F) (h' : w700129 Ω L q G) :
    w700129 Ω L q (F + G) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨M, M₀, e'⟩ := h'.2
  refine ⟨h.1.add h'.1, N * M, mul_ne_zero N₀ M₀, fun l hl => funext fun x => ?_⟩
  rw [Pi.add_apply, ← congrFun (e _ (nsmul_mem hl M)) x, ← congrFun (e' _ (nsmul_mem hl N)) x]
  simp only [w360844, Pi.add_apply, mul_add, smul_smul, mul_comm M]

theorem w700129.v563462 (h : w700129 Ω L q F) (c : ℕ) {d : ℕ} (d₀ : d ≠ 0)
    (hq : (q' : ℝ) = (c / d) ^ 2 * q) : w700129 Ω L q' fun x => F ((c / d : ℝ) • x) := by
  obtain ⟨N, N₀, e⟩ := h.2
  refine ⟨hq ▸ w040034 h.1 _, d * N, mul_ne_zero d₀ N₀, fun l hl => ?_⟩
  rw [hq, w914908, mul_smul, w882731, smul_smul,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.2 d₀), ← w882731, smul_comm,
    e _ (nsmul_mem hl c)]

section
variable {s : RingAut ℂ} {u : AddMonoid.End (w882018 (Fin g) ⧸ L)}

theorem w276763.both (c : w276763 s u F F') (c' : w276763 s u G G')
    (a : w882018 (Fin g)) :
    ∃ n ≠ 0, ∀ a', w492574 u n a a' → s (F (w940000 a)) = F' (w940000 a') ∧
      s (G (w940000 a)) = G' (w940000 a') := by
  obtain ⟨n, n₀, e⟩ := c a
  obtain ⟨m, m₀, e'⟩ := c' a
  exact ⟨n * m, mul_ne_zero n₀ m₀, fun a' h =>
    ⟨e a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_right _ _)),
    e' a' (h.mono (mul_ne_zero n₀ m₀) (dvd_mul_left _ _))⟩⟩

theorem w276763.add (c : w276763 s u F F') (c' : w276763 s u G G') :
    w276763 s u (F + G) (F' + G') :=
      fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.add_apply, map_add, (h.2 a' e).1, (h.2 a' e).2, Pi.add_apply]⟩

theorem w276763.smul (c : w276763 s u F F') (z : ℂ) :
    w276763 s u (z • F) (s z • F') :=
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

theorem w529660 (c : w276763 σ.1 (X.action σ) F F') (c' : w276763 σ.1
    (X.action σ) G G') :
    w276763 σ.1 (X.action σ) (F * G) (F' * G') :=
      fun a => (c.both c' a).imp fun _ h => ⟨h.1, fun a' e => by
  rw [Pi.mul_apply, map_mul, (h.2 a' e).1, (h.2 a' e).2, Pi.mul_apply]⟩

theorem w734983 (hN : ∀ l ∈ X.lattice,
    w360844 q (w940000 (N • l)) F = F) (ht : n • t ∈ X.lattice) {l}
    (hl : l ∈ X.lattice) :
      w360844 q (w940000 (t + (2 * n * N) • l)) F = w360844 q
      (w940000 t) F ∧
      w244397 ((q : ℝ) * w040172 (w940000 t) (w940000 ((2 * n * N) • l))) = 1 := by
  obtain ⟨z, hz⟩ := w334296 ht hl
  have e : w040172 (w940000 t) (w940000 ((2 * n * N) • l)) = 2 * N * z := by
    rw [w545593] at hz
    rw [w397331, w436927]
    norm_cast
    push_cast
    linear_combination 2 * N * hz
  refine ⟨?_, (w205253 (q * N * z) (by rw [e]; push_cast; ring)).trans w922061⟩
  conv_rhs => rw [← hN _ (nsmul_mem hl (2 * n)), w089151, smul_smul,
    mul_comm N, w925503, e]
  rw [w205253 (t := 0) (-(q * N * z)) (by push_cast; ring), w922061, one_smul, w519803]

theorem w321154 (h : w700129 X.Ω X.lattice q F) (t : w882018 (Fin g)) :
    w700129 X.Ω X.lattice q (w360844 q (w940000 t) F) := by
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.w385762 t
  refine ⟨h.1.w360844 X.w499241 _, 2 * n * N, by positivity, fun l hl => ?_⟩
  rw [w089151, (w544855.w734983 e ht hl).2, one_smul,
    add_comm, ← w519803, (w544855.w734983 e ht hl).1]

private theorem w362685 (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice,
    w360844 q (w940000 (N • l)) F' = F')
    (c : w276763 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice)
    (h : w492574 (X.action σ) (2 * n * N) a a') :
      σ.1 (F (w940000 a)) = F' (w940000 a') := by
  obtain ⟨m, m₀, e⟩ := c a
  have n₁ : 2 * n * N ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := w292467 (X := X) σ (mul_ne_zero n₁ m₀) a
  rw [e x (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_left _ _))]
  obtain ⟨l, hl, rfl⟩ := h.v305604 (hx.mono (mul_ne_zero n₁ m₀) (dvd_mul_right _ _)) n₁
  simpa [w360844, w040172, w922061] using congrFun
    (w544855.w734983 hN (h.v891801 n₁ ha) hl).1 0

theorem w134051 (h' : w463289 X.Ω X.lattice q F') (c : w276763 σ.1
    (X.action σ) F F') (n₀ : n ≠ 0)
    (ha : n • a ∈ X.lattice) (h : w492574 (X.action σ) (2 * n) a a') :
      σ.1 (F (w940000 a)) = F' (w940000 a') :=
  w362685 one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ha (by rwa [mul_one])

theorem w627640 (N₀ : N ≠ 0) (hN : ∀ l ∈ X.lattice,
    w360844 q (w940000 (N • l)) F' = F')
    (c : w276763 σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice)
    (h : w492574 (X.action σ) (2 * n * N) t t') :
      w276763 σ.1 (X.action σ) (w360844 q (w940000 t) F)
      (w360844 q (w940000 t') F') := by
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
  rw [← (w544855.w734983 hN (h.v891801 n₁ ht) hl).1, ← e, w360844,
    w360844, map_mul, ← w519803, ← w519803,
    w362685 N₀ hN c (mul_ne_zero n₀ m₀) (by
      rw [smul_add]; exact add_mem ha' ht') (h'.add hx)]
  simpa [w397331, w545593, -nsmul_eq_mul] using Or.inl p

theorem w862492 (h' : w463289 X.Ω X.lattice q F') (c : w276763 σ.1
    (X.action σ) F F')
    (n₀ : n ≠ 0) (ht : n • t ∈ X.lattice) (h : w492574 (X.action σ) (2 * n) t t') :
    w276763 σ.1 (X.action σ) (w360844 q (w940000 t) F)
      (w360844 q (w940000 t') F') :=
  w627640 one_ne_zero (by simpa only [one_smul] using h'.2) c n₀ ht (by rwa [mul_one])

theorem w757421 (h' : w700129 X.Ω X.lattice q F')
    (h'' : w700129 X.Ω X.lattice q F'')
    (c : w276763 σ.1 (X.action σ) F F') (c' : w276763 σ.1 (X.action σ) F F'') :
      F' = F'' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  obtain ⟨M, M₀, e'⟩ := h''.2
  rw [← sub_eq_zero, sub_eq_add_neg, ← neg_one_smul ℂ]
  refine w416337 X.w499241 (h'.1.add (h''.1.smul _)) fun a' => ?_
  obtain ⟨n, n₀, ha⟩ := X.w385762 a'
  have n₁ : 2 * n * N * M ≠ 0 := by positivity
  obtain ⟨a, h, d⟩ := w351678 (X := X) σ n₁ a'
  simp [← w362685 N₀ e c n₀ (d n ha) (h.mono n₁ (dvd_mul_right _ _)),
    ← w362685 M₀ e' c' n₀ (d n ha) (h.mono n₁ ⟨N, by ring⟩)]

theorem w731617 (h' : w463289 X.Ω X.lattice q F')
    (h'' : w463289 X.Ω X.lattice q F'')
    (c : w276763 σ.1 (X.action σ) F F') (c' : w276763 σ.1 (X.action σ) F F'') :
      F' = F'' :=
  w757421 h'.w506798 h''.w506798 c c'

theorem w782884 (h : w463289 X.Ω X.lattice q F)
    (h' : w700129 X.Ω X.lattice q F')
    (c : w276763 σ.1 (X.action σ) F F') : w463289 X.Ω X.lattice q F' := by
  obtain ⟨N, N₀, e⟩ := h'.2
  refine ⟨h'.1, fun l' hl => ?_⟩
  obtain ⟨l, m, d⟩ := w351678 (X := X) σ (n := 2 * 1 * N) (by positivity) l'
  have hl' := d 1 (by rwa [one_smul])
  have c' := w627640 N₀ e c one_ne_zero hl' m
  rw [h.2 l (by rwa [one_smul] at hl')] at c'
  exact w757421 (w321154 h' l') h' c' c

theorem w389976 (h : w463289 X.Ω X.lattice q F) :
    w276763 (1 : Γ).1 (X.action 1) F F := fun a => by
  obtain ⟨n, n₀, ha⟩ := X.w385762 a
  refine ⟨2 * n * 1, by positivity, fun a' h' => ?_⟩
  obtain ⟨l, hl, rfl⟩ := w492574.v305604 (a' := a) (by rw [map_one]; rfl) h' (by positivity)
  simpa [w360844, w040172, w922061] using congrFun
    (w544855.w734983 (N := 1) (by
      simpa only [one_smul] using h.2) ha hl).1.symm 0

theorem w293435 (h' : w463289 X.Ω X.lattice q F')
    (h'' : w463289 X.Ω X.lattice q F'')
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

end

section

open w403962.w732699
namespace w595962

open Matrix

variable {g k q r : ℕ} {F : w340506 (Fin g) → ℂ} {Γ : Subgroup (RingAut ℂ)}
    {X : w544855 g k Γ} {σ : Γ}

namespace w544855

variable (X σ q) in
def w526344 : Submodule ℂ (w340506 (Fin g) → ℂ) where
  carrier := {F | ∃ F', w700129 X.Ω X.lattice q F' ∧ w276763 σ.1 (X.action σ) F F'}
  add_mem' := fun ⟨_, h, c⟩ ⟨_, h', c'⟩ => ⟨_, h.add h', c.add c'⟩
  zero_mem' := ⟨0, w463289.w506798 (w168773 _ _ _).zero_mem, fun _ =>
    ⟨1, one_ne_zero, fun _ _ => map_zero _⟩⟩
  smul_mem' := fun z _ ⟨_, h, c⟩ => ⟨_, h.smul _, c.smul z⟩

theorem w090322 (h : F ∈ X.w526344 q σ) (t : w882018 (Fin g)) :
    w360844 q (w940000 t) F ∈ X.w526344 q σ := by
  obtain ⟨F', h, c⟩ := h
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.w385762 t
  obtain ⟨t', m⟩ := w292467 (X := X) σ (n := 2 * n * N) (by positivity) t
  exact ⟨_, w321154 h t', w627640 N₀ e c n₀ ht m⟩

private theorem w147866 {s : ℕ} (h : F ∈ X.w526344 (s ^ 2) σ) (s₀ : s ≠ 0) (r : ℕ) :
    (fun x => F ((r / s : ℝ) • x)) ∈ X.w526344 (r ^ 2) σ := by
  obtain ⟨F', h, c⟩ := h
  exact ⟨_, h.v563462 r s₀ (by push_cast; field_simp), c.v563462 r s₀⟩

theorem w267899 (σ : Γ) (r : ℕ) (t : w882018 (Fin g)) :
    v412643 X.Ω r t ∈ X.w526344 (r ^ 2) σ := by
  obtain ⟨s, s₀, F, F₀, F', h, h', c⟩ := X.conjugate σ
  have s₁ : 2 * s ≠ 0 := by positivity
  have m := w147866 ⟨F', h'.w506798, c⟩ s₀ (2 * s)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 s₀)] at m
  have e : (((2 * s) ^ 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ 2 * (s ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨z, -, sum, part⟩ :=
    w454350 (X := X) (F := fun x => F (((2 : ℕ) : ℝ) • x)) s₁ (even_two_mul s)
    ⟨e ▸ w040034 h.1 _, fun l hl => by
      rw [e, w914908, ← w882731, h.2 _ (nsmul_mem hl 2)]⟩
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! o
    refine F₀ (funext fun x => ?_)
    simpa [o] using congrFun sum ((2 : ℝ)⁻¹ • x)
  obtain ⟨u, hu⟩ := part b
  have k₀ := X.ne_zero
  have m₁ : v412643 X.Ω (2 * s) (w560311 b) ∈ X.w526344 ((2 * s) ^ 2) σ := by
    rw [← Submodule.smul_mem_iff _ hb, ← Submodule.smul_mem_iff _
      (Nat.cast_ne_zero.2 (by positivity) : (((2 * s * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0),
        Nat.cast_smul_eq_nsmul, hu]
    exact Submodule.sum_mem _ fun l _ =>
      Submodule.smul_mem _ _ (w544855.w090322 m _)
  have m₂ := w544855.w090322 m₁
    (((2 * s : ℕ) : ℚ)⁻¹ • (t - w560311 b))
  rw [w508341, Submodule.smul_mem_iff _ (w232323 _), w246012 s₁,
    sub_add_cancel] at m₂
  convert w147866 m₂ s₁ r using 2 with x
  rw [v412643, v412643, smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 s₁)]

theorem w863404 (σ : Γ) (r₀ : r ≠ 0) (hr : Even r) (h : w463289 X.Ω X.lattice
    (r ^ 2) F) :
    ∃ F', w463289 X.Ω X.lattice (r ^ 2) F' ∧ w276763 σ.1 (X.action σ) F F' := by
  obtain ⟨z, -, sum, -⟩ := w454350 r₀ hr h
  obtain ⟨F', h', c⟩ : F ∈ X.w526344 (r ^ 2) σ :=
    sum ▸ Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (w267899 σ r _)
  exact ⟨F', w782884 h h' c, c⟩

variable (X) in
theorem w917216 (r₀ : r ≠ 0) (hr : Even r) :
    ∃ ρ : Γ →* AddMonoid.End (w168773 X.Ω X.lattice (r ^ 2)),
      (∀ σ F, w276763 σ.1 (X.action σ) F.1 (ρ σ F).1) ∧ ∀ σ (c : ℂ) F,
        ρ σ (c • F) = σ.1 c • ρ σ F := by
  have key (σ : Γ) (F : w168773 X.Ω X.lattice (r ^ 2)) : ∃ F' : w168773 X.Ω X.lattice (r ^ 2),
      w276763 σ.1 (X.action σ) F.1 F'.1 :=
        (w863404 σ r₀ hr F.2).elim fun F' h => ⟨⟨F', h.1⟩, h.2⟩
  choose f hf using key
  have unique (σ) (F F' : w168773 X.Ω X.lattice (r ^ 2)) (c : w276763 σ.1
    (X.action σ) F.1 F'.1) :
      f σ F = F' := Subtype.ext (w731617 (f σ F).2 F'.2 (hf σ F) c)
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (f σ) fun F G => unique σ _ _ ((hf σ F).add (hf σ G)),
    AddMonoidHom.ext fun F => unique 1 F F (w389976 F.2)⟩, fun τ σ =>
      AddMonoidHom.ext fun F =>
      unique (τ * σ) F (f τ (f σ F)) (w293435 (f σ F).2 (f τ _).2 (hf σ F) (hf τ _))⟩, hf,
    fun σ c F => unique σ _ _ ((hf σ F).smul c)⟩

theorem w376132 (r₀ : r ≠ 0) (hr : Even r)
    (fix : ∀ y, (2 * (r ^ 2 * k ^ 2) ^ 2) • y = 0 → X.action σ y = y) :
      ∃ d : ℂ, d ≠ 0 ∧ ∀ t, w888744 X.lattice r t →
      w276763 σ.1 (X.action σ) (v412643 X.Ω r t) (d • v412643 X.Ω r t) := by
  have k₀ := X.ne_zero
  have n₀ : r ^ 2 * k ^ 2 ≠ 0 := by positivity
  obtain ⟨F, h, c⟩ := w863404 σ r₀ hr
    (w276911 (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [w126535]⟩)
  have move (a) (ha : (r ^ 2 * k ^ 2) • a ∈ X.lattice) := w862492 (t' :=
    a) h c n₀ ha (fix _ (by
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
      w246012 (mul_ne_zero two_ne_zero n₀)]))
  obtain ⟨d, rfl⟩ := w065169 X.w499241 r₀ h.1 fun a ha => by
    have c' := move a (w996436 (m := k * r) (by
      rw [mul_smul]; exact X.exponent _ ha) ⟨k * r, by ring⟩)
    obtain ⟨l, hl⟩ := w441890.1 ha
    have e : (((r • a).1 ⬝ᵥ (r • a).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by
      simp [hl, w647555, dotProduct]
    rw [w769616 X.w499241 ha, show w126535 0 (r • a) = 0 by
      simp [w126535], mul_zero, add_zero, e, w667545] at c'
    rw [e, w667545]
    exact w757421 (w321154 h.w506798 a)
      (h.w506798.smul _) c'
      (by simpa only [map_zpow₀, map_neg, map_one] using c.smul ((-1) ^ (l.1 ⬝ᵥ l.2)))
  refine ⟨d, fun o => w554083 X.w499241 r₀ 0 (w416337 X.w499241
    (w276911 (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [w126535]⟩).1 fun a =>
      ?_), fun t ht => ?_⟩
  · obtain ⟨n, n₁, e⟩ := c a
    obtain ⟨a', m⟩ := w292467 (X := X) σ n₁ a
    simpa [o] using e a' m
  · have mem : (r * k) • t ∈ w429632 _ :=
      w308471 fun l hl => (ht _ (X.exponent l hl)).elim fun z hz =>
      ⟨-z, by rw [w944183, w545593, Int.cast_neg, ← hz, w436927, Nat.cast_mul,
        mul_assoc]⟩
    have c' := move ((r : ℚ)⁻¹ • t) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k) * r by ring, mul_smul, w246012 r₀, mul_smul]
      exact X.exponent _ mem)
    have e : w360844 (r ^ 2 : ℕ) (w940000 ((r : ℚ)⁻¹ • t))
      (v412643 X.Ω r 0) = v412643 X.Ω r t := by
      rw [w508341, w246012 r₀, add_zero, show w126535 0 t = 0 by
        simp [w126535], Rat.cast_zero, w922061,
        one_smul]
    rw [← e]
    convert c' using 1
    funext x
    simp only [w360844, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end w544855

end w595962

end
