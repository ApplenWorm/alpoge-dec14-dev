import P.M88781

namespace w595962

open w242173.K w123946 Matrix

variable {g k q r : ℕ} {F : V (Fin g) → ℂ} {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {σ : Γ}

namespace w544855

variable (X σ q) in
def w526344 : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | ∃ F', w700129 X.Ω X.lattice q F' ∧ w276763 σ.1 (X.action σ) F F'}
  add_mem' := fun ⟨_, h, c⟩ ⟨_, h', c'⟩ => ⟨_, h.add h', c.add c'⟩
  zero_mem' := ⟨0, w463289.w506798 (w168773 _ _ _).zero_mem, fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩⟩
  smul_mem' := fun z _ ⟨_, h, c⟩ => ⟨_, h.smul _, c.smul z⟩

theorem w118668 (h : F ∈ X.w526344 q σ) (t : w811617 (Fin g)) : v159054 q (v382633 t) F ∈ X.w526344 q σ := by
  obtain ⟨F', h, c⟩ := h
  obtain ⟨N, N₀, e⟩ := h.2
  obtain ⟨n, n₀, ht⟩ := X.w385762 t
  obtain ⟨t', m⟩ := w292467 (X := X) σ (n := 2 * n * N) (by positivity) t
  exact ⟨_, w321154 h t', w627640 N₀ e c n₀ ht m⟩

theorem w147866 {s : ℕ} (h : F ∈ X.w526344 (s ^ 2) σ) (s₀ : s ≠ 0) (r : ℕ) :
    (fun x => F ((r / s : ℝ) • x)) ∈ X.w526344 (r ^ 2) σ := by
  obtain ⟨F', h, c⟩ := h
  exact ⟨_, h.v563462 r s₀ (by push_cast; field_simp), c.v563462 r s₀⟩

theorem w267899 (σ : Γ) (r : ℕ) (t : w811617 (Fin g)) : v412643 X.Ω r t ∈ X.w526344 (r ^ 2) σ := by
  obtain ⟨s, s₀, F, F₀, F', h, h', c⟩ := X.conjugate σ
  have s₁ : 2 * s ≠ 0 := by positivity
  have m := w147866 ⟨F', h'.w506798, c⟩ s₀ (2 * s)
  rw [Nat.cast_mul, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.2 s₀)] at m
  have e : (((2 * s) ^ 2 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) ^ 2 * (s ^ 2 : ℕ) := by push_cast; ring
  obtain ⟨z, -, sum, part⟩ := w454350 (X := X) (F := fun x => F (((2 : ℕ) : ℝ) • x)) s₁ (even_two_mul s)
    ⟨e ▸ w040034 h.1 _, fun l hl => by rw [e, w717194, ← w882731, h.2 _ (nsmul_mem hl 2)]⟩
  obtain ⟨b, hb⟩ : ∃ b, z b ≠ 0 := by
    by_contra! o
    refine F₀ (funext fun x => ?_)
    simpa [o] using congrFun sum ((2 : ℝ)⁻¹ • x)
  obtain ⟨u, hu⟩ := part b
  have k₀ := X.ne_zero
  have m₁ : v412643 X.Ω (2 * s) (w837989 b) ∈ X.w526344 ((2 * s) ^ 2) σ := by
    rw [← Submodule.smul_mem_iff _ hb, ← Submodule.smul_mem_iff _
      (Nat.cast_ne_zero.2 (by positivity) : (((2 * s * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0), Nat.cast_smul_eq_nsmul, hu]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (w118668 m _)
  have m₂ := w118668 m₁ (((2 * s : ℕ) : ℚ)⁻¹ • (t - w837989 b))
  rw [w231284, Submodule.smul_mem_iff _ (w561525.w714227 _), w246012 s₁, sub_add_cancel] at m₂
  convert w147866 m₂ s₁ r using 2 with x
  rw [v412643, v412643, smul_smul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 s₁)]

theorem w863404 (σ : Γ) (r₀ : r ≠ 0) (hr : Even r) (h : w463289 X.Ω X.lattice (r ^ 2) F) :
    ∃ F', w463289 X.Ω X.lattice (r ^ 2) F' ∧ w276763 σ.1 (X.action σ) F F' := by
  obtain ⟨z, -, sum, -⟩ := w454350 r₀ hr h
  obtain ⟨F', h', c⟩ : F ∈ X.w526344 (r ^ 2) σ :=
    sum ▸ Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (w267899 σ r _)
  exact ⟨F', w782884 h h' c, c⟩

variable (X) in
theorem w917216 (r₀ : r ≠ 0) (hr : Even r) :
    ∃ ρ : Γ →* AddMonoid.End (w168773 X.Ω X.lattice (r ^ 2)),
      (∀ σ F, w276763 σ.1 (X.action σ) F.1 (ρ σ F).1) ∧ ∀ σ (c : ℂ) F, ρ σ (c • F) = σ.1 c • ρ σ F := by
  have key (σ : Γ) (F : w168773 X.Ω X.lattice (r ^ 2)) : ∃ F' : w168773 X.Ω X.lattice (r ^ 2),
      w276763 σ.1 (X.action σ) F.1 F'.1 := (w863404 σ r₀ hr F.2).elim fun F' h => ⟨⟨F', h.1⟩, h.2⟩
  choose f hf using key
  have unique (σ) (F F' : w168773 X.Ω X.lattice (r ^ 2)) (c : w276763 σ.1 (X.action σ) F.1 F'.1) :
      f σ F = F' := Subtype.ext (w731617 (f σ F).2 F'.2 (hf σ F) c)
  exact ⟨⟨⟨fun σ => AddMonoidHom.mk' (f σ) fun F G => unique σ _ _ ((hf σ F).add (hf σ G)),
    AddMonoidHom.ext fun F => unique 1 F F (w389976 F.2)⟩, fun τ σ => AddMonoidHom.ext fun F =>
      unique (τ * σ) F (f τ (f σ F)) (w293435 (f σ F).2 (f τ _).2 (hf σ F) (hf τ _))⟩, hf,
    fun σ c F => unique σ _ _ ((hf σ F).smul c)⟩

theorem w376132 (r₀ : r ≠ 0) (hr : Even r)
    (fix : ∀ y, (2 * (r ^ 2 * k ^ 2) ^ 2) • y = 0 → X.action σ y = y) : ∃ d : ℂ, d ≠ 0 ∧ ∀ t, w888744 X.lattice r t →
      w276763 σ.1 (X.action σ) (v412643 X.Ω r t) (d • v412643 X.Ω r t) := by
  have k₀ := X.ne_zero
  have n₀ : r ^ 2 * k ^ 2 ≠ 0 := by positivity
  obtain ⟨F, h, c⟩ := w863404 σ r₀ hr
    (w276911 (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [w419095]⟩)
  have move (a) (ha : (r ^ 2 * k ^ 2) • a ∈ X.lattice) := w862492 (t' := a) h c n₀ ha (fix _ (by
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq, mul_left_comm, mul_smul,
      w246012 (mul_ne_zero two_ne_zero n₀)]))
  obtain ⟨d, rfl⟩ := w065169 X.w499241 r₀ h.1 fun a ha => by
    have c' := move a (w996436 (m := k * r) (by rw [mul_smul]; exact X.exponent _ ha) ⟨k * r, by ring⟩)
    obtain ⟨l, hl⟩ := w441890.1 ha
    have e : (((r • a).1 ⬝ᵥ (r • a).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by simp [hl, w647555, dotProduct]
    rw [w057890 X.w499241 ha, show w419095 0 (r • a) = 0 by simp [w419095], mul_zero, add_zero, e, w561525.w158689] at c'
    rw [e, w561525.w158689]
    exact w757421 (w321154 h.w506798 a) (h.w506798.smul _) c'
      (by simpa only [map_zpow₀, map_neg, map_one] using c.smul ((-1) ^ (l.1 ⬝ᵥ l.2)))
  refine ⟨d, fun o => w554083 X.w499241 r₀ 0 (w416337 X.w499241
    (w276911 (X := X) (t := 0) hr fun _ _ => ⟨0, by simp [w419095]⟩).1 fun a => ?_), fun t ht => ?_⟩
  · obtain ⟨n, n₁, e⟩ := c a
    obtain ⟨a', m⟩ := w292467 (X := X) σ n₁ a
    simpa [o] using e a' m
  · have mem : (r * k) • t ∈ w829584 _ := w308471 fun l hl => (ht _ (X.exponent l hl)).elim fun z hz =>
      ⟨-z, by rw [w944183, w545593, Int.cast_neg, ← hz, w436927, Nat.cast_mul, mul_assoc]⟩
    have c' := move ((r : ℚ)⁻¹ • t) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k) * r by ring, mul_smul, w246012 r₀, mul_smul]
      exact X.exponent _ mem)
    have e : v159054 (r ^ 2 : ℕ) (v382633 ((r : ℚ)⁻¹ • t)) (v412643 X.Ω r 0) = v412643 X.Ω r t := by
      rw [w231284, w246012 r₀, add_zero, show w419095 0 t = 0 by simp [w419095], Rat.cast_zero, w561525.w287139,
        one_smul]
    rw [← e]
    convert c' using 1
    funext x
    simp only [v159054, Pi.smul_apply, smul_eq_mul, mul_left_comm]

end w544855

end w595962
