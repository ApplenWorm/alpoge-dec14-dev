import P.M47078
import P.M22079
import P.M68068

namespace w595962

open w242173.K w123946 Matrix Filter

variable {g : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ} {F : V (Fin g) → ℂ} {a a' l t : w811617 (Fin g)} {n : ℕ}

abbrev w426401 (g : ℕ) : Type := w811617 (Fin g) ⧸ w829584 (Fin g)

def w891620 (σ : RingAut ℂ) (u : AddMonoid.End (w426401 g)) (F F' : V (Fin g) → ℂ) : Prop :=
  ∀ n ≠ 0, ∀ a a', n • a ∈ w829584 _ → w492574 u (2 * n) a a' → σ (F (v382633 a)) = F' (v382633 a')

def w451685 (σ : RingAut ℂ) (u : AddMonoid.End (w426401 g)) : Prop :=
  ∀ n ≠ 0, ∀ a a' b b', n • a ∈ w829584 _ → n • b ∈ w829584 _ → w492574 u (2 * n) a a' → w492574 u (2 * n) b b' →
    σ (ex (w419095 a b : ℚ)) = ex (w419095 a' b' : ℚ)

theorem w492574.v652722 {u : AddMonoid.End (w426401 g)} {m : ℕ} (h : w492574 u m a a') (m₀ : m ≠ 0)
    (ha : n • a ∈ w829584 _) : n • a' ∈ w829584 _ := by
  have k : ∀ x : w811617 (Fin g), (n * m) • (((m : ℚ)⁻¹ • x : w811617 (Fin g)) : w426401 g) = (n • x : w811617 (Fin g)) := fun x => by
    rw [← QuotientAddGroup.mk_nsmul, mul_smul, ← Nat.cast_smul_eq_nsmul ℚ m, smul_inv_smul₀ (Nat.cast_ne_zero.2 m₀)]
  rw [← QuotientAddGroup.eq_zero_iff, ← k, ← show _ = _ from h, ← map_nsmul, k,
    (QuotientAddGroup.eq_zero_iff _).2 ha, map_zero]

theorem w499527 (u : AddMonoid.End (w426401 g)) (n₀ : n ≠ 0) (a : w811617 (Fin g)) : ∃ a', w492574 u n a a' := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (u ((n : ℚ)⁻¹ • a : w811617 (Fin g)))
  exact ⟨(n : ℚ) • x, by rw [w492574, inv_smul_smul₀ (Nat.cast_ne_zero.2 n₀), hx]⟩

private theorem w654694 (a b : w811617 (Fin g)) : ((sym (v382633 a) (v382633 b) : ℝ) : ℂ) = (w419095 a b : ℚ) := by
  simp [sym, w419095, v382633, dotProduct]

private theorem w164959 (a : w811617 (Fin g)) : ((2 : ℕ) : ℝ) • v382633 a = v382633 (2 • a) := by
  ext <;> simp [v382633]

private theorem w639579 (c d : ℕ) (a b : w811617 (Fin g)) : w419095 (c • a) (d • b) = c * d * w419095 a b := by
  simp only [w419095, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul]
  ring

private theorem w822307 (a b : w811617 (Fin g)) : w419095 a b = -w419095 b a := by
  simp [w419095, dotProduct_comm]

private theorem w191773 {x y : ℚ} (z : ℤ) (h : x = y + 2 * z) : ex x = ex y := by
  rw [h, Rat.cast_add, w340837, show ((2 * z : ℚ) : ℂ) = 2 * z by push_cast; rfl, w347996, mul_one]

private theorem w774991 (a b : w811617 (Fin g)) (F : V (Fin g) → ℂ) :
    v159054 1 (v382633 a) (v159054 1 (v382633 b) F) = ex (w419095 b a : ℚ) • v159054 1 (v382633 (a + b)) F := by
  rw [w883849, w892023.w715514, w654694, Complex.ofReal_one, one_mul]

private theorem w488450 (h : w892023.w380327 Ω (w829584 _) F) (hl : l ∈ w829584 _) : v159054 1 (v382633 (2 • l)) F = F := by
  obtain ⟨ε, e, k⟩ := h.2 l hl
  have : v159054 1 (v382633 l) (ε • F) = ε • v159054 1 (v382633 l) F := funext fun _ => mul_left_comm _ _ _
  have z : w419095 l l = 0 := by linarith [w822307 l l]
  rw [two_nsmul, ← one_smul ℂ (v159054 _ _ _), ← w340790, ← Rat.cast_zero, ← z, ← w774991, k, this, k, smul_smul, ← sq,
    e, one_smul]

private theorem w653714 (w976298 : w421579 Ω) (h : w892023.w380327 Ω (w829584 _) F) (ht : 2 • t ∈ w829584 _) :
    w463289 Ω (w829584 _) (2 ^ 2) fun x => v159054 1 (v382633 t) F (((2 : ℕ) : ℝ) • x) := by
  refine ⟨?_, fun l hl => funext fun x => ?_⟩
  · obtain ⟨f, d, hf⟩ := h.1.v159054 w976298 (v382633 t)
    refine ⟨fun z => f ((2 : ℂ) • z), by fun_prop, fun x => ?_⟩
    have c : ∀ y : Fin g → ℝ, w040329 (((2 : ℕ) : ℝ) • y) = (2 : ℂ) • w040329 y := fun y => funext fun i => by simp [w040329]
    have p : w443008 Ω (((2 : ℕ) : ℝ) • x) = (2 : ℂ) • w443008 Ω x := by
      rw [w443008, w443008, Prod.smul_fst, Prod.smul_snd, c, c, mulVec_smul, smul_add]
    beta_reduce
    rw [hf, p, Prod.smul_fst, c, smul_dotProduct, dotProduct_smul]
    congr 2
    simp only [smul_eq_mul]
    push_cast
    ring
  · obtain ⟨s, -, hs, -⟩ := w663529.w901582 ht hl
    have : v159054 1 (v382633 (2 • l)) (v159054 1 (v382633 t) F) = v159054 1 (v382633 t) F := by
      conv_rhs => rw [← w488450 h hl]
      rw [w774991, w774991, add_comm, w191773 s]
      have a := w639579 2 1 t l
      have b := w639579 1 2 t l
      rw [one_smul] at a b
      rw [w822307 (2 • l), ← hs, a, b]
      push_cast
      ring
    conv_rhs => rw [← this]
    rw [v159054, v159054, v159054, v159054, smul_add, w164959]
    congr 2
    rw [← w164959]
    simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    ring

private theorem v607141 (U : ℕ → w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g)) (hU : ∀ N, ∀ l ∈ w829584 _, U N l ∈ w829584 _) :
    ∃ u : AddMonoid.End (w426401 g), ∀ n ≠ 0, ∀ a a', w492574 u n a a' →
      ∀ᶠ N in hyperfilter ℕ, ∃ l ∈ w829584 _, a' = U N a + n • l := by
  let W (N) : w426401 g →+ w426401 g := QuotientAddGroup.map _ _ (U N).toAddMonoidHom (hU N)
  choose u hu using fun y : w426401 g => show ∃ z, ∀ᶠ N in hyperfilter ℕ, W N y = z by
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨m, m₀, hm⟩ := w663529.w876982 a
    obtain ⟨z, -, hz⟩ := ((hyperfilter ℕ).eventually_exists_mem_iff (P := fun z N => W N a = z)
      (w357067.w664428.w634685 (g := g) m₀).1).1 (.of_forall fun N => ⟨_, show m • W N a = 0 by
        rw [← map_nsmul, ← QuotientAddGroup.mk_nsmul, (QuotientAddGroup.eq_zero_iff _).2 hm, map_zero], rfl⟩)
    exact ⟨z, hz⟩
  refine ⟨AddMonoidHom.mk' u fun x y => ?_, fun n n₀ a a' h => (hu ((n : ℚ)⁻¹ • a : w811617 (Fin g))).mono fun N k => ?_⟩
  · obtain ⟨N, p, q, r⟩ := ((hu x).and ((hu y).and (hu (x + y)))).exists
    rw [← p, ← q, ← r, map_add]
  · refine ⟨_, QuotientAddGroup.eq_iff_sub_mem.1 (k.trans h).symm, ?_⟩
    change _ = _ + n • (_ - U N _)
    rw [map_smul, ← smul_sub, ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀), add_sub_cancel]

theorem w268156 (w976298 : w421579 Ω) (σ : RingAut ℂ) : ∃ Ω' u, w421579 Ω' ∧ w451685 σ u ∧ ∀ t, 2 • t ∈ w829584 _ →
    ∃ F', w463289 Ω' (w829584 _) (2 ^ 2) F' ∧ w891620 σ u (v412643 Ω 2 t) F' := by
  obtain ⟨Ω', F, s, sec, k⟩ := w357067.w395414 w976298 σ
  choose U keep hU using fun N : ℕ => k N.factorial N.factorial_ne_zero
  obtain ⟨u, hu⟩ := v607141 U keep
  have deep : ∀ a : w811617 (Fin g), ∀ᶠ N : ℕ in hyperfilter ℕ, N.factorial • a ∈ w829584 _ := fun a => by
    obtain ⟨m, m₀, hm⟩ := w663529.w876982 a
    refine Nat.hyperfilter_le_atTop ((eventually_ge_atTop m).mono fun N h => ?_)
    obtain ⟨c, hc⟩ := Nat.dvd_factorial (Nat.pos_of_ne_zero m₀) h
    rw [hc, mul_nsmul]
    exact nsmul_mem hm c
  have int : ∀ N {n : ℕ} {a l}, n • a ∈ w829584 _ → l ∈ w829584 _ → ∃ z : ℤ, w419095 ((2 * n) • l) (U N a) = 2 * z := by
    intro N n a l ha hl
    obtain ⟨z, -, hz, -⟩ := w663529.w901582 hl (keep N _ ha)
    refine ⟨z, ?_⟩
    rw [← hz, map_nsmul, ← one_smul ℕ (U N a), w639579, one_smul, ← one_smul ℕ l, w639579, one_smul]
    push_cast
    ring
  refine ⟨Ω', u, s, fun n n₀ a a' b b' ha hb p q => ?_, fun t ht => ?_⟩
  · obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d'⟩ := (((hu _ (by positivity) _ _ p).and
      (hu _ (by positivity) _ _ q)).and ((deep a).and (deep b))).exists
    obtain ⟨x, hx⟩ := int N hb hl
    obtain ⟨y, hy⟩ := int N ha hm
    obtain ⟨z, -, hz, -⟩ := w663529.w901582 hl hm
    have w := w639579 (2 * n) (2 * n) l m
    rw [(hU N a d).2 b d', eq_comm]
    refine w191773 (x - y + 2 * n * n * z) ?_
    rw [w822307] at hy
    simp only [w136695.w584172, map_add, LinearMap.add_apply] at hx hy hz w ⊢
    push_cast at w ⊢
    rw [w, hx, hz]
    linear_combination -hy
  obtain ⟨t', p⟩ := w499527 u (n := 2 * 2) (by decide) t
  have form := w653714 s sec (p.v652722 (by decide) ht)
  refine ⟨_, form, fun n n₀ a a' ha q => ?_⟩
  obtain ⟨N, ⟨⟨l, hl, rfl⟩, m, hm, rfl⟩, d, d', d''⟩ := (((hu _ (by decide) _ _ p).and
    (hu _ (by positivity) _ _ q)).and ((deep t).and ((deep (2 • a)).and (deep (2 • a + t))))).exists
  obtain ⟨x, hx⟩ := int N ht hl
  obtain ⟨y, hy⟩ := int N ha hm
  have shift := congrFun (form.2 _ (nsmul_mem hm (2 * n))) (v382633 (U N a))
  rw [v159054, w654694, hy, show ex (((2 ^ 2 : ℕ) : ℝ) * ((2 * y : ℚ) : ℂ)) = 1 from
    (congrArg ex (by push_cast; ring)).trans (w347996 (4 * y)), one_mul, ← w892023.w715514] at shift
  have move := w774991 (U N t) ((2 * 2) • l) F
  rw [w191773 (y := 0) x (by rw [hx, zero_add]), Rat.cast_zero, w340790, one_smul, mul_smul,
    w488450 sec (nsmul_mem hl 2), ← mul_smul] at move
  rw [shift, ← move, v412643, w164959, w164959, v159054, v159054, w654694, w654694, Complex.ofReal_one, one_mul, one_mul,
    ← w892023.w715514, ← w892023.w715514, map_mul, (hU N t d).2 _ d', (hU N _ d'').1, map_add, map_nsmul]

end w595962
