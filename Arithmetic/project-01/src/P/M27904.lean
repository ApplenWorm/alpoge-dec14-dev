import P.M39338
import P.M04784
import P.M37019

namespace w892023.J

open Matrix w217432 w239205 w239205.T w123946 w242173.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : w870640}
  {e : w340002 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}
variable {Ω' : Matrix (Fin g) (Fin g) ℂ} {F : V (Fin g) → ℂ}

theorem w835989 {a : V (Fin g)} (h : IsRat a) : ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ w433119 g :=
  let ⟨m, l, a, b⟩ := h
  ⟨m, a, w521204.w803498.2 ⟨l, by rw [← b, Nat.cast_smul_eq_nsmul]⟩⟩

theorem w308526 (s : w421579 Ω) (σ : RingAut ℂ) : ∃ (Ω' : _) (F : V (Fin g) → ℂ), w421579 Ω' ∧
    w750543 Ω' 1 F ∧ (∀ l ∈ w433119 g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x) ∧
    (∃ x, IsRat x ∧ F x ≠ 0) ∧ ∀ n, n ≠ 0 → ∃ U, w041006 Ω σ F n U := by
  obtain ⟨Ω', F, Γ, s', h, p, z, k⟩ := w383184 s σ
  obtain ⟨a, a1, a2⟩ := w602049.exists_mem_open (isOpen_ne_fun s.w499379.v887515
    (continuous_const (y := 0))) (Function.ne_iff.1 s.w202960)
  obtain ⟨m, m0, hm⟩ := w835989 a1
  have w097175 : ∀ {n : ℕ} (k : ℕ) {a}, n • a ∈ w433119 g → (k * n) • a ∈ w433119 g := fun k a e => by
    rw [mul_smul]
    exact nsmul_mem e k
  obtain ⟨U₀, d₀, ⟨u1, -, w780697⟩, w991243⟩ := k (m * (4 * m)) (by positivity)
  have e0 := (w780697 a (by rw [mul_comm]; exact w097175 _ hm)).1
  have ne : (d₀ • F) (U₀ a) ≠ 0 := e0 ▸ (map_ne_zero σ).2 a2
  refine ⟨Ω', d₀ • F, s', h.smul _, fun l hl x => by simp only [Pi.smul_apply, p l hl, smul_eq_mul]; ring,
    ⟨_, (w521204.w803498.1 (u1 _ hm)).elim fun l e => ⟨m, l, m0, by
      rw [e, map_nsmul, Nat.cast_smul_eq_nsmul]⟩, ne⟩, fun n n0 => ?_⟩
  obtain ⟨U, d, ⟨v1, v2, v3⟩, w490815⟩ := k (n * (m * (4 * m))) (by positivity)
  obtain ⟨c, rfl⟩ : ∃ c, a = (4 * m) • c := ⟨_, (w924467 (by omega) a).symm⟩
  rw [← mul_smul] at hm
  have l1 := z (U c - U₀ c) (by simpa using sub_mem (w490815 c (w097175 n hm)) (w991243 c hm))
  have e1 := (v3 ((4 * m) • c) (w097175 n (by
    rw [smul_comm]; exact nsmul_mem hm _))).1
  obtain ⟨i, hi⟩ := w593671 (u1 _ hm) l1
  rw [show U ((4 * m) • c) = U₀ ((4 * m) • c) + 4 • m • (U c - U₀ c) by
    rw [map_nsmul, map_nsmul, ← mul_smul, smul_sub, add_sub_cancel], e0, Pi.smul_apply,
    Pi.smul_apply, p _ (nsmul_mem l1 m), w561525.w001669 (t := 0) (2 * i) (by
      rw [mul_smul, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, w561525.w370283] at hi
      rw [← Nat.cast_smul_eq_nsmul ℝ m, w561525.w542873, hi]
      push_cast
      ring), w561525.w287139, one_mul] at e1
  obtain rfl : d₀ = d := mul_right_cancel₀ (right_ne_zero_of_mul ne) e1
  have w524794 : ∀ {a}, n • a ∈ w433119 g → (n * (m * (4 * m))) • a ∈ w433119 g := fun e => by
    rw [mul_comm]
    exact w097175 _ e
  refine ⟨U, v1, fun x hx => ?_, fun a ha => ⟨(v3 a (w524794 ha)).1, fun b hb =>
    (v3 a (w524794 ha)).2 b (w524794 hb)⟩⟩
  obtain ⟨l, w747348, y, w583709, e⟩ := v2 x hx
  exact ⟨l, w747348, _, nsmul_mem w583709 (m * (4 * m)), by rw [e, smul_smul, mul_assoc 4 n]⟩

theorem w351942 (s : w421579 Ω) (p : ∀ l ∈ w433119 g, ∀ x, F (x + 4 • l) = ex (4 * sym x l) * F x)
    {n : ℕ} (hn : n ≠ 0) {U} (h : w041006 Ω σ F n U) {b} (hb : b ∈ w433119 g) :
    ∃ ε : ℂ, ε ^ 2 = 1 ∧ ∀ x, n • x ∈ w433119 g → v159054 1 b F x = ε * F x := by
  obtain ⟨u1, w780697, w991243⟩ := h
  obtain ⟨l, a1, l₂, a2, rfl⟩ := w780697 b hb
  obtain ⟨k, rfl⟩ := w521204.w803498.1 a1
  refine ⟨(-1) ^ (k.1 ⬝ᵥ k.2), by rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm, _root_.zpow_mul]; simp,
    fun x hx => ?_⟩
  obtain ⟨a, a3, l₁, w560602, e⟩ := w780697 _ hx
  obtain ⟨a, rfl⟩ : ∃ c, a = n • c := ⟨_, (w924467 hn a).symm⟩
  obtain rfl : x = U a + 4 • l₁ := nsmul_right_injective hn (by
    simp only [e, smul_add, map_nsmul, smul_smul, mul_comm])
  have c1 := congrArg σ (congrFun (s.w518426 k) a)
  rw [v159054, Pi.smul_apply, smul_eq_mul, map_mul, map_mul, Complex.ofReal_one, one_mul, (w991243 a a3).1,
    (w991243 _ (nsmul_mem a1 n)).2 a a3, (w991243 _ (by
      rw [smul_add]; exact add_mem a3 (nsmul_mem a1 n))).1, map_add, map_zpow₀, map_neg,
    map_one] at c1
  have m := u1 _ a1
  have w066881 := nsmul_mem a2 n
  rw [mul_smul]
  generalize U (w502884 k) = β, U a = y, n • l₂ = l₃ at c1 m w066881 ⊢
  obtain ⟨i, hi⟩ := w593671 m w560602
  obtain ⟨j, hj⟩ := w593671 m w066881
  obtain ⟨o, ho⟩ := w593671 w066881 w560602
  rw [v159054, add_add_add_comm, ← smul_add, p _ (add_mem w560602 w066881), p _ w560602, mul_left_comm ((-1) ^ _), ← c1,
    ← mul_assoc, ← mul_assoc, ← w561525.w958366, ← w561525.w958366]
  congr 1
  refine w561525.w001669 (4 * i + 2 * j + 8 * o) ?_
  simp only [← Nat.cast_smul_eq_nsmul ℝ, w561525.w728276, w561525.w668331, w561525.w370283,
    w561525.w542873, hi, hj, ho, w561525.w129431 (a := l₃) (b := y)]
  push_cast
  ring

theorem w354863 (h : w421579 Ω) (σ : RingAut ℂ) : ∃ Ω' F, w421579 Ω' ∧ w380327 Ω' (w829584 _) F ∧ ∀ N : ℕ, N ≠ 0 →
    ∃ U : w811617 (Fin g) →ₗ[ℚ] w811617 (Fin g), (∀ l ∈ w829584 _, U l ∈ w829584 _) ∧ ∀ a, N • a ∈ w829584 _ →
      σ (w385834 Ω (v382633 a)) = F (v382633 (U a)) ∧
        ∀ b, N • b ∈ w829584 _ → σ (ex (w419095 a b : ℚ)) = ex (w419095 (U a) (U b) : ℚ) := by
  obtain ⟨Ω', F, s, h1, p, ⟨x, x1, w838305⟩, k⟩ := w308526 h σ
  refine ⟨Ω', F, s, ⟨h1, fun b hb => ?_⟩, fun N hN => ?_⟩
  · obtain ⟨m, m0, hm⟩ := w835989 x1
    refine ⟨v159054 1 (v382633 b) F x / F x, ?_, ?_⟩
    · obtain ⟨U, hU⟩ := k m m0
      obtain ⟨ε, e1, e2⟩ := w351942 h p m0 hU (w959501.2 hb)
      rwa [e2 x hm, mul_div_cancel_right₀ _ w838305]
    · refine Continuous.ext_on w602049 (h1.v159054 s _).v887515 (h1.smul _).v887515
        fun y hy => ?_
      obtain ⟨n, n0, hn⟩ := w835989 hy
      obtain ⟨U, hU⟩ := k (m * n) (by positivity)
      obtain ⟨ε, -, e2⟩ := w351942 h p (by positivity) hU (w959501.2 hb)
      rw [e2 x (by rw [mul_comm, mul_smul]; exact nsmul_mem hm _), mul_div_cancel_right₀ _ w838305]
      exact e2 y (by rw [mul_smul]; exact nsmul_mem hn _)
  · obtain ⟨U, u1, -, w780697⟩ := k N hN
    obtain ⟨U', v1, v2⟩ := w681900 u1
    have e : ∀ a b : w811617 (Fin g), ((w419095 a b : ℚ) : ℂ) = (sym (v382633 a) (v382633 b) : ℝ) := fun a b => by
      simp [sym, w419095, v382633, dotProduct]
    exact ⟨U', v2, fun a ha => ⟨v1 a ▸ (w780697 _ (w871522.2 ha)).1, fun b hb => by
      rw [e, e, v1, v1, (w780697 _ (w871522.2 ha)).2 _ (w871522.2 hb)]⟩⟩

theorem w292961 {c E θ} {Φ : v419327 M →* AddMonoid.End (w811617 (Fin g) ⧸ w829584 (Fin g))} (h : w558391 e Ω c E θ)
    (hc : c ≠ 0) (k : w859874 E θ Φ)
    (u : ∃ m, ∀ g : v419327 M, w788031 m g.1 → ∀ (j : ℕ) y, 2 ^ j • y = 0 → Φ g y = y) :
    w294945 E θ Φ := by
  refine ⟨fun r hr => w702885.v074346 e.injective (RingHom.id _) hc (by
    simpa only [h.ex, ← h.w456816] using w603196 h.sg (r := r) (by omega)), k.law, k.cont, u,
    fun e' => ?_⟩
  have : Countable w340002 := Cardinal.mk_le_aleph0_iff.1 (by
    have : Algebra.IsAlgebraic ℚ w340002 := AlgebraicClosure.isAlgebraic ℚ
    exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ w340002).trans (by simp))
  obtain ⟨σ, hσ⟩ := w240783 e e'
  obtain ⟨Ω', F, s, ⟨f1, f2⟩, w207706⟩ := w354863 h.sg σ
  refine ⟨Ω', (σ c)⁻¹ • F, s, ⟨f1.smul _, fun b hb => (f2 b hb).imp fun ε q => ⟨q.1, funext fun a => by
    have := congrFun q.2 a
    simp only [v159054, Pi.smul_apply, smul_eq_mul] at this ⊢
    linear_combination (σ c)⁻¹ * this⟩⟩, fun N hN => (w207706 N hN).imp fun U q => ⟨q.1, fun a ha =>
      ⟨?_, fun b hb => by rw [← hσ, h.ex, (q.2 a ha).2 b hb]⟩⟩⟩
  rw [Pi.smul_apply, ← (q.2 a ha).1, h.w456816, map_mul, hσ, smul_eq_mul,
    inv_mul_cancel_left₀ ((map_ne_zero σ).2 hc)]

end w892023.J
