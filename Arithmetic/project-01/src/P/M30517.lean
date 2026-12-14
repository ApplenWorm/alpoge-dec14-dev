import P.M86570
import P.M60607

namespace w595962.v240081.w436331

open w242173.K w123946 Matrix w544855

variable {g k q r : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : w544855 g k Γ} {σ : Γ} {F F' : V (Fin g) → ℂ}

theorem w129767 (Ω : Matrix (Fin g) (Fin g) ℂ) (x y : V (Fin g)) : w443008 Ω (x - y) = w443008 Ω x - w443008 Ω y := by
  have c (u v : Fin g → ℝ) : w040329 (u - v) = w040329 u - w040329 v := funext fun i => by simp [w040329]
  simp only [w443008, Prod.fst_sub, Prod.snd_sub, c, mulVec_sub]
  abel

theorem w501648 (h : w463289 X.Ω X.lattice q F) {l : w811617 (Fin g)} (hl : l ∈ X.lattice)
    (x : V (Fin g)) : F (x + v382633 l) = (ex ((q : ℝ) * sym (v382633 l) x))⁻¹ * F x := by
  rw [← congrFun (h.2 l hl) x, v159054, inv_mul_cancel_left₀ (w561525.w714227 _)]

theorem w363267 (r₀ : r ≠ 0) (hr : Even r) (h : w463289 X.Ω X.lattice (r ^ 2) F)
    (h' : w463289 X.Ω X.lattice (r ^ 2) F') (c : w276763 (σ⁻¹).1 (X.action σ⁻¹) F F') :
    w276763 σ.1 (X.action σ) F' F := by
  obtain ⟨F'', h'', c'⟩ := w863404 σ r₀ hr h'
  have t := w293435 h' h'' c c'
  rw [mul_inv_cancel] at t
  rwa [w731617 h'' h t (w389976 h)] at c'

theorem w767608 (r₀ : r ≠ 0) (hr : Even r) (h : w463289 X.Ω X.lattice (r ^ 2) F') :
    ∃ F, w463289 X.Ω X.lattice (r ^ 2) F ∧ w276763 σ.1 (X.action σ) F F' := by
  obtain ⟨F, hF, c⟩ := w863404 σ⁻¹ r₀ hr h
  exact ⟨F, hF, w363267 r₀ hr h hF c⟩

theorem w261952 {a a' p p' : V (Fin g)} (h : X.w581457 σ a a') (hp : p ∈ X.v610481)
    (hp' : p' ∈ X.v610481) : X.w581457 σ (a + p) (a' + p') := by
  obtain ⟨l, hl, rfl⟩ := w595962.w544855.w030019.1 hp
  obtain ⟨l', hl', rfl⟩ := w595962.w544855.w030019.1 hp'
  intro r r₀ hr
  obtain ⟨κ, w568087, hκ⟩ := h r r₀ hr
  refine ⟨σ.1 (ex (((r ^ 2 : ℕ) : ℝ) * sym (v382633 l) a))⁻¹ * κ * ex (((r ^ 2 : ℕ) : ℝ) * sym (v382633 l') a'),
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero (w561525.w714227 _))) w568087) (w561525.w714227 _),
    fun F F' hF hF' c => ?_⟩
  rw [w501648 hF hl, w501648 hF' hl', map_mul, hκ F F' hF hF' c, map_inv₀,
    mul_assoc _ (ex _) _, mul_inv_cancel_left₀ (w561525.w714227 _), mul_assoc]

theorem w893099 (hE : w397907) {b a' b' : V (Fin g)} (h : X.w581457 σ b a') (h' : X.w581457 σ b b') :
    b' - a' ∈ X.v610481 := by
  obtain ⟨m, ψ, f, Λ, span, emb, w576304, hψ⟩ := hE _ _ _ X
  obtain ⟨κ, w568087, hκ⟩ := h 16 (by norm_num) (by decide)
  obtain ⟨μ, μ₀, hμ⟩ := h' 16 (by norm_num) (by decide)
  have form (i : Fin m) : w463289 X.Ω X.lattice (16 ^ 2) (ψ i) := by
    have : ψ i ∈ w168773 X.Ω X.lattice (16 ^ 2) := span ▸ Submodule.subset_span ⟨i, rfl⟩
    exact this
  have prop : (ψ · a') = (μ / κ) • (ψ · b') := funext fun i => by
    obtain ⟨F, hF, c⟩ := w767608 (r := 16) (σ := σ) (by norm_num) (by decide) (form i)
    have e := (hκ F (ψ i) hF (form i) c).symm.trans (hμ F (ψ i) hF (form i) c)
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination e
  obtain ⟨ν, w366876, hν⟩ := hψ a'
  obtain ⟨ν', w889187, hν'⟩ := hψ b'
  have fib : w443008 X.Ω a' - w443008 X.Ω b' ∈ Λ := (emb.fibre _ _).1 ⟨ν⁻¹ * (μ / κ) * ν', by
    rw [mul_smul, mul_smul, ← hν', ← prop, hν, inv_smul_smul₀ w366876]⟩
  rw [← w129767, w576304] at fib
  simpa using neg_mem fib

theorem w188078 {a a' : w811617 (Fin g)} (q : ℕ) (ha : X.action σ a = a') : ∃ c : ℂ, c ≠ 0 ∧ ∀ F F',
    w463289 X.Ω X.lattice q F' → w276763 σ.1 (X.action σ) F F' → σ.1 (F (v382633 a)) = c * F' (v382633 a') := by
  obtain ⟨n, n₀, hn⟩ := X.w385762 a
  have m₁ : 2 * n ≠ 0 := mul_ne_zero two_ne_zero n₀
  obtain ⟨a'', h⟩ := w292467 (X := X) σ m₁ a
  have h₁ := w492574.v873494 m₁ (one_dvd _) h
  rw [w492574, Nat.cast_one, inv_one, one_smul, one_smul, ha] at h₁
  obtain ⟨l, hl, rfl⟩ : ∃ l ∈ X.lattice, a'' = a' + l := ⟨_, QuotientAddGroup.eq.1 h₁, (add_neg_cancel_left _ _).symm⟩
  refine ⟨(ex ((q : ℝ) * sym (v382633 l) (v382633 a')))⁻¹, inv_ne_zero (w561525.w714227 _), fun F F' h' c => ?_⟩
  rw [w134051 h' c n₀ hn h, w519803, w501648 h' hl]

end w595962.v240081.w436331

namespace w595962.v240081

open w242173.K w544855 w436331

theorem w951998 : w397907 → w436331 := by
  intro hE g k Γ X σ
  refine ⟨fun a a' b b' h hb => ⟨fun h' => ?_, fun hp => ?_⟩, fun a a' e r r₀ hr => ?_, fun a a' h r r₀ hr => ?_⟩
  · have s := w261952 h hb (zero_mem _)
    rw [add_sub_cancel, add_zero] at s
    exact w893099 hE s h'
  · have s := w261952 h hb hp
    rwa [add_sub_cancel, add_sub_cancel] at s
  · obtain ⟨c, c₀, hc⟩ := w188078 (r ^ 2) e
    exact ⟨c, c₀, fun F F' _ h' w391106 => hc F F' h' w391106⟩
  · obtain ⟨κ, w568087, hκ⟩ := h r r₀ hr
    refine ⟨(σ⁻¹).1 κ⁻¹, (map_ne_zero _).2 (inv_ne_zero w568087), fun F F' hF hF' c => ?_⟩
    have e := hκ F' F hF' hF (w363267 r₀ hr hF hF' c)
    have e' : F a' = κ⁻¹ * σ.1 (F' a) := by rw [e, inv_mul_cancel_left₀ w568087]
    rw [e', map_mul]
    congr 1
    show σ.1.symm (σ.1 (F' a)) = F' a
    exact σ.1.symm_apply_apply _

end w595962.v240081
