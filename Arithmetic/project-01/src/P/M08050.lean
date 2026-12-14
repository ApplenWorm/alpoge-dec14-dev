import Mathlib
set_option autoImplicit false

namespace w249175.P.v893965
open AddSubgroup

theorem w585519 {V ι : Type} [AddCommGroup V] [Module ℝ V] [Fintype ι] (B : Module.Basis ι ℝ V) (T : Set V) (h : ∀ t ∈ T, ∀ i, ∃ k : ℤ, B.repr t i = k) (l : V)
    (hl : ∀ i, ∃ k : ℤ, B.repr l i = k) (m : l ∈ Submodule.span ℝ T) : ∃ n : ℕ, n ≠ 0 ∧ n • l ∈ closure T := by
  obtain ⟨ρ, hρ⟩ := (Algebra.linearMap ℚ ℝ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℝ).injective)
  have r1 : ρ 1 = 1 := by simpa using LinearMap.congr_fun hρ 1
  let Φ : V → V := fun v => ∑ i, (ρ (B.repr v i) : ℝ) • B i
  have e : ∀ t, (∀ i, ∃ k : ℤ, B.repr t i = k) → ∀ c : ℝ, Φ (c • t) = (ρ c : ℝ) • t := fun t ht c => by
    conv_rhs => rw [← B.sum_repr t, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨k, hk⟩ := ht i
    rw [map_smul, Finsupp.smul_apply, hk, smul_eq_mul, mul_comm, ← zsmul_eq_mul, map_zsmul, smul_smul, zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast, mul_comm]
  have k : ∀ c : ℝ, ∃ n : ℕ, n ≠ 0 ∧ n • Φ (c • l) ∈ closure T := by
    clear hl
    induction m using Submodule.span_induction with
    | mem t ht =>
      refine fun c => ⟨(ρ c).den, (ρ c).den_nz, ?_⟩
      rw [e t (h t ht), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← Rat.cast_natCast, ← Rat.cast_mul, Rat.den_mul_eq_num, Rat.cast_intCast, Int.cast_smul_eq_zsmul]
      exact zsmul_mem (subset_closure ht) _
    | zero => exact fun c => ⟨1, one_ne_zero, by simp [Φ]⟩
    | add v w _ _ w573381 hw =>
      intro c
      obtain ⟨n, n0, p⟩ := w573381 c
      obtain ⟨n', n1, q⟩ := hw c
      have a : Φ (c • (v + w)) = Φ (c • v) + Φ (c • w) := by
        simp only [Φ, smul_add, map_add, Finsupp.add_apply, Rat.cast_add, add_smul, Finset.sum_add_distrib]
      refine ⟨n * n', mul_ne_zero n0 n1, ?_⟩
      rw [a, smul_add]
      exact add_mem (by rw [mul_comm, mul_smul]; exact nsmul_mem p _) (by rw [mul_smul]; exact nsmul_mem q _)
    | smul a v _ w573381 => exact fun c => by rw [smul_smul]; exact w573381 _
  have := k 1
  rwa [e l hl, r1, Rat.cast_one, one_smul] at this

theorem v609327 {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (Λ : AddSubgroup V) (d : DiscreteTopology Λ) (s : Submodule.span ℝ (Λ : Set V) = ⊤)
    (T : Set V) (h : T ⊆ Λ) (l : V) (hl : l ∈ Λ) (m : l ∈ Submodule.span ℝ T) : ∃ n : ℕ, n ≠ 0 ∧ n • l ∈ AddSubgroup.closure T := by
  have : DiscreteTopology Λ.toIntSubmodule := d
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨s⟩
  let b := Module.finBasis ℤ Λ.toIntSubmodule
  have k : ∀ t ∈ Λ, ∀ i, ∃ k : ℤ, (b.ofZLatticeBasis ℝ Λ.toIntSubmodule).repr t i = k := fun t ht i => ⟨_, b.ofZLatticeBasis_repr_apply ℝ Λ.toIntSubmodule ⟨t, ht⟩ i⟩
  exact w585519 _ T (fun t ht => k t (h ht)) l (k l hl) m

variable {V G F : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup G] {Λ : AddSubgroup V} {u : AddSubgroup (V × G)} (N : F → V →ₗ[ℂ] V) (φ : F → G →+ G)
  (U : Submodule ℂ V)

def v825352 (Λ : AddSubgroup V) : Set V := {w | ∃ f, ∃ l ∈ U, l ∈ Λ ∧ w = N f l}

theorem w395834 [Module ℝ V] [IsScalarTower ℝ ℂ V] (hU : ∀ z ∈ U, z ∈ Submodule.span ℝ (U ∩ Λ : Set V)) (z : V) (hz : z ∈ ⨆ f, U.map (N f)) : z ∈ Submodule.span ℝ (v825352 N U Λ) := by
  refine Submodule.iSup_induction _ (motive := (· ∈ Submodule.span ℝ (v825352 N U Λ))) hz ?_ (zero_mem _) fun _ _ => add_mem
  rintro f _ ⟨w, hw, rfl⟩
  exact (Submodule.span_le.2 (fun l m => Submodule.subset_span ⟨f, l, m.1, m.2, rfl⟩) : _ ≤ (Submodule.span ℝ (v825352 N U Λ)).comap ((N f).restrictScalars ℝ)) (hU w hw)

variable (w456038 : ∀ z, (z, 0) ∈ u ↔ z ∈ Λ) (hN : ∀ f z P, (z, P) ∈ u → (N f z, φ f P) ∈ u)
include w456038 hN
theorem w502884 (f : F) {l : V} (h : l ∈ Λ) : N f l ∈ Λ := (w456038 _).1 (map_zero (φ f) ▸ hN f l 0 ((w456038 l).2 h))

theorem v121055 : v825352 N U Λ ⊆ (⨆ f, U.map (N f) : Submodule ℂ V) ∩ Λ := by
  rintro _ ⟨f, l, a, b, rfl⟩
  exact ⟨Submodule.mem_iSup_of_mem f ⟨l, a, rfl⟩, w502884 N φ w456038 hN f b⟩

theorem w305471 (w069986 : ∀ a, ∃ z, (z, a) ∈ u) (S : Set G) (n : ℕ) (h : ∀ z, ∀ a ∈ S, (z, a) ∈ u → ∃ l ∈ Λ, n • z - l ∈ U) (n' : ℕ) (a : G)
    (ha : n' • a ∈ closure {b | ∃ f, ∃ c ∈ S, b = φ f c}) : ∃ z, ∃ l ∈ Λ, (z, a) ∈ u ∧ (n * n') • z - l ∈ ⨆ f, U.map (N f) := by
  obtain ⟨w, l, m, a1, a2⟩ : ∃ z, ∃ l ∈ Λ, (z, n' • a) ∈ u ∧ n • z - l ∈ ⨆ f, U.map (N f) := by
    generalize n' • a = b at ha
    induction ha using closure_induction with
    | mem b hb =>
      obtain ⟨f, c, hc, rfl⟩ := hb
      obtain ⟨z, hz⟩ := w069986 c
      obtain ⟨l, m, p⟩ := h z c hc hz
      exact ⟨_, _, w502884 N φ w456038 hN f m, hN f z c hz, Submodule.mem_iSup_of_mem f ⟨_, p, by rw [map_sub, map_nsmul]⟩⟩
    | zero => exact ⟨0, 0, zero_mem _, zero_mem u, by simp⟩
    | add b c _ _ hb hc =>
      obtain ⟨z, l, m, p, q⟩ := hb
      obtain ⟨z', l', m', p', q'⟩ := hc
      exact ⟨z + z', l + l', add_mem m m', add_mem p p', by rw [smul_add, add_sub_add_comm]; exact add_mem q q'⟩
    | neg b _ hb =>
      obtain ⟨z, l, m, p, q⟩ := hb
      exact ⟨-z, -l, neg_mem m, neg_mem p, by rw [smul_neg, ← neg_sub']; exact neg_mem q⟩
  obtain ⟨z, hz⟩ := w069986 a
  have a3 : n' • z - w ∈ Λ := (w456038 _).1 (sub_self (n' • a) ▸ sub_mem (nsmul_mem hz n') a1)
  refine ⟨z, l + n • (n' • z - w), add_mem m (nsmul_mem a3 n), hz, ?_⟩
  rwa [mul_smul, smul_sub, show n • n' • z - (l + (n • n' • z - n • w)) = n • w - l by abel]

theorem v761359 (w475049 : ∀ a, (0, a) ∈ u → a = 0) (tor : ∀ z (n : ℕ), n ≠ 0 → n • z ∈ Λ → ∃ a, (z, a) ∈ u) (C : AddSubgroup G) {p n : ℕ} (pp : p.Prime) (w153357 : ¬ p ∣ n)
    (hC : ∀ f z b (n' : ℕ), z ∈ U → (z, b) ∈ u → ¬ p ∣ n' → n' • b = 0 → φ f b ∈ C) {z : V} {P : G} (hz : (z, P) ∈ u) (hP : n • P = 0) {m : ℕ} (m0 : m ≠ 0)
    (hm : m • n • z ∈ closure (v825352 N U Λ)) : P ∈ C := by
  obtain ⟨e, m', pm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd m0 p pp.ne_one
  have q : ¬ p ∣ m' * n := pp.not_dvd_mul pm w153357
  have q0 : m' * n ≠ 0 := fun h => q (h ▸ dvd_zero p)
  have w087246 : ∀ v : V, (m' * n) • ((m' * n : ℕ) : ℂ)⁻¹ • v = v := fun v => by
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ (Nat.cast_ne_zero.2 q0)]
  have k : ∀ w ∈ closure (v825352 N U Λ), ∃ b ∈ C, (((m' * n : ℕ) : ℂ)⁻¹ • w, b) ∈ u := fun w hw => by
    induction hw using closure_induction with
    | mem w hw =>
      obtain ⟨f, l, a1, a2, rfl⟩ := hw
      obtain ⟨b, hb⟩ := tor _ _ q0 ((w087246 l).symm ▸ a2)
      have a3 := sub_mem (nsmul_mem hb (m' * n)) ((w456038 l).2 a2)
      rw [Prod.smul_mk, w087246, Prod.mk_sub_mk, sub_self, sub_zero] at a3
      exact ⟨φ f b, hC f _ b _ (U.smul_mem _ a1) hb q (w475049 _ a3), map_smul (N f) _ l ▸ hN f _ b hb⟩
    | zero => exact ⟨0, zero_mem _, by rw [smul_zero]; exact zero_mem u⟩
    | add v w _ _ w573381 hw =>
      obtain ⟨b, m, a⟩ := w573381
      obtain ⟨b', m', a'⟩ := hw
      exact ⟨b + b', add_mem m m', by rw [smul_add]; exact add_mem a a'⟩
    | neg v _ w573381 =>
      obtain ⟨b, m, a⟩ := w573381
      exact ⟨-b, neg_mem m, by rw [smul_neg]; exact neg_mem a⟩
  obtain ⟨b, hb, a1⟩ := k _ hm
  rw [smul_smul, mul_assoc, mul_smul, smul_comm, smul_comm _ (m' * n), w087246] at a1
  have a2 := sub_mem (nsmul_mem hz (p ^ e)) a1
  rw [Prod.smul_mk, Prod.mk_sub_mk, sub_self] at a2
  obtain ⟨x, y, h⟩ := (((Nat.Prime.coprime_iff_not_dvd pp).2 w153357).pow_left e).isCoprime
  rw [← one_zsmul P, ← h, add_zsmul, mul_zsmul, mul_zsmul, natCast_zsmul, natCast_zsmul, hP, zsmul_zero, add_zero, sub_eq_zero.1 (w475049 _ a2)]
  exact zsmul_mem hb x

end w249175.P.v893965
