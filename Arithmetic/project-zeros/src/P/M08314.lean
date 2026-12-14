module
public import P.M67439
public import P.M59972

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field.w083008
open w357961 w357961.w080701

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : w865716 b c)

theorem w454864 {q q' : ℕ} (s : ℕ) (hq : q' = s * q) {y y' : 𝓞 L}
    (h : w909024 b q y = w909024 b q y') : w909024 b q' ((s : 𝓞 L) * y) = w909024 b q' ((s : 𝓞 L) * y') := by
  subst hq
  funext j
  have hj := congrFun h j
  simp only [w909024] at hj ⊢
  rw [← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul, map_nsmul, Finsupp.smul_apply, Finsupp.smul_apply,
    nsmul_eq_mul, nsmul_eq_mul]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hj ⊢
  push_cast
  rw [← mul_sub]
  exact mul_dvd_mul_left _ hj

theorem w479823 {p q : ℕ} [NeZero p] (h : p = q) (x : w778835 D p) :
    w136914 b (w909024 b q (w136914 b x)) = w136914 b x := by
  subst h
  rw [w147857]

theorem w847348 (ω : w131897) (m : ℕ) :
    G.w705506 m ω = w136914 b (w909024 b (G.M (G.n - m)) (G.w705506 m ω)) := by
  cases m with
  | zero => exact (w479823 (by simp [w865716.M]) (G.Z ω)).symm
  | succ m =>
    simp only [w865716.w705506]
    rw [w147857]

theorem w865267 (ω : w131897) {m : ℕ} (hm : m ≤ G.n) :
    w909024 b (G.M (G.n - m)) (G.w705506 m ω) =
      w909024 b (G.M (G.n - m)) (∑ k ∈ Finset.Ico (G.n - m) G.n,
        (G.s : 𝓞 L) ^ (k - (G.n - m)) * w136914 b (G.X k ω) + (G.s : 𝓞 L) ^ m * w136914 b (G.Z ω)) := by
  induction m with
  | zero => simp [w865716.w705506]
  | succ m ih =>
    have ih := ih (by omega)
    have hM : G.M (G.n - (m + 1)) = G.s * G.M (G.n - m) := by
      simp only [w865716.M, w865716.s]
      rw [show G.n - (G.n - (m + 1)) = G.n - (G.n - m) + 1 by omega, mul_add, mul_one, pow_add]
      ring
    have hlt : G.n - (m + 1) < G.n := by omega
    have hk : G.n - (m + 1) + 1 = G.n - m := by omega
    simp only [w865716.w705506]
    rw [w147857, w575385, w454864 G.s hM ih, ← w575385,
      Finset.sum_eq_sum_Ico_succ_bot hlt, hk]
    congr 1
    rw [Nat.sub_self, pow_zero, one_mul, mul_add, Finset.mul_sum, pow_succ' (G.s : 𝓞 L) m,
      mul_assoc (G.s : 𝓞 L), add_assoc (w136914 b (G.X (G.n - (m + 1)) ω))]
    congr 2
    refine Finset.sum_congr rfl fun k hk' => ?_
    rw [Finset.mem_Ico] at hk'
    rw [← mul_assoc (G.s : 𝓞 L), ← pow_succ' (G.s : 𝓞 L), show k - (G.n - (m + 1)) = k - (G.n - m) + 1 by omega]

theorem w400691 (ω : w131897) :
    G.w641148 0 ω = w136914 b (w909024 b (G.M 0) (lam G ω + (G.S : 𝓞 L) * w136914 b (G.Z ω))) := by
  have hM : ∀ {k₁ k₂ : ℕ}, k₁ = k₂ → ∀ t : 𝓞 L,
      w136914 b (w909024 b (G.M k₁) t) = w136914 b (w909024 b (G.M k₂) t) := by
    rintro k₁ k₂ rfl t
    rfl
  have hS : ((G.S : ℕ) : 𝓞 L) = (G.s : 𝓞 L) ^ G.n := by
    simp only [w865716.S, w865716.s]
    push_cast
    ring
  have hsum : ∑ k ∈ Finset.Ico (G.n - G.n) G.n, (G.s : 𝓞 L) ^ (k - (G.n - G.n)) * w136914 b (G.X k ω) +
      (G.s : 𝓞 L) ^ G.n * w136914 b (G.Z ω) = lam G ω + (G.S : 𝓞 L) * w136914 b (G.Z ω) := by
    simp only [Nat.sub_self, Nat.sub_zero, lam, ← Finset.range_eq_Ico, hS]
  show G.w705506 (G.n - 0) ω = _
  rw [Nat.sub_zero, w847348 G ω G.n, w865267 G ω le_rfl, hsum]
  exact hM (Nat.sub_self _) _

end w883580.Field.w083008
