import P.M84505
import P.M93686

noncomputable section
namespace w439130.v240138.w692647
open w563048.V Module IntermediateField Polynomial WithZero

namespace w868606
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsAlgClosed K] [w523590 K L]

theorem w506126 (x : v921748 K L) (l : L →ₗ[K] K) (h : ∀ y, x.1 y ≤ 1 → l y = 0)
    (h' : ∀ n : ℕ, ∃ z, x.1 z = exp (n + 1 : ℤ) ∧ l z = 0) (y : L) : l y = 0 := by
  have key : ∀ (n : ℕ) y, x.1 y ≤ exp (n : ℤ) → l y = 0 := fun n => by
    induction n with
    | zero => exact h
    | succ n ih =>
      intro y hy
      obtain ⟨z, hz, e⟩ := h' n
      have p : 0 < x.1 z := hz ▸ exp_pos
      have z0 : z ≠ 0 := fun c => by simp [c] at p
      have := x.w350113 (f := y / z) (by rwa [map_div₀, div_le_one₀ p, hz])
      rw [div_sub' z0, map_div₀, div_lt_one₀ p, hz, mul_comm, ← Algebra.smul_def] at this
      have := ih _ (by simpa using w000077 this)
      rwa [map_sub, map_smul, e, smul_zero, sub_zero] at this
  rcases eq_or_ne y 0 with rfl | w253539
  · exact map_zero l
  · exact key (-x.v121985 y).toNat y (by rw [x.w719894 w253539, exp_le_exp]; exact Int.self_le_toNat _)

variable [CharZero K]

theorem w741223 {δ : Derivation K L L} (hδ : δ ≠ 0) (P : v921748 K L) {s : L} (s0 : s ≠ 0) (hs : P.1 s < 1) :
    P.1 (δ s) * P.1 P.u = P.1 s * P.1 (δ P.u) := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, P.v121985 s = n + 1 := ⟨(P.v121985 s - 1).toNat, by have := (P.v456744 s0).2 hs; omega⟩
  have e : P.1 s = P.1 P.u ^ (n + 1) := by
    rw [P.w719894 s0, hn, P.w622521.1, ← exp_nsmul]; congr 1; simp
  have := w910393 hδ P (w := s / P.u ^ (n + 1)) (n := n) (by
    rw [map_div₀, map_pow, ← e, div_self ((_root_.map_ne_zero _).2 s0)])
  rw [div_mul_cancel₀ _ (pow_ne_zero _ (w802482 P))] at this
  rw [this, e, pow_succ, mul_right_comm]

theorem v711957 {s u : L} (hs : Transcendental K s) (x : v921748 K L) (hx : ∀ R : v921748 K L, R.1 s < 1 ↔ R = x)
    (hu : x.v121985 u = 1) (δ : Derivation K L L) (hδ : δ s⁻¹ = 1) (c : L →ₗ[K] K) (c0 : ∀ y, x.1 y ≤ 1 → c y = 0)
    (c1 : ∀ n : ℕ, c (u⁻¹ ^ (n + 2)) = 0) (ψ : L) (hψ : ∀ P ≠ x, P.1 ψ ≤ P.1 (δ P.u)) : c (ψ / δ u) = 0 := by
  have δ0 : δ ≠ 0 := fun e => by simp [e] at hδ
  have s0 := w856254 hs
  have ht : Transcendental K s⁻¹ := fun e => hs (by simpa using e.inv)
  obtain ⟨u0, u1⟩ := w495545 x hu
  obtain ⟨d0, d1⟩ := w985506 δ0 x hu
  have pd : 0 < x.1 (δ u) := (x.1.pos_iff).2 d0
  have pu : ∀ n : ℕ, x.1 (u⁻¹ ^ n) = exp (n : ℤ) := fun n => by
    rw [map_pow, map_inv₀, u1, x.w622521.1, ← exp_neg, ← exp_nsmul]; congr 1; simp
  have du : ∀ n : ℕ, δ (u⁻¹ ^ (n + 1)) = (-(n + 1 : K)) • (u⁻¹ ^ (n + 2) * δ u) := fun n => by
    rw [δ.leibniz_pow, δ.leibniz_inv, Algebra.smul_def (-(n + 1 : K))]
    simp only [smul_eq_mul, nsmul_eq_mul, map_neg, map_add, map_natCast, map_one, Nat.add_sub_cancel]
    push_cast; ring
  let ρ : L →ₗ[K] K := c ∘ₗ LinearMap.mulRight K (δ u)⁻¹
  have hρ : ∀ y, ρ y = c (y / δ u) := fun y => congrArg c (div_eq_mul_inv _ _).symm
  have ex : ∀ y, ρ (δ y) = 0 := w506126 x (ρ ∘ₗ δ.toLinearMap) (fun y hy => (hρ (δ y)).trans (c0 _ (by
      rw [map_div₀, div_le_one₀ pd, d1]; exact w910817 δ x hy))) fun n => ⟨_, pu (n + 1), by
    change ρ (δ _) = 0
    rw [du, map_smul, hρ, mul_div_cancel_right₀ _ d0, c1, smul_zero]⟩
  obtain ⟨T, N, w314287, T1, w074002, w561525, w276988⟩ := w686094 ht δ hδ
  have tm := mem_adjoin_simple_self K s⁻¹
  have w942729 : s ∈ K⟮s⁻¹⟯ := by simpa using inv_mem tm
  have v0 : x.1 s ≠ 0 := (_root_.map_ne_zero _).2 s0
  have w398810 : x.1 (δ u) = x.1 s * exp (-1) := by
    have := w741223 δ0 x s0 ((hx x).2 rfl)
    rw [show δ s = -s ^ 2 by rw [← inv_inv s, δ.leibniz_inv, hδ]; simp, Valuation.map_neg, map_pow, sq, mul_assoc,
      ← d1, x.w622521.1] at this
    exact (mul_left_cancel₀ v0 this).symm
  have key : ∀ y, ρ (T (y * δ u)) - N • c y = 0 := by
    refine w506126 x (ρ ∘ₗ T ∘ₗ LinearMap.mulRight K (δ u) - N • c) (fun y hy => ?_) fun n => ?_
    · change ρ (T (y * δ u)) - N • c y = 0
      have := w276988 s w942729 s0 _ tm (y * δ u) (fun Q hQ => by
        rw [(hx Q).1 hQ, map_mul, map_mul, w398810, map_inv₀, mul_left_comm, inv_mul_cancel_left₀ v0, ← x.w622521.1,
          mul_comm]
        exact mul_lt_one_of_lt_of_le (w866409 x) hy) x ((hx x).2 rfl)
      have := w000077 (n := 0) this
      rw [map_mul, map_inv₀, inv_mul_le_iff₀ (zero_lt_iff.2 v0), zero_sub, ← w398810] at this
      rw [c0 y hy, hρ, c0 _ (by rwa [map_div₀, div_le_one₀ pd]), smul_zero, sub_zero]
    · rcases n with _ | n
      · refine ⟨s / δ u, by rw [map_div₀, w398810, div_mul_cancel_left₀ v0, ← exp_neg]; rfl, ?_⟩
        change ρ (T (_ * δ u)) - N • c _ = 0
        rw [div_mul_cancel₀ _ d0, w074002 s w942729, map_smul, hρ, sub_self]
      · refine ⟨_, pu (n + 2), ?_⟩
        change ρ (T (_ * δ u)) - N • c _ = 0
        have := ex (T (u⁻¹ ^ (n + 1)))
        rw [← w561525, du, map_smul, map_smul, smul_eq_zero_iff_right (neg_ne_zero.2 (Nat.cast_add_one_ne_zero n))] at this
        rw [this, c1, smul_zero, sub_zero]
  obtain ⟨p, hp⟩ := w913582 ht (T1 ψ) fun a => by
    have m : s⁻¹ - algebraMap K L a ∈ K⟮s⁻¹⟯ := sub_mem tm (IntermediateField.algebraMap_mem _ a)
    have a0 : s⁻¹ - algebraMap K L a ≠ 0 := sub_ne_zero.2 fun e => w148549.1 ht ⟨a, e.symm⟩
    refine w276988 _ m a0 _ m ψ fun Q hQ => ?_
    have ne : Q ≠ x := fun e => by
      have t1 : Q.1 s⁻¹ ≤ 1 := by simpa using Q.1.map_add_le hQ.le (w445693 Q a)
      exact ((Q.1.one_lt_val_iff (inv_ne_zero s0)).2 (by rw [inv_inv]; exact (hx Q).2 e)).not_ge t1
    have := w741223 δ0 Q a0 hQ
    rw [map_sub, hδ, δ.map_algebraMap, sub_zero, map_one, one_mul] at this
    rw [map_mul]
    exact (mul_le_mul_right (hψ Q ne) _).trans_lt (this ▸ w866409 Q)
  have w857491 : ∀ n : ℕ, ρ (s⁻¹ ^ n) = 0 := fun n => by
    have := ex (s⁻¹ ^ (n + 1))
    rwa [δ.leibniz_pow, hδ, Nat.add_sub_cancel, smul_eq_mul, mul_one, map_nsmul,
      smul_eq_zero_iff_right n.succ_ne_zero] at this
  have := key (ψ / δ u)
  rw [div_mul_cancel₀ _ d0, hp, aeval_eq_sum_range, map_sum, Finset.sum_eq_zero fun i _ => by
    rw [map_smul, w857491, smul_zero], zero_sub, neg_eq_zero] at this
  exact (smul_eq_zero_iff_right w314287).1 this

end w868606

theorem w473247 (h : w977152) : w692647.w507421 := by
  intro K L _ _ _ _ _ _ x u J w513829 d C d0 hC φ hφ
  obtain ⟨e1, e2⟩ := h.w594559 K L x u
  obtain ⟨s, hs, hx⟩ := w754026 x
  have t0 : d s⁻¹ ≠ 0 := w823926 d0 fun e => hs (by simpa using e.inv)
  have := w868606.v711957 hs x (fun R => (R.v456744 (w856254 hs)).symm.trans (hx R)) (e1.2 ⟨J, w513829⟩) ((d s⁻¹)⁻¹ • d)
    (inv_mul_cancel₀ t0) ⟨⟨fun y => (J y).coeff (-1), fun y z => by rw [map_add, HahnSeries.coeff_add]⟩, fun a y => by
      simp only [Algebra.smul_def a y, map_mul, J.commutes, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
        HahnSeries.coeff_smul, RingHom.id_apply]⟩
    (fun y hy => ((e2 J w513829 y).1 0).1 hy (-1) (by omega)) (fun n => by
      have := (e2 J w513829 1).2.2 (-(n + 2 : ℕ)) (n + 1)
      rw [one_mul, map_one, HahnSeries.coeff_one, ite_eq_right (by omega), zpow_neg, zpow_natCast, ← inv_pow,
        show (n : ℤ) + 1 + -((n + 2 : ℕ) : ℤ) = -1 by omega] at this
      exact this) ((d s⁻¹)⁻¹ * φ) fun P hP => by
      change _ ≤ P.1 ((d s⁻¹)⁻¹ * d P.u)
      rw [map_mul, map_mul, P.w719894 (w985506 d0 P P.w622521.2.1).1, ← hC P]
      exact mul_le_mul_right (hφ P hP) _
  rwa [show ((d s⁻¹)⁻¹ • d) u = (d s⁻¹)⁻¹ * d u from rfl, mul_div_mul_left _ _ (inv_ne_zero t0)] at this

end w439130.v240138.w692647
