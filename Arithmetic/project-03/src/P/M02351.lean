import P.M41282
import P.M27526
import P.M62341

namespace w595962

open w242173.K Matrix w439130.w611278 MvPolynomial

variable {g M n k : ℕ} {Ω Ω' : Matrix (Fin g) (Fin g) ℂ}

private noncomputable def w930249 (Ω : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (a : V (Fin g)) : ℂ :=
  ∑' l, ex (w356441 a l ⬝ᵥ Ω *ᵥ w356441 a l + 2 * (w356441 a l ⬝ᵥ (z + w040329 a.2)))

private theorem w532923 (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    w264123 M Ω z l = w930249 Ω z (v422919 M l) := by
  rw [w264123, w393588, w930249, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  generalize v422919 M l = a
  have e : 2 * (w356441 a v ⬝ᵥ w040329 a.2) = w040329 a.1 ⬝ᵥ w040329 a.2 + (fun i => 2 * (v i : ℂ) + a.1 i) ⬝ᵥ w040329 a.2 := by
    simp only [dotProduct, w356441, w040329, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [w485562, ite_true, one_mul, term, ← w340837, dotProduct_add]
  congr 1
  linear_combination -e

private theorem w105801 (z : Fin g → ℂ) (a : V (Fin g)) (m : (Fin g → ℤ) × (Fin g → ℤ)) :
    w930249 Ω z (a + w502884 m) = ex (2 * (w040329 a.1 ⬝ᵥ w040329 (w502884 m).2)) * w930249 Ω z a := by
  rw [w930249, w930249, ← tsum_mul_left]
  refine .trans ?_ ((Equiv.addRight m.1).tsum_eq _)
  refine tsum_congr fun v => ?_
  have e₁ : w356441 (a + w502884 m) v = w356441 a (v + m.1) := funext fun i => by simp [w356441, w502884]; ring
  have e₂ : w356441 a (v + m.1) ⬝ᵥ w040329 (w502884 m).2 = w040329 a.1 ⬝ᵥ w040329 (w502884 m).2 + ((v + m.1) ⬝ᵥ m.2 : ℤ) := by
    simp only [dotProduct, w356441, w040329, w502884, Int.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by push_cast; ring
  rw [e₁, Equiv.coe_addRight, ← mul_one (ex _ * _), ← w347996 ((v + m.1) ⬝ᵥ m.2), ← w340837,
    ← w340837, Prod.snd_add, w523211]
  simp only [dotProduct_add, e₂]
  congr 1
  ring

private theorem w662325 (h : Ω.IsSymm) (z : Fin g → ℂ) (a b : V (Fin g)) : w930249 Ω (z + w443008 Ω a) b =
    ex (-(w040329 a.1 ⬝ᵥ (Ω *ᵥ w040329 a.1 + 2 • (z + w040329 a.2)))) * ex (-(2 * (w040329 a.1 ⬝ᵥ w040329 b.2))) * w930249 Ω z (b + a) := by
  rw [w930249, w930249, ← tsum_mul_left]
  refine tsum_congr fun v => ?_
  have e₁ : w356441 (b + a) v = w356441 b v + w040329 a.1 := funext fun i => by simp [w356441, w040329]; ring
  rw [e₁, ← w340837, ← w340837, Prod.snd_add, w523211]
  simp only [w443008, two_smul, mulVec_add, dotProduct_add, add_dotProduct, w860235 h (w040329 a.1) (w356441 b v)]
  congr 1
  ring

private theorem w228187 (t : ℂ) (n : ℤ) : ex t ^ n = ex (n * t) := by
  rw [ex, ex, ← Complex.exp_int_mul, mul_left_comm]

private theorem w451824 (l m : (Fin g → ℤ) × (Fin g → ℤ)) : v422919 M (l + m) = v422919 M l + v422919 M m := by
  ext i <;> simp [v422919, w502884, mul_add]

theorem w561899 (hM : M ≠ 0) (z : Fin g → ℂ) (l m : (Fin g → ℤ) × (Fin g → ℤ)) :
    w264123 M Ω z (l + (M : ℤ) • m) = ex (2 / M ^ 2) ^ (M * (l.1 ⬝ᵥ m.2)) * w264123 M Ω z l := by
  have h : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have h' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM
  have e : v422919 M (l + (M : ℤ) • m) = v422919 M l + w502884 m := by
    ext i <;> simp [v422919, w502884, mul_add, inv_mul_cancel_left₀ h]
  rw [w532923, w532923, e, w105801, w228187]
  congr 2
  simp only [dotProduct, w040329, v422919, w502884, Prod.smul_fst, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by field_simp

theorem w747289 (hk : k ≠ 0) (z : Fin g → ℂ) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    w264123 (M * k) Ω z ((k : ℤ) • l) = w264123 M Ω z l := by
  have h : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have e : v422919 (M * k) ((k : ℤ) • l) = v422919 M l := by
    ext i <;> simp [v422919, w502884, mul_comm _ (M : ℝ)⁻¹, mul_assoc, inv_mul_cancel_left₀ h]
  rw [w532923, w532923, e]

theorem w617390 (h : w421579 Ω) (z : Fin g → ℂ) (a l : (Fin g → ℤ) × (Fin g → ℤ)) :
    w264123 M Ω (z + w443008 Ω (v422919 M a)) l =
      ex (-(w040329 (v422919 M a).1 ⬝ᵥ (Ω *ᵥ w040329 (v422919 M a).1 + 2 • (z + w040329 (v422919 M a).2)))) *
        ex (2 / M ^ 2) ^ (-(a.1 ⬝ᵥ l.2)) * w264123 M Ω z (l + a) := by
  rw [w532923, w532923, w451824, w662325 h.1, w228187]
  congr 3
  simp only [dotProduct, w040329, v422919, w502884, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  push_cast
  simp only [Finset.mul_sum, Finset.sum_mul, neg_mul, neg_inj]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem w398666 (h : w421579 Ω) (z : Fin g → ℂ) : w600508 M 1 Ω z = w304546 M Ω z := by
  funext c
  have e : v422919 M (fun j => ((c.1 j : ℕ) : ℤ), fun j => ((1 * c.2 j : ℕ) : ℤ)) = v749107 c := by
    ext i <;> simp [v422919, w502884, v749107, div_eq_inv_mul]
  rw [w600508, w264123, e]
  exact (congrFun (w177509 (P := (Ω, z)) h c) (.inl (.inl true))).symm

theorem w437802 (hM : M ≠ 0) {n' : ℕ} (h : n ≡ n' [MOD M ^ 2]) :
    w600508 (g := g) M n = w600508 M n' := by
  obtain ⟨t, ht⟩ := h.symm.dvd
  funext Ω z c
  have e : ((fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n * c.2 j : ℕ) : ℤ)) : (Fin g → ℤ) × (Fin g → ℤ)) =
      (fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n' * c.2 j : ℕ) : ℤ)) +
        (M : ℤ) • (0, (M : ℤ) • fun j => t * (c.2 j : ℕ)) := by
    ext i
    · simp
    · push_cast at ht
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]
      linear_combination ((c.2 i : ℕ) : ℤ) * ht
  rw [w600508, w600508, e, w561899 hM, dotProduct_smul, smul_eq_mul, ← mul_assoc, ← sq,
    _root_.zpow_mul, ← Nat.cast_pow (α := ℤ), (w444849 hM).zpow_eq_one, _root_.one_zpow, one_mul]

private theorem w041286 {ζ : ℂ} {N : ℕ} (hN : N ≠ 0) (hζ : IsPrimitiveRoot ζ N) (n : ℤ) :
    ζ ^ (n % N).toNat = ζ ^ n := by
  have h0 : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hN
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ h0)]
  conv_rhs => rw [← Int.emod_add_mul_ediv n N, zpow_add₀ (hζ.ne_zero hN),
    _root_.zpow_mul, hζ.zpow_eq_one, _root_.one_zpow, mul_one]

private def v224228 (hM : M ≠ 0) (k : ℕ) (c : w935068 g M) : w935068 g M :=
  (c.1, fun i => ⟨k * c.2 i % M, Nat.mod_lt _ (Nat.pos_of_ne_zero hM)⟩)

private theorem w557442 (hM : M ≠ 0) {k : ℕ} (hk : k.Coprime M) : Function.Injective (v224228 (g := g) hM k) := by
  intro c c' h
  refine Prod.ext (congrArg Prod.fst h :) (funext fun i => Fin.ext ?_)
  have h1 : k * c.2 i ≡ k * c'.2 i [MOD M] := congrArg Fin.val (congrFun (congrArg Prod.snd h) i)
  exact Nat.ModEq.eq_of_lt_of_lt (h1.cancel_left_of_coprime hk.symm) (c.2 i).2 (c'.2 i).2

private theorem w416582 (hM : M ≠ 0) (k : ℕ) (c : w935068 g M) (i : Fin g) :
    (((v224228 hM k c).2 i : ℕ) : ℤ) = k * (c.2 i : ℕ) - M * (k * c.2 i / M : ℕ) := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast Nat.mod_add_div (k * c.2 i) M

private theorem w756052 (hM : M ≠ 0) {k : ℕ} (hk : Odd k) {χ : w529675 (Fin g) 2 → w529675 (Fin g) M}
    (h : w134742 χ) : w134742 (v224228 hM k ∘ χ) := by
  intro q hq
  obtain ⟨c, l, hl⟩ := h q hq
  obtain ⟨n, rfl⟩ := w109969.1 hq
  obtain ⟨j, rfl⟩ := hk
  refine ⟨c, (l.1, fun i => j * n.2 i + (2 * j + 1) * l.2 i - 2 * ((2 * j + 1) * (χ c).2 i / M : ℕ)),
    Prod.ext (congrArg Prod.fst hl :) (funext fun i => ?_)⟩
  have h1 := congrFun (congrArg Prod.snd hl) i
  have h2 := congrArg (Int.cast : ℤ → ℝ) (w416582 hM (2 * j + 1) (χ c) i)
  have h3 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM
  simp only [v749107, v422919, w502884, Prod.snd_sub, Pi.sub_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
    Function.comp] at h1 ⊢
  generalize (2 * j + 1) * (χ c).2 i / M = m at h2 ⊢
  push_cast at h1 h2 ⊢
  rw [h2, sub_div, mul_div_assoc, mul_div_cancel_left₀ _ h3]
  linear_combination (2 * j + 1) * h1

theorem w755088 (hM : M ≠ 0) (h₄ : 4 ∣ M) (hn : n.Coprime M) :
    ∃ (σ : w935068 g M ≃ w935068 g M) (ε : w935068 g M → ℂ), (∀ c, ε c ^ M = 1) ∧
      (∀ χ, w134742 χ → w134742 (σ ∘ χ)) ∧ (∀ c, w270997 M (ex (2 / M ^ 2) ^ n) c =
        MvPowerSeries.C (ε c) * w270997 M (ex (2 / M ^ 2)) (σ c)) ∧
      ∀ Ω z c, w421579 Ω → w600508 M n Ω z c = ε c * w304546 M Ω z (σ c) := by
  have hN : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  have hζ := w444849 hM
  have hη := hζ.pow_of_coprime n (hn.pow_right 2)
  have hodd : Odd n := Nat.coprime_two_right.1 (hn.coprime_dvd_right (dvd_trans ⟨2, rfl⟩ h₄))
  have h0 := hζ.ne_zero hN
  refine ⟨Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (w557442 hM hn)),
    fun c => ex (2 / M ^ 2) ^ (M * ∑ i, c.1 i * (n * c.2 i / M)), fun c => ?_,
    fun χ h => w756052 hM hodd h, fun c => ?_, fun Ω z c h => ?_⟩
  · rw [← pow_mul, mul_right_comm, ← sq, pow_mul, hζ.pow_eq_one, one_pow]
  · ext d
    rw [MvPowerSeries.coeff_C_mul]
    simp only [MvPowerSeries.coeff_apply, w270997, Equiv.ofBijective_apply]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v w573381 => ?_
    choose w hw using (show ∀ i, (M : ℤ) ∣ v i - (c.1 i : ℕ) from (Finset.mem_filter.1 w573381).2.1)
    generalize ex (2 / M ^ 2) = ζ at *
    rw [← Nat.cast_pow, w041286 hN hη, w041286 hN hζ, ← zpow_natCast, ← zpow_natCast, ← _root_.zpow_mul,
      ← zpow_add₀ h0]
    have e : (n : ℤ) * ∑ i, v i * (c.2 i : ℕ) = (M * ∑ i, c.1 i * (n * c.2 i / M) : ℕ) +
        ∑ i, v i * ((v224228 hM n c).2 i : ℕ) + (M ^ 2 : ℕ) * ∑ i, w i * (n * c.2 i / M : ℕ) := by
      simp only [w416582, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by linear_combination (M * (n * c.2 i / M : ℕ)) * hw i
    rw [e, zpow_add₀ h0, _root_.zpow_mul, hζ.zpow_eq_one, _root_.one_zpow, mul_one]
  · have e : ((fun j => ((c.1 j : ℕ) : ℤ), fun j => ((n * c.2 j : ℕ) : ℤ)) : (Fin g → ℤ) × (Fin g → ℤ)) =
        (fun j => (((v224228 hM n c).1 j : ℕ) : ℤ), fun j => ((1 * (v224228 hM n c).2 j : ℕ) : ℤ)) +
          (M : ℤ) • (0, fun j => ((n * c.2 j / M : ℕ) : ℤ)) := by
      ext i
      · simp [v224228]
      · simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, w416582,
          Nat.cast_mul, sub_add_cancel]
    rw [← w398666 h, w600508, w600508, e, w561899 hM]
    refine congrArg₂ _ (.trans ?_ (zpow_natCast _ _)) rfl
    simp only [Nat.cast_mul, Nat.cast_sum]
    rfl

end w595962
