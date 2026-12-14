import P.M34951
import P.M12435
import P.M46740
import P.M53171

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w926680.w682902
open Matrix NumberField w581521.L w581521.E.w344946
open W (v699051 w137743)
open NormedSpace (exp)
variable {D : w063846}

theorem w555195 {ι : Type} [Fintype ι] (f : ι → ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ z : ℤ, (z : ℚ) = d * f i :=
  ⟨∏ i, (f i).den, Finset.prod_pos fun i _ => (f i).den_pos, fun i => by
    obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (f i).den) (Finset.mem_univ i)
    exact ⟨(f i).num * k, by rw [hk, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]⟩⟩
theorem v116123 {R : Type} [CommRing R] {q : R} {ε : Rˣ} (h : q ∣ ε - 1) (k : ℤ) : q ∣ (ε ^ k : Rˣ) - 1 := by
  have e : Units.map (Ideal.Quotient.mk (Ideal.span {q})).toMonoidHom ε = 1 :=
    Units.ext (Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 h))
  have e2 := congrArg Units.val ((map_zpow _ ε k).trans ((congrArg (· ^ k) e).trans (one_zpow k)))
  exact Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e2)
theorem w322269 {π : Fin 5 → w427199 D.n ℝ} {h : w295602 D.n ℝ} (s : ∑ a, π a = 1)
    (p : ∀ a, ad D.L ℝ h * π a = wt a • π a ∧ π a * ad D.L ℝ h = wt a • π a) {T T' : w427199 D.n ℝ} (m : T ∈ v325187 D.L ℝ) (i : T' * T = 1) :
    w964983.w379299 D (∑ a, π a * (T ^ 2) ^ wt a) := by
  obtain ⟨c⟩ := w240553 (w396750 D.mem) (w211112 m)
  have l1 : c.F (fun t => Real.log (t * t)) ∈ v325187 D.L ℝ := w327887.2 fun x => c.w731930 c (φ := id) (fun a _ v e => by
    rw [mulVec_mulVec, w327887.1 m, ← mulVec_mulVec, e, mulVec_smul, id]) _
  have w079641 : exp (c.F fun t => Real.log (t * t)) = T ^ 2 := (c.exp _).trans ((c.ext (Real.exp ∘ fun t => Real.log (t * t)) (id * id) fun a ha => by exact Real.exp_log (x := a * a) (mul_self_pos.2
    fun z => by
      obtain ⟨v, v0, e⟩ := c.w648953 a ha
      exact v0 (by rw [← one_mulVec v, ← i, ← mulVec_mulVec, e, z, zero_smul, mulVec_zero]))).trans (by rw [map_mul, c.id, sq]))
  generalize c.F (fun t => Real.log (t * t)) = l at l1 w079641
  have k : ∀ a, π a * (T ^ 2) ^ wt a = exp (l * ad D.L ℝ h) * π a := fun a => ext_iff_mulVec.2 fun y => by
    have e : ∀ v, π a *ᵥ (wt a • l) *ᵥ v = (l * ad D.L ℝ h) *ᵥ π a *ᵥ v := fun v => by
      rw [mulVec_mulVec, mulVec_mulVec, mul_assoc, (p a).1, mul_smul_comm, mul_smul_comm, w866110 s p (w327887.1 l1 h)]
    have := w234091.w763171.w477719 (V := ⊤) (A := wt a • l) (y := y) (fun _ _ => trivial) trivial (fun v _ => e v) (e y)
    rwa [mulVec_sub, sub_left_inj, Matrix.exp_zsmul, w079641, mulVec_mulVec, mulVec_mulVec] at this
  simp only [k]
  rw [← Finset.mul_sum, s, mul_one, ← w112261 l1]
  exact w445618 D _

theorem w791193 (s : v699051 D) (b : w524132 D) {a : D.w498032} (g : H.v897839 a) {P : ℕ} (P0 : 0 < P) {δ : ℝ} (δ0 : 0 < δ) :
    ∃ (ι : Type) (_ : Fintype ι) (γ : ι → w473129 D.n) (η : ι → w427199 D.n ℚ) (c : ι → ℚ), (∀ i, γ i ∈ D.w499190 3 ∧ 0 ≤ c i ∧ η i ∈ w137743 D ∧
      ∀ j, w430843 (γ i ^ P) *ᵥ w684624 (a.N j) = η i *ᵥ w684624 (a.N j)) ∧ ∑ i, (c i : ℝ) ≤ δ ∧ ∑ i, c i • η i = 1 ∧
        ∀ ω ∈ w137743 D, ∃ r : ι → ℚ, ∑ i, r i • η i = ω := by
  obtain ⟨K, _, _, _, ρ, h1, hρ⟩ := w435932 s b
  obtain ⟨π, h, p1, p2, w042049, w182631⟩ := w466165 g
  have cm : ∀ x a, π a * ρ x = ρ x * π a := fun x => w866110 p2 w182631 ((hρ _).2 ⟨x, rfl⟩ h)
  obtain ⟨G, hG⟩ : ∃ G : K → w427199 D.n ℚ, ∀ x, G x = ∑ a, π a * ρ ((x ^ 2) ^ wt a) := ⟨_, fun _ => rfl⟩
  have g1 : ∀ x b y, G x * (π b * ρ y) = π b * ρ ((x ^ 2) ^ wt b * y) := fun x b y => by
    rw [hG, Finset.sum_mul, Finset.sum_eq_single b (fun a _ n => by rw [cm, mul_assoc, ← mul_assoc (π a), w042049, if_neg n, zero_mul, mul_zero])
      (fun h => absurd (Finset.mem_univ _) h), cm, mul_assoc, ← mul_assoc (π b), w042049, if_pos rfl, ← mul_assoc, ← cm, mul_assoc, map_mul]
  have g2 : ∀ x, x ≠ 0 → G x * G x⁻¹ = 1 := fun x n => by
    rw [hG x⁻¹, Finset.mul_sum, ← p2]
    exact Finset.sum_congr rfl fun a _ => by rw [g1, ← mul_zpow, ← mul_pow, mul_inv_cancel₀ n, one_pow, _root_.one_zpow, map_one, mul_one]
  have w731638 : ∀ x (k : ℕ), G x ^ k * π 4 = π 4 * ρ ((x ^ 2) ^ (2 * k)) := fun x k => by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, ih, g1, show wt 4 = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_add, mul_add_one, add_comm]
  let φ : w427199 D.n ℚ →+* w427199 D.n ℝ := (Rat.castHom ℝ).mapMatrix
  have w969539 : ∀ x, x ≠ 0 → w964983.w379299 D (φ (G x)) := fun x n => by
    have w136914 : ∀ y, (φ.comp ρ) y⁻¹ = ((φ.comp ρ) y)⁻¹ := fun y => by
      rcases eq_or_ne y 0 with rfl | n
      · rw [_root_.inv_zero, map_zero, Matrix.inv_zero]
      · exact (inv_eq_right_inv (by rw [← map_mul, mul_inv_cancel₀ n, map_one])).symm
    have := w322269 (π := fun a => φ (π a)) (h := w729349 h) (T := (φ.comp ρ) x) (T' := (φ.comp ρ) x⁻¹) (by rw [← map_sum, p2, map_one])
      (fun a => by
        rw [show ad D.L ℝ (w729349 h) = φ (ad D.L ℚ h) from w691207 h, ← map_mul, ← map_mul, (w182631 a).1, (w182631 a).2, map_zsmul]
        exact ⟨rfl, rfl⟩) (w413334 (w327887.2 ((hρ _).2 ⟨x, rfl⟩))) (by rw [← map_mul, inv_mul_cancel₀ n, map_one])
    simp only [← map_pow, ← map_zpow' _ w136914] at this
    simp only [hG, map_sum, map_mul]
    exact this
  let ψ : w427199 D.n ℤ →+* w427199 D.n ℚ := (Int.castRingHom ℚ).mapMatrix
  obtain ⟨d, d0, hd⟩ := w555195 fun p : (Fin 5 × _) × Fin D.n × Fin D.n => (π p.1.1 * ρ (RingOfIntegers.basis K p.1.2)) p.2.1 p.2.2
  have w674330 : ∀ a (z : 𝓞 K), d • (π a * ρ z) ∈ ψ.range := fun a z => by
    rw [← (RingOfIntegers.basis K).sum_repr z, RingOfIntegers.coe_eq_algebraMap, map_sum, map_sum, Finset.mul_sum, Finset.smul_sum]
    refine sum_mem fun i _ => ?_
    rw [map_zsmul, map_zsmul, mul_smul_comm, smul_comm]
    choose A hA using fun p q => hd ((a, i), p, q)
    exact zsmul_mem (RingHom.mem_range.2 ⟨of A, Matrix.ext fun p q => (hA p q).trans (nsmul_eq_mul _ _).symm⟩) _
  have w399631 : ∀ ε : (𝓞 K)ˣ, ((3 * d : ℕ) : 𝓞 K) ∣ ε - 1 → ∃ B, ψ (1 + (3 : ℤ) • B) = G ε := fun ε e => by
    choose z hz using fun a => v116123 e (2 * wt a)
    obtain ⟨B, hB⟩ := sum_mem fun a (_ : a ∈ Finset.univ) => w674330 a (z a)
    refine ⟨B, ?_⟩
    rw [map_add, map_one, map_zsmul, hB, hG, ← p2, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have e1 : ((ε : K) ^ 2) ^ wt a = 1 + (3 : ℤ) • d • (z a : K) := by
      have := congrArg (algebraMap (𝓞 K) K) (hz a)
      rw [map_sub, map_mul, map_one, map_natCast, sub_eq_iff_eq_add'] at this
      rw [← zpow_ofNat, ← _root_.zpow_mul, ← Units.coe_zpow]
      exact this.trans (by rw [zsmul_eq_mul, nsmul_eq_mul, ← mul_assoc]; push_cast; rfl)
    rw [e1, map_add, map_one, map_zsmul, map_nsmul, mul_add, mul_one, mul_smul_comm, mul_smul_comm]
  have w514551 : ∀ ε : (𝓞 K)ˣ, ((3 * d : ℕ) : 𝓞 K) ∣ ε - 1 → ∃ γ ∈ D.w499190 3, w430843 γ = G ε := fun ε e => by
    have inj : Function.Injective ψ := Matrix.map_injective Int.cast_injective
    obtain ⟨B, hB⟩ := w399631 ε e
    obtain ⟨B', hB'⟩ := w399631 _ (v116123 e (-1))
    rw [Units.coe_zpow, _root_.zpow_neg_one] at hB'
    have r := w969539 _ (Units.coe_ne_zero ε)
    rw [← hB, show φ (ψ (1 + (3 : ℤ) • B)) = (1 + (3 : ℤ) • B).map (Int.cast : ℤ → ℝ) from
      Matrix.ext fun _ _ => Rat.cast_intCast _] at r
    obtain ⟨γ, m, e⟩ := w728312 (A' := 1 + (3 : ℤ) • B') (inj (by
      rw [map_mul, hB, hB', map_one, g2 _ (Units.coe_ne_zero ε)])) r
    exact ⟨γ, m, (congrArg ψ e).trans hB⟩
  obtain ⟨ε, c, c1, c2, w915672, w905775⟩ := v241572 h1 (mul_pos three_pos d0) (mul_pos two_pos P0) δ0
  choose γ m e using fun w => w514551 (ε w) (c1 w).1
  have w222901 : ∀ r : InfinitePlace K → ℚ, ∑ w, r w • ρ (((ε w : K) ^ 2) ^ (2 * P)) = ρ (∑ w, r w • ((ε w : K) ^ 2) ^ (2 * P)) := fun r => by
    simp only [map_sum, map_rat_smul]
  refine ⟨_, inferInstance, γ, fun w => ρ (((ε w : K) ^ 2) ^ (2 * P)), c, fun w => ⟨m w, (c1 w).2, (hρ _).2 ⟨_, rfl⟩, fun j => ?_⟩, c2,
    by rw [w222901, w915672, map_one], fun ω o => ?_⟩
  · have : w430843 (γ w ^ P) = G (ε w) ^ P := by rw [← e]; exact (congrArg ψ (Units.val_pow_eq_pow_val _ _)).trans (map_pow ψ _ _)
    rw [this, ← p1, mulVec_mulVec, mulVec_mulVec, w731638, cm]
  obtain ⟨x, rfl⟩ := (hρ ω).1 o
  obtain ⟨r, hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 (w905775.ge (Submodule.mem_top : x ∈ _))
  exact ⟨r, by rw [w222901, hr]⟩

end w581521.w926680.w682902
