import P.M64508
import P.M38170
import P.M31988
import P.M67330
import P.M13346
import P.M81845
import P.M57045

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace w581521.E
open Pointwise
theorem w227313 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) {c : ℕ} (_ : c ≤ w608293) : ∃ e ≤ w399838.A 9 w608293, w399838.w693945.w937508 c e := ⟨2 * c + 2 * ((c + 1).factorial * 2 ^ c) * c, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun P X hX h0 h => by
  classical
  obtain ⟨y', p, b⟩ := h _ (Nat.find_spec h0)
  refine ⟨_, Nat.find_spec h0, ?_⟩
  replace b := (Nat.cast_le.2 (Nat.find_min' h0 p)).trans b
  generalize Nat.find h0 = y at b
  have w763331 := Real.log_natCast_nonneg y
  have w778853 : 1 ≤ X := by linarith
  rcases le_total (Real.log y) X with l | l
  · refine b.trans ((pow_le_pow_left₀ (by linarith) (show _ ≤ X ^ 2 by nlinarith) c).trans ?_)
    rw [← pow_mul]
    exact pow_le_pow_right₀ w778853 le_self_add
  have w253539 : (0 : ℝ) < y := Nat.cast_pos.2 (Nat.pos_of_ne_zero (by rintro rfl; simp at l; linarith))
  have e := Real.pow_div_factorial_le_exp _ w763331 (c + 1)
  rw [Real.exp_log w253539, div_le_iff₀ (by positivity)] at e
  have w583709 : (y : ℝ) ≤ (2 * Real.log y) ^ c := b.trans (pow_le_pow_left₀ (by linarith) (by linarith) c)
  have k : Real.log y ≤ ((c + 1).factorial * 2 ^ c : ℕ) := le_of_mul_le_mul_left (a := Real.log y ^ c) (by
    rw [← pow_succ]
    refine e.trans ((mul_le_mul_of_nonneg_right w583709 (by positivity)).trans_eq ?_)
    push_cast
    ring) (pow_pos (by linarith) c)
  generalize (c + 1).factorial * 2 ^ c = K at k ⊢
  have w475049 : 2 * Real.log y ≤ X ^ (2 * K) :=
    calc _ ≤ ((2 * K : ℕ) : ℝ) := by push_cast; linarith
      _ ≤ ((2 ^ (2 * K) : ℕ) : ℝ) := Nat.cast_le.2 Nat.lt_two_pow_self.le
      _ ≤ _ := by push_cast; exact pow_le_pow_left₀ (by norm_num) hX _
  refine w583709.trans ((pow_le_pow_left₀ (by linarith) w475049 c).trans ?_)
  rw [← pow_mul]
  exact pow_le_pow_right₀ w778853 le_add_self⟩
end w581521.E
namespace w581521.w608183.w119390
open NumberField Finset
open Module (finrank)
open E (w870640)
open w209888.w119390 (w800825)
theorem w890531 (d : ℕ) : ∃ c ≤ (d.factorial + d * d) * 2, w399838.w693945.w313688 d c := ⟨(d.factorial + d * d) * 2, le_rfl, fun F K _ _ S H hd e l h => by
  let _ := (IntermediateField.inclusion l).toRingHom.toAlgebra
  refine (Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero F)) (Int.natAbs_dvd_natAbs.2 (discr_dvd_discr K F))).trans ?_
  obtain ⟨T, hT⟩ : ∃ T : ℕ → Set F, ∀ k z, z ∈ T k ↔ IsIntegral ℤ z ∧ ∀ φ : F →+* ℂ, ‖φ z‖ ≤ ((H + 2) ^ k : ℕ) :=
    ⟨fun k => {z | _}, fun _ _ => Iff.rfl⟩
  have m : Monotone fun k => Submodule.span ℚ (T k) := fun i j c => Submodule.span_mono fun z a => (hT _ _).2
    (((hT _ _).1 a).imp_right fun b φ => (b φ).trans (Nat.cast_le.2 (Nat.pow_le_pow_right (by omega) c)))
  obtain ⟨k, w456038, w475049⟩ := w050415 m
  have t := (congrArg IntermediateField.toSubalgebra e).trans
    (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic fun z c => (h z c).1.tower_top.isAlgebraic)
  have a : ∀ z (c : z ∈ Algebra.adjoin ℚ S), ∀ y ∈ Submodule.span ℚ (T k), (⟨z, t.ge c⟩ : F) * y ∈ Submodule.span ℚ (T k) :=
    fun z c => by
      induction c using Algebra.adjoin_induction with
      | mem z c =>
        refine fun y b => Submodule.span_le (p := (Submodule.span ℚ (T k)).comap (LinearMap.mulLeft ℚ _)).2
          (fun y b => w475049 (Submodule.subset_span ((hT _ _).2 ⟨((isIntegral_algebraMap_iff (B := ℂ)).1 (h z c).1).mul
            ((hT _ _).1 b).1, fun φ => ?_⟩))) b
        obtain ⟨s, hs⟩ := w800825 (algebraMap F ℂ) φ
        rw [LinearMap.mulLeft_apply, map_mul, norm_mul, pow_succ', Nat.cast_mul, ← hs]
        exact mul_le_mul (((h z c).2 s).trans (Nat.cast_le.2 (Nat.le_add_right _ _))) (((hT _ _).1 b).2 φ) (norm_nonneg _)
          (Nat.cast_nonneg _)
      | algebraMap q => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (Algebra.smul_def q y)).mp (Submodule.smul_mem _ q b)
      | add x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (add_mul _ _ y)).mpr (add_mem (u y b) (v y b))
      | mul x z c c' u v => exact fun y b => (congrArg (· ∈ Submodule.span ℚ (T k)) (mul_assoc _ _ y)).mpr (u _ (v y b))
  refine (w044710 (T := T d) (fun z _ => m (w456038.trans hd) ((congrArg (· ∈ Submodule.span ℚ (T k)) (mul_one z)).mp
    (a z (t.le z.2) 1 (m k.zero_le (Submodule.subset_span ((hT _ _).2 ⟨isIntegral_one, by simp⟩)))))) fun z => (hT _ _).1).trans ?_
  rw [pow_mul, pow_add, pow_mul]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul ((Nat.factorial_le hd).trans (Nat.lt_pow_self (by omega)).le)
    (Nat.pow_le_pow_right (by positivity) hd)) 2⟩
end w581521.w608183.w119390
namespace w581521.E.w032595
open Polynomial
open W (w134706)
open w692049 (w793557)
theorem w736380 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (S : w911996) (D : w063846) (_ : (S.C D).r 3 ≤ w608293) : ∃ c ≤ w399838.A 9 w608293, w399838.w693945.w131672 S D c := ⟨(S.C D).r 3 + 4, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun y k η ⟨hy, fd, _, _⟩ ⟨w512593, s, s0, hs⟩ => by
  choose N w314287 b hN using fun i => v122109 (hs i).1 (hs i).2 w512593
  have w457948 := ((S.C D).base 3 three_pos dvd_rfl).1.model
  refine ⟨∏ i, N i, Finset.prod_pos fun i _ => w314287 i, ?_, fun p v d f => ?_⟩
  · rw [Nat.cast_prod, Real.log_prod fun i _ => Nat.cast_ne_zero.2 (w314287 i).ne', pow_add]
    refine (Finset.sum_le_sum fun i _ => b i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (le_trans ?_ (pow_le_pow_left₀ zero_le_two (le_add_of_nonneg_left (by positivity)) _))
      (by positivity)
    exact_mod_cast Nat.lt_two_pow_self.le
  replace hN := fun i => hN i p v (fun z => d (z.trans (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) (f _ (hs i).1)
  have n1 : ∀ i, (S.C D).θ 3 y i ≠ 0 → v.ν ((S.C D).θ 3 y i) = (v.ν s)⁻¹ := fun i z =>
    eq_inv_of_mul_eq_one_right ((map_mul _ _ _).symm.trans ((hN i).1 (mul_ne_zero s0 z)))
  obtain ⟨i₀, z₀⟩ := Function.ne_iff.1 (w457948.ne y hy)
  have w570428 : w692049.v558972 (S.C D) v y = (v.ν s)⁻¹ := le_antisymm (Real.iSup_le (fun i => by
      by_cases z : (S.C D).θ 3 y i = 0
      · rw [z, map_zero]; positivity
      · exact (n1 i z).le) (by positivity))
    ((n1 i₀ z₀).symm.trans_le (le_ciSup (f := fun i => v.ν ((S.C D).θ 3 y i)) (Set.finite_range _).bddAbove i₀))
  obtain ⟨T, w377402, hT⟩ := w457948.w344779 y hy
  refine ⟨hy, ⟨T, w377402, ?_⟩, fun i j ε e => ?_⟩
  · rw [map_prod, w570428, Finset.prod_congr rfl fun i m => n1 i (Finset.prod_ne_zero_iff.1 hT i m), Finset.prod_const]
  by_cases z : (S.C D).θ 3 y j = 0
  · exact ⟨0, by simpa [z] using e⟩
  rw [← mul_div_mul_left _ _ s0]
  have u := (hN j).1 (mul_ne_zero s0 z)
  have le := w265827 v (hs i).2.1
  obtain ⟨q, d⟩ := (hN i).2 ε e
  obtain ⟨q', d'⟩ := (hN j).2 _ (lt_min e one_pos)
  generalize s * (S.C D).θ 3 y i = a at d le
  generalize s * (S.C D).θ 3 y j = b at d' u
  have u' := v939934 v u (d'.trans_le (min_le_right _ _))
  have w277002 := v.ν.ne_zero_iff.1 (u.trans_ne one_ne_zero)
  have q0 := v.ν.ne_zero_iff.1 (u'.trans_ne one_ne_zero)
  refine ⟨q / q', ?_⟩
  rw [Rat.cast_div, div_sub_div _ _ w277002 q0, map_div₀, map_mul, u, u', mul_one, div_one,
    show a * q' - b * q = b * (a - q) + -(a * (b - q')) by ring]
  refine (v.w173738 _ _).trans_lt (max_lt ?_ ?_)
  · rwa [map_mul, u, one_mul]
  · rw [v.ν.map_neg, map_mul]
    exact (mul_le_of_le_one_left (apply_nonneg _ _) le).trans_lt (d'.trans_le (min_le_left _ _))⟩
end w581521.E.w032595
namespace w581521.E.w032595
open Polynomial NumberField Module
open W (w134706)
theorem w841155 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (S : w911996) (D : w063846) (az : w399838.w123946 w608293 ((S.C D).ζ 3)) : ∃ c ≤ w399838.A 9 w608293, w399838.w693945.w300103 S D c := by
  obtain ⟨bs, al⟩ := (S.C D).base 3 three_pos dvd_rfl
  obtain ⟨m, c, cl, m0, hm⟩ := w399838.w693945.w755483 az
  have : w608293 ≤ w608293 := le_rfl
  replace cl : c ≤ w399838.A 2 w608293 := cl.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495)
  refine ⟨c + 7, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun y k η ⟨hy, fd, w973183, rk⟩ ⟨w512593, s, s0, hs⟩ => ?_⟩
  obtain ⟨j, z⟩ := Function.ne_iff.1 (bs.model.ne y hy)
  obtain ⟨N, w, w314287, e, hw, -⟩ := w225675 (hs j).1 (hs j).2 (mul_ne_zero s0 z)
  have w579066 : w * s ≠ 0 := mul_ne_zero (by rintro rfl; exact Int.cast_ne_zero.2 w314287 (e.symm.trans (mul_zero _))) s0
  have hb : ∀ i, w134706 (finrank ℚ k * η) (w * s * (S.C D).θ 3 y i) := fun i =>
    (mul_assoc w s _).symm ▸ W.w249835.mono (W.w249835.mul hw (hs i).2) (le_of_eq (by ring))
  obtain ⟨G, hG⟩ : ∃ G : Set ℂ, G = insert (m * (S.C D).ζ 3) (Set.range fun i => w * s * (S.C D).θ 3 y i) := ⟨_, rfl⟩
  have le : IntermediateField.adjoin ℚ G ≤ k := IntermediateField.adjoin_le_iff.2 (by
    rw [hG]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact mul_mem (intCast_mem k m) w973183
    · have := mul_mem (intCast_mem k N) (rk i j)
      rw [← e] at this
      have z' : (S.C D).θ 3 y j ≠ 0 := z
      rwa [show s * (S.C D).θ 3 y j * w * ((S.C D).θ 3 y i / (S.C D).θ 3 y j) = w * s * (S.C D).θ 3 y i by field_simp] at this)
  haveI := FiniteDimensional.of_injective (IntermediateField.inclusion le).toLinearMap (IntermediateField.inclusion_injective le)
  haveI : NumberField (IntermediateField.adjoin ℚ G) := ⟨⟩
  have w841755 : ∀ i, w * s * (S.C D).θ 3 y i ∈ IntermediateField.adjoin ℚ G := fun i =>
    IntermediateField.subset_adjoin _ _ (hG ▸ Or.inr ⟨i, rfl⟩)
  have p0 : 0 ≤ finrank ℚ k * η := by positivity
  refine ⟨_, inferInstance, le, ⟨hy, inferInstance, ?_, fun i i' => mul_div_mul_left _ _ w579066 ▸ div_mem (w841755 i) (w841755 i')⟩,
    ⟨p0, _, w579066, fun i => ⟨w841755 i, hb i⟩⟩, (w044710 (v237384 (B := finrank ℚ k * η + c) (by positivity) ?_)).trans ?_⟩
  · have := div_mem (IntermediateField.subset_adjoin ℚ G (hG.ge (Or.inl rfl))) (intCast_mem _ m)
    rwa [mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 m0)] at this
  · rw [hG]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact W.w249835.mono hm (le_add_of_nonneg_left p0)
    · exact W.w249835.mono (hb i) (le_add_of_nonneg_right c.cast_nonneg)
  · have d1 : (finrank ℚ (IntermediateField.adjoin ℚ G) : ℝ) ≤ finrank ℚ k := Nat.cast_le.2
      (LinearMap.finrank_le_finrank_of_injective (f := (IntermediateField.inclusion le).toLinearMap)
        (IntermediateField.inclusion_injective le))
    have d0 := (finrank ℚ (IntermediateField.adjoin ℚ G)).cast_nonneg (α := ℝ)
    generalize (finrank ℚ (IntermediateField.adjoin ℚ G) : ℝ) = d₀ at d0 d1
    generalize (finrank ℚ k : ℝ) = d at d1
    obtain ⟨T, hT⟩ : ∃ T, T = d + η + 2 := ⟨_, rfl⟩
    rw [← hT]
    have w074002 : 2 ≤ T := by linarith
    have a1 : d₀ ≤ T := by linarith
    have a2 : d ≤ T := by linarith
    have a3 : η ≤ T := by linarith
    have w560602 : (c : ℝ) ≤ T ^ c := le_trans (by exact_mod_cast Nat.lt_two_pow_self.le) (pow_le_pow_left₀ zero_le_two w074002 c)
    have w531508 : 1 ≤ T ^ c := one_le_pow₀ (by linarith)
    have w142267 : 1 ≤ T * T := by nlinarith
    have a7 : 2 ^ 3 ≤ T ^ 3 := pow_le_pow_left₀ zero_le_two w074002 3
    have w955566 : 0 ≤ d := d0.trans d1
    rw [pow_add]
    generalize T ^ c = Y at w560602 w531508
    calc _ ≤ 2 * (T * (T * (T * T * 1 + 1 * Y) + T * 1 * 1)) := by simp only [mul_one, one_mul]; gcongr
      _ ≤ 2 * (T * (T * (T * T * Y + T * T * Y) + T * (T * T) * Y)) := by gcongr
      _ = 6 * (T ^ 4 * Y) := by ring
      _ ≤ T ^ 3 * (T ^ 4 * Y) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = _ := by ring
end w581521.E.w032595
namespace w581521.w248003
open NumberField Module
open E (w870640 w722121)
open Cardinal
theorem w585430 (c₁ e : ℕ) : ∃ C ≤ 4 ^ (2 * c₁ + e + 3), 5 ≤ C ∧ ∀ A : ℝ, 2 ≤ A → ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ e ≤ A ^ C := by
  obtain ⟨t, ht⟩ : ∃ t, t = 2 * c₁ + e + 3 := ⟨_, rfl⟩
  have h2 : t + 1 ≤ 2 ^ t := Nat.lt_two_pow_self
  have h4 : (4 : ℕ) ^ t = 2 ^ t * 2 ^ t := by rw [← mul_pow]; norm_num
  have w209487 := Nat.mul_le_mul h2 h2
  have hC : (2 * t + 1) * c₁ + e ≤ 4 ^ t := by rw [h4]; nlinarith
  have w008945 : 64 ≤ 4 ^ t := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (show 3 ≤ t by omega))
  have h5 : 5 + 4 ^ t ≤ 2 ^ (2 * t + 1) := by
    have : 2 ^ (2 * t + 1) = 2 * 4 ^ t := by rw [pow_succ, pow_mul]; norm_num; ring
    omega
  refine ⟨4 ^ t, ht ▸ le_rfl, by omega, fun A hA => ?_⟩
  have hA1 : (1 : ℝ) ≤ A := by linarith
  calc ((5 + 4 ^ t : ℕ) : ℝ) ^ c₁ * A ^ e ≤ ((2 : ℝ) ^ (2 * t + 1)) ^ c₁ * A ^ e := by
        gcongr; exact_mod_cast h5
    _ ≤ (A ^ (2 * t + 1)) ^ c₁ * A ^ e := by gcongr
    _ = A ^ ((2 * t + 1) * c₁ + e) := by rw [← pow_mul, ← pow_add]
    _ ≤ A ^ (4 ^ t) := pow_le_pow_right₀ hA1 hC
theorem w536279 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w618489 : ∃ c ≤ w608293, w399838.w693945.w047042 c) (w662960 : w293723.w435401) (hD : ∃ c ≤ w608293, w399838.w693945.w702484 c) (hR : _root_.w810138.w527224.w248785) : ∃ c ≤ w399838.A 9 w608293, w399838.w693945.w024799 c := by
  classical
  obtain ⟨c₁, _, hc₁⟩ := w618489
  obtain ⟨c₂, _, hc₂⟩ := hD
  obtain ⟨C, w155199, w522864, hCA⟩ := w585430 c₁ ((c₂ + 2) * c₁)
  refine ⟨C, w155199.trans (by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495), fun N τ r 𝓑 hO hτ hr hU => ?_⟩
  obtain ⟨k, hkf, w844260⟩ := hO
  have w999132 : NumberField k := ⟨⟩
  obtain ⟨L, w544183⟩ := w744644 k N
  have w854536 : ∀ σ ∈ N, ∀ y ∈ L, σ y = y := fun σ hσ y hy => ((w544183 y).1 hy).2 σ hσ
  have w944725 : L ≤ w149981 k := fun y hy => ((w544183 y).1 hy).1
  have w620509 : FiniteDimensional ℚ L :=
    Module.Finite.of_injective (IntermediateField.inclusion w944725).toLinearMap
      fun a b h => (IntermediateField.inclusion w944725).toRingHom.injective h
  have w452441 : NumberField L := ⟨⟩
  have w188591 : N ≤ w239167 L := fun σ hσ => (mem_fixingSubgroup_iff w509195).2 fun y hy => w854536 σ hσ y hy
  have w595136 : N.index ≠ 0 := by
    intro h
    have := Subgroup.index_dvd_of_le w844260
    rw [w173847 k, h] at this
    exact (Module.finrank_pos (R := ℚ) (M := k)).ne' (Nat.eq_zero_of_zero_dvd this)
  have hidx : finrank ℚ L ≤ N.index := by
    have := Subgroup.index_dvd_of_le w188591
    rw [w173847 L] at this
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero w595136) this
  have w860516 : ∀ (σ : w509195) (x : ℂ), x ∈ w149981 k → σ x ∈ w149981 k := fun σ x hx =>
    (w896295 k σ ⟨x, hx⟩) ▸ (w828394 k σ ⟨x, hx⟩).2
  have w781119 : ∀ x ∈ L, τ⁻¹ x ∈ L := by
    intro x hx
    obtain ⟨w755455, hfix⟩ := (w544183 x).1 hx
    refine (w544183 _).2 ⟨w860516 _ _ w755455, fun σ hσ => ?_⟩
    have h1 : τ (σ (τ⁻¹ x)) = x := hfix _ (hτ σ hσ)
    calc σ (τ⁻¹ x) = τ⁻¹ (τ (σ (τ⁻¹ x))) := (τ.symm_apply_apply _).symm
      _ = τ⁻¹ x := by rw [h1]
  let w101846 : L →+* L :=
    { toFun := fun x => ⟨τ⁻¹ x, w781119 x x.2⟩
      map_one' := Subtype.ext (map_one (τ⁻¹ : w509195))
      map_mul' := fun x y => Subtype.ext (map_mul (τ⁻¹ : w509195) (x : ℂ) (y : ℂ))
      map_zero' := Subtype.ext (map_zero (τ⁻¹ : w509195))
      map_add' := fun x y => Subtype.ext (map_add (τ⁻¹ : w509195) (x : ℂ) (y : ℂ)) }
  let φ : L →ₐ[ℚ] L := w101846.toRatAlgHom
  let u : L ≃ₐ[ℚ] L := AlgEquiv.ofBijective φ (AlgHom.bijective φ)
  let σ₀ : L ≃ₐ[ℚ] L := u.symm
  have w645331 : ∀ y : L, ((σ₀ y : L) : ℂ) = τ y := by
    intro y
    have e1 : τ⁻¹ ((σ₀ y : L) : ℂ) = y := congrArg Subtype.val (u.apply_symm_apply y)
    calc ((σ₀ y : L) : ℂ) = τ (τ⁻¹ ((σ₀ y : L) : ℂ)) := (τ.apply_symm_apply _).symm
      _ = τ y := by rw [e1]
  let w871030 := IntermediateField.fixedField (Subgroup.zpowers σ₀)
  have w576402 : NumberField w871030 := ⟨⟩
  have w900837 : IsGalois w871030 L := w683224 _
  let σ : L ≃ₐ[w871030] L := w279406 σ₀
  set A : ℝ := (N.index : ℝ) + Real.log r + 𝓑.card + 2 with hA
  set X : ℝ := A ^ C with hX
  obtain ⟨w457693, w108668⟩ : ∃ s : Finset ℕ, s = 𝓑.filter (fun b : ℕ => 0 < b ∧ (b : ℝ) ≤ X) := ⟨_, rfl⟩
  have w037368 : ∀ b, b ∈ w457693 ↔ b ∈ 𝓑 ∧ 0 < b ∧ (b : ℝ) ≤ X := fun b => by rw [w108668, Finset.mem_filter]
  obtain ⟨r', hr'⟩ : ∃ m : ℕ, m = r * (discr L).natAbs * ∏ b ∈ w457693, b := ⟨_, rfl⟩
  have w579870 : 0 < (discr L).natAbs := Int.natAbs_pos.2 (discr_ne_zero L)
  have hP : 0 < ∏ b ∈ w457693, b := Finset.prod_pos fun b hb => ((w037368 b).1 hb).2.1
  have w424520 : (0 : ℕ) < r' := hr' ▸ Nat.mul_pos (Nat.mul_pos hr w579870) hP
  obtain ⟨p, Q, hp, hpr, hQ, hnorm, w613992, w700477⟩ := hc₁ w871030 L σ r' w424520
  have w792007 : (discr L).natAbs ∣ r' := ⟨r * ∏ b ∈ w457693, b, by rw [hr']; ring⟩
  have hpd : ¬ (p : ℤ) ∣ discr L := fun h => hpr ((Int.natCast_dvd.1 h).trans w792007)
  obtain ⟨v, w222260, w573381, -, -⟩ := w662960 w871030 L (algebraMap L ℂ) σ p Q hp hpd hQ hnorm w613992
  have hρ : τ⁻¹ * v.σ ∈ N := w408332 k N w844260 _ fun x w755455 hfix => by
    have hxL : x ∈ L := (w544183 x).2 ⟨w755455, hfix⟩
    have e' : v.σ x = τ x := (w573381 ⟨x, hxL⟩).trans (w645331 ⟨x, hxL⟩)
    change τ.symm (v.σ x) = x
    rw [e', τ.symm_apply_apply]
  have w092302 : ∀ ℓ ∈ (discr L).natAbs.primeFactors, ℓ ∈ r.primeFactors := by
    intro ℓ hℓ
    rw [Nat.mem_primeFactors] at hℓ ⊢
    obtain ⟨w363775, w798715, -⟩ := hℓ
    refine ⟨w363775, ?_, hr.ne'⟩
    by_contra hnd
    obtain ⟨O, σ', h0, hI, a, ha, w713276⟩ := hR L ℓ w363775 (Int.natCast_dvd.2 w798715)
    exact w713276 (w854536 σ' (hU ℓ O σ' w363775 hnd h0 hI) a ha)
  have hS : ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ ≤ Real.log r := by
    have w211003 : ∀ ℓ ∈ r.primeFactors, ℓ ≠ 0 := fun ℓ hℓ => (Nat.prime_of_mem_primeFactors hℓ).ne_zero
    calc _ ≤ ∑ ℓ ∈ r.primeFactors, Real.log ℓ :=
          Finset.sum_le_sum_of_subset_of_nonneg w092302 fun ℓ _ _ => Real.log_natCast_nonneg ℓ
      _ = Real.log ((∏ ℓ ∈ r.primeFactors, ℓ : ℕ) : ℝ) := by
          rw [Nat.cast_prod, Real.log_prod]
          intro ℓ hℓ
          exact Nat.cast_ne_zero.2 (w211003 ℓ hℓ)
      _ ≤ Real.log r := Real.log_le_log
          (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 w211003)))
          (Nat.cast_le.2 (Nat.le_of_dvd hr (Nat.prod_primeFactors_dvd r)))
  have hS0 : 0 ≤ ∑ ℓ ∈ (discr L).natAbs.primeFactors, Real.log ℓ :=
    Finset.sum_nonneg fun ℓ _ => Real.log_natCast_nonneg ℓ
  have w661078 : 0 ≤ Real.log r := Real.log_natCast_nonneg r
  have w556428 : (0 : ℝ) ≤ N.index := Nat.cast_nonneg _
  have hcard0 : (0 : ℝ) ≤ 𝓑.card := Nat.cast_nonneg _
  have hA2 : 2 ≤ A := by linarith
  have hA1 : 1 ≤ A := by linarith
  have w770371 : Real.log r ≤ A := by linarith
  have hcard : (𝓑.card : ℝ) ≤ A := by linarith
  have hnA : (finrank ℚ L : ℝ) ≤ A := by
    have : (finrank ℚ L : ℝ) ≤ N.index := by exact_mod_cast hidx
    linarith
  have w630611 : 0 ≤ Real.log A := Real.log_nonneg hA1
  have w826553 : Real.log A ≤ A := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have w760782 : Real.log |(discr L : ℝ)| ≤ A ^ (c₂ + 1) := by
    refine (hc₂ L).trans ?_
    rw [pow_succ]
    exact mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hnA _) (hS.trans w770371) hS0 (by positivity)
  have w690953 : 0 ≤ Real.log |(discr L : ℝ)| := by
    apply Real.log_nonneg
    have : (1 : ℤ) ≤ |discr L| := Int.one_le_abs (discr_ne_zero L)
    exact_mod_cast this
  have w549531 : Real.log r' = Real.log r + Real.log |(discr L : ℝ)| + ∑ b ∈ w457693, Real.log b := by
    have e1 : ((r' : ℕ) : ℝ) = (r : ℝ) * |(discr L : ℝ)| * ∏ b ∈ w457693, (b : ℝ) := by
      rw [hr']; push_cast [Nat.cast_natAbs, Int.cast_abs]; ring
    have n1 : (r : ℝ) ≠ 0 := (Nat.cast_pos.2 hr).ne'
    have w570428 : |(discr L : ℝ)| ≠ 0 := abs_ne_zero.2 (Int.cast_ne_zero.2 (discr_ne_zero L))
    have w074350 : ∀ b ∈ w457693, (b : ℝ) ≠ 0 := fun b hb => Nat.cast_ne_zero.2 ((w037368 b).1 hb).2.1.ne'
    rw [e1, Real.log_mul (mul_ne_zero n1 w570428) (Finset.prod_ne_zero_iff.2 w074350), Real.log_mul n1 w570428,
      Real.log_prod w074350]
  have w662413 : ∑ b ∈ w457693, Real.log b ≤ 𝓑.card * (C * Real.log A) := by
    calc ∑ b ∈ w457693, Real.log b ≤ ∑ b ∈ w457693, Real.log X := Finset.sum_le_sum fun b hb =>
          Real.log_le_log (Nat.cast_pos.2 ((w037368 b).1 hb).2.1) ((w037368 b).1 hb).2.2
      _ = w457693.card * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 𝓑.card * (C * Real.log A) := by
          rw [hX, Real.log_pow]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast w108668 ▸ Finset.card_filter_le _ _)
            (mul_nonneg (Nat.cast_nonneg _) w630611)
  have w261986 : A ≤ A ^ (c₂ + 2) := by
    calc A = A ^ 1 := (pow_one A).symm
      _ ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have w320355 : A ^ (c₂ + 1) ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have w895885 : A ^ 2 ≤ A ^ (c₂ + 2) := pow_le_pow_right₀ hA1 (by omega)
  have hSig : (𝓑.card : ℝ) * (C * Real.log A) ≤ C * A ^ (c₂ + 2) := by
    calc (𝓑.card : ℝ) * (C * Real.log A) ≤ A * (C * A) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left w826553 (Nat.cast_nonneg _))
            (mul_nonneg (Nat.cast_nonneg _) w630611) (by linarith)
      _ = C * A ^ 2 := by ring
      _ ≤ C * A ^ (c₂ + 2) := mul_le_mul_of_nonneg_left w895885 (Nat.cast_nonneg _)
  have w751357 : (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 ≤
      ((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2) := by
    rw [w549531]
    push_cast
    nlinarith
  have w664804 : 0 ≤ (finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2 := by
    have := Real.log_natCast_nonneg r'
    positivity
  have hpX : (p : ℝ) ≤ X := by
    calc (p : ℝ) ≤ ((finrank ℚ L : ℝ) + Real.log |(discr L : ℝ)| + Real.log r' + 2) ^ c₁ := w700477
      _ ≤ (((5 + C : ℕ) : ℝ) * A ^ (c₂ + 2)) ^ c₁ := pow_le_pow_left₀ w664804 w751357 _
      _ = ((5 + C : ℕ) : ℝ) ^ c₁ * A ^ ((c₂ + 2) * c₁) := by rw [mul_pow, ← pow_mul]
      _ ≤ A ^ C := hCA A hA2
  refine ⟨p, v, w222260, fun h => hpr (h.trans ⟨(discr L).natAbs * ∏ b ∈ w457693, b, by rw [hr']; ring⟩),
    fun hb => hpr ((Finset.dvd_prod_of_mem (fun b : ℕ => b) ((w037368 p).2 ⟨hb, hp.pos, hpX⟩)).trans
      ⟨r * (discr L).natAbs, by rw [hr']; ring⟩), hρ, hpX⟩
end w581521.w248003
namespace w581521.w248003
open Matrix LieModule LieAlgebra w581521.L
open w608183 (w943200 w288919)
open w209888 (w579530 w831843)
open LieAlgebra.IsKilling
theorem w122095 (n : ℕ) : ∃ c ≤ n ^ n, w399838.w693945.w131293 n c := by
  exact ⟨n ^ n, le_rfl, fun L e 𝔰 _ hs hc => ⟨v855993.fin hs hc, v855993.w403806 hs hc, v855993.v814383 hs hc⟩⟩
end w581521.w248003
namespace w581521.w248003
open Matrix
theorem w756071 {w608293 : ℕ} (w774495 : w399838.w524132 w608293) (w924829 : F.w311857) (w485162 : F.w814132) (w481204 : w775030) (D : w063846) (w942729 : ∃ c ≤ w608293, w399838.w693945.w789735 D c) : ∃ c ≤ w399838.A 9 w608293, w399838.w693945.w886181 D c := by
  obtain ⟨c, _, hc⟩ := w942729
  refine ⟨((c + 1) * c + 1) * c + 1, by repeat' first | exact w399838.w693945.v381367 ‹_› | exact w399838.w693945.up ‹_› | exact w399838.w693945.w220534 w774495 (by decide) | with_reducible first | apply w399838.w693945.ad w774495 | apply w399838.w693945.v665522 w774495 | apply w399838.w693945.w857491 w774495 | apply w399838.w693945.w249014 w774495, fun y U t B h w670618 => ?_⟩
  have r := w642158 w924829 w485162 w481204 y U t B h
  exact ⟨⟨r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2, w808009 w481204 y U t B h w670618⟩, w816651 w485162 w481204 c hc y U t B h, r.2.1, r.2.2⟩
end w581521.w248003
