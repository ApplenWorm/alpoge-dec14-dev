import P.M36025
import P.M09199
import P.M64580
import P.M59711

set_option autoImplicit false
noncomputable section
namespace w228282.w642562.K
open Matrix Complex w810138
open w810138.w527224 (v574918 v657442 v458770 v229546 w977481 w590911)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 w357067 w418758 w488775 w497977 w538570)
open MvPolynomial (aeval)
variable {g r M m : ℕ}

theorem w674952 {A : Type} [CommRing A] (j φ : A →+* ℂ) (hj : Function.Injective j) (w : A) (h1 : j w ≠ 0)
    (h2 : φ w ≠ 0) : ∃ (A' : Subring ℂ) (ψ : A' →+* ℂ),
      (∀ x, (∀ O : ValuationSubring ℂ, (∀ a, j a ∈ O) → (j w)⁻¹ ∈ O → x ∈ O) → x ∈ A') ∧ ∀ a, val ψ (j a) = φ a := by
  let R := Localization.Away w
  let j' : R →+* ℂ := IsLocalization.Away.lift w (g := j) h1.isUnit
  let φ' : R →+* ℂ := IsLocalization.Away.lift w (g := φ) h2.isUnit
  have e1 : ∀ a, j' (algebraMap A R a) = j a := IsLocalization.Away.lift_eq w _
  have e2 : ∀ a, φ' (algebraMap A R a) = φ a := IsLocalization.Away.lift_eq w _
  let w721339 : R →+* w250134.IC (Set.range j') := j'.codRestrict _ fun x => w250134.w521119.2 fun O h => h _ ⟨x, rfl⟩
  obtain ⟨ψ, hψ⟩ := w250134.w632775.ext _ _ ℂ w721339 φ' (fun b => by
    obtain ⟨Q, hQ, h0⟩ := (w250134.w563759 j').1 b.2
    exact ⟨Q, hQ, Subtype.ext ((Polynomial.hom_eval₂ Q w721339 (w250134.IC _).subtype _).trans h0)⟩) fun x hx => by
      obtain ⟨n, a, h⟩ := IsLocalization.Away.surj w x
      have a1 := congrArg j' h
      have a2 := congrArg φ' h
      rw [map_mul, show j' x = 0 from congrArg Subtype.val hx, zero_mul, e1, ← map_zero j] at a1
      rw [map_mul, map_pow, e2, e2, ← hj a1, map_zero] at a2
      exact (mul_eq_zero.1 a2).resolve_right (pow_ne_zero n h2)
  refine ⟨_, ψ, fun x hx => w250134.w521119.2 fun O h => hx O (fun a => h _ ⟨_, e1 a⟩) (h _ ⟨IsLocalization.Away.invSelf w, ?_⟩),
    fun a => by rw [← e1, ← e2]; exact (w250134.v013988 ψ (w721339 _)).trans (RingHom.congr_fun hψ _)⟩
  have := congrArg j' (IsLocalization.Away.mul_invSelf (S := R) w)
  rw [map_mul, e1, map_one] at this
  exact eq_inv_of_mul_eq_one_right this

theorem w215329 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {a : Γ} (h0 : 0 < a) (h1 : a ≤ 1) {k Y : ℕ} (h : k ≤ Y) :
    a ^ Y * a⁻¹ ^ k ≤ 1 :=
  (mul_le_mul' (pow_le_pow_of_le_one zero_le' h1 h) le_rfl).trans_eq (by rw [← mul_pow, mul_inv_cancel₀ h0.ne', one_pow])

theorem w869851 {l : ℕ} (hl : 0 < l) (k : ℤ) (O : ValuationSubring ℂ) : w977481 (2 * l) k ∈ O :=
  (O.valuation_le_one_iff _).1 ((pow_eq_one_iff_of_nonneg zero_le' (n := 32 * l ^ 2) (by positivity)).1 (by
    rw [← map_pow, w123882 hl, map_one])).le

theorem w413804 (w419095 : w055004) (tr : w975152) (r : ℕ) : ∃ E : ℕ, ∀ g M m (c₀ : w529675 g M), 4 ∣ M → 0 < M → ∀ T₁ ∈ w982834 g r,
    w228282.co M T₁ (none, c₀) ≠ 0 → ∀ (σ 𝕃 : Type) [Field 𝕃] [CharZero 𝕃] (T : σ → 𝕃) (ξ : Fin m → 𝕃) (j : 𝕃 →+* ℂ)
    (x : w247873 g r M → Fin m) (w : 𝕃) (N X D Y : ℕ), (∀ c, j (ξ (x c)) = F.v343061 (w228282.co M) (none, c₀) T₁ c) → 0 < N →
    N ≤ 2 ^ X → (∀ i, w357067 T (N * ξ i) X (2 ^ X)) → w ≠ 0 → w357067 T w 1 1 → 0 < D →
    (∃ U, w161086 U ∧ ∀ c ∈ U, ∃ f, w418758 f D (2 ^ D) ∧ ξ (x c) * aeval ξ f = w ^ X) → (D + g + X) * E ≤ Y →
    ∀ (L : ℕ) (a : v574918 (g + r)) (y : 𝕃), 0 < L → ∑ j, |a (.inr (Fin.natAdd g j))| ≤ 4 * L * r → j y = w204465 L c₀ T₁ a →
    (2 * N) ^ Y * w ^ Y * y ∈ w455416 T ∧ w357067 T (w * ((2 * N) ^ Y * w ^ Y * y)) (Y + 1 + X * Y) (2 ^ ((2 * X + 3) * Y)) := by
  obtain ⟨e, w991681⟩ := w991681 w419095 tr
  obtain ⟨e', gb⟩ := v536558 w419095 tr
  refine ⟨(e + e') * (r ^ 2 + 1), ?_⟩
  rintro g M m c₀ h4 hM T₁ hT n0 σ 𝕃 _ _ T ξ j x w N X D Y hx w314287 w015879 hξ w579066 hw w109557 ⟨U, hU, inv⟩ hY L a y hL ha hy
  have w500984 : j w ≠ 0 := (map_ne_zero j).2 w579066
  have ja : ∀ f : MvPolynomial (Fin m) ℤ, j (aeval ξ f) = w059768 (fun i => j (ξ i)) f := fun f =>
    MvPolynomial.comp_aeval_apply ξ j.toIntAlgHom f
  have pos : ∀ (O : ValuationSubring ℂ) {z : ℂ}, z ≠ 0 → 0 < O.valuation z := fun O z h =>
    zero_lt_iff.2 (O.valuation.ne_zero_iff.2 h)
  have w966260 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 w314287.ne'
  have vb := fun (O : ValuationSubring ℂ) (h1 : ∀ i, j (N * ξ i) ∈ O) (h2 : j w ∈ O) => by
    have w747348 : 1 ≤ (O.valuation N)⁻¹ := (one_le_inv₀ (pos O w966260)).2 (w250134.w868482 _ N)
    have w583709 : 1 ≤ (O.valuation (j w))⁻¹ ^ X :=
      one_le_pow₀ ((one_le_inv₀ (pos O w500984)).2 ((O.valuation_le_one_iff _).2 h2))
    have w462446 : ∀ i, O.valuation (j (ξ i)) ≤ (O.valuation N)⁻¹ := fun i => by
      rw [← mul_one (O.valuation N)⁻¹, le_inv_mul_iff₀ (pos O w966260), ← map_mul, ← map_natCast j, ← map_mul]
      exact (O.valuation_le_one_iff _).2 (h1 i)
    exact w991681 g r M c₀ h4 hM T₁ hT n0 L hL O ((O.valuation N)⁻¹ ^ D * (O.valuation (j w))⁻¹ ^ X)
      (one_le_mul (one_le_pow₀ w747348) w583709) (fun c => hx c ▸ (w462446 _).trans
        ((le_self_pow₀ w747348 w109557.ne').trans (le_mul_of_one_le_right' w583709))) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, w160708⟩ := inv c hc
      rw [mul_comm (_ ^ D), mul_assoc, inv_pow _ X, le_inv_mul_iff₀ (pow_pos (pos O w500984) X), mul_one, ← map_pow,
        ← map_pow j, ← w160708, map_mul j, map_mul, hx, mul_comm, ja]
      exact mul_le_mul' (w250134.w746376 w747348 w462446 (w250134.w172155.v527400 _ _ _ _ sf).1) le_rfl⟩
  rw [add_mul e, mul_add, add_mul, add_mul, add_mul, add_mul] at hY
  generalize hE : e * (r ^ 2 + 1) = E at hY
  generalize w745764 : e' * (r ^ 2 + 1) = E' at hY
  have w328238 : (2 * N) ^ Y * w ^ Y * y ∈ w455416 T := w250134.w034976.2 fun O hO => by
    obtain ⟨O, rfl⟩ := w557246.w281723 j O
    have h2 : j w ∈ O := w250134.w034976.1 hw.1 _ hO
    have := (vb O (fun i => w250134.w034976.1 (hξ i).1 _ hO) h2 _ r (w065923 M ha)).1
    rw [w202543 hM, hE, ← hy] at this
    rw [ValuationSubring.mem_comap, ← O.valuation_le_one_iff]
    simp only [map_mul, map_pow, mul_pow, map_natCast, map_ofNat j, ← pow_mul] at this ⊢
    refine (mul_le_mul' le_rfl this).trans (le_of_eq_of_le (by ac_rfl) (mul_le_one' (mul_le_one'
      (w215329 (pos O two_ne_zero) ((O.valuation_le_one_iff _).2 (ofNat_mem O 2)) (show g * E ≤ Y by omega))
      (w215329 (pos O w966260) (w250134.w868482 _ N) (show D * E ≤ Y by omega)))
      (w215329 (pos O w500984) ((O.valuation_le_one_iff _).2 h2) (show X * E ≤ Y by omega))))
  refine ⟨w328238, mul_mem hw.1 w328238, fun φ ρ r1 r2 => ?_⟩
  by_cases w085608 : val φ w = 0
  · rw [w250134.v939105 φ hw.w564880 (w250134.w727165 w328238), w085608, zero_mul, norm_zero]; positivity
  obtain ⟨A, ψ, mem, hψ⟩ := w674952 (j.comp (w377109 T).subtype) φ (j.injective.comp Subtype.val_injective) ⟨w, hw.w564880⟩ w500984
    (by rwa [← w250134.w273828])
  replace hψ : ∀ b ∈ w377109 T, j b ∈ A ∧ val ψ (j b) = val φ b := fun b hb =>
    ⟨mem _ fun O h _ => h ⟨b, hb⟩, (hψ ⟨b, hb⟩).trans (w250134.w273828 φ hb).symm⟩
  have w702372 : 0 < M * L := Nat.mul_pos hM hL
  have one : ∀ (O : ValuationSubring ℂ), (∀ b : w377109 T, j b ∈ O) → (j w)⁻¹ ∈ O → ∀ a : v574918 (g + r), w204465 (M * L) c₀ T₁ a ∈ O ∧
      ∃ m : v574918 g, 1 ≤ O.valuation (w204465 (M * L) c₀ T₁ (a + ((M * L : ℕ) : ℤ) • v504839 m)) := fun O h1 h2 a => by
    have u : ∀ n : ℕ, n ≠ 0 → O.valuation n = 1 := fun n hn => w250134.w475784 (Nat.cast_ne_zero.2 hn) (natCast_mem O n)
      (by simpa using h1 ⟨_, w250134.w058158 T (n : ℚ)⁻¹⟩)
    have := vb O (fun i => h1 ⟨_, (hξ i).w564880⟩) (h1 ⟨w, hw.w564880⟩) a (∑ j, |a (.inr (Fin.natAdd g j))|).toNat
      ((Int.self_le_toNat _).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast (by omega : 1 ≤ 4 * (M * L)))))
    simp only [u N w314287.ne', show O.valuation 2 = 1 by exact_mod_cast u 2 two_ne_zero,
      w250134.w475784 w500984 (h1 ⟨w, hw.w564880⟩) h2, inv_one, one_pow, one_mul] at this
    exact ⟨(O.valuation_le_one_iff _).1 this.1, this.2⟩
  have w871664 : ∀ a, w204465 (M * L) c₀ T₁ a ∈ A := fun a => mem _ fun O h1 h2 => (one O h1 h2 a).1
  have w714578 : ∀ i, ξ i ∈ w377109 T := fun i => w250134.w818435 w314287 (hξ i).w564880
  have t0 : 0 < ‖val φ w‖ := norm_pos_iff.2 w085608
  have t1 : ‖val φ w‖ ≤ ρ := by simpa using hw.2 φ ρ r1 r2
  have w704652 : 1 ≤ 2 ^ X * ρ ^ X := one_le_mul_of_one_le_of_one_le (w538570 X) (one_le_pow₀ r1)
  have w113818 : ∀ i, ‖val φ (ξ i)‖ ≤ 2 ^ X * ρ ^ X := fun i => (w250134.v570682 φ w314287 (w714578 i)).trans ((hξ i).2 φ ρ r1 r2)
  obtain ⟨ω, w641236, hω⟩ : ∃ ω, 1 ≤ ω ∧ ω * ‖val φ w‖ = ρ := ⟨_, (one_le_div t0).2 t1, div_mul_cancel₀ _ t0.ne'⟩
  obtain ⟨B, hB⟩ : ∃ B : NNReal, (B : ℝ) = 2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X := ⟨⟨_, by positivity⟩, rfl⟩
  have w553221 : 2 ^ X * ρ ^ X ≤ B := hB ▸ ((le_self_pow₀ w704652 w109557.ne').trans (le_mul_of_one_le_left (by positivity) (w538570 D))).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ w641236))
  have := (gb g r M c₀ h4 hM T₁ hT n0 L hL NNReal (fun z => ‖val ψ z‖₊) A (2 ^ g) B (one_le_pow₀ one_le_two)
    (NNReal.coe_le_coe.1 (w704652.trans w553221)) w871664 (fun k => by
      have w470140 := mem _ fun O _ _ => w869851 w702372 k O
      exact ⟨w470140, NNReal.eq (norm_eq_one_of_pow_eq_one (n := 32 * (M * L) ^ 2)
        (by rw [← w250134.v855644 ψ w470140, w123882 w702372, w250134.v511997]) (by positivity))⟩)
    (fun p hp q hq => by simp only [w250134.v939105 ψ hp hq, nnnorm_mul]) (fun p hp f hf e => by
      obtain ⟨i, hi⟩ := Finite.exists_max fun i => ‖val ψ (f i)‖₊
      have := congrArg (fun z => ‖val ψ z‖₊) e
      simp only [show (2 : ℂ) ^ g = (2 ^ g : ℕ) by push_cast; rfl, w250134.v939105 ψ (natCast_mem A _) hp, w250134.v009364,
        w250134.v082918 ψ _ fun i _ => hf i, nnnorm_mul, Complex.nnnorm_natCast] at this
      refine ⟨i, le_of_mul_le_mul_left (this.trans_le ((nnnorm_sum_le _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun k _ => hi k).trans_eq ?_))) (by positivity)⟩
      simp [pow_add, mul_assoc]) (fun a => by
      obtain ⟨O, h1, h2⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker ψ) (RingHom.ker_ne_top ψ)
      obtain ⟨m, hm⟩ := (one O (fun b => h1 (hψ b b.2).1) (h1 (mem _ fun _ _ h => h)) a).2
      exact ⟨m, fun h => absurd (O.mem_nonunits_iff.1 (h2 ⟨⟨_, w871664 _⟩,
        (w250134.w273828 ψ (w871664 _)).symm.trans (nnnorm_eq_zero.1 h), rfl⟩)) (not_lt.2 hm)⟩)
    (fun c => NNReal.coe_le_coe.1 (by rw [← hx, (hψ _ (w714578 _)).2]; exact (w113818 _).trans w553221)) ⟨U, hU, fun c hc => by
      obtain ⟨f, sf, w160708⟩ := inv c hc
      have := congrArg (fun z => ‖val φ z‖) w160708
      simp only [w250134.v939105 φ (w714578 _) (w250134.w713358 _ w714578 f), w250134.w921950 φ w714578, w250134.v855644 φ hw.w564880, norm_mul,
        norm_pow] at this
      rw [← NNReal.coe_le_coe, ← hx, (hψ _ (w714578 _)).2, NNReal.coe_mul, hB, coe_nnnorm, NNReal.coe_one]
      refine (one_le_pow₀ r1 (n := X)).trans ?_
      conv_lhs => rw [← hω, mul_pow, ← this, ← mul_assoc, mul_comm, ← mul_assoc]
      gcongr
      exact sf _ _ w704652 w113818⟩ _ r (w065923 M ha)).1
  have w989778 := w871664 ((M : ℤ) • a)
  rw [w202543 hM, ← hy] at this w989778
  rw [w745764, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_pow, NNReal.coe_mul, hB, NNReal.coe_pow, NNReal.coe_two] at this
  have w929975 : w * (((2 * N) ^ Y : ℕ) * w ^ Y) ∈ w377109 T := mul_mem hw.w564880 (mul_mem (natCast_mem _ _) (pow_mem hw.w564880 Y))
  rw [← (hψ _ (mul_mem hw.w564880 (w250134.w727165 w328238))).2, show w * ((2 * N) ^ Y * w ^ Y * y) = w * (((2 * N) ^ Y : ℕ) * w ^ Y) * y
    by push_cast; ring, map_mul, w250134.v939105 ψ (hψ _ w929975).1 w989778, (hψ _ w929975).2, w250134.v939105 φ hw.w564880 (mul_mem (natCast_mem _ _)
    (pow_mem hw.w564880 Y)), w250134.v939105 φ (natCast_mem _ _) (pow_mem hw.w564880 Y), w250134.v855644 φ hw.w564880, w250134.v009364, norm_mul,
    norm_mul, norm_mul, norm_pow, Complex.norm_natCast]
  have a1 : (((2 * N) ^ Y : ℕ) : ℝ) ≤ (2 * 2 ^ X) ^ Y := by exact_mod_cast Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 w015879) Y
  have a2 : (2 ^ D * (2 ^ X * ρ ^ X) ^ D * ω ^ X * 2 ^ g) ^ E' ≤ 2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y := by
    generalize 2 ^ X * ρ ^ X = β at w704652
    simp only [mul_pow, ← pow_mul]
    gcongr <;> first | exact one_le_two | omega
  calc _ ≤ ‖val φ w‖ * ((2 * 2 ^ X) ^ Y * ‖val φ w‖ ^ Y) * (2 ^ Y * (2 ^ X * ρ ^ X) ^ Y * ω ^ (Y + 1) * 2 ^ Y) :=
        mul_le_mul (by gcongr) (this.trans a2) (norm_nonneg _) (by positivity)
    _ = 2 ^ ((2 * X + 3) * Y) * ((ω * ‖val φ w‖) ^ (Y + 1) * ρ ^ (X * Y)) := by ring
    _ = _ := by rw [hω, ← pow_add]

end w228282.w642562.K
