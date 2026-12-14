import P.M83859
import P.M95035
import P.M78420

set_option autoImplicit false
noncomputable section
namespace w581521.LT.A
open Matrix w581521.L w581521.Lie Complex
variable {n m k : ℕ} {L : w148367 n} {L' : w148367 m}

def v930430 (x : w295602 n ℤ) : w295602 n ℂ := fun i => x i
def v083616 (x : w295602 n ℚ) : w295602 n ℂ := fun i => x i
def w977481 (M : Matrix (Fin m) (Fin n) ℤ) : Matrix (Fin m) (Fin n) ℂ := M.map Int.cast
section
variable (σ : w509195) (M : Matrix (Fin m) (Fin n) ℤ)
theorem w045670 (x y : w295602 n ℤ) : v930430 (ad L ℤ x *ᵥ y) = B L (v930430 x) (v930430 y) := funext fun i => by
  simp only [v930430, w532108, ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Int.cast_sum,
    Int.cast_mul, Int.cast_id]
theorem w721392 (x y : w295602 n ℚ) : v083616 (ad L ℚ x *ᵥ y) = B L (v083616 x) (v083616 y) := funext fun i => by
  simp [v083616, w532108, ad, mulVec, dotProduct, Matrix.sum_apply]
theorem w099627 (x : w295602 n ℤ) : v930430 (M *ᵥ x) = w977481 M *ᵥ v930430 x := funext fun i => by simp [v930430, w977481, mulVec, dotProduct]
theorem w728465 (x : w295602 n ℚ) : v083616 (M.map Int.cast *ᵥ x) = w977481 M *ᵥ v083616 x := funext fun i => by simp [v083616, w977481, mulVec, dotProduct]
theorem w169012 (x : w295602 n ℝ) : v337716 (w041377 M *ᵥ x) = w977481 M *ᵥ v337716 x := funext fun i => by simp [v337716, w041377, w977481, mulVec, dotProduct]
theorem w536808 (x : w295602 n ℤ) : S σ (v930430 x) = v930430 x := funext fun _ => map_intCast σ _
theorem w111301 (x : w295602 n ℚ) : S σ (v083616 x) = v083616 x := funext fun _ => map_ratCast σ _
theorem w422004 (x : w295602 n ℂ) : S σ (w977481 M *ᵥ x) = w977481 M *ᵥ S σ x :=
  (w768181 σ x _).trans (congrArg (· *ᵥ _) (Matrix.ext fun _ _ => map_intCast σ _))
theorem w856003 (i : Fin n) : v930430 (Pi.single i 1) = Pi.single i 1 := funext fun j => by simp [v930430, Pi.single_apply]
theorem w501138 (i : Fin n) : v083616 (Pi.single i 1) = Pi.single i 1 := funext fun j => by
  by_cases h : j = i <;> simp [v083616, Pi.single_apply, h]
theorem w865829 : Function.Injective (v083616 (n := n)) := fun _ _ e => funext fun i => Rat.cast_injective (congrFun e i)
theorem w231743.w977481 {E : IntermediateField ℚ ℂ} {x : w295602 n ℂ} (h : w231743 E x) : w231743 E (w977481 M *ᵥ x) := fun i =>
  show ∑ j, (M i j : ℂ) * x j ∈ E from sum_mem fun j _ => mul_mem (intCast_mem E _) (h j)
theorem w534255 {Θ : Matrix (Fin m) (Fin n) ℂ} {W : Submodule ℂ (w295602 m ℂ)} (h : ∀ j, Θ *ᵥ Pi.single j 1 ∈ W) (x : w295602 n ℂ) :
    Θ *ᵥ x ∈ W := by
  rw [pi_eq_sum_univ' x, mulVec_sum]
  exact sum_mem fun j _ => by rw [mulVec_smul]; exact W.smul_mem _ (h j)
end

theorem w502884 {Λ : Submodule ℤ (w295602 m ℂ)} (fg : Λ.FG) (s : ∀ x ∈ Λ, ∀ y ∈ Λ, B L' x y ∈ Λ) :
    ∃ (n : ℕ) (L : w148367 n) (Θ : Matrix (Fin m) (Fin n) ℂ), (Function.Injective fun x => Θ *ᵥ v930430 x) ∧
      (∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ v930430 x = v) ∧ ∀ x y, Θ *ᵥ B L x y = B L' (Θ *ᵥ x) (Θ *ᵥ y) := by
  have : Module.Finite ℤ Λ := Module.Finite.iff_fg.2 fg
  obtain ⟨n, ⟨b⟩⟩ : ∃ n, Nonempty (Module.Basis (Fin n) ℤ Λ) := ⟨_, ⟨Module.finBasis ℤ Λ⟩⟩
  let Θ : Matrix (Fin m) (Fin n) ℂ := of fun i j => (b j).1 i
  have hΘ : ∀ x, Θ *ᵥ v930430 x = (b.equivFun.symm x).1 := fun x => funext fun i => by simp [Θ, v930430, mulVec, dotProduct, mul_comm]
  have inj : Function.Injective fun x => Θ *ᵥ v930430 x := fun x y e =>
    b.equivFun.symm.injective (Subtype.ext ((hΘ x).symm.trans (e.trans (hΘ y))))
  have la : ∀ v, v ∈ Λ ↔ ∃ x, Θ *ᵥ v930430 x = v := fun v => ⟨fun a => ⟨b.equivFun ⟨v, a⟩, by
    rw [hΘ, LinearEquiv.symm_apply_apply]⟩, fun ⟨z, e⟩ => by rw [← e, hΘ]; exact (b.equivFun.symm z).2⟩
  choose w hw using fun i j => (la _).1 (s _ (b i).2 _ (b j).2)
  obtain ⟨c, c1, c2⟩ : ∃ c : Fin n → w427199 n ℤ, (∀ i k j, c i k j = w i j k) ∧ ∀ i, Θ * w977481 (c i) = ad L' ℂ (b i).1 * Θ :=
    ⟨fun i => of fun k j => w i j k, fun _ _ _ => rfl, fun i => Matrix.ext fun p j => congrFun (hw i j) p⟩
  have w942729 : ∀ x : w295602 n ℂ, Θ * ∑ i, x i • w977481 (c i) = ad L' ℂ (Θ *ᵥ x) * Θ := fun x => by
    rw [show Θ *ᵥ x = ∑ i, x i • (b i).1 from funext fun i => by simp [Θ, mulVec, dotProduct, mul_comm]]
    simp only [w963047, w758509, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, c2]
  have can : ∀ M N : w427199 n ℤ, Θ * w977481 M = Θ * w977481 N → M = N := fun M N e => Matrix.ext fun k j =>
    congrFun (inj (a₁ := fun k => M k j) (a₂ := fun k => N k j) (funext fun p => congrFun (congrFun e p) j)) k
  refine ⟨n, ⟨c, fun i j k => ?_, fun i j => can _ _ ?_⟩, Θ, inj, la, fun x y => ?_⟩
  · rw [c1, c1]
    exact congrFun (inj (show Θ *ᵥ v930430 (w i j) = Θ *ᵥ v930430 (-w j i) by
      rw [show v930430 (-w j i) = -v930430 (w j i) from funext fun _ => Int.cast_neg _, mulVec_neg, hw, hw, v365672])) k
  · rw [show w977481 (∑ k, c i k j • c k) = ∑ k, v930430 (w i j) k • w977481 (c k) from Matrix.ext fun p q => by
      simp only [w977481, v930430, map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, ← c1 i _ j], show w977481 (c i * c j - c j * c i) = w977481 (c i) * w977481 (c j) - w977481 (c j) * w977481 (c i) from
      Matrix.ext fun p q => by simp [w977481, mul_apply], w942729, hw, w532108, w343292, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc, c2, c2, Matrix.mul_assoc, Matrix.mul_assoc]
  · rw [w532108, w532108, mulVec_mulVec y, mulVec_mulVec y, ← w942729]; rfl
theorem v152324 {Θ : Matrix (Fin m) (Fin n) ℂ} (ψ : w295602 k ℂ →ₗ[ℂ] w295602 m ℂ) (h : ∀ j, ∃ x, Θ *ᵥ v930430 x = ψ (Pi.single j 1)) :
    ∃ M : Matrix (Fin n) (Fin k) ℤ, ∀ x, Θ *ᵥ w977481 M *ᵥ x = ψ x := by
  choose w hw using h
  refine ⟨of fun i j => w j i, LinearMap.congr_fun (f := Θ.mulVecLin ∘ₗ (w977481 _).mulVecLin) ((Pi.basisFun ℂ _).ext fun j => ?_)⟩
  rw [Pi.basisFun_apply, ← hw]
  exact congrArg (Θ *ᵥ ·) (mulVec_single_one _ j)

theorem w223935 (a2 : w810138.F.w410957) {c : ℂ} (h : ∀ σ : w509195, σ c = c) : ∃ q : ℚ, (q : ℂ) = c := by
  obtain ⟨-, a, b⟩ := a2 (Rat.castHom ℂ).fieldRange (Set.countable_range (Rat.castHom ℂ)).to_subtype
  have al := a c ((Set.countable_singleton c).mono (by rintro _ ⟨σ, -, rfl⟩; exact h σ))
  have x : ∀ i, IsAlgebraic (Rat.castHom ℂ).fieldRange (![1, c] i) := Fin.forall_fin_two.2 ⟨isAlgebraic_one, al⟩
  obtain ⟨d, σ, -, -, ⟨L, _, l1, w079641⟩, s2⟩ := b (Fin 2) ![1, c] (by simp) fun i j => (x j).mul (x i).inv
  have : d ≤ 1 := Fin.subsingleton_iff_le_one.1 ⟨fun i j => s2 i j ⟨1, one_ne_zero, funext
    (Fin.forall_fin_two.2 ⟨by simp, by simp [h]⟩)⟩⟩
  obtain rfl := IntermediateField.finrank_eq_one_iff.1 (le_antisymm (l1.trans this) Module.finrank_pos)
  obtain ⟨⟨_, q, rfl⟩, e⟩ := IntermediateField.mem_bot.1 (w079641 0 1)
  exact ⟨q, e.trans (div_one c)⟩
theorem den (q : w295602 n ℚ) : ∃ (d : ℤ) (x : w295602 n ℤ), d ≠ 0 ∧ w684624 x = (d : ℚ) • q ∧ v930430 x = (d : ℂ) • v083616 q := by
  obtain ⟨⟨d, hd⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose x hx using h
  have : ∀ i, (x i : ℚ) = d * q i := fun i => (hx i).trans (zsmul_eq_mul _ _)
  exact ⟨d, x, nonZeroDivisors.ne_zero hd, funext this, funext fun i => show (x i : ℂ) = d * q i by exact_mod_cast this i⟩
theorem v467982 (a2 : w810138.F.w410957) {Θ : Matrix (Fin m) (Fin n) ℂ} (inj : Function.Injective fun x => Θ *ᵥ v930430 x) (v : w295602 n ℂ)
    (h : ∀ σ, Θ *ᵥ S σ v = 0) : v = 0 := by
  classical
  induction hn : (Finset.univ.filter fun i => v i ≠ 0).card using Nat.strong_induction_on generalizing v with | _ s ih =>
  subst hn
  refine funext fun k => by_contra fun (d : v k ≠ 0) => ?_
  have a : ∀ ρ, S ρ ((v k)⁻¹ • v) - (v k)⁻¹ • v = 0 := fun ρ => by
    refine ih _ ?_ _ (fun σ => ?_) rfl
    refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun i a => ?_).2 ⟨k, by simpa using d, fun z => ?_⟩)
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ i, fun z => (Finset.mem_filter.1 a).2
        (show ρ ((v k)⁻¹ * v i) - (v k)⁻¹ * v i = 0 by simp [z])⟩
    · exact (Finset.mem_filter.1 z).2 (show ρ ((v k)⁻¹ * v k) - (v k)⁻¹ * v k = 0 by simp [d])
    · simp only [map_sub, w768669, mulVec_sub, mulVec_smul, w589823, h, smul_zero, sub_zero]
  choose q hq using fun i => w223935 a2 (c := ((v k)⁻¹ • v) i) fun ρ => congrFun (sub_eq_zero.1 (a ρ)) i
  obtain ⟨e, x, e0, -, hx⟩ := den q
  rw [show v083616 q = (v k)⁻¹ • v from funext hq] at hx
  obtain rfl : x = 0 := inj (show Θ *ᵥ v930430 x = Θ *ᵥ v930430 0 by
    rw [hx, mulVec_smul, mulVec_smul, show Θ *ᵥ v = 0 from h (.refl ℂ), show v930430 0 = (0 : w295602 n ℂ) from funext fun _ => Int.cast_zero]
    simp)
  simpa [v930430, d, e0] using (congrFun hx k).symm

theorem w749342 {Q A B : w427199 n ℝ} (h : Q.PosDef) (e : Aᵀ * Q = -(Q * B)) (z : A ≠ 0) : (A * B).trace < 0 := by
  obtain ⟨P, P', -, i, rfl, -⟩ := w450089 h (T := 1) (by simp)
  have i' := mul_eq_one_comm.1 i
  have t : Pᵀ * P'ᵀ = 1 := by rw [← transpose_mul, i', transpose_one]
  have b : P' * B * P = -(P' * A * P)ᵀ := by
    rw [transpose_mul, transpose_mul]
    linear_combination (norm := noncomm_ring) Pᵀ * e * P - t * P' * B * P - Pᵀ * Aᵀ * P'ᵀ * i'
  have m0 : P' * A * P ≠ 0 := fun e => z (by
    linear_combination (norm := noncomm_ring) P * e * P' - i * A * P * P' - A * i)
  rw [show A * B = A * P * (P' * B * P) * P' by linear_combination (norm := noncomm_ring) -(A * i * B * P * P') - A * B * i,
    trace_mul_comm, ← mul_assoc P', ← mul_assoc P', b, mul_neg, trace_neg, neg_lt_zero]
  exact (posSemidef_self_mul_conjTranspose _).trace_nonneg.lt_of_ne' fun e =>
    m0 (trace_mul_conjTranspose_self_eq_zero_iff.1 e)

variable {J : w295602 n ℝ} {J' : w295602 m ℝ} {ι : Type} (T : Finset ι)
theorem pull {R : ι → Matrix (Fin m) (Fin n) ℝ} (h : J' ∈ w715738 L') (hm : ∀ s x, R s * ad L ℝ x = ad L' ℝ (R s *ᵥ x) * R s)
    (hj : ∀ s, R s * ad L ℝ J = ad L' ℝ J' * R s) (inj : ∀ x, (∀ s ∈ T, R s *ᵥ x = 0) → x = 0)
    (w481399 : ∀ x, ad L ℝ x = 0 → x = 0) : J ∈ w715738 L := by
  have e' : ∀ s (M : w427199 n ℝ), R s * (ad L ℝ J * M) = ad L' ℝ J' * (R s * M) := fun s M => by
    rw [← Matrix.mul_assoc, hj, Matrix.mul_assoc]
  have w368920 : ∀ s, R s * w178655 L J = w178655 L' J' * R s := fun s => by
    rw [w178655, w178655, sq, sq, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, e', hj, Matrix.mul_one,
      Matrix.one_mul, Matrix.mul_assoc]
  have s0 := fun s => (w396750 h).posSemidef.conjTranspose_mul_mul_same (R s)
  have q : (∑ s ∈ T, (R s)ᴴ * w581521.L.w814766 L' J' * R s).PosDef := by
    refine .of_dotProduct_mulVec_pos (posSemidef_sum _ fun s _ => s0 s).1 fun v v0 => ?_
    obtain ⟨j, hj⟩ := not_forall.1 (mt (inj v) v0)
    rw [sum_mulVec, dotProduct_sum]
    refine Finset.sum_pos' (fun i _ => (s0 i).dotProduct_mulVec_nonneg v) ⟨j, (Classical.not_imp.1 hj).1, ?_⟩
    have := (w396750 h).dotProduct_mulVec_pos (Classical.not_imp.1 hj).2
    rwa [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec] at this
  refine ⟨ext_iff_mulVec.2 fun v => sub_eq_zero.1 (inj _ fun s _ => ?_), .of_dotProduct_mulVec_pos ?_ fun x x0 => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, pow_three, e', e', Matrix.mul_neg, hj, ← Matrix.neg_mul, ← h.1, pow_three,
      Matrix.mul_assoc, Matrix.mul_assoc, sub_self]
  · refine (conjTranspose_eq_transpose_of_trivial _).trans ?_
    rw [transpose_neg, transpose_mul, w804354, transpose_add, transpose_one, transpose_smul, sq, transpose_mul, add_mul,
      mul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, w003932, mul_neg, ← mul_assoc, w003932, neg_mul, neg_neg, one_mul,
      mul_one, mul_assoc]
  · rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, w891079, neg_pos]
    refine w749342 q ?_ (mt (w481399 x) x0)
    change _ = -(_ * ad L ℝ (w178655 L J *ᵥ x))
    rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have t := w582246 h.1 (w178655 L' J' *ᵥ R s *ᵥ x)
    rw [v594492 h] at t
    have u : (ad L' ℝ (R s *ᵥ x))ᵀ * w581521.L.w814766 L' J' = -(w581521.L.w814766 L' J' * ad L' ℝ (w178655 L' J' *ᵥ R s *ᵥ x)) := by
      rw [w581521.L.w814766, mul_neg, neg_mul, ← mul_assoc, w003932, neg_mul, mul_assoc, mul_assoc, t]
    rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc _ (R s), hm, mulVec_mulVec, w368920, ← mulVec_mulVec,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hm, transpose_mul, Matrix.mul_assoc (R s)ᵀ, u, Matrix.mul_neg,
      Matrix.neg_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
theorem w963125 {Θ : ι → Matrix (Fin m) (Fin n) ℂ} (h : J' ∈ w715738 L') (re : ∀ s i j, star (Θ s i j) = Θ s i j)
    (hm : ∀ s x y, Θ s *ᵥ B L x y = B L' (Θ s *ᵥ x) (Θ s *ᵥ y)) (hj : ∀ s y, Θ s *ᵥ B L (v337716 J) y = B L' (v337716 J') (Θ s *ᵥ y))
    (inj : ∀ x, (∀ s ∈ T, Θ s *ᵥ x = 0) → x = 0) (w481399 : ∀ x, (∀ y, B L x y = 0) → x = 0) : J ∈ w715738 L := by
  have e : ∀ s x, v337716 ((Θ s).map Complex.re *ᵥ x) = Θ s *ᵥ v337716 x := fun s x =>
    (w801708 _ x).trans (congrArg (· *ᵥ _) (Matrix.ext fun i j => conj_eq_iff_re.1 (re s i j)))
  exact pull T (R := fun s => (Θ s).map Complex.re) h
    (fun s x => ext_iff_mulVec.2 fun v => w369817 (by simp only [← mulVec_mulVec, e, w442634, hm]))
    (fun s => ext_iff_mulVec.2 fun v => w369817 (by simp only [← mulVec_mulVec, e, w442634, hj]))
    (fun x a => w369817 (inj _ fun s b => (e s x).symm.trans (congrArg v337716 (a s b)))) fun x a => w369817 (w481399 _ fun y => by
      rw [w532108, w108612, a, Matrix.map_zero _ ofReal_zero, zero_mulVec])

variable {W : Submodule ℂ (w295602 n ℂ)} (h : J ∈ w715738 L) (a : ∀ w ∈ W, S w391106 w ∈ W) (b : ∀ w ∈ W, B L (v337716 J) w ∈ W)
include h a b
open scoped ComplexOrder in
theorem v253188 : ∀ w ∈ W, (∀ x ∈ W, w ⬝ᵥ w825663 L ℂ *ᵥ x = 0) → w = 0 := fun w m z => by_contra fun d => by
  have p := ((w444814 h.2).dotProduct_mulVec_pos (w699584 (σ := w391106) d)).ne'
  have e : (-(w825663 L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))).map ofReal = -(w825663 L ℂ * (1 + (2 : ℂ) • ad L ℂ (v337716 J) ^ 2)) := by
    rw [w325980, w108612, two_smul, two_smul]
    change ofRealHom.mapMatrix _ = _
    simp only [map_neg, map_mul, map_add, map_pow, map_one]; rfl
  rw [show star (S w391106 w) = w from w566658 w, e, neg_mulVec, ← mulVec_mulVec, dotProduct_neg, add_mulVec, one_mulVec, smul_mulVec, sq,
    ← mulVec_mulVec, ← w532108, ← w532108, z _ (add_mem (a w m) (W.smul_mem _ (b _ (b _ (a w m))))), neg_zero] at p
  exact p rfl
theorem v989340 (s : Lie.Sub L W) {z : w295602 n ℂ} (c : ∀ w ∈ W, B L z w ∈ W) : ∃ u ∈ W, ∀ w ∈ W, B L (z - u) w = 0 := by
  obtain ⟨u, u1, w780697⟩ := w582146 W (v253188 h a b) z
  refine ⟨u, u1, fun w d => v253188 h a b _ (by rw [map_sub, LinearMap.sub_apply]; exact sub_mem (c w d) (s u u1 w d)) fun x e => ?_⟩
  rw [v365672, neg_dotProduct, w532108, w519622, neg_neg]
  exact w780697 _ (s w d x e)

end w581521.LT.A
