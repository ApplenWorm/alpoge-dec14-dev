import P.M17130
import P.M02833

set_option autoImplicit false
noncomputable section
namespace w810138.w527224.w459039
open w810138.w250134 MvPolynomial Filter Topology

theorem w791833 {σ ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} {D : ℕ} {B : ℝ} (h : ∀ i, w418758 (f i) D B) :
    w418758 (∏ i ∈ s, f i) (s.card * D) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w418758.v122109
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm, pow_succ']
    exact (h a).mul ih

def w196036 (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ →+* MvPolynomial (Option (Fin n)) ℂ :=
  (MvPolynomial.map (Int.castRingHom ℂ)).comp (rename (finSuccEquiv n)).toRingHom
theorem w400821 (n : ℕ) : Function.Injective (w196036 n) :=
  (map_injective _ Int.cast_injective).comp (rename_injective _ (finSuccEquiv n).injective)
theorem w602764 {n : ℕ} (t : Fin (n + 1) → ℂ) : (eval (w364621 t)).comp (w196036 n) = w059768 t :=
  ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [w196036, w364621]

theorem w228561 (w042049 : w250134.w645496) (h3 : w250134.w478572) (w739387 : w250134.w771909) : w588512 := by
  intro n q
  refine ⟨q + 4, ?_⟩
  intro L _ _ _ T hT κ _ b N e Y hq hY h
  classical
  have := hT.isAlgebraic_field
  have one : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
  let s : κ → MvPolynomial (Fin (n + 1)) ℤ := fun k => (N k : MvPolynomial (Fin (n + 1)) ℤ) * X 0 ^ e k
  have w541482 : ∀ {F : Type} [Field F] (t : Fin (n + 1) → F) k, w059768 t (s k) = N k * t 0 ^ e k := fun t k => by simp [s]
  have s0 : ∀ k, s k ≠ 0 := fun k => mul_ne_zero (Nat.cast_ne_zero.2 (h k).1.ne') (pow_ne_zero _ (X_ne_zero _))
  have w821985 : ∀ k, (N k * T 0 ^ e k : L) ∈ v436134 T := fun k => mul_mem (natCast_mem _ _) (pow_mem (w176578 T 0) _)
  set u : κ → L := fun k => N k * T 0 ^ e k * b k with hu
  have du : ∀ k, w250134.v957260 T (u k) ≤ Y := fun k => by
    refine le_trans ?_ (h k).2.2
    unfold w250134.v957260
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := v436134 T) (b k))
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem ((IntermediateField.adjoin (v436134 T) {b k}).algebraMap_mem ⟨_, w821985 k⟩)
         (IntermediateField.mem_adjoin_simple_self _ _)))
  choose p pm pd w855738 _ using fun k => h3 _ L T hT (u k) (h k).2.1.1
  choose Δ w024994 w619764 w434650 w726089 using fun k => (w739387 _ L T hT (u k) Y _ one (h k).2.1).2
  obtain ⟨a₀, J, w683407, w513829⟩ := (w042049 _ (∏ k, Δ k) 0 0 0).2.2 (Finset.prod_ne_zero_iff.2 fun k _ => w024994 k)
  have w847787 : J ≠ 0 := fun h => w513829 (h ▸ dvd_zero _)
  have w228538 : ∀ k, Δ k ∣ X 0 ^ a₀ * J := fun k => w683407 ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  let a := a₀ + ∑ k, e k * (Y + 1)
  have w986238 : ∀ k, e k * (Y + 1) + a₀ ≤ a := fun k => by
    have := Finset.single_le_sum (f := fun k => e k * (Y + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have sd : ∀ k, w196036 n (s k) ∣ w196036 n (X 0) ^ e k := fun k => by
    have : IsUnit (w196036 n (N k)) := by
      rw [map_natCast, ← map_natCast (C : ℂ →+* _)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (h k).1.ne')).map _
    simp only [s]
    rw [map_mul, map_pow, this.mul_left_dvd]
  have w641148 : ∀ k i, i ≤ Y + 1 → w196036 n (s k) ^ i * w196036 n (Δ k) ∣ w196036 n (X 0 * J) ^ (a + 1) := fun k i hi => by
    refine (mul_dvd_mul (pow_dvd_pow_of_dvd (sd k) i) (map_dvd _ (w228538 k))).trans ?_
    rw [map_mul, map_mul, map_pow, ← pow_mul, ← mul_assoc, ← pow_add, mul_pow]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) (dvd_pow_self _ (by omega))
    have := Nat.mul_le_mul_left (e k) hi
    have := w986238 k
    omega
  have fs : ∀ k, w196036 n (s k) ≠ 0 := fun k => (map_ne_zero_iff _ (w400821 n)).2 (s0 k)
  have nd : ∀ k, (Polynomial.C (w196036 n (s k)) * Polynomial.X).natDegree = 1 := fun k =>
    Polynomial.natDegree_C_mul_X _ (fs k)
  let w721339 : MvPolynomial (Fin (n + 1)) ℤ →+* w377109 T := (w059768 T).codRestrict _ (w713358 _ (w113124 T))
  have ev : ∀ k (x : w377109 T), ((((p k).map w721339).eval x : w377109 T) : L) = Polynomial.aeval (x : L) (minpoly (v436134 T) (u k)) ∧
      (((Polynomial.derivative ((p k).map w721339)).eval x : w377109 T) : L) =
        Polynomial.aeval (x : L) (Polynomial.derivative (minpoly (v436134 T) (u k))) := fun k x => by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, ← w855738,
      Polynomial.derivative_map, Polynomial.derivative_map]
    simp only [Polynomial.eval_map]
    exact ⟨Polynomial.hom_eval₂ _ w721339 (w377109 T).subtype x, Polynomial.hom_eval₂ _ w721339 (w377109 T).subtype x⟩
  have w022064 : ∀ k, ((p k).map w721339).eval ⟨u k, (h k).2.1.w564880⟩ = 0 := fun k =>
    Subtype.ext ((ev k _).1.trans (minpoly.aeval _ _))
  refine ⟨J, a, ⟨fun k => ((p k).map (w196036 n)).comp (Polynomial.C (w196036 n (s k)) * Polynomial.X),
    w196036 n (X 0 * J) ^ (a + 1), pow_ne_zero _ ((map_ne_zero_iff _ (w400821 n)).2 (mul_ne_zero (X_ne_zero _) w847787)),
    fun k => ?_, fun k => ?_⟩, w513829, ?_, rfl, fun k => ?_, fun φ k y hy => ?_, fun g k hg => ?_⟩
  · rw [Polynomial.leadingCoeff_comp (by rw [nd]; exact one_ne_zero), ((pm k).map _).leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C_mul_X, (pm k).natDegree_map, pd]
    exact (Dvd.intro _ rfl).trans (w641148 k _ ((du k).trans (Nat.le_succ _)))
  · obtain ⟨A, B, hAB⟩ := w726089 k (p k) (w855738 k)
    obtain ⟨c, hc⟩ := w641148 k 1 (by omega)
    have := congrArg (fun r => (r.map (w196036 n)).comp (Polynomial.C (w196036 n (s k)) * Polynomial.X)) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp] at this
    refine ⟨Polynomial.C c * Polynomial.C (w196036 n (s k)) * (A.map (w196036 n)).comp (Polynomial.C (w196036 n (s k)) * Polynomial.X),
      Polynomial.C c * (B.map (w196036 n)).comp (Polynomial.C (w196036 n (s k)) * Polynomial.X), ?_⟩
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, Polynomial.derivative_map, hc, pow_one,
      Polynomial.C_mul, Polynomial.C_mul, ← this]
    ring
  · have w747348 : ∀ k, w418758 (Δ k) (Y ^ 4) (2 ^ Y ^ 4) := fun k => by
      have d2 : w250134.v957260 T (u k) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (du k) 2
      have y2 : Y + 1 ≤ Y ^ 2 := by nlinarith
      have := Nat.mul_le_mul y2 d2
      refine (w619764 k).mono (by nlinarith) ?_
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have w583709 : Fintype.card κ * Y ^ 4 ≤ Y ^ (q + 4) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (hq.trans (Nat.lt_pow_self (by omega)).le)
    refine (w042049 _ J _ _ 0).2.1 a₀ (w683407 ▸ (w791833 Finset.univ w747348).mono w583709 ?_)
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two w583709
  · simp only []
    rw [Polynomial.natDegree_comp, nd, mul_one, (pm k).natDegree_map, pd]; exact du k
  · have e1 : φ.comp w721339 = w059768 fun i => val φ (T i) := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      rw [w576856, aeval_X, w273828 φ (w113124 T i)]; exact congrArg φ (Subtype.ext (aeval_X (R := ℤ) T i))
    have e2 := congrArg φ (w022064 k)
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, e1, ← w273828 φ (h k).2.1.w564880, ← hy, map_zero] at e2
    have w694113 : eval (w364621 fun i => val φ (T i)) (w196036 n (s k)) = N k * val φ (T 0) ^ e k :=
      (RingHom.congr_fun (w602764 _) _).trans (w541482 _ k)
    simp only [w468798.w634623, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_map, w602764, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, w694113]
    rwa [Polynomial.eval_map]
  · have w129223 : g (u k) ∈ w377109 T := w132351 (g : L →+* L) (w521144 g) (h k).2.1.w564880
    have w884060 : g (u k) - u k = (g (b k) - b k) * (N k * T 0 ^ e k) := by
      simp only [hu, map_mul, map_natCast, map_pow, w521144]; ring
    have w586492 : g (u k) - u k ≠ 0 := by
      rw [w884060, ← w541482]; exact mul_ne_zero (sub_ne_zero.2 hg) ((w042532 hT.1).v164908 (s0 k))
    obtain ⟨c, hc⟩ := ((p k).map w721339).binomExpansion ⟨u k, (h k).2.1.w564880⟩ (⟨_, w129223⟩ - ⟨u k, (h k).2.1.w564880⟩)
    rw [add_sub_cancel, w022064] at hc
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [(ev k _).1, (ev k _).2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero] at hc'
    have w309973 : w250134.w301269 T (u k) = -(c * (g (u k) - u k)) :=
      mul_right_cancel₀ w586492 (by unfold w250134.w301269; linear_combination -hc')
    obtain ⟨b', hb', w779527⟩ := w434650 k
    obtain ⟨r, hr⟩ := w228538 k
    have w033666 := congrArg (w059768 T) hr
    simp only [map_mul, map_pow, w576856, aeval_X] at w033666
    refine ⟨-(w059768 T (s k * r * X 0 * J ^ a₀) * c * b'), neg_mem (mul_mem (mul_mem (w713358 _ (w113124 T) _) c.2) hb'.w564880),
      a₀ + 1, ?_⟩
    rw [w309973, w884060] at w779527
    simp only [map_mul, map_pow, w541482]
    simp only [w576856, aeval_X]
    linear_combination (aeval T r * T 0 * aeval T J ^ a₀) * w779527 - (T 0 * aeval T J ^ a₀) * w033666

end w810138.w527224.w459039
