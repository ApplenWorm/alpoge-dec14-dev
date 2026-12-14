import P.M07877
import P.M53298
import P.M99042
import P.M07006
import P.M50798
import P.M12028
import P.M80639

namespace E291425.w771794
open MvPolynomial NumberField Height w439130.V w387988.w167031
noncomputable section

theorem v950857 {R K F : Type} [CommRing R] [Field K] [Field F] (ψ : R →+* K) (ev : R →+* F)
    (h : ∀ p, ψ p = 0 → ev p = 0) :
    ∃ z : v294081 K F, ∀ u a b, ev b ≠ 0 → u * ψ b = ψ a → u ∈ z.A ∧ z.val u = ev a / ev b := by
  let A : Subring K :=
    { carrier := {u | ∃ a b, ev b ≠ 0 ∧ u * ψ b = ψ a}
      mul_mem' := by
        rintro u u' ⟨a, b, hb, e⟩ ⟨a', b', hb', e'⟩
        exact ⟨a * a', b * b', by simp [hb, hb'], by rw [map_mul, map_mul, ← e, ← e']; ring⟩
      one_mem' := ⟨1, 1, by simp, by simp⟩
      add_mem' := by
        rintro u u' ⟨a, b, hb, e⟩ ⟨a', b', hb', e'⟩
        exact ⟨a * b' + a' * b, b * b', by simp [hb, hb'], by simp only [map_mul, map_add, ← e, ← e']; ring⟩
      zero_mem' := ⟨0, 1, by simp, by simp⟩
      neg_mem' := by
        rintro u ⟨a, b, hb, e⟩
        exact ⟨-a, b, hb, by rw [map_neg, ← e, neg_mul]⟩ }
  choose n d hd hn using fun u : A => u.2
  have key : ∀ (u : A) a b, ev b ≠ 0 → u * ψ b = ψ a → ev (n u) / ev (d u) = ev a / ev b := fun u a b hb e => by
    have := h (n u * b - a * d u) (by rw [map_sub, map_mul, map_mul, ← e, ← hn]; ring)
    rw [map_sub, map_mul, map_mul, sub_eq_zero] at this
    exact (div_eq_div_iff (hd u) hb).2 this
  let φ : A →+* F :=
    { toFun := fun u => ev (n u) / ev (d u)
      map_one' := (key 1 1 1 (by simp) (by simp)).trans (by simp)
      map_zero' := (key 0 0 1 (by simp) (by simp)).trans (by simp)
      map_mul' := fun u u' => (key _ (n u * n u') (d u * d u') (by simp [hd]) (by
        rw [map_mul, map_mul, ← hn, ← hn, Subring.coe_mul]; ring)).trans (by rw [map_mul, map_mul, div_mul_div_comm])
      map_add' := fun u u' => (key _ (n u * d u' + d u * n u') (d u * d u') (by simp [hd]) (by
        simp only [map_mul, map_add, ← hn, Subring.coe_add]; ring)).trans (by
        rw [div_add_div _ _ (hd u) (hd u'), map_add, map_mul, map_mul, map_mul]) }
  refine ⟨⟨A, φ⟩, fun u a b hb e => ?_⟩
  have hu : u ∈ A := ⟨a, b, hb, e⟩
  exact ⟨hu, (dif_pos hu).trans (key ⟨u, hu⟩ a b hb e)⟩

theorem w261796 (b : w704041 ℚ 2) {L : Type} [CommRing L] [Algebra ℚ L] {y : Fin 3 → L} (hy : y 0 = 1)
    (h : aeval y b ≠ 0) : ∃ b' : w704041 ℚ 2, w042895 b' ∧
      ∀ (L : Type) [CommRing L] [Algebra ℚ L] (x : Fin 3 → L), x 0 = 1 → aeval x b' = aeval x b := by
  have h1 : ∀ (L : Type) [CommRing L] [Algebra ℚ L] (x : Fin 3 → L), x 0 = 1 → aeval x (∑ i ∈ Finset.range
      (b.totalDegree + 1), X 0 ^ (b.totalDegree - i) * homogeneousComponent i b) = aeval x b := fun L _ _ x hx => by
    conv_rhs => rw [← sum_homogeneousComponent b]
    simp only [map_sum, map_mul, map_pow, aeval_X, hx, one_pow, one_mul]
  refine ⟨_, (w042895.w647353 (m := b.totalDegree) (IsHomogeneous.sum _ _ _ fun i hi => ?_) fun h0 => h ?_).1, h1⟩
  · have := (isHomogeneous_X_pow (R := ℚ) (0 : Fin 3) (b.totalDegree - i)).mul (homogeneousComponent_isHomogeneous i b)
    rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))] at this
  · rw [← h1 L y hy, h0, map_zero]

def v511422 (p : Fin 2 → w704041 ℚ 2) : w704041 ℚ 2 := pderiv 1 (p 0) * pderiv 2 (p 1) - pderiv 2 (p 0) * pderiv 1 (p 1)

def w527511 {L : Type} [Field L] [Algebra ℚ L] (x : Fin 3 → L) (p : Fin 2 → w704041 ℚ 2) : L :=
  aeval x (v511422 p) / aeval x (p 0 * p 1)

theorem w320561 (hV : w389554 Set.univ fun C L => C * (1 + L)) {B : Type} [Fintype B] (p : B → Fin 2 → w704041 ℚ 2) :
    ∃ G : w704041 ℚ 2, w042895 G ∧ ∀ (F : Type) [Field F] [NumberField F], ∃ c : ℝ, ∀ x : Fin 3 → F, x 0 = 1 →
      aeval x G ≠ 0 → ∀ (a : InfinitePlace F → B) (b : FinitePlace F → B), (∀ v, w527511 x (p (a v)) ≠ 0) →
        (∀ w, w527511 x (p (b w)) ≠ 0) →
          w449595 (fun β => w527511 x (p β)) (fun β i => aeval x (p β i)) a b ≤ logHeight x + c := by
  classical
  obtain ⟨K, _, _, ψ, hψ⟩ := w180034 2 ⊥ Ideal.isPrime_bot
  obtain ⟨w107538, w197245⟩ := w590821 w020257
    w084045 w366368 K ψ hψ
  have hinj : ∀ q, ψ q = 0 → q = 0 := fun q h => Ideal.mem_bot.1 (hψ.1 ▸ h)
  obtain ⟨y, hy⟩ : ∃ y : Fin 3 → K, y = fun i => ψ (Fin.cons (α := fun _ => MvPolynomial (Fin 2) ℚ) 1 X i) := ⟨_, rfl⟩
  have w253539 : y 0 = 1 := by simp [hy]
  have w660904 : ∀ j : Fin 2, y j.succ = ψ (X j) := fun j => by simp [hy]
  have w994600 : ∀ q, aeval y (rename Fin.succ q) = ψ q := fun q => by
    rw [aeval_rename, show y ∘ Fin.succ = fun j => ψ (X j) from funext w660904, ← comp_aeval_apply, aeval_X_left_apply]
  have hD : ∀ (j : Fin 2) (q : w704041 ℚ 2), w107538 j (aeval y q) = aeval y (pderiv j.succ q) := fun j q => by
    induction q using MvPolynomial.induction_on with
    | C c => rw [aeval_C, Derivation.map_algebraMap, pderiv_C, map_zero]
    | add q q' h h' => simp only [map_add, h, h']
    | mul_X q i h =>
      have : w107538 j (y i) = aeval y (pderiv j.succ (X i : w704041 ℚ 2)) := by
        cases i using Fin.cases with
        | zero => rw [w253539, Derivation.map_one_eq_zero, pderiv_X_of_ne (Fin.succ_ne_zero j).symm, map_zero]
        | succ i =>
          rw [w660904, w197245]
          split_ifs with e
          · rw [e, pderiv_X_self, map_one]
          · rw [pderiv_X_of_ne fun e' => e (Fin.succ_injective _ e').symm, map_zero]
      simp only [map_mul, Derivation.leibniz, map_add, aeval_X, h, this, smul_eq_mul]
  let P : w351061.Pair :=
    { K := K, M := 2, x := y, x_zero := w253539
      x_ne := Fin.cases (w253539 ▸ one_ne_zero) fun j h => X_ne_zero j (hinj _ ((w660904 j).symm.trans h))
      w501751 := eq_top_iff.2 ((w366368 2 ⊥ K ψ hψ).symm.le.trans
        (IntermediateField.adjoin.mono _ _ _ (by rintro _ ⟨j, rfl⟩; exact ⟨j.succ, w660904 j⟩)))
      n := 2, w107538 := w107538, r := 1, g := fun _ => 1, deg := fun _ => 0
      homogeneous := fun _ => isHomogeneous_one _ _
      proper := ⟨0, by rw [map_one]; exact one_ne_zero⟩ }
  have w513829 : ∀ q : Fin 2 → w704041 ℚ 2, P.w965591 (fun i => aeval y (q i)) = w527511 y q := fun q => by
    change (Matrix.of fun i j : Fin 2 => w107538 j (aeval y (q i)) / aeval y (q i)).det = _
    simp only [Matrix.det_fin_two, Matrix.of_apply, hD, w527511, v511422, map_sub, map_mul, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]
    ring
  have w713276 : ∀ {L : Type} [Field L] [Algebra ℚ L] {x : Fin 3 → L} {q : Fin 2 → w704041 ℚ 2}, w527511 x q ≠ 0 →
      ∀ i, aeval x (q i) ≠ 0 := fun h => by
    have := (div_ne_zero_iff.1 h).2
    rw [map_mul] at this
    exact Fin.forall_fin_two.2 (mul_ne_zero_iff.1 this)
  obtain ⟨G, hG⟩ := hV P {β // w527511 y (p β) ≠ 0} (fun β i => aeval y (p β i)) (fun β => w713276 β.2)
    (fun β => (w513829 _).symm ▸ β.2) 1 one_pos
  choose n d hd hn using hψ.2
  obtain ⟨G', hG', w107972⟩ := w261796 (∏ g ∈ G, rename Fin.succ (d g)) w253539 (by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun g _ => (w994600 _).symm ▸ hd g)
  refine ⟨G', hG', fun F _ _ => ?_⟩
  obtain ⟨c, hc⟩ := hG _ (Set.mem_univ (Module.finrank ℚ F))
  refine ⟨c * (1 + Real.log |(discr F : ℝ)|), fun x hx w895189 a b ha hb => ?_⟩
  have w441061 : ∀ q : w704041 ℚ 2, aeval y q = 0 → aeval x q = 0 := fun q h => by
    have e : x = fun i => aeval (x ∘ Fin.succ) (Fin.cons (α := fun _ => MvPolynomial (Fin 2) ℚ) 1 X i) :=
      funext (Fin.cases (by simp [hx]) fun j => by simp)
    rw [hy, ← comp_aeval_apply] at h
    rw [e, ← comp_aeval_apply, hinj _ h, map_zero]
  obtain ⟨z, hz⟩ := v950857 (aeval y : w704041 ℚ 2 →ₐ[ℚ] K).toRingHom (aeval x : w704041 ℚ 2 →ₐ[ℚ] F).toRingHom w441061
  replace hz : ∀ u (a b : w704041 ℚ 2), aeval x b ≠ 0 → u * aeval y b = aeval y a →
    u ∈ z.A ∧ z.val u = aeval x a / aeval x b := hz
  have w922698 : ∀ q : w704041 ℚ 2, aeval y q ∈ z.A ∧ z.val (aeval y q) = aeval x q := fun q => by
    simpa using hz (aeval y q) q 1
  have hgen : ∀ β, w527511 x (p β) ≠ 0 → w527511 y (p β) ≠ 0 := fun β h =>
    div_ne_zero (mt (w441061 _) (div_ne_zero_iff.1 h).1) (mt (w441061 _) (div_ne_zero_iff.1 h).2)
  have hzJ : ∀ β, w527511 x (p β) ≠ 0 → z.val (w527511 y (p β)) = w527511 x (p β) := fun β h =>
    (hz _ _ _ (div_ne_zero_iff.1 h).2 (div_mul_cancel₀ _ (div_ne_zero_iff.1 (hgen β h)).2)).2
  rw [w107972 F x hx, map_prod] at w895189
  have key := hc F rfl z (fun g hg => (hz g (rename Fin.succ (n g)) _ (Finset.prod_ne_zero_iff.1 w895189 g hg) (by
      rw [w994600, w994600]
      exact (eq_div_iff (hd g)).1 (hn g))).1)
    (fun q => by simpa using (w922698 (C q)).1) (fun v => ⟨a v, hgen _ (ha v)⟩) fun w => ⟨b w, hgen _ (hb w)⟩
  have hx' : (fun i => z.val (P.x i)) = x := funext fun i => by simpa using (w922698 (X i)).2
  rw [hx', one_mul] at key
  refine le_trans (le_of_eq ?_) key
  simp only [w449595, w513829, hzJ _ (ha _), hzJ _ (hb _), (w922698 _).2]
  congr!

end
end E291425.w771794
