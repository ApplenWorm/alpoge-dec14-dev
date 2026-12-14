import P.M04187
import P.M48751
import P.M71453
import P.M50398
import P.M23190

noncomputable section
namespace w439130.V.w121505
open MvPolynomial w439130.V.w618655 w439130.V.v817492
open w439130.V.w214750.v126221 (subst)
open w439130.w966260.w930355 (w526300)
open Fintype (card)

namespace w032948

theorem w981588 {α β : Type} (f : α → β) (P : MvPolynomial α ℤ) {l : β} (hl : ∀ k, f k ≠ l) :
    pderiv l (rename f P) = 0 := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | mul_X p k hp => simp [Derivation.leibniz, hp, pderiv_X, Pi.single_apply, hl k]

theorem w077290 {α β : Type} {f : α → β} (hf : Function.Injective f) (P : MvPolynomial α ℤ) :
    w526300 (rename f P) = w526300 P := by
  classical
  unfold w526300
  rw [support_rename_of_injective hf, Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  exact Finset.sum_congr rfl fun m _ => by rw [coeff_rename_mapDomain f hf]

theorem w586498 {τ : Type} {g g' : ℕ} {P : MvPolynomial τ ℤ} (h : v992012 g P) (hg : g ≤ g') : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem w069882 {τ : Type} {g g' : ℕ} {P : Polynomial (MvPolynomial τ ℤ)} (h : w596923 g P)
    (hg : g ≤ g') : w596923 g' P :=
  ⟨h.1.trans hg, fun k => w586498 (h.2 k) hg⟩

theorem v341076 {γ ι K : Type} [Field K] [CharZero K] (c : γ → K) (T : ι → K) (ϑ : K)
    {W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)} (w295639 : W.Monic) (w547309 : w930919 c T ϑ W = 0)
    (w159613 : w439130.V.w972680.v896987 c T ϑ W) : w930919 c T ϑ (Polynomial.derivative W) ≠ 0 := by
  intro h
  have hn : 1 ≤ W.natDegree := by
    by_contra h0
    have w537358 : W = 1 := w295639.natDegree_eq_zero.1 (by omega)
    subst w537358
    simp [w930919] at w547309
  have := w159613 _ (Polynomial.degree_derivative_lt w295639.ne_zero) h (W.natDegree - 1)
  rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hn, w295639.coeff_natDegree, one_mul] at this
  simp only [w021680, map_add, map_natCast, map_one] at this
  norm_cast at this

theorem w866610 {ι : Type} [Fintype ι] (φ : ι → MvPolynomial ι ℤ) {a D : ℕ} (hι : card ι ≤ a) (w200276 : a ≤ D)
    (hD : ∀ o, (φ o).totalDegree ≤ D) : card (w712465.v919210 φ) ≤ (D + 1) ^ (a + 1) := by
  classical
  rw [Fintype.card_sigma]
  calc ∑ o, card (φ o).support ≤ ∑ _o : ι, (D + 1) ^ a := Finset.sum_le_sum fun o _ => by
        rw [Fintype.card_coe]
        exact (w712465.w797177 _ (hD o)).trans (Nat.pow_le_pow_right (Nat.succ_pos D) hι)
    _ = card ι * (D + 1) ^ a := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ ≤ (D + 1) * (D + 1) ^ a := Nat.mul_le_mul_right _ (by omega)
    _ = (D + 1) ^ (a + 1) := by ring

theorem w020156 {τ : Type} {X D : ℕ} (hX : 1 ≤ X) {P : MvPolynomial τ ℤ} (hP : w526300 P ≤ X ^ D) (m : τ →₀ ℕ) :
    w351061.ht ((P.coeff m : ℤ) : ℚ) ≤ D * Real.log X := by
  have h1 : (P.coeff m).natAbs ≤ X ^ D := by
    by_cases hm : m ∈ P.support
    · exact (Finset.single_le_sum (f := fun m => (P.coeff m).natAbs) (fun _ _ => Nat.zero_le _) hm).trans hP
    · simp [notMem_support_iff.mp hm]
  have := w749950.w385536 _ (X ^ D) (Nat.one_le_pow _ _ (by omega)) h1
  rwa [Nat.cast_pow, Real.log_pow] at this

theorem w717837 (w350180 : w575420) (a L D g : ℕ) (hD : D = size (L + w353121 a 2))
    (hg : g = (D + 1) ^ (a + 1) * 2 ^ (a + 2)) : (w522146 a)^[729] g * (g * D + 2) ≤ size (L + 2 * w353121 a 2) := by
  have hD0 : D ≤ 2 ^ 2 ^ (L + w353121 a 2) := le_of_eq hD
  have hD1 : D + 1 ≤ 2 ^ 2 ^ (L + w353121 a 2 + 1) := w712465.w890159 hD0 Nat.one_le_two_pow
  have w838079 : (D + 1) ^ (a + 1) ≤ 2 ^ 2 ^ (L + w353121 a 2 + 1 + (a + 1)) :=
    w712465.w044034 hD1 Nat.lt_two_pow_self.le
  have w536068 : 2 ^ (a + 2) ≤ 2 ^ 2 ^ (L + w353121 a 2 + a + 2) :=
    (Nat.pow_le_pow_right two_pos Nat.lt_two_pow_self.le).trans (w712465.w834081 (by omega))
  have hg1 : g ≤ 2 ^ 2 ^ (L + w353121 a 2 + a + 2 + 1) := by
    rw [hg]; exact w712465.w003590 (w838079.trans (w712465.w834081 (by omega))) w536068
  have w105040 : D ≤ 2 ^ 2 ^ (L + w353121 a 2 + a + 2 + 1) := hD0.trans (w712465.w834081 (by omega))
  have w003901 : g * D ≤ 2 ^ 2 ^ (L + w353121 a 2 + a + 2 + 1 + 1) := w712465.w003590 hg1 w105040
  have h2 : 2 ≤ 2 ^ 2 ^ (L + w353121 a 2 + a + 2 + 1 + 1) :=
    (w712465.w742445 2).trans (w712465.w834081 (by omega))
  have w987545 : g * D + 2 ≤ 2 ^ 2 ^ (L + w353121 a 2 + a + 2 + 1 + 1 + 1) := w712465.w890159 w003901 h2
  have ha : a ≤ 2 ^ 2 ^ (L + w353121 a 2 + a + 2 + 1) :=
    (w712465.w742445 a).trans (w712465.w834081 (by omega))
  have w535100 : a + g ≤ 2 ^ 2 ^ (L + w353121 a 2 + a + 2 + 1 + 1) := w712465.w890159 ha hg1
  have w454730 : a + g + 2 ≤ 2 ^ 2 ^ (L + w353121 a 2 + a + 2 + 1 + 1 + 1) := w712465.w890159 w535100 h2
  have w354342 : (a + 11) ^ (2 * 729) ≤ 2 ^ ((a + 4) * 1458) := by
    rw [show 2 * 729 = 1458 by norm_num, pow_mul]
    refine Nat.pow_le_pow_left ?_ _
    have : a < 2 ^ a := Nat.lt_two_pow_self
    have h : 2 ^ (a + 4) = 16 * 2 ^ a := by rw [pow_add]; ring
    omega
  have w571671 : (w522146 a)^[729] g ≤ 2 ^ 2 ^ (L + w353121 a 2 + a + 2 + 1 + 1 + 1 + (a + 4) * 1458) :=
    ((w350180 a).2.1 729 g).trans (w712465.w044034 w454730 w354342)
  have hfin := w712465.w003590 w571671 (w987545.trans (w712465.w834081 (by omega)))
  refine hfin.trans (w712465.w834081 ?_)
  have hc : w353121 a 2 = (1000 * (a + 1)) ^ 2 := rfl
  have key : 1459 * a + 5838 ≤ w353121 a 2 := by rw [hc]; nlinarith
  omega

end w032948

open w032948 in
theorem w440672 : w032948 := by
  classical
  intro w350180 hgen hreg w578199 w484628 F σ _ _ _ _ 𝒢 a X L s r e j ξ hR hU hξ
  have hX : 2 ≤ X := hR.2.2.1
  have hsa : 𝒢.s ≤ a := hR.1
  have w073567 : a ≤ L := hR.2.1
  obtain ⟨-, w572827, hsum, -⟩ := hreg F 𝒢 a X L
  let y : Fin s → 𝒢.K := 𝒢.T ∘ j
  have hind : AlgebraicIndependent ℚ y := 𝒢.basis.1.comp j j.injective
  have w319710 : ∀ b, 𝒢.w799124 X L (y b) := fun b => (w572827 hX).2 _
  have w197245 : ∀ f : 𝒢.K, ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ b, d (y b) = 0) → d f = 0 := by
    intro f d hd
    have h0 : ∀ i, d (𝒢.T i) = 0 := fun i => by simpa [y] using hd (j.symm i)
    rw [hsum d]
    simp [h0]
  choose P hPs hP0 w513159 using fun l : σ ⊕ Fin r =>
    (w578199 F 𝒢 (Fin s) y).2 a X L (ξ l) hR hind w319710 (hU.2 l).1 (w197245 (ξ l))
  let v : σ ⊕ Fin r → Option (Fin s) → σ ⊕ Fin r := fun l o => o.elim l fun b => Sum.inl (e b)
  have w041178 : ∀ l, ξ ∘ v l = fun o : Option (Fin s) => o.elim (ξ l) y := by
    intro l; funext o
    rcases o with _ | b
    · rfl
    · exact congrFun hξ b
  let e' : Fin s ↪ σ ⊕ Fin r := ⟨fun b => Sum.inl (e b), fun b b' h => e.injective (Sum.inl_injective h)⟩
  have hxe : ξ ∘ e' = 𝒢.T ∘ j := funext fun b => congrFun hξ b
  let T : Finset (σ ⊕ Fin r) := Finset.univ.map e'
  have w422795 : ∀ l, l ∉ T → Function.Injective (v l) := by
    intro l hl o o' h
    have hl' : ∀ b, Sum.inl (e b) ≠ l := fun b hb => hl (Finset.mem_map.2 ⟨b, Finset.mem_univ _, hb⟩)
    rcases o with _ | b <;> rcases o' with _ | b'
    · rfl
    · exact (hl' b' h.symm).elim
    · exact (hl' b h).elim
    · exact congrArg some (e.injective (Sum.inl_injective h))
  let φ : σ ⊕ Fin r → MvPolynomial (σ ⊕ Fin r) ℤ := fun l => if l ∈ T then 0 else rename (v l) (P l)
  have hφ : ∀ l, l ∉ T → φ l = rename (v l) (P l) := fun l hl => if_neg hl
  have hcast : ∀ (Q : MvPolynomial (σ ⊕ Fin r) ℤ), aeval ξ (map (Int.castRingHom ℚ) Q) = aeval ξ Q := by
    intro Q; rw [← algebraMap_int_eq, aeval_map_algebraMap]
  have w135205 : ∀ l, l ∉ T → aeval ξ (φ l) = 0 := fun l hl => by
    rw [hφ l hl, aeval_rename, w041178 l]; exact hP0 l
  have w477607 : ∀ l, l ∉ T → aeval ξ (pderiv l (φ l)) ≠ 0 := by
    intro l hl h0
    have key : pderiv l (rename (v l) (P l)) = rename (v l) (pderiv none (P l)) := pderiv_rename (w422795 l hl) none (P l)
    rw [hφ l hl, key, aeval_rename, w041178 l] at h0
    apply w513159 l
    have hmem : ∀ o : Option (Fin s), o.elim (ξ l) y ∈ 𝒢.z.A := by
      rintro (_ | b)
      · exact (hU.2 l).1.1
      · exact 𝒢.mem _
    have := (w921950 𝒢.z (fun o : Option (Fin s) => o.elim (ξ l) y) hmem (pderiv none (P l))).2
    rw [h0, v767216] at this
    exact this.symm
  have w836756 : ∀ i, i ∉ T → ∀ l, l ≠ i → l ∉ T → pderiv l (φ i) = 0 := by
    intro i hi l hli hl
    rw [hφ i hi]
    refine w981588 _ _ fun o => ?_
    rcases o with _ | b
    · exact Ne.symm hli
    · exact fun h => hl (Finset.mem_map.2 ⟨b, Finset.mem_univ _, h⟩)
  have w553300 : w991101 T (fun i => map (Int.castRingHom ℚ) (φ i)) ξ := by
    refine ⟨fun i hi => ?_, fun w hw hrel => ?_⟩
    · dsimp only
      rw [hcast]; exact w135205 i hi
    · funext l
      by_cases hl : l ∈ T
      · exact hw l hl
      · have h := hrel l hl
        dsimp only at h
        rw [Finset.sum_eq_single l] at h
        · rw [pderiv_map, hcast] at h
          exact (mul_eq_zero.1 h).resolve_right (w477607 l hl)
        · intro l' _ hl'
          by_cases w356522 : l' ∈ T
          · rw [hw l' w356522, zero_mul]
          · rw [pderiv_map, hcast, w836756 l hl l' hl' w356522, map_zero, mul_zero]
        · intro h'; exact absurd (Finset.mem_univ l) h'
  obtain ⟨D, hD⟩ : ∃ D, D = size (L + w353121 a 2) := ⟨_, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g, g = (D + 1) ^ (a + 1) * 2 ^ (a + 2) := ⟨_, rfl⟩
  have hι : card (σ ⊕ Fin r) ≤ a := hU.1
  have w200276 : a ≤ D := w073567.trans ((v986156 L).trans (by rw [hD]; exact w666759 (by omega)))
  have w795580 : ∀ o, (φ o).totalDegree ≤ D := by
    intro o
    by_cases ho : o ∈ T
    · simp [φ, ho]
    · rw [hφ o ho]; exact (totalDegree_rename_le _ _).trans ((hPs o).1.trans hD.symm.le)
  have hnorm : ∀ o, w526300 (φ o) ≤ X ^ D := by
    intro o
    by_cases ho : o ∈ T
    · simp [φ, ho, w526300]
    · rw [hφ o ho, w077290 (w422795 o ho), hD]; exact (hPs o).2
  have hcard : card (w712465.v919210 φ) ≤ g :=
    (w866610 φ hι w200276 w795580).trans (by rw [hg]; exact Nat.le_mul_of_pos_right _ (by positivity))
  have w180760 : card (σ ⊕ Fin r) ≤ 2 ^ (a + 2) :=
    hι.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)))
  have w700477 : ∀ o, v992012 g (w712465.w630204 φ o) := fun o =>
    w586498 (w712465.w341570 φ a D w180760 o (w795580 o))
      (by rw [hg]; exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _))
  have w789220 : w991101 (Finset.univ.map e')
      (fun i => subst (fun k => (w712465.v716576 φ k : ℚ)) (w712465.w630204 φ i)) ξ := by
    simp only [w712465.w857879]; exact w553300
  have w187652 : AlgebraicIndependent ℚ (ξ ∘ e') := by rw [hxe]; exact hind
  obtain ⟨γ', hγ', c', w403562, θ, W, B, A, w915272, hθ, w703229, w287275, w914168, w295639, hlast⟩ :=
    hgen a g s ℚ 𝒢.K (w712465.v919210 φ) (σ ⊕ Fin r) (fun k => (w712465.v716576 φ k : ℚ)) e'
      (fun l => w712465.w630204 φ l) ξ hι hcard w700477 w789220 w187652
  obtain ⟨w547309, w159613, hB0, hAx⟩ := hlast
  generalize hG : (w522146 a)^[729] g = G at w915272 hθ w703229 w287275 w914168
  have w846333 := w717837 w350180 a L D g hD hg
  rw [hG] at w846333
  have hN : G ≤ size (L + 2 * w353121 a 2) := le_trans (Nat.le_mul_of_pos_right _ (by omega)) w846333
  have w046760 : w930919 (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (w021680 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) W = 0 := by
    rw [← hxe]; exact w547309
  have w855199 : w439130.V.w972680.v896987 (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j)
      (w021680 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) W := by
    rw [← hxe]; exact w159613
  have w632791 : w930919 (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (w021680 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) B ≠ 0 := by
    rw [← hxe]; exact hB0
  have w049447 : ∀ l, w930919 (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (w021680 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) B * ξ l =
      w930919 (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j) (w021680 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) (A l) := by
    rw [← hxe]; exact hAx
  have w345303 : 1 ≤ 2 * Real.log X := by
    have h2 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) (by exact_mod_cast hX)
    have := Real.log_two_gt_d9
    linarith
  have w823810 : 0 ≤ Real.log X := by linarith
  have w687996 : ∑ k, w351061.ht ((w712465.v716576 φ k : ℤ) : ℚ) ≤ g * D * Real.log X := by
    calc ∑ k, w351061.ht ((w712465.v716576 φ k : ℤ) : ℚ) ≤ ∑ _k : w712465.v919210 φ, (D : ℝ) * Real.log X :=
          Finset.sum_le_sum fun k _ => w020156 (by omega) (hnorm k.1) k.2
      _ = card (w712465.v919210 φ) * ((D : ℝ) * Real.log X) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ g * ((D : ℝ) * Real.log X) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (mul_nonneg (Nat.cast_nonneg _) w823810)
      _ = g * D * Real.log X := by ring
  have h1 : 1 + ∑ k, w351061.ht ((w712465.v716576 φ k : ℤ) : ℚ) ≤ ((g * D + 2 : ℕ) : ℝ) * Real.log X := by
    have e1 : ((g * D + 2 : ℕ) : ℝ) * Real.log X = g * D * Real.log X + 2 * Real.log X := by push_cast; ring
    rw [e1]; linarith
  have h2 : (G : ℝ) * (((g * D + 2 : ℕ) : ℝ) * Real.log X) ≤ (size (L + 2 * w353121 a 2) : ℝ) * Real.log X := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast w846333) w823810
  have w774704 : ∀ k, w351061.ht (c' k) ≤ (size (L + 2 * w353121 a 2) : ℝ) * Real.log X := fun k =>
    (w915272.2.2 k).trans (le_trans (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2)
  have w529176 : 𝒢.w799124 X (L + 3 * w353121 a 2) (w021680 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) := by
    have h := w484628 F γ' (σ ⊕ Fin r) 𝒢 a X (L + 2 * w353121 a 2) c' ξ θ hsa (by omega) hX (by omega)
      (w915272.2.1.trans hN) w774704 (fun l => 𝒢.w781718 (by omega) le_rfl (by omega) (hU.2 l).1) (w586498 hθ hN)
    rwa [show L + 2 * w353121 a 2 + w353121 a 2 = L + 3 * w353121 a 2 by ring] at h
  have w218222 : ∀ l, ξ l ≠ 0 := fun l h => (hU.2 l).2 (by rw [h]; exact v767216 𝒢.z)
  have w721131 : ∀ l, w156643.v724479 (⟨W, B, A, w295639⟩ : w156643 γ' s (σ ⊕ Fin r)) (algebraMap ℚ 𝒢.K ∘ c') (𝒢.T ∘ j)
      (w021680 (algebraMap ℚ 𝒢.K ∘ c') ξ θ) l = ξ l := fun l => by
    show w930919 _ _ _ (A l) / w930919 _ _ _ B = ξ l
    rw [← w049447 l, mul_div_cancel_left₀ _ w632791]
  refine ⟨γ', hγ', ⟨W, B, A, w295639⟩, c', w021680 (algebraMap ℚ 𝒢.K ∘ c') ξ θ,
    ⟨w915272.2.1.trans hN, w069882 w703229 hN, w069882 w287275 hN, fun l => w069882 (w914168 l) hN,
      fun _ => ⟨by simp, by simp⟩⟩, w774704, w529176,
    ⟨hind, w855199, ⟨w046760, v341076 _ _ _ w295639 w046760 w855199, fun l => by rw [w721131 l]; exact w218222 l⟩,
      funext w721131⟩, fun ρ hρ => w720699.w304258 _ ρ c' e ξ _ w187652 w159613 w547309 hB0 hAx hρ⟩

end w439130.V.w121505
