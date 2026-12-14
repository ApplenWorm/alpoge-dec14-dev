import P.M30141
import P.M55077
section

noncomputable section
namespace w403962.w560503
open w439130 w439130.v447140.v804606
open _root_.NumberField Matrix

namespace w546112

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem w823990 (w : InfinitePlace K) (k : ℤ) : w (k : K) = |(k : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

theorem w163429 (v : FinitePlace K) (a : K) : 0 ≤ v a := by
  rw [← FinitePlace.norm_embedding_eq]
  exact norm_nonneg _

theorem w789708 (v : FinitePlace K) (k : ℤ) : v (k : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (k : 𝓞 K)
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  simpa using h

omit [NumberField K] in
theorem w872995 {n : ℕ} (w : InfinitePlace K) (x : Fin n → ℤ) :
    w467041 w (fun i => (x i : K)) = w646365 x := by
  unfold w467041 w646365
  simp only [w823990]

theorem w467318 {α : Type} {g : α → ℝ} (h0 : ∀ a, 0 ≤ g a)
    (h1 : ∀ a, g a ≤ 1) : ∏ᶠ a, g a ≤ 1 := by
  by_cases hs : (Function.mulSupport g).Finite
  · rw [finprod_eq_prod g hs]
    exact Finset.prod_le_one₀ (fun a _ => h0 a) (fun a _ => h1 a)
  · rw [finprod_of_infinite_mulSupport hs]

theorem w569285 {n : ℕ} (x : Fin n → ℤ) :
    w126728 (fun i => (x i : K)) ≤ w646365 x ^ Module.finrank ℚ K := by
  have hS : 0 ≤ w646365 x := Real.iSup_nonneg fun i => abs_nonneg _
  have hfin : ∏ᶠ v : FinitePlace K, w369295 v (fun i => (x i : K)) ≤ 1 :=
    w467318 (fun v => Real.iSup_nonneg fun i => w163429 v _)
      fun v => Real.iSup_le (fun i => w789708 v (x i)) zero_le_one
  have hinf : ∏ w : InfinitePlace K, w467041 w (fun i => (x i : K)) ^ w.mult =
      w646365 x ^ Module.finrank ℚ K := by
    simp only [w872995]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  unfold w126728
  rw [hinf]
  exact mul_le_of_le_one_right (pow_nonneg hS _) hfin

theorem w965765 {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    w126728 x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem w288273 {ι : Type} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    Height.mulHeight (Sum.elim x (-x)) = Height.mulHeight x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i⟩
  have hx' : Sum.elim x (-x) ≠ 0 := Function.ne_iff.mpr ⟨.inl i, by simpa using hi⟩
  rw [Height.mulHeight_eq hx, Height.mulHeight_eq hx']
  have H (v : AbsoluteValue K ℝ) : ⨆ j, v (Sum.elim x (-x) j) = ⨆ i, v (x i) := by
    refine le_antisymm (ciSup_le fun j => ?_)
      (ciSup_le fun i => Finite.le_ciSup_of_le (Sum.inl i) le_rfl)
    cases j with
    | inl i => exact Finite.le_ciSup_of_le i le_rfl
    | inr i => simpa using Finite.le_ciSup_of_le (f := fun i => v (x i)) i le_rfl
  congr <;> ext1 v
  · exact H v
  · exact H v.val

theorem w905500 (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (φ τ : M →+* ℂ) : ∃ g : M ≃ₐ[ℚ] M, ∀ a, φ (g a) = τ a := by
  let Φ : (M ≃ₐ[ℚ] M) → (M →+* ℂ) := fun g => φ.comp (g : M →+* M)
  have hinj : Function.Injective Φ := by
    intro g₁ g₂ h
    ext a
    exact φ.injective (by simpa [Φ] using RingHom.congr_fun h a)
  have hcard : Nat.card (M ≃ₐ[ℚ] M) = Nat.card (M →+* ℂ) := by
    rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, NumberField.Embeddings.card]
  obtain ⟨g, hg⟩ := ((Nat.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩).2 τ
  exact ⟨g, fun a => by simpa [Φ] using RingHom.congr_fun hg a⟩

theorem w902627 {n : ℕ} (hn : 2 ≤ n) {x : Fin n → K} (hx : x ≠ 0) :
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ v818239 y ≤ v818239 x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j₀, w095346⟩ := exists_ne i₀
  let X : (Fin n ⊕ Fin n) ⊕ Unit → K := Sum.elim (Sum.elim x (-x)) 0
  let φ : Fin n → (Fin n ⊕ Fin n) ⊕ Unit := fun k =>
    if k = i₀ then .inl (.inl j₀) else if k = j₀ then .inl (.inr i₀) else .inr ()
  let u : Fin n → K := Pi.single i₀ (x j₀) - Pi.single j₀ (x i₀)
  have hu : u = X ∘ φ := by
    funext k
    simp only [u]
    by_cases h1 : k = i₀
    · rw [h1]
      have hφ : φ i₀ = .inl (.inl j₀) := by simp [φ]
      rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne w095346.symm, sub_zero]
      rfl
    · by_cases h2 : k = j₀
      · rw [h2]
        have hφ : φ j₀ = .inl (.inr i₀) := by simp [φ, w095346]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne w095346, zero_sub]
        rfl
      · have hφ : φ k = .inr () := by simp [φ, h1, h2]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_of_ne h1,
          Pi.single_eq_of_ne h2, sub_zero]
        rfl
  have hu0 : u ≠ 0 := by
    intro h
    have h2 := congrFun h j₀
    simp [u, w095346] at h2
    exact hi₀ h2
  refine ⟨u, hu0, ?_, ?_⟩
  · simp only [u]
    rw [sub_dotProduct, single_dotProduct, single_dotProduct]
    ring
  · have hmul : Height.mulHeight u ≤ Height.mulHeight x := by
      rw [hu]
      calc Height.mulHeight (X ∘ φ) ≤ Height.mulHeight X := Height.mulHeight_comp_le φ X
        _ = Height.mulHeight (Sum.elim x (-x)) := Height.mulHeight_sumElim_zero_eq _
        _ = Height.mulHeight x := w288273 hx
    unfold v818239
    rw [w965765 hu0, w965765 hx]
    exact div_le_div_of_nonneg_right (Real.log_le_log (Height.mulHeight_pos _) hmul)
      (Nat.cast_nonneg _)

theorem w411566 (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t e : ℕ)
    (he : e ≤ d.factorial)
    {w652651 hy hL' hL w271337 w396564 : ℝ} (hz : w652651 ≤ e * hy + Real.log e)
    (hyh : hy ≤ A n (R * e) e t * (1 + hL' + w271337)) (w139581 : hL' ≤ hL) (w863646 : 0 ≤ hL')
    (w809421 : 0 ≤ w271337) (w696391 : w271337 ≤ C d * (1 + w396564)) (hDF : 0 ≤ w396564) :
    w652651 ≤ w255117 A C n R d t * (1 + hL + w396564) := by
  have w262360 : 0 ≤ hL := w863646.trans w139581
  have w819175 : (0 : ℝ) ≤ C d := Nat.cast_nonneg _
  have hB1 : 1 ≤ 1 + hL + w396564 := by linarith
  have w190359 : 0 ≤ 1 + hL' + w271337 := by linarith
  have w004137 : 1 + hL' + w271337 ≤ ((C d : ℝ) + 1) * (1 + hL + w396564) := by
    nlinarith [mul_nonneg w819175 w262360]
  have he1 : (e : ℝ) ≤ d.factorial := by exact_mod_cast he
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have w010422 : (A n (R * e) e t : ℝ) ≤
      ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.single_le_sum (f := fun e' => (A n (R * e') e' t : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
  have w022392 : (0 : ℝ) ≤ ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.sum_nonneg fun i _ => by positivity
  have w737676 : (0 : ℝ) ≤ d.factorial := Nat.cast_nonneg _
  have w424931 : (e : ℝ) * hy ≤ (d.factorial : ℝ) *
      ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
        (((C d : ℝ) + 1) * (1 + hL + w396564))) := by
    calc (e : ℝ) * hy ≤ (e : ℝ) * ((A n (R * e) e t : ℝ) * (1 + hL' + w271337)) :=
          mul_le_mul_of_nonneg_left hyh he0
      _ ≤ _ := mul_le_mul he1 (mul_le_mul w010422 w004137 w190359 w022392)
          (mul_nonneg (by positivity) w190359) w737676
  have w463900 : Real.log e ≤ (d.factorial : ℝ) * (1 + hL + w396564) := by
    calc Real.log e ≤ e := Real.log_le_self he0
      _ ≤ d.factorial := he1
      _ ≤ (d.factorial : ℝ) * (1 + hL + w396564) := le_mul_of_one_le_right w737676 hB1
  have hq : ((w255117 A C n R d t : ℕ) : ℝ) = (d.factorial : ℝ) * ((C d : ℝ) + 1) *
      (∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) + d.factorial + 1 := by
    unfold w255117
    push_cast
    ring
  rw [hq]
  calc w652651 ≤ (e : ℝ) * hy + Real.log e := hz
    _ ≤ (d.factorial : ℝ) *
          ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
            (((C d : ℝ) + 1) * (1 + hL + w396564))) + (d.factorial : ℝ) * (1 + hL + w396564) :=
        add_le_add w424931 w463900
    _ ≤ (d.factorial : ℝ) *
          ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
            (((C d : ℝ) + 1) * (1 + hL + w396564))) + (d.factorial : ℝ) * (1 + hL + w396564) +
          (1 + hL + w396564) := le_add_of_nonneg_right (zero_le_one.trans hB1)
    _ = _ := by ring

end w546112

open w546112 in
theorem w067723 : w844842 := by
  intro A C hNF w900837 w694619 w094280 w351038 n R d t hn F _ _ hF σ L f w251804 x hx hP _
  obtain ⟨M, _, _, _, ι, τ, hτ, w795580, hdisc⟩ := w900837 d F hF σ
  obtain ⟨e, he⟩ : ∃ e, Module.finrank ℚ M = e := ⟨_, rfl⟩
  rw [he] at w795580
  have hτ' : ∀ a, τ (ι a) = σ a := fun a => by rw [← hτ]; rfl
  have w281617 : Fintype.card (M ≃ₐ[ℚ] M) = e := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, he]
  let P : Fin R × (M ≃ₐ[ℚ] M) ≃ Fin (R * e) :=
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq w281617)).trans finProdFinEquiv
  let L' : Fin (R * e) → Fin n → M := fun k j => (P.symm k).2 (ι (L (P.symm k).1 j))
  have hL' : ∀ r g, L' (P (r, g)) = fun j => g (ι (L r j)) := by
    intro r g
    funext j
    simp [L']
  choose w942977 w731111 using fun w : InfinitePlace M => w905500 M w.embedding τ
  let w254510 : InfinitePlace M → Fin n → Fin (R * e) := fun w i => P (f i, w942977 w)
  let w461042 : FinitePlace M → Fin n → Fin (R * e) := fun _ i => P (f i, 1)
  let xM : Fin n → M := fun i => (x i : M)
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have w755455 : xM ≠ 0 := fun h => hi₀ (by simpa [xM] using congrFun h i₀)
  have w386317 : v249888 L' ∅ w254510 w461042 := by
    refine ⟨fun w => ?_, fun v w573381 => by simp at w573381⟩
    have w908846 : (fun i => L' (w254510 w i)) =
        (((w942977 w : M →+* M).comp ι).mapMatrix (Matrix.of fun i j => L (f i) j)).row := by
      funext i j
      simp [w254510, hL', Matrix.row]
    rw [w908846, Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      ← RingHom.map_det]
    apply IsUnit.map
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_rows_iff_isUnit.mp w251804
  have w107972 : ∀ (w : InfinitePlace M) (i : Fin n),
      w (L' (w254510 w i) ⬝ᵥ xM) = ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ := by
    intro w i
    rw [← InfinitePlace.norm_embedding_eq, show w254510 w i = P (f i, w942977 w) from rfl, hL']
    simp only [dotProduct, xM, map_sum, map_mul, map_intCast, w731111, hτ']
  have hnI : ∀ w : InfinitePlace M, w467041 w xM = w646365 x := fun w => w872995 w x
  have hlhs : lhs L' ∅ w254510 w461042 xM =
      (∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / w646365 x) ^ e := by
    unfold lhs
    rw [Finset.prod_empty, mul_one]
    simp only [w107972, hnI, Finset.prod_pow]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, he]
  have hS1 : 1 ≤ w646365 x := by
    have h1 : (1 : ℝ) ≤ |(x i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
    exact h1.trans (by unfold w646365; exact Finite.le_ciSup_of_le i₀ le_rfl)
  have w871604 : 0 < w646365 x := one_pos.trans_le hS1
  have w307765 : 0 ≤ ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / w646365 x :=
    Finset.prod_nonneg fun i _ => div_nonneg (norm_nonneg _) w871604.le
  have w227398 : ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / w646365 x ≤
      w646365 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show -((n : ℝ) + 1 / ((t : ℝ) + 1)) = -(1 / ((t : ℝ) + 1)) + -(n : ℝ) by ring,
      Real.rpow_add w871604, Real.rpow_neg w871604.le (n : ℝ), Real.rpow_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hP (pow_nonneg w871604.le n)
  have hrel : w126728 xM ≤ w646365 x ^ e := by
    have h := w569285 (K := M) x
    rwa [he] at h
  obtain ⟨-, -, hpos, -, -, -, w572827, -⟩ := w164605
  have w188747 : 0 < w126728 xM := (hpos M n xM w755455).1
  have hz : -((n : ℝ) + 1 / ((t : ℝ) + 1)) ≤ 0 := by
    have : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hineq : lhs L' ∅ w254510 w461042 xM ≤ w126728 xM ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [hlhs]
    calc _ ≤ (w646365 x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1)))) ^ e := pow_le_pow_left₀ w307765 w227398 e
      _ = (w646365 x ^ e) ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
        rw [← Real.rpow_mul_natCast w871604.le, ← Real.rpow_natCast_mul w871604.le, mul_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos w188747 hrel hz
  obtain ⟨y, hy0, hyx, hyh⟩ : ∃ y : Fin n → M, y ≠ 0 ∧ y ⬝ᵥ xM = 0 ∧
      v818239 y ≤ (A n (R * e) e t : ℝ) * v674267 L' ∅ := by
    by_cases w869464 : (A n (R * e) e t : ℝ) * v674267 L' ∅ < v818239 xM
    · exact hNF n (R * e) e t hn M he L' ∅ w254510 w461042 w386317 xM w755455 hineq w869464
    · push Not at w869464
      obtain ⟨u, hu0, w960908, w633118⟩ := w902627 hn w755455
      exact ⟨u, hu0, w960908, w633118.trans w869464⟩
  obtain ⟨z, w333658, hzx, w528415⟩ := w351038 M n x y hy0 hyx
  refine ⟨z, w333658, hzx, ?_⟩
  rw [he] at w528415
  have w869981 : ∀ k, w819823 (L' k) = w819823 (L (P.symm k).1) := by
    intro k
    unfold w819823
    have hc : (Fin.cons 1 (L' k) : Fin (n + 1) → M) =
        fun i => (P.symm k).2.toRingEquiv (ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F)
            i)) := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [L']
    rw [hc]
    exact (w094280 M (P.symm k).2.toRingEquiv (n + 1)
      fun i => ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F) i)).trans
      (w694619 F M ι (n + 1) (Fin.cons 1 (L (P.symm k).1)))
  have w139581 : w224273 L' ≤ w224273 L := by
    have h0 := (w572827 F n R L ∅).2.2.1
    unfold w224273 at h0 ⊢
    exact Real.iSup_le (fun k => (w869981 k).le.trans
      (Finite.le_ciSup_of_le (P.symm k).1 le_rfl)) h0
  have w863646 : 0 ≤ w224273 L' := (w572827 M n (R * e) L' ∅).2.2.1
  have w502788 : v674267 L' ∅ = 1 + w224273 L' + Real.log |(discr M : ℝ)| := by
    unfold v674267 w285502
    rw [Finset.prod_empty, Real.log_one, add_zero]
  rw [w502788] at hyh
  exact w411566 A C n R d t e w795580 w528415 hyh w139581 w863646 (w572827 M n (R * e) L' ∅).1 hdisc
    (w572827 F n R L ∅).1

end w403962.w560503
