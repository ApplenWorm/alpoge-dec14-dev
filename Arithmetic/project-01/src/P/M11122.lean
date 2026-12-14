import P.M50566
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w901613.w546555.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open E291425 (w687479 w704041 w042895)
open w901613.w885523 (w231743 w366016 w703009)
open scoped Classical
open E291425 (v957260 w877358)
theorem star {e : ℕ} (ψ : w901613.v838904 w687479 1 e) (e0 : 0 < e) : ∃ φ : Φ →ₐ[w687479] Φ, (∀ u, v957260 w687479 (φ u) = e * v957260 w687479 u) ∧
    ∃ c ≠ 0, ∀ (G : w704041 w687479 1) d, G.IsHomogeneous d → φ (aeval v594492 G) = c ^ d * aeval v594492 (bind₁ ψ.F G) := by
  have h := w162708 ψ.hom (toD ψ e0).w721993
  have n : aeval v594492 (ψ.F 1) ≠ 0 := fun z => ψ.w346953 e0 (X_ne_zero 1) ((bind₁_X_right _ _).trans (w709268 (ψ.hom 1) z))
  obtain ⟨s, hs⟩ : ∃ s, ((aeval v594492 (ψ.F 1))⁻¹ • fun i => aeval v594492 (ψ.F i)) = ![s, 1] :=
    ⟨_, funext fun i => by fin_cases i; exacts [rfl, inv_mul_cancel₀ n]⟩
  rw [← E291425.w884450 _ (inv_ne_zero n), hs] at h
  have t : Transcendental w687479 s := E291425.v941678.2 fun c z => by
    rw [z, w342257, w674568] at h
    exact (mul_pos (Nat.cast_pos.2 e0) w405576).ne h
  obtain ⟨φ, hφ⟩ : ∃ φ : Φ →ₐ[w687479] Φ, φ RatFunc.X = s := ⟨IsFractionRing.liftAlgHom (g := Polynomial.aeval s)
    (transcendental_iff_injective.1 t), by rw [← RatFunc.algebraMap_X]; simp [-RatFunc.algebraMap_X]⟩
  have k : ∀ u, (fun i => φ (![u, 1] i)) = ![φ u, 1] := fun u => funext fun i => by fin_cases i <;> simp
  have w450000 : (fun i => φ (v594492 i)) = ![s, 1] := hφ ▸ k _
  have r := mul_right_cancel₀ w405576.ne' ((E291425.w388556 φ v594492).symm.trans (w450000 ▸ h))
  refine ⟨φ, fun u => ?_, _, inv_ne_zero n, fun G d g => ?_⟩
  · have := E291425.w388556 φ ![u, 1]
    rw [k, w342257, w342257, r] at this
    exact_mod_cast this
  · rw [E291425.w440942, w450000, ← hs, E291425.w399216 g, aeval_bind₁]
theorem w696884 (r : ℕ) (hr : 0 < r) : ∃ K : ℕ, ∀ (G : Fin (r + 1) → w704041 w687479 1) (D : ℕ) (T : Finset w047994),
    (∀ i, (G i).IsHomogeneous D) → ∑ i, aeval v594492 (G i) = 0 → LinearIndependent w687479 (fun i : Fin r => aeval v594492 (G i.succ)) →
    (∀ i (a : w047994), eval a.rep (G i) = 0 → a ∈ T) → ∀ i, v957260 w687479 (aeval v594492 (G i) / aeval v594492 (G 0)) ≤ K * (T.card + 1) := by
  refine ⟨r.choose 2 * ((E291425.ht w687479 v594492).natAbs + (E291425.w344779 w687479 Φ).natAbs), fun G D T h s l z i => ?_⟩
  have hL := IsHomogeneous.prod T (fun a => v957874 a.rep) (fun _ => 1) fun a _ => w591182 _
  rw [← Finset.card_eq_sum_ones] at hL
  have w763331 := mt (w709268 hL) (Finset.prod_ne_zero_iff.2 fun a _ z => w077056 (u := 0) a.rep_nonzero (by simp [z, w629898]))
  have c := E291425.w644037 hL w763331 (E291425.w816066 hL w763331).toFinset fun v w573381 => (E291425.w816066 hL w763331).mem_toFinset.1 w573381
  have := (E291425.w586038 (k := w687479) _ i 0).trans (E291425.w521914 (fun i => aeval v594492 (G i)) 1 hr
    (fun _ => one_ne_zero) (by simpa using s) l (E291425.w816066 hL w763331).toFinset fun v w573381 => by
      obtain ⟨x, hx⟩ := v.w898610 w133395
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep w687479 x hx.1
      have k : ∀ i, v.v121985 (aeval v594492 (G i)) = D * v.w723818 v594492 := fun i => by
        have a : ¬ v.w961495 (aeval v594492 (G i)) (D * v.w723818 v594492 + 1) := fun a => w573381 ((E291425.w816066 hL w763331).mem_toFinset.2
          ((hx.w454966 hL).2 ((map_prod _ _ _).trans (Finset.prod_eq_zero (z i (.mk w687479 x hx.1) (by
            rw [← hu, Units.smul_def, v565175 (h i), (hx.w454966 (h i)).1 ((w877358.w454966 (h i)).2 a), mul_zero]))
            ((w255639 (Projectivization.rep_nonzero _) hx.1).2 (Projectivization.mk_rep _).symm)))))
        have b := (w877358.w454966 (h i)).1 (v.w921236 v594492 _)
        rw [w877358.w520643, not_or] at a
        have := (v.v364476 a.1).1 b
        omega
      exact fun i j => (k i).trans (k j).symm)
  zify
  refine this.trans ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  nlinarith [abs_of_pos w405576, neg_abs_le (E291425.w344779 w687479 Φ), abs_nonneg (E291425.w344779 w687479 Φ), w405576, Nat.cast_nonneg (α := ℤ) T.card]

end w901613.w546555.U
