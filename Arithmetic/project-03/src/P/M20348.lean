module
public import P.M35964
public import P.M83217
public import P.M20930
public import P.M48264
public import P.M58602
public import P.M43693
public import P.M35996
public import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w364882
open MvPolynomial w439130.V.w618655 w740349
open scoped Nat

section
variable {K ι : Type} [Field K]

theorem w740349.w433588 {d : ℕ} (w : ι → K) (u : MvPolynomial ι ℤ) (base : Fin d → MvPolynomial ι ℤ)
    (P : MvPolynomial ι ℤ) (den : MvPolynomial (Fin d) ℤ) (num : ι → Polynomial (MvPolynomial (Fin d) ℤ))
    (W : Polynomial (MvPolynomial (Option (Fin d)) ℤ))
    (hW : w857070 (aeval w u) (fun j => aeval w (base j)) (aeval w P) W)
    (hnum : ∀ l, aeval (fun j => aeval w (base j)) den * w l =
      (num l).eval₂ (aeval fun j => aeval w (base j)).toRingHom (aeval w P))
    (k : Type) [Field k] (ω : k) (hω : w738993 (aeval w u) ω) :
    v006515 (v288850 w u ω) (fun j => w110843 k (base j)) (w110843 k P) (w110843 k den) (fun l => (num l).map (w110843 k))
      (W.map (spec k ω)) := by
  have key := w616330 w (aeval w u) (fun j => aeval w (base j)) (aeval w P) den num W hW hnum k ω hω
  refine ⟨?_, fun l => ?_, fun F hF => ?_, fun j => ?_, ?_⟩
  · have h := w629667 w u base P k ω 0 W (by rw [map_zero, hW.2.2.1])
    simpa using neg_mem h
  · have h := w629667 w u base P k ω (aeval base den * X l) ((num l).map (rename some).toRingHom) (by
      have e1 : ((aeval (R := ℤ) fun o : Option (Fin d) => o.elim (aeval w u) fun j => aeval w (base j)).toRingHom.comp
          (rename (R := ℤ) some).toRingHom) = (aeval fun j => aeval w (base j)).toRingHom := by
        refine MvPolynomial.ringHom_ext (fun a => ?_) (fun j => ?_) <;> simp
      rw [map_mul, aeval_X, w021680, Polynomial.eval₂_map, e1, ← hnum l, MvPolynomial.comp_aeval_apply])
    rwa [map_mul, w693377, w722407, map_X] at h
  · have hle : v288850 w u ω ≤ RingHom.ker (w267278 (W.map (spec k ω)) (w110843 k den) fun l => (num l).map (w110843 k)) := by
      refine sup_le (Ideal.map_le_iff_le_comap.2 fun F hF => ?_) ((Ideal.span_le).2 ?_)
      · rw [Ideal.mem_comap, RingHom.mem_ker, key F 0 (by rw [w021680, Polynomial.eval₂_zero]; exact hF)]
        rw [Polynomial.map_zero, map_zero]
      · rintro _ rfl
        rw [SetLike.mem_coe, RingHom.mem_ker, map_sub,
          key u (Polynomial.C (X none)) (by simp [w021680])]
        have hC : w267278 (W.map (spec k ω)) (w110843 k den) (fun l => (num l).map (w110843 k)) (C ω) =
            v215978 (W.map (spec k ω)) (w110843 k den) (Polynomial.C (C ω)) := by
          rw [w267278, MvPolynomial.eval₂Hom_C]; rfl
        rw [hC, Polynomial.map_C, sub_eq_zero]
        simp [spec]
    exact hle hF
  · rw [key (base j) (Polynomial.C (X (some j))) (by simp [w021680])]
    simp
  · rw [key P Polynomial.X (by simp [w021680])]
    simp
end

theorem w097480 : w805319 := by
  intro G G' hGG' hS hL w601432 hR w326255 w167078 E g ι _ w u Φ hw hu hΦ w795580 hcoeff w543060 hC k _ ω hk hω
  have hG : w767388 G := hGG'.1
  have fac : ∀ j ≤ 99, ((G^[j] g)! : k) ≠ 0 := fun j hj =>
    w717997 (hGG'.le (i := j) le_rfl hj) hk
  obtain ⟨M⟩ := w601432 E g ι w hw
  have w675583 : Polynomial.aeval (aeval w u) Φ = 0 := by
    rw [Polynomial.aeval_algHom_apply]
    exact RingHom.mem_ker.1 w543060
  have hζ : IsAlgebraic ℚ (aeval w u) :=
    ⟨Φ.map (algebraMap ℤ ℚ), (hΦ.map _).ne_zero, by rw [Polynomial.aeval_map_algebraMap]; exact w675583⟩
  obtain ⟨N, W, den, num, -, -, w703229, w620842, w567160, w159613, hnum⟩ :=
    w942091 G hG hS w326255 E g ι w u hw hu hζ M
  obtain ⟨c, w746200, hc'⟩ := w611715 G hG hS hL E g ι w u Φ hw hu hΦ w795580 hcoeff w543060 hC
  set P : MvPolynomial ι ℤ := C (N : ℤ) * M.prim
  have hxP : aeval w P = (N : E.K) * aeval w M.prim := by simp [P]
  rw [← hxP] at w159613 hnum
  have maps := fun (k' : Type) [Field k'] (ω' : k') (hr : w738993 (aeval w u) ω') =>
    w433588 w u M.base P den num W w159613 hnum k' ω' hr
  have w432456 := w671284 w u Φ hΦ w543060 hC k ω hω
  have w714616 : ∀ ω' : ℂ, Polynomial.aeval ω' Φ = 0 → Irreducible (W.map (spec ℂ ω')) := by
    intro ω' w399353
    refine (maps ℂ ω' (w671284 w u Φ hΦ w543060 hC ℂ ω' w399353)).irreducible (w159613.1.map _) ?_ ?_ (hC ω' w399353)
    · rw [w159613.1.natDegree_map]; exact w159613.2.1
    · exact fun h => w567160 (MvPolynomial.map_injective _ (Int.castRingHom ℂ).injective_int (by rw [h, map_zero]))
  have ha : g ≤ G^[40] g := hG.w016201 40 g
  have w672085 : M.dim ≤ G^[40] g := le_trans M.size.1 (hG.w324033 (i := 1) (j := 40) (by norm_num) le_rfl)
  have w204103 : ((G (G^[40] g))! : k) ≠ 0 := by
    rw [← Function.iterate_succ_apply' G 40 g]; exact fac 41 (by norm_num)
  have hirr : Irreducible (W.map (spec k ω)) :=
    w167078 (G^[40] g) (Fin M.dim) Φ W (by rw [Fintype.card_fin]; exact w672085) (w795580.trans ha)
      (fun i => (hcoeff i).trans (Nat.pow_le_pow_right (by norm_num) ha)) w159613.1 w703229 w714616 k ω w204103 hω
  have w660215 : w110843 k den ≠ 0 := by
    obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.1 w567160
    have hle : (den.coeff m).natAbs ≤ 2 ^ (G^[40] g) :=
      le_trans (Finset.single_le_sum (f := fun a => (den.coeff a).natAbs) (fun _ _ => Nat.zero_le _) (mem_support_iff.2 hm)) w620842.2
    have w713276 : ((den.coeff m : ℤ) : k) ≠ 0 :=
      w165533 hm (hle.trans (hG.w089393 (i := 40) le_rfl)) (fac 41 (by norm_num))
    intro h0
    apply w713276
    have := congrArg (fun p : MvPolynomial (Fin M.dim) k => p.coeff m) h0
    simpa [coeff_map] using this
  set s := G^[42] g with w333378
  have hs : G g + g + 2 ≤ s := by
    have h1 : G g + (g + 2) ≤ G^[2] g := hG.v707039 (i := 1) le_rfl (hG.w188650 g)
    have h2 : G^[2] g ≤ G^[42] g := hG.w324033 (by norm_num) le_rfl
    omega
  have hgs : g ≤ s := hG.w016201 42 g
  have w391614 : ((G s)! : k) ≠ 0 := by
    rw [w333378, ← Function.iterate_succ_apply' G 42 g]; exact fac 43 (by norm_num)
  have w826260 : Polynomial.aeval ω c = 0 := w432456 c w746200
  have w399196 := hc' k ω (fac 10 (by norm_num)) hω
  have w788716 : ∀ h₀ h' : MvPolynomial ι ℤ, v992012 s h₀ → v992012 s h' →
      (∀ x : MvPolynomial ι ℚ, w110843 ℚ h' * x ∈
          RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {w110843 ℚ h₀} →
        x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {w110843 ℚ h₀}) →
      ∀ x, w110843 k h' * x ∈ v288850 w u ω ⊔ Ideal.span {w110843 k h₀} →
        x ∈ v288850 w u ω ⊔ Ideal.span {w110843 k h₀} :=
    fun h₀ h' hh₀ hh' hq x hx => w187762 G hG hL hR E g s ι w u hw hs c w746200 h₀ h' hh₀ hh' hq k ω w391614 w826260 w399196 x hx
  have w777373 : ∀ h' : MvPolynomial ι ℤ, v992012 s h' → aeval w h' ≠ 0 →
      ∀ x, w110843 k h' * x ∈ v288850 w u ω → x ∈ v288850 w u ω := by
    intro h' hb w713276 x hx
    have hq : ∀ x : MvPolynomial ι ℚ, w110843 ℚ h' * x ∈
        RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {w110843 ℚ (0 : MvPolynomial ι ℤ)} →
        x ∈ RingHom.ker (aeval w : MvPolynomial ι ℚ →ₐ[ℚ] E.K) ⊔ Ideal.span {w110843 ℚ (0 : MvPolynomial ι ℤ)} := by
      intro y hy
      rw [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq] at hy ⊢
      rw [RingHom.mem_ker, map_mul] at hy
      rw [RingHom.mem_ker]
      rcases mul_eq_zero.1 hy with h1 | h1
      · exact absurd (by rwa [w856296] at h1) w713276
      · exact h1
    have w055743 : v992012 s (0 : MvPolynomial ι ℤ) := (w951798 ι ι s s 0 0).2.1
    have := w788716 0 h' w055743 hb hq x (by rwa [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq])
    rwa [map_zero, Ideal.span_singleton_eq_bot.2 rfl, sup_bot_eq] at this
  have hbase : ∀ j, v992012 (G^[40] g) (M.base j) := fun j =>
    w586498 (hG.w324033 (i := 1) (j := 40) (by norm_num) le_rfl) (M.size.2.2.1 j)
  have w568177 : v992012 s (aeval M.base den) := by
    have h1 := (w951798 (Fin M.dim) ι (G^[40] g) (G^[40] g) den den).2.2.2.2.2.2.2.2.2.2.2.1 w620842 M.base hbase
    refine w586498 ?_ h1
    have h2 : G^[40] g * G^[40] g ≤ G^[41] g := hG.v904578 le_rfl le_rfl
    have h3 : G^[40] g ≤ G^[41] g := hG.w324033 (by norm_num) le_rfl
    have h4 : G^[40] g + G^[40] g * G^[40] g ≤ G^[42] g := hG.v707039 h3 h2
    exact h4
  have w346089 : aeval w (aeval M.base den) ≠ 0 := by
    rw [MvPolynomial.comp_aeval_apply, ← w856296]
    intro h0
    exact w567160 (MvPolynomial.map_injective _ (Int.castRingHom ℚ).injective_int (M.indep (by rw [h0]; simp)))
  have hprime : (v288850 w u ω).IsPrime := by
    refine (maps k ω w432456).v659508 (w159613.1.map _) hirr w660215 fun x hx => ?_
    refine w777373 (aeval M.base den) w568177 w346089 x ?_
    rwa [w693377]
  refine ⟨hprime, fun h hh w766729 => ⟨fun hmem => ?_, fun h' hh' H x hx => ?_⟩⟩
  · have w713276 : aeval w h ≠ 0 := fun h0 => w766729 (RingHom.mem_ker.2 h0)
    have h1 := w777373 h (w586498 hgs hh) w713276 1 (by rw [mul_one]; exact hmem)
    exact hprime.ne_top ((Ideal.eq_top_iff_one _).2 h1)
  · have w713276 : aeval w h ≠ 0 := fun h0 => w766729 (RingHom.mem_ker.2 h0)
    exact w788716 h h' (w586498 hgs hh) (w586498 hgs hh') (w277330 w h h' w713276 H) x hx

end w439130.w364882
