import P.M78183
import P.M96150
import P.M29571
set_option autoImplicit false
noncomputable section
namespace w056784.w023567
open Matrix Complex Filter Topology w810138 w228282
open w810138.w468798 (w541248 sym w074208)
open MvPolynomial (X aeval rename)
open w299695 (w524132 E)
open w228282.w642562 (w143684 w197813 w541258)
open w228282.w642562.w231710

theorem w267227 (w079641 : v972529) (w367541 : w468798.w153466) (w266215 : w468798.w490032) (w030712 : w468798.w710860) (ci : w468798.w218678) (w066881 : w867821) (w894543 : w907858) (w747348 : w971503) (w841755 : w701186)
    (good : w638137) (w535350 : w344132) : w067418 := by
  rintro g M lv r R w785716 T₀ hT₀ c₀ w713276 v ⟨y, w223984, w253539, y2, w501625⟩
  have w694605 : v080436 6 g M := ⟨lv.1, (Nat.factorial_dvd_factorial (w299695.w848451 (by norm_num) _)).trans lv.2⟩
  have w113447 := (good g M w694605).good
  have b := w841755 g r M _ _ w113447
  have U := w139439.w317477 w079641 w367541 w030712 w066881 w894543 w747348 b
  obtain ⟨𝓔, w926895, E2⟩ := w535350 g M w694605 r R w785716 (none, c₀ none)
  have one : 1 ≤ E 10 R := w299695.w718892 10 ((w299695.w718892 95 lv.1).trans w785716.1)
  have two : E 9 R ≤ E 10 R := w299695.w848451 (by norm_num) R
  generalize E 9 R = N' at w926895 two
  generalize E 10 R = N at w501625 one two
  clear lv w694605 w785716
  obtain ⟨S, s1, s2⟩ := w165010 (fun o => log (w228282.co M T₀ (none, c₀ none) / w228282.co M T₀ (o, c₀ o)) / (2 * Real.pi * I))
    (by rw [div_self (w713276 none), log_one, zero_div])
  obtain ⟨T, eT⟩ : ∃ T, T = T₀ + v394629 g S := ⟨_, rfl⟩
  have hT : T ∈ w982834 g r := eT ▸ w541258 hT₀ s1
  have w568198 : v918804 T = v918804 T₀ := eT ▸ w197813 _ _
  have w407476 : ∀ o, w226452 T o = w226452 T₀ o := fun o => congrArg (· *ᵥ w427383 o) (by rw [eT]; ext i j; simp [w476996])
  have w908345 : ∀ p : w247873 g r M, w228282.co M T p = y 0 p * w228282.co M T₀ (none, c₀ none) := fun ⟨o, c⟩ => by
    have a1 : w228282.co M T (o, c) = w228282.co M T₀ (o, c) * ex (v385319 S o) := by
      rw [eT, ← w498731, (w329186 hT₀ isSymm_zero rfl s1 1).2, w210605 hT₀.1, mul_assoc, ← w994896.w958366]
      simp [w226452, v546566, w476996, v385319]
    rw [a1, s2, ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (div_ne_zero (w713276 none) (w713276 o)), w253539]
    ring
  have u0 : ∀ o, y 0 (o, c₀ o) = 1 := fun o => by rw [w253539]; exact div_self (w713276 o)
  have n1 : ∀ o, w228282.co M T (o, c₀ o) ≠ 0 := fun o => by rw [w908345, u0, one_mul]; exact w713276 none
  have n0 := n1 none
  have ye : ∀ k, y 0 k = w228282.co M T k / w228282.co M T (none, c₀ none) := fun k => by
    rw [w908345, w908345, u0, one_mul, mul_div_cancel_right₀ _ (w713276 none)]
  have w220534 : ∀ p c, y 0 p = v455516 M (c₀ none) (v918804 T₀) c → v p = 0 := fun p c e =>
    (hasDerivAt_pi.1 y2 p).unique ((hasDerivAt_const _ (v455516 M (c₀ none) (v918804 T₀) c)).congr_of_eventuallyEq
      ((w501625 (X (.inr p) - X (.inl (some c))) ((w802456 _ _).mono one) (by rw [← w253539]; simpa [sub_eq_zero] using e)).mono
        fun s h => by simpa [sub_eq_zero] using h))
  have cn : ∀ c, y 0 (none, c) = v455516 M (c₀ none) (v918804 T₀) c := fun c => by
    rw [w253539, v455516, ← w521492 hT₀.1, ← w521492 hT₀.1]
  rw [← w253539] at w501625
  have w605006 : sym (w074208 T) = T := w954241.w809892 hT.1
  have v0 : w074208 T ∈ {v : w541248 (g + r) | sym v ∈ w982834 g r} := show sym _ ∈ w982834 g r by rwa [w605006]
  have xa := analyticAt_pi_iff.1 w223984
  have on : w139439.w662836 {v : w541248 (g + r) | sym v ∈ w982834 g r} (fun v => w228282.co M (sym v)) (none, c₀ none) (w074208 T) (y 0) :=
    ⟨v0, by simpa only [w605006] using n0, funext fun k => by simp only [F.v343061, w605006, ye]⟩
  obtain ⟨ψ, w997924, w693812, w587725⟩ := U.lift ci w266215 on
  have w155750 : ψ (y 0) = w074208 T := on.2.2 ▸ w693812.self_of_nhds
  have ne : ∀ k, w228282.co M T k ≠ 0 → ∀ᶠ s in 𝓝 0, y s k ≠ 0 := fun k hk =>
    (xa _).continuousAt.eventually_ne ((ye k).trans_ne (div_ne_zero hk n0))
  have off : ∀ᶠ s in 𝓝 0, w932892 (w102747 g M) (y s) := by
    obtain ⟨⟨V, hV, a1⟩, -⟩ := b.off _ hT
    filter_upwards [V.eventually_all.2 fun c hc => ne _ (Finset.prod_ne_zero_iff.1 a1 c hc),
      eventually_all.2 fun o => ne _ (n1 o)] with s s1 s2
    exact ⟨⟨V, hV, Finset.prod_ne_zero_iff.2 s1⟩, fun o => ⟨c₀ o, s2 o⟩⟩
  have w057762 : ∀ (x : w247873 g r M → ℂ) (f : MvPolynomial (Option (w247873 g r M)) ℤ), aeval (Sum.elim (fun o : Option (w529675 g M) =>
      o.elim (w642562.w882505 M) (v455516 M (c₀ none) (v918804 T₀))) x) (rename (fun o => o.elim (.inl none) .inr) f) =
      aeval (fun o : Option (w247873 g r M) => o.elim (w642562.w882505 M) x) f := fun x f => by
    rw [MvPolynomial.aeval_rename]
    congr 2
    funext o; cases o <;> rfl
  have w228561 : ∀ᶠ s in 𝓝 0, ∀ f ∈ 𝓔, aeval (fun o : Option (w247873 g r M) => o.elim (w642562.w882505 M) (y s)) f = 0 :=
    𝓔.eventually_all.2 fun f hf => (w501625 _ (w943200.mono (w100780 (w926895 f hf).1 _) two)
      (by rw [w057762, funext ye]; exact (w926895 f hf).2 T hT n0)).mono fun s h => (w057762 _ f).symm.trans h
  have w384715 : ∀ᶠ s in 𝓝 0, w139439.w662836 {v : w541248 (g + r) | sym v ∈ w982834 g r} (fun v => w228282.co M (sym v)) (none, c₀ none)
      (ψ (y s)) (y s) := by
    filter_upwards [off, w228561, w223984.continuousAt.eventually w587725] with s s1 s2 w886459
    obtain ⟨τ, t1, t2, w823203⟩ := E2 (y s) s2 s1
    have := w954241.w809892 t1.1
    exact w886459 ⟨w074208 τ, show sym _ ∈ w982834 g r by rwa [this], by simpa only [this] using t2,
      funext fun k => by simpa only [F.v343061, this] using congrFun w823203 k⟩
  obtain ⟨w, hw⟩ : ∃ w, HasDerivAt (fun s => ψ (y s)) w 0 := ⟨_, (w997924.comp w223984).differentiableAt.hasDerivAt⟩
  have ln : HasDerivAt (fun s : ℂ => w074208 T + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add (w074208 T)
  have sl : ∀ s : ℂ, sym (w074208 T + s • w) = T + s • sym w := fun s =>
    ((w954241.w574846 _).map_add _ _).trans (congrArg₂ (· + ·) w605006 ((w954241.w574846 _).map_smul _ _))
  have w032096 := analyticAt_pi_iff.1 (U.w464246 _ v0)
  have main : ∀ p : w247873 g r M, HasDerivAt
      (fun s : ℂ => w228282.co M (T + s • sym w) p / w228282.co M (T + s • sym w) (none, c₀ none)) (v p) 0 := fun p => by
    have a1 := ((w032096 p).fun_div (w032096 (none, c₀ none)) (by simpa only [w605006] using n0)).differentiableAt.hasFDerivAt
    have a2 := a1.comp_hasDerivAt_of_eq 0 hw w155750.symm
    have a3 := a1.comp_hasDerivAt_of_eq 0 ln (by simp)
    rw [← (a2.congr_of_eventuallyEq (w384715.mono fun s s1 => (congrFun s1.2.2 p).symm)).unique (hasDerivAt_pi.1 y2 p)]
    simp only [Function.comp_def, sl] at a3
    exact a3
  have d0 := (w032096 (none, c₀ none)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 ln (by simp)
  simp only [Function.comp_def, sl] at d0
  generalize fderiv ℂ (fun v => w228282.co M (sym v) (none, c₀ none)) (w074208 T) w = D at d0
  have d1 := d0.continuousAt.eventually_ne (y := 0) (by simpa using n0)
  have t0 : v918804 (sym w : w300491 (g + r)) = 0 := by
    refine w113447.base.w729444 (v918804 T) hT.2 _ (D / w228282.co M T (none, c₀ none)) ((w143684 w).submatrix _) fun i => ?_
    have a1 := (main (none, i)).fun_mul d0
    rw [w220534 _ _ (cn i), zero_mul, zero_add, zero_smul, add_zero] at a1
    rw [← w521492 hT.1, div_mul_comm]
    refine HasDerivAt.deriv (a1.congr_of_eventuallyEq ?_)
    filter_upwards [d1] with s s2
    rw [div_mul_cancel₀ _ s2, w521492 (hT.1.add ((w143684 w).smul s))]
    rfl
  refine ⟨sym w, w143684 w, t0, fun ⟨o, c⟩ => ?_⟩
  have a1 := (main (o, c)).fun_div (main (o, c₀ o)) (by simpa using ⟨n1 o, n0⟩)
  rw [w220534 (o, c₀ o) _ ((u0 o).trans ((u0 none).symm.trans (cn _))), zero_smul, add_zero, ← ye (o, c₀ o), u0, mul_zero,
    sub_zero, mul_one, one_pow, div_one] at a1
  have a2 := w764824 (τ := v918804 T) hT.2 (w226452 T o) (w226452 (sym w) o) (s := 0) (c₁ := c₀ o) (by
    rw [zero_smul, add_zero]; exact left_ne_zero_of_mul (w210605 (M := M) hT.1 o _ ▸ n1 o)) c
  rw [← w568198, ← w407476]
  refine (a1.unique (a2.congr_of_eventuallyEq ?_)).trans (by rw [zero_smul, add_zero])
  filter_upwards [d1] with s s2
  rw [div_div_div_cancel_right₀ s2, ← w621950, w990285 hT ⟨w143684 w, t0⟩ isSymm_zero]

end w056784.w023567
