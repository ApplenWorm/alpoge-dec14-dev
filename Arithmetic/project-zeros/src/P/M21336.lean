module
public import P.M24467
public import P.M52190
public import P.M48366
public import P.M08298
public import P.M59365
public import P.M13521
public import P.M90428
public import P.M23050
public import P.M74013
public import P.M70123
public import P.M60717
public import P.M99765
public import P.M21819
public import P.M33119
public import P.M88437
public import P.M35791
public import P.M10201
public import P.M20915
public import P.M75791
import P.M10674


@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section


namespace w920300.v193216.w523470

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {sc : w816080} {w779923 : w566519} {q q' : ℕ} [NeZero q] [NeZero q']
  {p g g' top : ℕ → ℝ → ℝ≥0} {lam : ℝ≥0}

open w920300.v193216.w206120

theorem w342253 (w605702 : lam ≤ 1) (hT : w648824.w841544 sc)
    (w080981 : sc.T ^ (1 / 2000 : ℝ) + 21 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ))
    (hst : w883580.w849085 sc.n p ∧ w883580.w849085 sc.n g ∧ w883580.w849085 sc.n g' ∧ w883580.w849085 sc.n top)
    (w730263 : w779923.w616240 p ∧ w779923.w616240 g ∧ w779923.w616240 g' ∧ w779923.w616240 top)
    (hg : ∀ j μ, g j μ = 0 ∨ g j μ = 1) (hg' : ∀ j μ, g' j μ = 0 ∨ g' j μ = 1)
    (w639569 : ∀ j μ, top j μ = 0 ∨ top j μ = 1)
    (hgg' : ∀ j μ, g j μ ≤ g' j μ) (hp : ∀ j μ, p j μ ≤ lam) (w678886 : ∀ j μ, g' j μ ≠ 0 → p j μ = lam)
    (htop : ∀ j μ, p j μ + (1 - lam) * g' j μ ≤ top j μ)
    (hsup : ∀ (a : ℕ → ℝ → ℝ≥0), w883580.w849085 sc.n a → w779923.w616240 a → (∀ j μ, a j μ ≤ top j μ) →
      (∀ (Q : ℕ) [NeZero Q], sc.T ^ (1 / 2000 : ℝ) ≤ Real.log Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) →
        Nonempty (w.w514595 sc Q a)) ∧
      (∃ ζ : w551197 w sc q a, w648824.w464626 ζ) ∧ (∃ ζ : w551197 w sc q' a, w648824.w464626 ζ))
    (w985840 : (q' : ℝ) * sc.T ^ 10 ≤ q) (w679150 : Real.log q ≤ sc.T ^ (1 / 2000 : ℝ))
    {ζ₁ : w551197 w sc q (p + (1 - lam) • g')} {ζ₂ : w551197 w sc q' g} {ζ : w551197 w sc q (p + (1 - lam) • g)}
    (hζ₁ : w648824.w464626 ζ₁) (hζ₂ : w648824.w464626 ζ₂) (hζ : w648824.w464626 ζ)
    {Z : w131897 → ZMod q} {X' : w131897 → ZMod q'} (w437781 : w369767 fun o => (Z o, X' o)) :
    dist (w831599 Z ((ζ₁.Y (fun o => Z o - ((X' o).val : ZMod q)) ⊞₂ (1 - lam) • ζ₂.Y X') ⊞₂
      lam • w851296 w.A.tow058570 X')) (ζ.Y Z) ≤ w648824.v670591 sc 5 := by
  have H : w405892.v232698 w sc w779923 q q' p g g' top lam :=
    ⟨w605702, hT, w080981, hst, w730263, hg, hg', w639569, hgg', hp, w678886, htop, hsup, w985840, w679150⟩
  obtain ⟨⟨w890194, w637320⟩, ⟨w289867, w119817⟩, ⟨w046715, w417601⟩, ⟨w846571, w155733⟩, ⟨w735937, w031326⟩⟩ := w405892.w672746 H
  have hU : ∀ V : w131897 → ZMod q × ZMod q', w369767 V →
      w369767 fun o => (V o).1 - (((V o).2.val : ℕ) : ZMod q) :=
    w723595 (w689107 q q')
  have hF : ∀ V : w131897 → ZMod q × ZMod q', w369767 V → w369767 fun o => (V o).1 :=
    w723595 w668252
  have hS : ∀ V : w131897 → ZMod q × ZMod q', w369767 V → w369767 fun o => (V o).2 :=
    w723595 w650351
  let sh : ZMod q × ZMod q' → ZMod q := fun a => a.1 - ((a.2.val : ℕ) : ZMod q)
  let y₀ : w889322 w (ZMod q × ZMod q') :=
    w062687 lam Prod.snd (add (ζ₁.tow889322.v663963 sh hU) ((ζ₂.tow889322.v663963 Prod.snd hS).smul (1 - lam)))
  let y₁ : w889322 w (ZMod q × ZMod q') := w062687 lam Prod.snd (w890194.tow889322.v663963 sh hU)
  let y₂ : w889322 w (ZMod q × ZMod q') := add (w289867.tow889322.v663963 sh hU) (w046715.tow889322.v663963 Prod.snd hS)
  let w206125 : w889322 w (ZMod q × ZMod q') := w062687 lam Prod.snd (w890194.tow889322.v663963 Prod.fst hF)
  let y₂' : w889322 w (ZMod q × ZMod q') := add (w846571.tow889322.v663963 Prod.snd hS) (w735937.tow889322.v663963 Prod.fst hF)
  have hsum : w623087 y₀ (add y₁ y₂) (3 * w648824.v670591 sc 2) := fun W hW =>
    w405892.w401271 (Z := fun o => (W o).1) (X' := fun o => (W o).2) H hζ₁ hζ₂ w637320 w119817 w417601 hW
  have hg₁ : w623087 (v815277 2 Prod.fst Prod.snd y₁) w206125 (w648824.v670591 sc 2) := fun W hW =>
    w405892.w132185 (Z := fun o => (W o).1) (X' := fun o => (W o).2) H w637320 hW
  have hg₂ : w623087 (v815277 2 Prod.fst Prod.snd y₂) y₂' (w648824.v670591 sc 3) := fun W hW =>
    w405892.w282245 (Z := fun o => (W o).1) (X' := fun o => (W o).2) H w119817 w417601 w155733 w031326 hW
  have hd : dist (y₁.Y fun o => (Z o, X' o)) (y₂.Y fun o => (Z o, X' o)) ^ 2 ≤
      dist (w206125.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ^ 2 +
        sc.T ^ (1 / 100 : ℝ) * w648824.v670591 sc 2 :=
    w405892.w828357 H w637320 w119817 w417601 w155733 w031326 w437781
  have w240261 : dist (w206125.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) ≤ sc.T ^ (1 / 100 : ℝ) :=
    w405892.w369431 H w637320 w155733 w031326 w437781
  have w536135 : 0 ≤ sc.T := le_trans (by positivity) hT.1
  have w857782 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have w032394 : ∀ k : ℕ, 0 ≤ w648824.v670591 sc k := fun k => Real.rpow_nonneg w536135 _
  have h23 : w648824.v670591 sc 2 ≤ w648824.v670591 sc 3 := Real.rpow_le_rpow_of_exponent_le w857782 (by norm_num)
  set hf : ℝ≥0 := 1 / 2 with hhf
  have w029106 : 0 < hf := by norm_num [hhf]
  have hfr : (hf : ℝ) = 1 / 2 := by norm_num [hhf]
  have w117673 : ∀ {y y' : w889322 w (ZMod q × ZMod q')} {e : ℝ}, w623087 (v815277 2 Prod.fst Prod.snd y) y' e →
      w623087 (v815277 1 Prod.fst Prod.snd (y.smul hf)) (y'.smul hf) ((hf : ℝ) * e) := by
    intro y y' e h W hW
    have hs := w592160 2 hf w029106 Prod.fst Prod.snd y W hW
    rw [show hf * 2 = 1 by norm_num [hhf]] at hs
    rw [hs]
    show dist (hf • _) (hf • y'.Y W) ≤ _
    rw [w903466.v039638]
    exact mul_le_mul_of_nonneg_left (h W hW) hf.2
  have hz₁ : w623087 (v815277 1 Prod.fst Prod.snd (y₁.smul hf)) (w206125.smul hf) (w648824.v670591 sc 3) := fun W hW =>
    (w117673 hg₁ W hW).trans (by rw [hfr]; linarith [w032394 2])
  have hz₂ : w623087 (v815277 1 Prod.fst Prod.snd (y₂.smul hf)) (y₂'.smul hf) (w648824.v670591 sc 3) := fun W hW =>
    (w117673 hg₂ W hW).trans (by rw [hfr]; linarith [w032394 3])
  set D' := dist (w206125.Y fun o => (Z o, X' o)) (y₂'.Y fun o => (Z o, X' o)) with hD'
  set s := sc.T ^ (1 / 100 : ℝ) * w648824.v670591 sc 2 with hs
  have hs0 : 0 ≤ s := mul_nonneg (Real.rpow_nonneg w536135 _) (w032394 2)
  have w706330 : dist ((w206125.smul hf).Y fun o => (Z o, X' o)) ((y₂'.smul hf).Y fun o => (Z o, X' o)) = 1 / 2 * D' := by
    show dist (hf • _) (hf • _) = _
    rw [w903466.v039638, hfr]
  have w441784 : dist ((y₁.smul hf).Y fun o => (Z o, X' o)) ((y₂.smul hf).Y fun o => (Z o, X' o)) ^ 2 ≤
      dist ((w206125.smul hf).Y fun o => (Z o, X' o)) ((y₂'.smul hf).Y fun o => (Z o, X' o)) ^ 2 + s / 4 := by
    rw [w706330]
    show dist (hf • _) (hf • _) ^ 2 ≤ _
    rw [w903466.v039638, hfr]
    nlinarith [hd]
  have hmid := w920300.w648824.w348364.w993161 (w032394 3) (by positivity) hz₁ hz₂ w437781 w441784
  rw [w706330] at hmid
  have hsum' : w623087 (y₀.smul hf) (add (y₁.smul hf) (y₂.smul hf)) ((hf : ℝ) * (3 * w648824.v670591 sc 2)) := fun W hW => by
    show dist (hf • y₀.Y W) (hf • y₁.Y W ⊞₂ hf • y₂.Y W) ≤ _
    rw [← w903466.w658576, w903466.v039638]
    exact mul_le_mul_of_nonneg_left (hsum W hW) hf.2
  have hA := w623087.v815277 2 Prod.fst Prod.snd hsum' _ w437781
  have w008639 : 0 ≤ D' := dist_nonneg
  have w315122 : dist ((v815277 2 Prod.fst Prod.snd (add (y₁.smul hf) (y₂.smul hf))).Y fun o => (Z o, X' o))
      ((add (w206125.smul hf) (y₂'.smul hf)).Y fun o => (Z o, X' o)) ^ 2 ≤
      s + 4 * w648824.v670591 sc 3 * √(D' ^ 2 + s) + 4 * w648824.v670591 sc 3 ^ 2 := by
    refine hmid.trans ?_
    have e1 : √((1 / 2 * D') ^ 2 + s / 4) ≤ √(D' ^ 2 + s) := Real.sqrt_le_sqrt (by nlinarith)
    have e2 := mul_le_mul_of_nonneg_left e1 (by linarith [w032394 3] : (0 : ℝ) ≤ 4 * w648824.v670591 sc 3)
    linarith
  have hnum := w222341 hT (dA := (hf : ℝ) * (3 * w648824.v670591 sc 2)) (by rw [hfr]; linarith [w032394 2])
    dist_nonneg w008639 w240261 w315122
  have w621097 : dist ((v815277 2 Prod.fst Prod.snd (y₀.smul hf)).Y fun o => (Z o, X' o))
      ((add (w206125.smul hf) (y₂'.smul hf)).Y fun o => (Z o, X' o)) ≤ w648824.v670591 sc 4 :=
    (dist_triangle _ _ _).trans (le_trans (add_le_add hA le_rfl) hnum)
  have hpr := w405892.w088325 w437781 (y₀ := y₀.smul hf) (y := ζ.tow889322.smul hf) (ε' := (hf : ℝ) * w648824.v670591 sc 2)
    (δ := (hf : ℝ) ^ 2 * w648824.v670591 sc 3) w621097
    (fun v w573381 w961853 => by
      show w530770 (hf • (w206125.Y fun o => (Z o, X' o)) ⊞₂ hf • (y₂'.Y fun o => (Z o, X' o))) v ≤
        w530770 (hf • ζ.Y Z) v + (hf : ℝ) * w648824.v670591 sc 2 * w225675 v
      have w286148 : w530770 ((w206125.Y fun o => (Z o, X' o)) ⊞₂ (y₂'.Y fun o => (Z o, X' o))) v ≤
          w530770 (ζ.Y Z) v + w648824.v670591 sc 2 * w225675 v := w405892.w867305 H w637320 w155733 w031326 hζ w437781 v w573381 w961853
      exact w493343 hf _ _ _ v _ w286148)
    (by
      show w225675 (hf • ζ.Y Z) ^ 2 - (hf : ℝ) ^ 2 * w648824.v670591 sc 3 ≤
        w530770 (hf • (y₀.Y fun o => (Z o, X' o))) (hf • ζ.Y Z)
      have w800715 : w225675 (ζ.Y Z) ^ 2 - w648824.v670591 sc 3 ≤ w530770 (y₀.Y fun o => (Z o, X' o)) (ζ.Y Z) :=
        w405892.w278083 H hζ₁ hζ₂ hζ w437781
      exact w041741 hf _ _ _ w800715)
  change dist (w831599 Z (hf • (y₀.Y fun o => (Z o, X' o)))) (hf • ζ.Y Z) ^ 2 ≤
    (w648824.v670591 sc 4 + (hf : ℝ) * w648824.v670591 sc 2) * w225675 (w831599 Z (hf • (y₀.Y fun o => (Z o, X' o)))) +
      (hf : ℝ) ^ 2 * w648824.v670591 sc 3 at hpr
  rw [w148671, w903466.v039638, w903466.w889675, hfr] at hpr
  set m := w831599 Z (y₀.Y fun o => (Z o, X' o)) with hm
  have hl := w405892.w521666 H hζ (hF _ w437781)
  have hN : w225675 m ≤ 10 * sc.T ^ (1 / 2000 : ℝ) + dist m (ζ.Y Z) := by
    have := dist_triangle m (ζ.Y Z) 0
    show dist m 0 ≤ _
    change w225675 (ζ.Y Z) ≤ _ at hl
    change dist (ζ.Y Z) 0 ≤ _ at hl
    linarith
  have hD : dist m (ζ.Y Z) ^ 2 ≤ (2 * w648824.v670591 sc 4 + w648824.v670591 sc 2) * w225675 m + w648824.v670591 sc 3 := by
    nlinarith [w032394 2, w032394 3, w032394 4]
  exact w964145 hT dist_nonneg hN hD

end w920300.v193216.w523470
