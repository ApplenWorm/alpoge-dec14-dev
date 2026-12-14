module

public import P.M16091
import P.M13521
import P.M21759
import P.M73642
import P.M10499
import P.M89178
import P.M89966
import P.M51850
import P.M22225

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824.w064875

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w182518

variable {w : w883580.w178017} {sc : w816080} {σ : Type} [Fintype σ] [DecidableEq σ] {q q' : σ → ℕ}
  [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)]

private def w360498 (V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))) (x : w.A.M.F) : w.A.M.F :=
  v036057 w.A.tow058570 2 ((x ⊞₂ (2 : ℝ≥0) • w851296 w.A.tow058570 (fun o => (V o).1)) ⊞₂
    (2 : ℝ≥0) • w851296 w.A.tow058570 (fun o => (V o).2))

private theorem w830021 {V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : w369767 V) (c : ℝ≥0) :
    v050344 V (c • w851296 w.A.tow058570 (fun o => (V o).1)) := by
  have hu := (w352282.w477848 hV).1
  exact v050344.mono ((w889322.w780036 (w := w) c).fix _ hu) fun ω ω' h => by simp only [h]

private theorem w194087 {V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : w369767 V) (c : ℝ≥0) :
    v050344 V (c • w851296 w.A.tow058570 (fun o => (V o).2)) := by
  have hu := (w352282.w477848 hV).2.1
  exact v050344.mono ((w889322.w780036 (w := w) c).fix _ hu) fun ω ω' h => by simp only [h]

private theorem w228901 {V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : w369767 V) {x y : w.A.M.F}
    (hx : v050344 V x) (hy : v050344 V y) : dist (w360498 V x) (w360498 V y) ≤ dist x y := by
  have h1 := w830021 (w := w) hV 2
  have h2 := w194087 (w := w) hV 2
  have fx := w849039.w005887 (w849039.w005887 hx h1) h2
  have w971534 := w849039.w005887 (w849039.w005887 hy h1) h2
  refine (w538842 (fx.w982659 hV.1) (w971534.w982659 hV.1) 2).trans ?_
  refine (w933315 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  refine (w933315 _ _ _ _).trans ?_
  rw [dist_self, add_zero]

private theorem w121654 {V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : w369767 V) {x y : w.A.M.F}
    (hx : v050344 V x) (hy : v050344 V y) :
    dist (w360498 V x) (w360498 V y) ≤
      dist (x ⊞₂ (2 : ℝ≥0) • w851296 w.A.tow058570 (fun o => (V o).1))
        (y ⊞₂ (2 : ℝ≥0) • w851296 w.A.tow058570 (fun o => (V o).1)) := by
  have h1 := w830021 (w := w) hV 2
  have h2 := w194087 (w := w) hV 2
  have fx := w849039.w005887 (w849039.w005887 hx h1) h2
  have w971534 := w849039.w005887 (w849039.w005887 hy h1) h2
  refine (w538842 (fx.w982659 hV.1) (w971534.w982659 hV.1) 2).trans ?_
  refine (w933315 _ _ _ _).trans ?_
  rw [dist_self, add_zero]

private theorem w690723 {V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : w369767 V) {x : w.A.M.F}
    (hx : v050344 V x) : v050344 V (w360498 V x) :=
  w250583 hV.1 (w849039.w005887 (w849039.w005887 hx (w830021 (w := w) hV 2)) (w194087 (w := w) hV 2)) 2

private theorem w615118 {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0} (w965683 : 0 < θ)
    (ζ' : ∀ α, w551197 w sc (q' α) (a α)) {V : w131897 → (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α))} (hV : w369767 V) :
    v036057 w.A.tow058570 θ ((θ • w851296 w.A.tow058570 V ⊞₂ (w889322.v361912 fun α => (ζ' α).tow889322).Y (fun o => (V o).2)) ⊞₂
      θ • w851296 w.A.tow058570 (fun o => (V o).1)) =
      θ • w851296 w.A.tow058570 (fun o => (V o).1) ⊞₂ (w889322.v361912 fun α => (ζ' α).tow889322).Y (fun o => (V o).2) := by
  have w437781 : Indep (fun o => (V o).1) (fun o => (V o).2) := (w352282.w477848 hV).2.2
  have w336062 : w369767 fun o => (V o).1 := (w352282.w477848 hV).1
  have w815779 : w369767 fun o => (V o).2 := (w352282.w477848 hV).2.1
  have w737560 : w851296 w.A.tow058570 V = w851296 w.A.tow058570 (fun o => (V o).1) ⊞₂ w851296 w.A.tow058570 (fun o => (V o).2) :=
    (w878789 w437781).1
  have w368932 : v050344 (fun o => (V o).2) ((w889322.v361912 fun α => (ζ' α).tow889322).Y (fun o => (V o).2)) :=
    (w889322.v361912 fun α => (ζ' α).tow889322).fix _ w815779
  have w099265 : v050344 (fun o => (V o).2) (θ • w851296 w.A.tow058570 (fun o => (V o).2)) :=
    (w889322.w780036 (w := w) θ).fix _ w815779
  have w043907 := w849039.w005887 w099265 w368932
  have w674330 := (w075432 w437781.symm w043907).2
  have w399631 := (w075432 w437781.symm w368932).2
  have w514551 := (w878789 (W := w.A.tow058570) w437781).2
  have e1 : θ • w851296 w.A.tow058570 V ⊞₂ (w889322.v361912 fun α => (ζ' α).tow889322).Y (fun o => (V o).2) =
      θ • w851296 w.A.tow058570 (fun o => (V o).1) ⊞₂ (θ • w851296 w.A.tow058570 (fun o => (V o).2) ⊞₂
        (w889322.v361912 fun α => (ζ' α).tow889322).Y (fun o => (V o).2)) := by
    rw [w737560, w658576]
    refine w336888 ?_
    rw [w126598, w126598, w126598, w659468, w044525 _ (_ ⊞₂ _), w674330, w514551, w044525, w399631]
    simp
  have e2 : (θ • w851296 w.A.tow058570 (fun o => (V o).1) ⊞₂ (θ • w851296 w.A.tow058570 (fun o => (V o).2) ⊞₂
        (w889322.v361912 fun α => (ζ' α).tow889322).Y (fun o => (V o).2))) ⊞₂ θ • w851296 w.A.tow058570 (fun o => (V o).1) =
      (θ + θ) • w851296 w.A.tow058570 (fun o => (V o).1) ⊞₂ (θ • w851296 w.A.tow058570 (fun o => (V o).2) ⊞₂
        (w889322.v361912 fun α => (ζ' α).tow889322).Y (fun o => (V o).2)) := by
    rw [w661912 (θ • w851296 w.A.tow058570 (fun o => (V o).1)), w336888, w224828, w661912]
    rw [w224828, w659468, w659468, w674330]
    simp
  rw [e1, e2, w051627 w336062 w437781 w043907 le_add_self, add_tsub_cancel_right]
  congr 1
  have hN := v193216.w467935.w134492 θ θ w965683 le_rfl (w889322.v361912 fun α => (ζ' α).tow889322) _ w815779
  rw [tsub_self] at hN
  have hN' := dist_le_zero.1 hN
  rw [w661912]
  refine hN'.trans ?_
  show (w889322.v361912 fun α => (ζ' α).tow889322).Y (fun o => (V o).2) ⊞₂ (0 : ℝ≥0) • w851296 w.A.tow058570 (fun o => id ((V o).2)) = _
  rw [w903466.v720974, w360789]

theorem w059850 {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : σ → ℕ → ℝ → ℝ≥0} {θ : ℝ≥0}
    (hθ₀ : (sc.T)⁻¹ ≤ θ) (hθ : θ ≤ 1) (hT : w841544 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    (ζ : ∀ α, w551197 w sc (q α) (a α)) (ζ' : ∀ α, w551197 w sc (q' α) (a α)) (hζ : ∀ α, w464626 (ζ α))
    (hζ' : ∀ α, w464626 (ζ' α)) (hq : ∀ α, (q' α : ℝ) * sc.T ^ 4 ≤ q α) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (w869645 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) (_J : ∀ α, w.w514595 sc (Q α) (a α)) :
    w623087 (w581646 θ q' (w062687 θ id (w889322.v361912 fun α => (ζ α).tow889322)))
      (w889322.box (w889322.w780036 θ) (w889322.v361912 fun α => (ζ' α).tow889322)) (v670591 sc 3 * √(Fintype.card σ)) := by
  intro V hV
  obtain ⟨w336062, w815779, w437781⟩ := w352282.w477848 hV
  have w617924 : w369767 fun o => (V o).1 := w336062
  have w256722 : w369767 fun o => (V o).2 := w815779
  have w133081 : Indep (fun o => (V o).1) (fun o => (V o).2) := w437781
  obtain ⟨w575570, -, hDX⟩ := w352282.w477848 (w440379 hV)
  have w938349 : w369767 fun o => w961946 (V o).1 (V o).2 := w575570
  have w222242 : Indep (fun o => w961946 (V o).1 (V o).2) (fun o => (V o).2) := hDX
  have w404670 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hT.1
  have w965683 : 0 < θ := by
    have : (0 : ℝ) < θ := lt_of_lt_of_le (inv_pos.2 w404670) hθ₀
    exact_mod_cast this
  set P := (w889322.v361912 fun α => (ζ α).tow889322).Y (fun o => w961946 (V o).1 (V o).2) with w799076
  set P' := (w889322.v361912 fun α => (ζ' α).tow889322).Y (fun o => (V o).2) with w073430
  set u := θ • w851296 w.A.tow058570 V with w657862
  have w559257 : v050344 (fun o => w961946 (V o).1 (V o).2) P := (w889322.v361912 fun α => (ζ α).tow889322).fix _ w938349
  have w987756 : v050344 V P := v050344.mono w559257 fun ω ω' h => by rw [h]
  have w862132 : v050344 (fun o => (V o).2) P' := (w889322.v361912 fun α => (ζ' α).tow889322).fix _ w256722
  have w995335 : v050344 V P' := v050344.mono w862132 fun ω ω' h => by rw [h]
  have w730936 : v050344 V u := (w889322.w780036 (w := w) θ).fix V hV
  have w271540 : w851296 w.A.tow058570 (v908891 (fun o => w961946 (V o).1 (V o).2) (fun o => (V o).2)) =
      w851296 w.A.tow058570 (fun o => w961946 (V o).1 (V o).2) ⊞₂ w851296 w.A.tow058570 (fun o => (V o).2) :=
    (w878789 w222242).1
  have w800729 : w851296 w.A.tow058570 (v908891 (fun o => w961946 (V o).1 (V o).2) (fun o => (V o).2)) =
      w851296 w.A.tow058570 V := w816993 V
  have hip := w075432 (W := w.A.tow058570) w222242 w559257
  have w737560 : w851296 w.A.tow058570 V =
      w851296 w.A.tow058570 (fun o => (V o).1) ⊞₂ w851296 w.A.tow058570 (fun o => (V o).2) := (w878789 w133081).1
  have hM : (P ⊞₂ θ • w851296 w.A.tow058570 (fun o => id (w961946 (V o).1 (V o).2))) ⊞₂
      θ • w851296 w.A.tow058570 (fun o => (V o).2) = u ⊞₂ P := by
    have e : (fun o => id (w961946 (V o).1 (V o).2)) = fun o => w961946 (V o).1 (V o).2 := rfl
    rw [e, w336888, ← w658576, ← w271540, w800729, w661912]
    rw [← w658576, ← w271540, w659468, w659468, w659468, hip.1, hip.2]
    simp
  show dist (v036057 w.A.tow058570 θ (w360498 V ((P ⊞₂ θ • w851296 w.A.tow058570
      (fun o => id (w961946 (V o).1 (V o).2))) ⊞₂ θ • w851296 w.A.tow058570 (fun o => (V o).2)) ⊞₂
      θ • w851296 w.A.tow058570 (fun o => (V o).1))) (θ • w851296 w.A.tow058570 (fun o => (V o).1) ⊞₂ P') ≤ _
  rw [hM]
  have hinj : Function.Injective fun x : (∀ α, ZMod (q α)) × (∀ α, ZMod (q' α)) => (x.1, x.2) :=
    fun x y h => by simpa using h
  have w292498 : w360498 V ((2 : ℝ≥0) • u) = (2 : ℝ≥0) • u := by
    have e : (2 : ℝ≥0) • u = (w889322.box (w889322.w780036 (w := w) (2 * θ)) (w889322.w780036 (w := w) (2 * θ))).Y V := by
      show _ = (2 * θ) • w851296 w.A.tow058570 (fun o => (V o).1) ⊞₂ (2 * θ) • w851296 w.A.tow058570 (fun o => (V o).2)
      rw [w657862, smul_smul, w737560, w658576]
    rw [e]
    exact w725601 2 hinj _ V hV w133081 ((w889322.w780036 (w := w) (2 * θ)).fix _ w617924)
      ((w889322.w780036 (w := w) (2 * θ)).fix _ w256722) ((w889322.w780036 (w := w) (2 * θ)).mean _ w617924)
      ((w889322.w780036 (w := w) (2 * θ)).mean _ w256722) rfl
  have w748873 : w360498 V ((2 : ℝ≥0) • P') = (2 : ℝ≥0) • P' := by
    have e : (2 : ℝ≥0) • P' = (v477383.v663963 Prod.snd v477383.w650351
        (w889322.smul (2 : ℝ≥0) (w889322.v361912 fun α => (ζ' α).tow889322))).Y V := rfl
    rw [e]
    exact w725601 2 hinj _ V hV w133081 (v887503.w918122 _)
      ((w889322.smul (2 : ℝ≥0) (w889322.v361912 fun α => (ζ' α).tow889322)).fix _ w256722) w560912.w745794
      ((w889322.smul (2 : ℝ≥0) (w889322.v361912 fun α => (ζ' α).tow889322)).mean _ w256722) (w305512 _).symm
  have h2u : v050344 V ((2 : ℝ≥0) • u) := (w140289 V).1.smul 2 u w730936
  have w322482 : v050344 V ((2 : ℝ≥0) • P) := (w140289 V).1.smul 2 P w987756
  have w031260 : v050344 V ((2 : ℝ≥0) • P') := (w140289 V).1.smul 2 P' w995335
  have w118301 : v050344 V (u ⊞₂ P) := w849039.w005887 w730936 w987756
  have hmid := w440404 u P
  have ha : dist (w360498 V (u ⊞₂ P)) ((2 : ℝ≥0) • u) ≤
      dist (v767560.mid ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • u) := by
    rw [← hmid]
    conv_lhs => rw [← w292498]
    exact w228901 hV w118301 h2u
  have hb : dist (w360498 V (u ⊞₂ P)) (w360498 V ((2 : ℝ≥0) • P)) ≤
      dist (v767560.mid ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P) := by
    rw [← hmid]
    exact w228901 hV w118301 w322482
  have w621878 := w081572 hT ζ ζ' hζ hζ' hq hQ w869645 _J hV
  have w075897 : dist (w360498 V ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P') ≤ 2 * (√(Fintype.card σ) * v670591 sc 2) := by
    have w694113 : dist ((2 : ℝ≥0) • P ⊞₂ (2 : ℝ≥0) • w851296 w.A.tow058570 (fun o => (V o).1))
        ((2 : ℝ≥0) • P' ⊞₂ (2 : ℝ≥0) • w851296 w.A.tow058570 (fun o => (V o).1)) =
        2 * dist (P ⊞₂ w851296 w.A.tow058570 (fun o => (V o).1)) (P' ⊞₂ w851296 w.A.tow058570 (fun o => (V o).1)) := by
      rw [← w658576, ← w658576, w903466.v039638]
      norm_num
    calc dist (w360498 V ((2 : ℝ≥0) • P)) ((2 : ℝ≥0) • P')
        = dist (w360498 V ((2 : ℝ≥0) • P)) (w360498 V ((2 : ℝ≥0) • P')) := by rw [w748873]
      _ ≤ _ := w121654 hV w322482 w031260
      _ = _ := w694113
      _ ≤ _ := by linarith
  have hdc := w418292 hθ ζ ζ' hζ hζ' hV
  have hd : dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P) ≤ dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P') +
      2 * √(6 * Fintype.card σ / sc.T) := by
    rw [w903466.v039638, w903466.v039638]
    push_cast
    linarith
  have hε₁ : 0 ≤ 2 * (√(Fintype.card σ) * v670591 sc 2) :=
    mul_nonneg zero_le_two (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg w404670.le _))
  have hε₂ : 0 ≤ 2 * √(6 * Fintype.card σ / sc.T) := mul_nonneg zero_le_two (Real.sqrt_nonneg _)
  have hsq := w901988 hε₁ hε₂ ha hb w075897 hd
  rw [← w440404 u P'] at hsq
  rw [← w615118 w965683 ζ' hV]
  have w472749 : v050344 V (w360498 V (u ⊞₂ P) ⊞₂ θ • w851296 w.A.tow058570 (fun o => (V o).1)) :=
    w849039.w005887 (w690723 hV w118301) (w830021 (w := w) hV θ)
  have huF : v050344 V ((u ⊞₂ P') ⊞₂ θ • w851296 w.A.tow058570 (fun o => (V o).1)) :=
    w849039.w005887 (w849039.w005887 w730936 w995335) (w830021 (w := w) hV θ)
  refine (w538842 (w472749.w982659 hV.1) (huF.w982659 hV.1) θ).trans ?_
  refine (w933315 _ _ _ _).trans ?_
  rw [dist_self, add_zero]
  have w240261 := w147611 hθ hT ζ' hζ' hq hQ w869645 _J hV
  have w469865 : dist ((2 : ℝ≥0) • u) ((2 : ℝ≥0) • P') ≤ 2 * √(6 * Fintype.card σ * (sc.T ^ (1 / 1000 : ℝ) + 1)) := by
    rw [w903466.v039638]
    push_cast
    linarith
  refine le_trans ?_ (w188019 hT (Nat.cast_nonneg _) w469865 dist_nonneg)
  exact Real.le_sqrt_of_sq_le hsq

end w920300.w648824.w064875
