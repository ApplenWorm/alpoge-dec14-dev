module
public import P.M03453
public import P.M61340
public import P.M53659
public import P.M66872
public import P.M72259
public import P.M09853
public import P.M10273
public import P.M18884
public import P.M77798

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098

open w883580 w357961 w357961.w080701 w903466 w920300.v477383 w920300.w047857

def w006791 : Prop :=
  ∃ c : ℕ, ∃ C : ℝ, ∀ {w : w883580.w178017} {sc : w816080} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ] [DecidableEq Φ] {k₀ : ℤ}
    {Θ z lo U w683295 US zc : ℝ} {q₁ w397086 q₂ : ℕ} [NeZero q₁] [NeZero w397086] [NeZero q₂] {R₀ : ℕ},
    v037641 h η β r k₀ → w111917 c Θ w sc h η β r Φ k₀ z lo U w683295 US zc 0 0 0 0 0 →
    4 ^ w021946 β r * (w021946 β r + 1) * sc.T ^ 10 * w397086 ≤ q₁ → (q₂ : ℝ) * sc.T ^ 10 ≤ w397086 → zc ≤ Real.log q₁ →
    zc ≤ Real.log q₂ → Real.log q₁ ≤ z → w841399 h * w288658 β r * sc.G ^ 2 + 2 ≤ R₀ → (R₀ : ℝ) ≤ sc.G ^ 4 →
    ∀ ζ : ∀ x : w386538 Φ β r, w551197 w sc q₁ ((w772776 (β := β) h η k₀ x).w321324 h η), (∀ x, w648824.w464626 (ζ x)) →
      ∀ ζ₂ : ∀ x : w386538 Φ β r, w551197 w sc q₂ ((w053920 (β := β) h η k₀ x).w321324 h η), (∀ x, w648824.w464626 (ζ₂ x)) →
        Le w961946 (w655082 h w397086 R₀ (w889322.v361912 fun x => (ζ x).tow889322)) (w889322.v361912 fun x => (ζ₂ x).tow889322)
          ((C * w648824.v670591 sc 8 + C * η * Real.sqrt (r * Θ)) * Real.sqrt (Fintype.card (w386538 Φ β r)))

set_option maxHeartbeats 800000 in
theorem w540157 : w006791 := by
  obtain ⟨w929975, CA, hCA, hA⟩ := w432712.w509993
  obtain ⟨w010438, w450218, hCB, hB⟩ := w811111.w539091
  obtain ⟨w879939, w110973, hCE, hE⟩ := w014735.w367628
  obtain ⟨w930378, hD⟩ := w452902.w822697 w450218
  refine ⟨max w929975 (max w010438 (max w930378 w879939)), CA + 2 * w450218 + w110973, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U w683295 US zc q₁ w397086 q₂ _ _ _ R₀ hN hR hq₁ hq₂ hz₁ hz₂ w475613 hR₀ w546219 ζ hζ ζ₂ hζ₂
  have hRA := w111917.mono (le_max_left _ _) hR
  have w544230 := w111917.mono (le_max_of_le_right (le_max_left _ _)) hR
  have w542852 := w111917.mono (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hR
  have hRE := w111917.mono (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hR
  have hbij : ∀ d : w502244.Box (fun _ : w386538 Φ β r => q₂),
      Function.Bijective fun b : w502244.Box (fun _ : w386538 Φ β r => w397086) => w961946 b d := by
    intro d
    refine ⟨fun a b hab => funext fun α => ?_, fun c => ⟨fun α => c α - ((d α).val : ZMod w397086), funext fun α => ?_⟩⟩
    · have := congrFun hab α
      simpa [w961946] using this
    · simp [w961946]
  by_cases w646646 : Fintype.card (w386538 Φ β r) = 0
  · haveI : IsEmpty (w386538 Φ β r) := Fintype.card_eq_zero_iff.mp w646646
    refine ⟨hbij, fun A X _ => ?_⟩
    have hA : (fun o => w961946 (A o) (X o)) = A := funext fun o => funext fun α => isEmptyElim α
    have hz : Real.sqrt (Fintype.card (w386538 Φ β r) : ℝ) = 0 := by rw [w646646]; simp
    simp only [hA, dist_self, hz, mul_zero, le_refl]
  have hM1 : 1 ≤ (Fintype.card (w386538 Φ β r) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr w646646
  obtain ⟨Q₂, Q, w272274, w201064, w307765, w196250, m1, w066881, w894543, w258653, w743280, w399601, w605206, w844132, w475316, w745251, w021248, w542764, w661637, w610017, w343279, w513829⟩ :=
    hD hN w542852 hq₁ hq₂ hz₁ hz₂ w475613
  haveI : NeZero Q₂ := ⟨w201064.ne'⟩
  haveI : NeZero Q := ⟨w307765.ne'⟩
  haveI : NeZero w272274 := ⟨w196250.ne'⟩
  obtain ⟨J⟩ := w513829
  have w569935 := hA hN hRA m1 w066881 w399601 w844132 w475316 w542764 w661637 w610017 w743280 hz₂ w343279 hR₀ w546219 J ζ₂ hζ₂
  have w493937 := hB hN w544230 hM1 m1 hq₁ w894543 w258653 w399601 w605206 w844132 w475316 hz₁ w745251 w021248 w475613 hR₀ w546219 J ζ hζ
  have w404670 : 0 < sc.T := by linarith [sc.w487912]
  have hn : w623087 (w062687 1 Prod.fst (v663963 (fun p : (w502244.Box fun _ : w386538 Φ β r => Q) ×
        (w502244.Box fun _ : w386538 Φ β r => w397086) => w961946 p.1 p.2)
        (w182047.w028835 (q := fun _ : w386538 Φ β r => Q) (fun _ => w397086))
        (w655082 h Q R₀ (w889322.v361912 fun x => (J x).tow223076.tow889322))))
      (w062687 1 Prod.fst (v663963 Prod.snd w650351 (w655082 h w397086 R₀ (w889322.v361912 fun x => (ζ x).tow889322))))
      (w450218 * w648824.v670591 sc 8 * Real.sqrt (Fintype.card (w386538 Φ β r))) := by
    intro X hX
    have h1 := w493937 (fun o => (X o).1) (fun o => (X o).2) hX
    show dist ((w655082 h Q R₀ _).Y (fun o => w961946 (X o).1 (X o).2) ⊞₂
        (1 : ℝ≥0) • w851296 w.A.tow058570 (fun o => (X o).1))
      ((w655082 h w397086 R₀ _).Y (fun o => (X o).2) ⊞₂ (1 : ℝ≥0) • w851296 w.A.tow058570 (fun o => (X o).1)) ≤ _
    simpa only [one_smul] using h1
  have w522455 : 0 ≤ Real.log (w272274 : ℝ) := Real.log_nonneg (by exact_mod_cast w196250)
  have w478351 : Real.log (∏ _x : w386538 Φ β r, (w272274 : ℝ)) = Fintype.card (w386538 Φ β r) * Real.log w272274 := by
    rw [Finset.prod_const, Finset.card_univ, Real.log_pow]
  have hMod := w036501 (q' := Q) hN.h_pos hN.w879364 R₀ (w889322.v361912 fun x => (J x).tow223076.tow889322) le_rfl
  have w646646 : (0 : ℝ) ≤ Fintype.card (w386538 Φ β r) := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.log (∏ _x : w386538 Φ β r, (w272274 : ℝ)) := by rw [w478351]; positivity
  have hS1 : Real.log (∏ _x : w386538 Φ β r, (w272274 : ℝ)) ≤ Fintype.card (w386538 Φ β r) * sc.T ^ (1 / 1000 : ℝ) := by
    rw [w478351]
    have : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := by positivity
    exact mul_le_mul_of_nonneg_left (by linarith) w646646
  have w285604 := hE hN hRE hM1 hS0 hS1
  have hTm : sc.T ^ (-10 : ℝ) = (sc.T ^ 10)⁻¹ := by
    rw [Real.rpow_neg w404670.le]; norm_cast
  have ht : (q₂ : ℝ) ≤ sc.T ^ (-10 : ℝ) * w397086 := by
    rw [hTm, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hq₂
  have hτ := w935144.w747504 (σ := w386538 Φ β r) (Q := Q) (w397086 := w397086) (q₂ := q₂) ht
  have w551961 : 0 ≤ (Fintype.card (w386538 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) := by positivity
  have hτ1 : (Fintype.card (w386538 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
    have hc := hR.card_le
    have h2 : sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (-10 : ℝ) ≤ 1 := by
      rw [← Real.rpow_add w404670]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sc.w487912]) (by norm_num)
    calc (Fintype.card (w386538 Φ β r) : ℝ) * sc.T ^ (-10 : ℝ) ≤ sc.T ^ (1 / 100000 : ℝ) * sc.T ^ (-10 : ℝ) :=
          mul_le_mul_of_nonneg_right hc (by positivity)
      _ ≤ 1 := h2
  have hdesc := w975252 (act := w961946) (act' := w961946) hbij
    (w182047.w028835 (q := fun _ : w386538 Φ β r => Q) (fun _ => w397086)) 1 hn hMod w551961 hτ1 (by convert hτ using 2 <;> simp) w569935
  refine ⟨hdesc.1, fun A X w611673 => (hdesc.2 A X w611673).trans ?_⟩
  have hη : 0 ≤ η := hN.w890138.le
  have hx : 0 ≤ (2 * w450218 + w110973) * η * Real.sqrt (r * Θ) * Real.sqrt (Fintype.card (w386538 Φ β r)) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hη) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  linarith [w285604, hx]

end w920300.v468098
