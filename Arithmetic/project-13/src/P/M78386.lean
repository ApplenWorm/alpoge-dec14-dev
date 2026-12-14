import P.M89658
import P.M40766
import P.M03897
import P.M17587

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w628006 v405171 w544844 w660530)
open w439130.G (w036615 w536022)

variable {ι : Type} [Finite ι] [DecidableEq ι]

private theorem w853889 {n : ℕ} {dep : ι → ℕ} (w578199 : ∀ l, dep l ≤ n) (κ : ℝ)
    (hκ : 0 ≤ κ) (s t : w036615 dep → ℝ≥0) (β : w036615 dep) (hβ : 1 / 2 ≤ s β ∨ 1 / 2 ≤ t β) :
    κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * v376252 (w536022 dep) n κ x y * G.wt dep s t y := by
  have hnn : ∀ x y, 0 ≤ (G.wt (n := n) dep s t x : ℝ) * v376252 (w536022 dep) n κ x y * G.wt dep s t y := by
    intro x y
    have : 0 ≤ v376252 (w536022 dep) n κ x y := by
      unfold v376252
      split_ifs <;> positivity
    positivity
  have hj : G.w036615.v879376 β < n := G.w838611 w578199 β
  have key : ∀ (b : Bool) (u : ℝ≥0), 1 / 2 ≤ u → (u = if b then t β else s β) →
      κ / 4 ≤ ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * v376252 (w536022 dep) n κ x y * G.wt dep s t y := by
    intro b u hu w108786
    set x₀ : w536022 dep × Fin n := ((β, b), ⟨G.w036615.v879376 β, hj⟩)
    have hw : (G.wt (n := n) dep s t x₀ : ℝ) = u := by
      cases b <;> simp [x₀, G.wt, w108786]
    have hg : v376252 (w536022 dep) n κ x₀ x₀ = ((G.w036615.v879376 β : ℕ) + 1) * κ := by
      simp [v376252, x₀]
    have hu' : (1 / 2 : ℝ) ≤ u := by exact_mod_cast hu
    have hj1 : (1 : ℝ) ≤ (G.w036615.v879376 β : ℕ) + 1 := by
      linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (G.w036615.v879376 β : ℕ))]
    calc κ / 4 ≤ (u : ℝ) * (((G.w036615.v879376 β : ℕ) + 1) * κ) * u := by
          have h1 : κ ≤ ((G.w036615.v879376 β : ℕ) + 1) * κ := le_mul_of_one_le_left hκ hj1
          nlinarith [mul_le_mul hu' hu' (by norm_num) (by linarith)]
      _ = (G.wt (n := n) dep s t x₀ : ℝ) * v376252 (w536022 dep) n κ x₀ x₀ * G.wt dep s t x₀ := by
          rw [hw, hg]
      _ ≤ ∑ y, (G.wt (n := n) dep s t x₀ : ℝ) * v376252 (w536022 dep) n κ x₀ y * G.wt dep s t y :=
          Finset.single_le_sum (fun y _ => hnn x₀ y) (Finset.mem_univ _)
      _ ≤ _ := Finset.single_le_sum (f := fun x => ∑ y, (G.wt (n := n) dep s t x : ℝ) *
            v376252 (w536022 dep) n κ x y * G.wt dep s t y)
            (fun x _ => Finset.sum_nonneg fun y _ => hnn x y)
            (Finset.mem_univ _)
  rcases hβ with h | h
  · exact key false (s β) h rfl
  · exact key true (t β) h rfl

private theorem w125689 {L : Type*} [w694147 L] (w : w560912 L) (x x' : ℝ) :
    w919496.v560712 (w.step x) (w.step x') ≤ |w919496.val (w.step x) - w919496.val (w.step x')| := by
  rcases le_total x x' with h | h
  · rw [w919496.w640794, w919496.w217093 (w.anti h)]
    exact le_abs_self _
  · rw [w919496.w217093 (w.anti h), abs_sub_comm]
    exact le_abs_self _

theorem w624552 : w359948 := by
  intro w520528 _ _ w831455 A n ι _ _ K dep τ a hK hS N c z s t y l b h hN hw hy hl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, w690640, w788802, w790653, -⟩ := w439130.E.w175802.w981460
  obtain ⟨w506021, w188411⟩ := hy
  obtain ⟨w040182, w795580⟩ := (w831455 K hK).step c y l w506021
  have w605702 := hK.w885716
  refine ⟨w040182, ?_, ?_⟩
  · have w715732 : (100 : ℝ) ≤ K.D₀ := by
      have := hK.w189020 (i := 0) (j := 60) (by norm_num)
      rw [pow_zero, mul_one] at this
      exact this.trans (hK.w144903.trans hK.low.2.2.1)
    push_cast
    linarith
  refine (w520528 K.S).mono w188411 (by push_cast; nlinarith [hK.w837146]) fun P hP hPR E hE => ?_
  obtain ⟨hF, hT⟩ := hPR
  have w745764 : w395727 ((P.1 : ℕ) ^ n) a.F E ((90 : ℕ) * K.π) := by exact_mod_cast hE
  have hdy := hT E w745764
  have hU : w369767 (fun ω α => E α ω) := hE.1
  have w513829 := (K.S.cont P hP).w515110
  set w := K.S.v749107 (w346892 K dep z) (G.wt dep s t) P E with w381514
  have w387345 : K.S.v749107 (w346892 K dep z) ((N : ℝ≥0) • G.wt dep s t) P E = (N : ℝ≥0) • w :=
    w513829.smul E _ _ _ hU hF
  have w128625 : (0 : ℝ≥0) < N := by exact_mod_cast hN
  set y' : A.M.F := (N : ℝ≥0)⁻¹ • y with w132041
  have hd : dist (A.w420401 P y') w ≤ K.w485201 52 := by
    have hw' : w = (N : ℝ≥0)⁻¹ • ((N : ℝ≥0) • w) := (inv_smul_smul₀ w128625.ne' w).symm
    rw [w132041, v166225.w817772, hw', ← w387345, w903466.v039638]
    calc (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) *
          dist (A.w420401 P y) (K.S.v749107 (w346892 K dep z) ((N : ℝ≥0) • G.wt dep s t) P E)
        ≤ (((N : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) * (N * K.w485201 52) :=
          mul_le_mul_of_nonneg_left hdy (by positivity)
      _ = K.w485201 52 := by
        have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
        push_cast
        field_simp
  have hnorm : w.v008408 = ProbabilityTheory.gaussianReal 0 (w225675 w ^ 2).toNNReal :=
    w513829.normal E _ _ hU hF
  set v : ℝ≥0 := (w225675 w ^ 2).toNNReal with w826706
  have w573381 : K.lam ^ 2 / 12 ≤ (v : ℝ) := by
    have w156420 : w225675 w ^ 2 =
        ∑ x, ∑ y, (G.wt (n := n) dep s t x : ℝ) * v376252 (w536022 dep) n K.S.κ x y * G.wt dep s t y := by
      rw [← w903466.w206583]
      exact w513829.gram E _ _ _ hU hF
    obtain ⟨β, hβ⟩ := hw.2
    have hq4 := w853889 (fun l => (hS.w559634 l).2) K.S.κ K.S.w963999 s t β hβ
    rw [w826706, Real.coe_toNNReal _ (sq_nonneg _), w156420]
    obtain ⟨w456038, -⟩ := hK.w927159
    linarith
  have w961853 : (0 : ℝ) < v := lt_of_lt_of_le (by positivity) w573381
  have w598398 : 0 < v := by exact_mod_cast w961853
  have hsq : K.lam / 2 ≤ Real.sqrt v * Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_mul w961853.le]
    apply Real.le_sqrt_of_sq_le
    nlinarith [Real.pi_gt_three]
  have w227713 : K.lam / 2 ≤ Real.sqrt (2 * Real.pi * v) := by
    rw [mul_comm (2 * Real.pi), Real.sqrt_mul w961853.le]
    exact hsq
  have w424931 : y'.step ((l : ℝ) / N) = y.step l := by
    rw [w132041, w560912.w927538 (inv_ne_zero w128625.ne')]
    congr 1
    have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    push_cast
    field_simp
  have hr := hK.w317451 35
  have hR := w790653 _ (A.w420401 P y') w v (K.w485201 52) (K.w485201 35) ((l : ℝ) / N) w598398 hr hnorm hd
  rw [v166225.w345391, w424931] at hR
  have hshift : w919496.v560712 (w.step ((l : ℝ) / N)) (w.step b) ≤ 2 * h / K.lam := by
    refine (w125689 w _ _).trans ?_
    rw [w788802 _ w v w598398 hnorm, w788802 _ w v w598398 hnorm]
    refine (w690640 _ _ _ (Real.sqrt_pos.2 w961853)).trans ?_
    have hh : 0 ≤ h := (abs_nonneg _).trans hl
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) hsq) w605702]
    nlinarith [mul_le_mul_of_nonneg_left hsq hh, mul_le_mul_of_nonneg_right hl w605702.le]
  have w502249 : K.w485201 52 / K.w485201 35 = 1 / (K.Q : ℝ) ^ 17 := by
    rw [div_eq_div_iff hr.ne' (hK.w654653 17).ne',
      ← hK.w576254 (a := 17) (i := 35) (j := 52) rfl]
    ring
  have w886000 : 2 * (K.w485201 52 / K.w485201 35) ^ 2 = 2 / (K.Q : ℝ) ^ 34 := by
    rw [w502249, div_pow, one_pow, ← pow_mul]
    ring
  have w062432 : 2 * K.w485201 35 / Real.sqrt (2 * Real.pi * v) ≤ 4 / (K.Q : ℝ) ^ 35 := by
    rw [div_le_div_iff₀ (lt_of_lt_of_le (by positivity) w227713) (hK.w654653 35)]
    have h1 := hK.w576254 (a := 35) (i := 0) (j := 35) rfl
    rw [v479324.w306008.w962076] at h1
    linarith
  have w740289 : 2 / (K.Q : ℝ) ^ 34 + 4 / (K.Q : ℝ) ^ 35 ≤ 1 / (K.Q : ℝ) ^ 32 := by
    have h32 := hK.w654653 32
    have w178095 : (K.Q : ℝ) ^ 34 = (K.Q : ℝ) ^ 2 * (K.Q : ℝ) ^ 32 := by ring
    have w736609 : (K.Q : ℝ) ^ 35 = (K.Q : ℝ) ^ 3 * (K.Q : ℝ) ^ 32 := by ring
    have w376242 : (10000 : ℝ) ≤ (K.Q : ℝ) ^ 2 :=
      calc (10000 : ℝ) = 100 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) * K.Q := mul_le_mul hK.w311877 hK.w311877 (by norm_num) hK.w955518.le
        _ = (K.Q : ℝ) ^ 2 := by ring
    have w853793 : (1000000 : ℝ) ≤ (K.Q : ℝ) ^ 3 :=
      calc (1000000 : ℝ) = 10000 * 100 := by norm_num
        _ ≤ (K.Q : ℝ) ^ 2 * K.Q := mul_le_mul w376242 hK.w311877 (by norm_num) (by positivity)
        _ = (K.Q : ℝ) ^ 3 := by ring
    rw [w178095, w736609, ← div_div, ← div_div, ← add_div]
    refine div_le_div_of_nonneg_right ?_ h32.le
    have : 2 / (K.Q : ℝ) ^ 2 ≤ 2 / 10000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) w376242
    have : 4 / (K.Q : ℝ) ^ 3 ≤ 4 / 1000000 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) w853793
    linarith
  change w919496.v560712 (A.v040221 P (y.step l)) (w.step b) ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam
  calc w919496.v560712 (A.v040221 P (y.step l)) (w.step b)
      ≤ w919496.v560712 (A.v040221 P (y.step l)) (w.step ((l : ℝ) / N)) +
          w919496.v560712 (w.step ((l : ℝ) / N)) (w.step b) :=
        w919496.w654087 _ _ _
    _ ≤ 1 / (K.Q : ℝ) ^ 32 + 2 * h / K.lam := by linarith

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959

private theorem w665369 {L : Type*} [Lattice L] [w919496 L] (a a' b b' : L) :
    w919496.v560712 (a ⊔ a') (b ⊔ b') ≤ w919496.v560712 a b + w919496.v560712 a' b' := by
  have right := w919496.w886451 a' b' b
  rw [sup_comm a', sup_comm b'] at right
  linarith [w919496.w654087 (a ⊔ a') (b ⊔ a') (b ⊔ b'), w919496.w886451 a b a']

private theorem w570256 {L : Type*} [Lattice L] [w919496 L] (a a' b b' : L) :
    w919496.v560712 (a ⊓ a') (b ⊓ b') ≤ w919496.v560712 a b + w919496.v560712 a' b' := by
  have right := w919496.w899867 a' b' b
  rw [inf_comm a', inf_comm b'] at right
  linarith [w919496.w654087 (a ⊓ a') (b ⊓ a') (b ⊓ b'), w919496.w899867 a b a']

private theorem w501671 {A : v166225} {n : ℕ} {K : v479324 A n} (hK : K.w306008) {c c' : ℕ} {X : ℝ}
    (hX : X ≤ ((c : ℝ) + c') * K.D₀) (hcc : c + c' ≤ K.Q ^ 9) :
    2 * X / (1 / (K.Q : ℝ) ^ 60) ≤ K.μ := by
  have w626819 : (c : ℝ) + c' ≤ (K.Q : ℝ) ^ 9 := by exact_mod_cast hcc
  have hD := hK.w578368
  have hq := hK.w654653 60
  have w004267 := hK.w189020 (i := 9) (j := 20) (by norm_num)
  have w822322 := (hK.w654653 9).le
  have e1 : (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.μ / (K.Q : ℝ) ^ 60 :=
    calc (K.Q : ℝ) ^ 20 * K.D₀ ≤ K.S.η * K.μ := hK.w096252
      _ ≤ 1 / (K.Q : ℝ) ^ 60 * K.μ := mul_le_mul_of_nonneg_right hK.tr.2 hK.w837146
      _ = K.μ / (K.Q : ℝ) ^ 60 := by ring
  have e2 : (K.Q : ℝ) ^ 20 * K.D₀ * (K.Q : ℝ) ^ 60 ≤ K.μ := (le_div_iff₀ hq).1 e1
  have w694113 : 2 * X ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
    have w033666 : 2 * (((c : ℝ) + c') * K.D₀) ≤ (K.Q : ℝ) ^ 20 * K.D₀ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith) hD.le
    linarith
  rw [div_div_eq_mul_div, div_one]
  exact (mul_le_mul_of_nonneg_right w694113 hq.le).trans e2

theorem w892042 : w608807 := by
  intro w411657 A n ι _ _ K dep τ a hK _ T T' U U' ϱ w457498 c c' hT
  have w072617 := w411657 K.S
  obtain ⟨w909964, w277076, w377402⟩ := hT
  have hD := hK.w578368
  have hμ := hK.w837146
  refine ⟨fun w041845 hc => ?_, fun hT' hcc => ?_⟩
  · have hc' : (c : ℝ) ≤ c' := by exact_mod_cast hc
    exact ⟨w909964, w277076.trans (mul_le_mul_of_nonneg_right hc' hD.le),
      w072617.mono w377402 (mul_le_mul_of_nonneg_right hc' hμ) fun P _ hP E hE => (hP E hE).trans w041845⟩
  obtain ⟨w373508, w839933, w096893⟩ := hT'
  obtain ⟨hsum, hsup, hinf, bsup, w212762⟩ := K.S.w727006.box.sup T T' w909964 w373508
  have hε : (0 : ℝ) < 1 / (K.Q : ℝ) ^ 60 := by
    have := hK.w654653 60
    positivity
  have hX : 4 - A.v957260 T - A.v957260 T' ≤ ((c : ℝ) + c') * K.D₀ := by linarith
  have w725415 := w501671 hK hX hcc
  have count : (c : ℝ) * K.μ + c' * K.μ + 2 * (4 - A.v957260 T - A.v957260 T') / (1 / (K.Q : ℝ) ^ 60) ≤
      ((c + c' + 1 : ℕ) : ℝ) * K.μ := by
    push_cast
    linarith
  have w770819 := w072617.and (w072617.and w377402 w096893) (w072617.w298296 bsup hsum hε)
  have w554569 := w072617.and (w072617.and w377402 w096893) (w072617.w298296 w212762 hsum hε)
  refine ⟨⟨v166225.w842092 w909964 w373508, ?_, w072617.mono w770819 count fun P _ hP E hE => ?_⟩,
    ⟨v166225.w067405 w909964 w373508, ?_, w072617.mono w554569 count fun P _ hP E hE => ?_⟩⟩
  · push_cast
    linarith
  · linarith [w665369 (A.v040221 P T) (A.v040221 P T') (U P E) (U' P E),
      w919496.w654087 (A.v040221 P (T ⊔ T')) (A.v040221 P T ⊔ A.v040221 P T') (U P E ⊔ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]
  · push_cast
    linarith
  · linarith [w570256 (A.v040221 P T) (A.v040221 P T') (U P E) (U' P E),
      w919496.w654087 (A.v040221 P (T ⊓ T')) (A.v040221 P T ⊓ A.v040221 P T') (U P E ⊓ U' P E),
      hP.1.1 E hE, hP.1.2 E hE, hP.2]

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.E (v936915 w931289 w932892 w060389 w395727)
open w439130.E.w816080 (v987712 w660530)
open w439130.G (w036615 w536022)

variable {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n}
  {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem w964861 (hR : w749415) (hF : w695697) {a : v235887 K dep τ} (hK : K.w306008)
    (V : a.w516549) {g : w354531} {z : ι → K.C → ℤ} {s t : w036615 dep → ℝ≥0} (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1)
    (hoff : w932892 (w060389 g a.F) (v987712 (w093002 K dep z) a.F) K.π) :
    K.w765278 a.F (w346892 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t) ((1 : ℕ) * K.w485201 52)
      90 1 := by
  obtain ⟨h₀, -, -, w275348, -⟩ := (hF K).2 dep z 0
  rw [h₀, zero_add] at w275348
  have w325487 : w932892 (w060389 g a.F) (v987712 (w093002 K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
    rwa [Nat.cast_one, one_mul]
  have h₁ := (hR K hK a.F (K.w581994 (w536022 dep))).carry a.F (w093002 K dep z) (w346892 K dep z) g
    (G.wt dep s t) (V.x s t) (K.w485201 60) 99 1 1 a.w024166.1 w325487 w275348 (V.rep s t hst).2.1
  have h₂ := (hR K hK a.F (w346892 K dep z)).mono _ _ _ _ _ 90 _ 1 h₁
    (hK.w841343 (i := 52) (j := 60) (by norm_num)) (by norm_num) le_rfl
  simpa using h₂

private theorem w572142 (hS : w973191) {a : v235887 K dep τ} (hK : K.w306008)
    (w965514 : v088177 K dep τ) (V : a.w516549) {g : w354531} {z : ι → K.C → ℤ} {s t : w036615 dep → ℝ≥0} (l : ℤ)
    (hw : w660530 s t)
    (h : K.w765278 a.F (w346892 K dep z) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) (g • V.x s t)
      ((1 : ℕ) * K.w485201 52) 90 1) :
    a.w059462 (A.w362792 g ((V.x s t).step l)) (w411932 K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 := by
  have h₁ := hS a hK w965514 1 1 z s t (g • V.x s t) l (l : ℝ) 0 one_pos hw h (by simp)
  have e : (1 / (K.Q : ℝ) ^ 32 + 2 * 0 / K.lam) = 1 / (K.Q : ℝ) ^ 32 := by simp
  rw [e] at h₁
  exact h₁

theorem w614420 : w780080 := by
  intro hR hF hP hS hO A n ι _ _ K dep τ a hK w965514 V
  have w043798 : ∀ (g : w354531) z s t (l : ℤ), w660530 s t →
      w932892 (w060389 g a.F) (v987712 (w093002 K dep z) a.F) K.π →
      a.w059462 (A.w362792 g ((V.x s t).step l)) (w411932 K z s t l) (1 / (K.Q : ℝ) ^ 32) 3 ∧
      (s ≤ t → a.w059462 (A.w362792 g ((V.x s t).step l)) (w411932 K 0 s t l) (1 / (K.Q : ℝ) ^ 32) 3) := by
    intro g z s t l hw hoff
    have hrp := w964861 hR hF hK V hw.1 hoff
    refine ⟨w572142 hS hK w965514 V l hw hrp, fun hle => w572142 hS hK w965514 V l hw ?_⟩
    exact hP K hK a.F z 0 s t _ _ _ _ _ (fun β => Or.inl (hle β)) hrp
  have hadm : ∀ x, a.v364617 x → w878527 K a.q a.w892880 2 x.y := fun x hx l I =>
    (hx.1 l I).trans (by gcongr; norm_num)
  refine ⟨w043798, fun x hx => ⟨(w043798 (a.mv x.y) x.y x.s x.t _ hx.2 (a.w616100 x.y (hadm x hx))).1,
    ?_⟩⟩
  have hrp := w964861 hR hF hK V hx.2.1 (a.w616100 x.y (hadm x hx))
  have w054873 := V.w247121 x.s x.t x.β
  have hb : |((V.w499190 x.s x.t x.β : ℤ) : ℝ) / ((1 : ℕ) : ℝ) - x.β * K.sig| ≤ 2 * K.w485201 4 := by
    rw [Nat.cast_one, div_one, abs_le]
    constructor <;> linarith [w054873.1, w054873.2]
  have h₁ := hS a hK w965514 1 1 x.y x.s x.t _ _ _ _ one_pos hx.2 hrp hb
  have e : 2 * (2 * K.w485201 4) / K.lam = 4 / (K.Q : ℝ) ^ 4 := by
    rw [v479324.w306008.w759747]
    field_simp [hK.w885716.ne', (hK.w654653 4).ne']
    ring
  have h32 : 1 / (K.Q : ℝ) ^ 32 ≤ 1 / (K.Q : ℝ) ^ 4 :=
    one_div_le_one_div_of_le (hK.w654653 4) (hK.v321964 (by norm_num))
  have hle : 1 / (K.Q : ℝ) ^ 32 + 2 * (2 * K.w485201 4) / K.lam ≤ 5 / (K.Q : ℝ) ^ 4 := by
    rw [e]
    have : 1 / (K.Q : ℝ) ^ 4 + 4 / (K.Q : ℝ) ^ 4 = 5 / (K.Q : ℝ) ^ 4 := by ring
    linarith
  exact (hO a hK w965514 _ (V.val x) _ (V.w253013 x) _ _ _ _ h₁).1 hle le_rfl

end w439130.w906888.w682013.v992012

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466

namespace w188647

theorem w209821 (A : v166225) (T : A.M.Sub Unit) : w225675 (w560912.v777704 T).w219048 ≤ 1 := by
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.v296260
  have h₁ := w560912.w257955 hm (w560912.v777704 T)
  have h₂ : w225675 (w560912.v777704 T) ^ 2 ≤ 1 := (w560912.w626534 T).trans_le ((w560912.w021539 T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (w603083 _)).1 h₂)

theorem w253673 {A : v166225} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] {K : v479324 A n}
    {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : v235887 K dep τ) {z : ι → K.C → ℤ} (hz : a.w668408 z) :
    w878527 K a.q a.w892880 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

end w188647

open w188647

theorem w235320 : w602359 := by
  intro w566272 w223887 w889512 w907312 A n ι _ _ K dep τ a hK hS V z x hz hx w240261
  have w727006 := w223887 K hK
  have w988505 := w566272 K.S a.F
  obtain ⟨w601594, w795580, w305054⟩ := w907312 a hK hS V x hx w240261
  have w356087 : K.w698470 (((1 : ℕ) : ℝ≥0) • w560912.v777704 (x.eval V.val)) :=
    (w727006.ind 1 _ 0 w601594 w795580 hK.w886673 (w727006.mono 0 1 0 w727006.zero zero_le_one)).1
  have w495259 := w727006.mv (a.mv z)⁻¹ _ w356087.1
  have hmid := w495259.2.2.2.2 w356087
  have hinv := ((w889512 K).2 dep z 0).2.2.1
  have w018716 := ((w889512 K).2 dep (-z) 0).2.2.2.1.1
  have w524750 : K.S.w836350 a.F (((1 : ℕ) : ℝ≥0) • w560912.v777704 (x.eval V.val))
      (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) (10 * K.π + K.π) ((K.Q : ℝ) ^ 10 * K.μ) :=
    w988505.mono _ _ _ _ _ _ _ (w305054 1) le_rfl (by linarith [hK.w987722.1])
      (mul_le_mul_of_nonneg_right (hK.v321964 (by norm_num)) hK.w837146)
  have w800729 := w988505.move (w093002 K dep z) (w093002 K dep (-z)) (a.mv z) _ _ _ _ _ a.w024166.1
    (a.w616100 z (w253673 a hz)) w018716 hinv w524750
  have htop := a.top _ _ hmid (by positivity) w800729
  have hvol : (A.v132842 a.q).w907786 (a.mv z • a.Λ) = 0 := (A.w713460 a.q (a.mv z) a.Λ).1.trans a.w907786
  have h₃ := K.S.w727006.twist.ind a.q (a.mv z • a.Λ) (x.eval V.val) ((1 : ℕ) : ℝ≥0) hvol
  have h₁ := (K.S.w727006.twist.inv a.q (a.mv z) a.Λ).2 _ hmid.1
  rw [smul_inv_smul, h₃] at h₁
  have hΨ : a.v494687 z (x.eval V.val) =
      -A.w781854 a.q a.Λ ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • w560912.v777704 (x.eval V.val)) := by
    rw [← h₁]
    simp [v235887.v494687]
  have hn : w225675 ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • w560912.v777704 (x.eval V.val)).w219048 ≤ 1 := by
    rw [w495259.2.1, w560912.w500733, w889675]
    simpa using w209821 A (x.eval V.val)
  have w513829 := hK.w705503
  have e₁ : K.w485201 10 * K.J * w225675 ((a.mv z)⁻¹ • ((1 : ℕ) : ℝ≥0) • w560912.v777704 (x.eval V.val)).w219048 ≤
      K.w485201 10 * K.J := mul_le_of_le_one_right (mul_nonneg (hK.w317451 10).le w513829.le) hn
  have e₂ : (K.Q : ℝ) ^ 11 * K.lam * K.J * (((1 : ℕ) : ℝ) / (K.Q : ℝ) ^ 15) = K.w485201 4 * K.J := by
    have := hK.w654653 15
    have := hK.w654653 4
    simp only [v479324.w485201, v479324.lam, Nat.cast_one]
    field_simp
  have e₃ : K.w485201 10 + K.w485201 4 + K.w485201 40 ≤ K.w485201 2 := by
    linarith [hK.w841343 (i := 3) (j := 10) (by norm_num), hK.w841343 (i := 3) (j := 4) (by norm_num),
      hK.w841343 (i := 3) (j := 40) (by norm_num), hK.w059576 (i := 2) (j := 3) (by norm_num),
      hK.w317451 3]
  have e₄ := mul_le_mul_of_nonneg_right e₃ w513829.le
  rw [hΨ]
  linarith

end w439130.w906888.w682013.v992012

end

end
