import P.M94023
import P.M96652
import P.M91024
import P.M95182
import P.M88122
import P.M65838
import P.M99878
import P.M58202
import P.M81101

open scoped NNReal BigOperators
noncomputable section
namespace w403962.v288354
open w357961 w357961.w075803 w903466

private theorem w727743 {ι : Type} (W : Finset ι) (q : ι → Finset v642603 → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset v642603, ∀ i ∈ W, q i N := by
  classical
  choose! J w513829 using h
  exact ⟨W.sup J, fun i hi => mono i _ _ (Finset.le_sup hi) (w513829 i hi)⟩

private theorem w511161 {X r D δ : ℝ} (hX : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) :
    X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : 1 ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  refine (pow_le_pow_iff_left₀ hX (by positivity) two_ne_zero).1 ?_
  rcases le_total δ (Real.sqrt 2 * r) with hc | hc
  · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 hc) hD 2, mul_nonneg (mul_nonneg hs0 hr) hδ]
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr, sq_nonneg D]

private theorem w943509 {A : v746865} (g : w354531) (y : A.M.F) :
    w225675 (y ⊞₂ g • y).w219048 ^ 2 = 4 * w225675 y.w219048 ^ 2 - dist y (g • y) ^ 2 := by
  have w749115 : w357961.v296260 (A.M.Sub Unit) = 1 := A.mass
  have w254702 : w225675 (g • y).w219048 = w225675 y.w219048 := w010284.w225110 g y
  have w850081 : (g • y).v463997 = y.v463997 := w058570.w882102 A.tow058570 g y
  have w046396 := w903466.w909958 y.w219048 (g • y).w219048
  have hdist := w903466.v758105 y.w219048 (g • y).w219048
  have w829029 : dist y (g • y) ^ 2 = dist y.w219048 (g • y).w219048 ^ 2 := by
    rw [w560912.w633724 w749115 y (g • y), w850081]
    ring
  rw [← w403962.v767908.w333656]
  rw [w254702] at w046396 hdist
  linarith

theorem w656676 (hR : w982958.w357733) : w620093 := by
  classical
  obtain ⟨-, -, -, hT, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, w993872, -⟩ := hR
  intro A d n S I y e m w285542 ⟨B₁, hB₁, w752278⟩ he w080981
  have w791765 : ∀ g : w354531, S.w623600 (g • y) := fun g => by
    obtain ⟨w674138, hInt, hD⟩ := w285542
    obtain ⟨h₁, h₂, h₃⟩ := w993872 d y S.w128037 g w674138 hInt
    exact ⟨h₁, h₂, h₃.le.trans hD⟩
  have w592256 : 0 ≤ S.w675907 := Real.sqrt_nonneg _
  have w418967 (P : Nat.Primes) (k : w354531) : A.w420401 P (k • y) = k • A.w420401 P y := A.w925127 P k y
  have hcard (B B' : Finset Nat.Primes) (h : (B.card : ℝ) ≤ m) (h' : (B'.card : ℝ) ≤ S.w068945) :
      ((B ∪ B').card : ℝ) ≤ m + S.w068945 := by
    have : ((B ∪ B').card : ℝ) ≤ B.card + B'.card := by exact_mod_cast Finset.card_union_le B B'
    linarith
  obtain ⟨N₀, hN₀⟩ := w727743 S.w473136 (fun P J => P ∉ B₁ → ∃ (Γ : Type) (E : w131897 → Γ)
      (w : (A.res P).M.F), DependsOn E ((I ∪ J : Finset v642603) : Set v642603) ∧
        Indep E (w080701.w886509 I) ∧ (∀ h : w354531, w205776 h E = E → h • w = w) ∧ dist (A.w420401 P y) w ≤ e)
    (fun P J J' w513829 hq hP => by
      obtain ⟨Γ, E, w, hE, hw⟩ := hq hP
      exact ⟨Γ, E, w, hE.mono (Finset.coe_subset.2 (Finset.union_subset_union_right w513829)), hw⟩)
    (fun P hP => by
      by_cases w982678 : P ∈ B₁
      · exact ⟨∅, fun h => (h w982678).elim⟩
      obtain ⟨Γ, E, w, w418712, hfix, hdist⟩ := w752278 P hP w982678
      obtain ⟨J, w513829⟩ := w418712.1
      exact ⟨J, fun _ => ⟨Γ, E, w, w513829.mono (Finset.coe_subset.2 Finset.subset_union_right), w418712,
        hfix, hdist⟩⟩)
  set K := N₀ \ I
  have hIK : I ∪ K = I ∪ N₀ := Finset.union_sdiff_self_eq_union
  obtain ⟨g, K', hK', w169809⟩ := w080701.w070184 K I
  have hKK' : Disjoint K' K := (Finset.disjoint_union_right.1 hK').1
  have w104050 : Disjoint I (K ∪ K') := Finset.disjoint_union_right.2
    ⟨Finset.disjoint_sdiff, (Finset.disjoint_union_right.1 hK').2.symm⟩
  have w986404 {Γ : Type} {E : w131897 → Γ} (hE : DependsOn E ((I ∪ N₀ : Finset v642603) : Set v642603))
      (w418712 : Indep E (w080701.w886509 I)) :=
    w097722 E I K K' g w104050 hKK' (by rwa [hIK]) w169809 w418712
  obtain ⟨g', N', hNN', w965006, w399197⟩ := w491259 y w285542.1 (I ∪ N₀)
  obtain ⟨B₃, w028606, h₃⟩ := hT S y (g' • y) w285542 (w791765 g')
  obtain ⟨P, w755951, w982678⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₃) (t := S.w473136) <|
      by
    have : ((B₁ ∪ B₃).card : ℝ) < S.w473136.card := by
      linarith [hcard B₁ B₃ hB₁ w028606, (Nat.cast_nonneg _ : (0 : ℝ) ≤ B₃.card).trans w028606]
    exact_mod_cast this
  rw [Finset.mem_union, not_or] at w982678
  obtain ⟨Γ, E, w, w530810, w418712, hfix, hdist⟩ := hN₀ P w755951 w982678.1
  obtain ⟨-, -, w696842, -⟩ := h₃ P w755951 w982678.2
  rw [w418967 P g'] at w696842
  have heq := w191747 E w g g' hfix (w986404 w530810 w418712).1
    (w080701.w188743 (w399197 E w530810) w530810 hNN'.symm)
  have hlip : dist (A.w420401 P y) (g • A.w420401 P y) ≤ dist y (g • y) := by
    simpa [w418967] using (A.w586893 P).dist_le_mul y (g • y)
  have a₁ := dist_triangle4 w (A.w420401 P y) (g • A.w420401 P y) (g • w)
  have a₂ := dist_triangle4 (A.w420401 P y) w (g' • w) (g' • A.w420401 P y)
  have b₁ := dist_smul g (A.w420401 P y) w
  have b₂ := dist_smul g' w (A.w420401 P y)
  have b₃ := dist_comm w (A.w420401 P y)
  have w964068 : Real.sqrt 2 * w225675 y.w219048 ≤ dist y (g' • y) := by
    have h₀ : 0 ≤ Real.sqrt 2 * w225675 y.w219048 := mul_nonneg (Real.sqrt_nonneg _) (w903466.w603083 _)
    refine (pow_le_pow_iff_left₀ h₀ dist_nonneg two_ne_zero).1 ?_
    rw [w965006, mul_pow, Real.sq_sqrt (by norm_num)]
  have hnorm : w225675 (y ⊞₂ g • y).w219048 ≤ Real.sqrt 2 * w225675 y.w219048 + (4 * e + S.w675907) :=
    w511161 (w903466.w603083 _) (w903466.w603083 _) (by linarith)
      (w943509 g y) (by linarith)
  obtain ⟨B₂, hB₂, h₂⟩ := hT S y (g • y) w285542 (w791765 g)
  refine ⟨g, ⟨K ∪ K', w104050, (w080701.w617952.renaming w169809).1⟩, hnorm, B₁ ∪ B₂, hcard B₁ B₂ hB₁ hB₂,
    fun Q hQ w290141 => ?_⟩
  rw [Finset.mem_union, not_or] at w290141
  obtain ⟨Γ, E, w, w530810, w418712, hfix, hdist⟩ := hN₀ Q hQ w290141.1
  obtain ⟨-, w046396, -, -⟩ := h₂ Q hQ w290141.2
  rw [w418967 Q g] at w046396
  refine ⟨Γ × Γ, w080701.v908891 (w205776 g E) E, w ⊞₂ g • w, (w986404 w530810 w418712).2, fun h hh => ?_, ?_⟩
  · have w090448 : w205776 h (w205776 g E) = w205776 g E := congrArg (fun F ω => (F ω).1) hh
    have hw : h • w = w := hfix h (congrArg (fun F ω => (F ω).2) hh)
    have w731111 : h • g • w = g • w := by
      have hc := hfix (g⁻¹ * h * g) <| by
        change w205776 g⁻¹ (w205776 h (w205776 g E)) = E
        rw [w090448]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω)
      rwa [mul_smul, mul_smul, inv_smul_eq_iff] at hc
    exact (w058570.w648701 (A.res Q) h w (g • w)).trans (congrArg₂ (· ⊞₂ ·) hw w731111)
  · have := w903466.w933315 (A.w420401 Q y) (g • A.w420401 Q y) w (g • w)
    have := dist_smul g (A.w420401 Q y) w
    linarith [dist_triangle (A.w420401 Q (y ⊞₂ g • y)) (A.w420401 Q y ⊞₂ g • A.w420401 Q y) (w ⊞₂ g • w)]

end w403962.v288354
