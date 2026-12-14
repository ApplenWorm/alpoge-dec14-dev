import P.M64945
import P.M95182
import P.M88122
import P.M65838
import P.M99878

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v234420.w727035.v645675
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099 w439130.E.v234420

theorem w030945 {L : Type*} [w694147 L] (u v : w560912 L) : u.w219048 ⊞₂ v.w219048 = (u ⊞₂ v).w219048 := by
  rw [w560912.w219048, w560912.w219048, w560912.w219048, w560912.w861523, w903466.w661912, w560912.w861523, w903466.w661912,
    w560912.w028171, w560912.w115079, neg_add_rev]

theorem w569948 {Γ : Type} {E : w131897 → Γ} {J J' : Finset v642603} (h : DependsOn E (J : Set v642603))
    (w513829 : J ⊆ J') :
    DependsOn E (J' : Set v642603) :=
  fun _ _ hx => h fun i hi => hx i (Finset.mem_coe.2 (w513829 (Finset.mem_coe.1 hi)))

theorem v738330 {ι : Type} (W : Finset ι) (q : ι → Finset v642603 → Prop)
    (mono : ∀ i J J', J ⊆ J' → q i J → q i J') (h : ∀ i ∈ W, ∃ J, q i J) :
    ∃ N : Finset v642603, ∀ i ∈ W, q i N := by
  classical
  induction W using Finset.induction_on with
  | empty => exact ⟨∅, fun i hi => absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨N, hN⟩ := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    obtain ⟨J, w513829⟩ := h a (Finset.mem_insert_self a s)
    refine ⟨N ∪ J, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact mono _ _ _ Finset.subset_union_right w513829
    · exact mono _ _ _ Finset.subset_union_left (hN i hi)

theorem w373908 {X r D δ : ℝ} (w966046 : 0 ≤ X) (hr : 0 ≤ r) (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hX2 : X ^ 2 = 4 * r ^ 2 - D ^ 2) (hD : Real.sqrt 2 * r - δ ≤ D) : X ≤ Real.sqrt 2 * r + δ := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hsr : (Real.sqrt 2 * r) ^ 2 = 2 * r ^ 2 := by rw [mul_pow, hs]
  have hB : 0 ≤ Real.sqrt 2 * r + δ := by positivity
  have hsq : X ^ 2 ≤ (Real.sqrt 2 * r + δ) ^ 2 := by
    rcases le_total δ (Real.sqrt 2 * r) with hc | hc
    · have h2 : (Real.sqrt 2 * r - δ) ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (by linarith) hD 2
      nlinarith [sq_nonneg δ, mul_nonneg (mul_nonneg hs0 hr) hδ]
    · have w492960 : 2 * r ≤ Real.sqrt 2 * r + δ := by nlinarith [mul_nonneg (sub_nonneg.2 hs1) hr]
      have h4 : (2 * r) ^ 2 ≤ (Real.sqrt 2 * r + δ)     ^ 2 := pow_le_pow_left₀ (by positivity) w492960 2
      nlinarith [sq_nonneg D]
  exact (pow_le_pow_iff_left₀ w966046 hB two_ne_zero).1 hsq

theorem w947515 {A : v746865} (g : w354531) (y : A.M.F) :
    w225675 (y ⊞₂ g • y).w219048 ^ 2 = 4 * w225675 y.w219048 ^ 2 - dist y (g • y) ^ 2 := by
  have hm : w357961.v296260 (A.M.Sub Unit) = 1 := A.mass
  have hnm : w225675 (g • y).w219048 = w225675 y.w219048 := w010284.w225110 g y
  have w850081 : (g • y).v463997 = y.v463997 := w058570.w882102 A.tow058570 g y
  have e1 := w903466.w909958 y.w219048 (g • y).w219048
  have e2 := w903466.v758105 y.w219048 (g • y).w219048
  have w694113 : dist y (g • y) ^ 2 = dist y.w219048 (g • y).w219048 ^ 2 := by
    rw [w560912.w633724 hm y (g • y), w850081]; ring
  rw [← w030945]
  rw [hnm] at e1 e2
  linarith

theorem w979076 (hR : w552555) (hX : w832501) (hD : w487066) (hF : w686943) : w143386 := by
  classical
  have hT : v518328 := hR.2.2.2.1
  have w944725 : w988598 := hR.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  intro A d n S I y e m w285542 w350212 he w080981
  obtain ⟨w674138, w410011, w215061⟩ := id w285542
  have w993872 : ∀ g : w354531, S.w135607 (g • y) := fun g => by
    obtain ⟨a, b, c⟩ := w944725 d y S.w392597 g w674138 w410011
    exact (show A.w152852 (g • y) ∧ w904492.w327685 (g • y) S.w392597 ∧ d.D (g • y) ≤
        S.w806956 from ⟨a, b, c.le.trans w215061⟩)
  have w592256 : 0 ≤ S.v159054 := Real.sqrt_nonneg _
  have w495259 : ∀ (P : Nat.Primes) (k : w354531), A.w420401 P (k • y) = k • A.w420401 P y :=
      fun P k => A.w925127 P k y
  obtain ⟨w971503, hB1, h1⟩ := w350212
  obtain ⟨N₀, hN₀⟩ := v738330 S.W (fun P J => P ∉ w971503 → ∃ (Γ : Type) (E : w131897 → Γ) (w : (A.res P).M.F),
      DependsOn E (J : Set v642603) ∧ Indep E (w080701.w886509 I) ∧ (∀ h : w354531, w205776 h E = E → h • w = w) ∧
      dist (A.w420401 P y) w ≤ e)
    (fun P J J' w513829 hq hP => by
      obtain ⟨Γ, E, w, hE, w220781⟩ := hq hP
      exact ⟨Γ, E, w, w569948 hE w513829, w220781⟩)
    (fun P hP => by
      by_cases w982678 : P ∈ w971503
      · exact ⟨∅, fun h => absurd w982678 h⟩
      · obtain ⟨Γ, E, w, w418712, hfix, hdist⟩ := h1 P hP w982678
        obtain ⟨J, w513829⟩ := w418712.1
        exact ⟨J, fun _ => ⟨Γ, E, w, w513829, w418712, hfix, hdist⟩⟩)
  have hN : ∀ P ∈ S.W, P ∉ w971503 → ∃ (Γ : Type) (E : w131897 → Γ) (w : (A.res P).M.F),
      DependsOn E ((I ∪ N₀ : Finset v642603) : Set v642603) ∧ Indep E (w080701.w886509 I) ∧
      (∀ h : w354531, w205776 h E = E → h • w = w) ∧ dist (A.w420401 P y) w ≤ e := fun P hP w982678 => by
    obtain ⟨Γ, E, w, hE, w220781⟩ := hN₀ P hP w982678
    exact ⟨Γ, E, w, w569948 hE Finset.subset_union_right, w220781⟩
  obtain ⟨g, K', hK', w169809⟩ := w080701.w070184 ((I ∪ N₀) \ I) (I ∪ (I ∪ N₀))
  have w110546 : Disjoint I ((I ∪ N₀) \ I ∪ K') := Finset.disjoint_left.2 fun x hxI hx => by
    rcases Finset.mem_union.1 hx with h | h
    · exact (Finset.mem_sdiff.1 h).2 hxI
    · exact Finset.disjoint_left.1 hK' h (Finset.mem_union_right _ (Finset.mem_union_left _ hxI))
  have w469865 : Disjoint K' ((I ∪ N₀) \ I) :=
    Finset.disjoint_left.2 fun x hx hx' =>
        Finset.disjoint_left.1 hK' hx (Finset.mem_union_left _ hx')
  have w255330 : I ∪ N₀ ⊆ I ∪ ((I ∪ N₀) \ I) := fun x hx => by
    simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
  have w479898 : w846758 I g := by
    unfold w846758; exact ⟨(I ∪ N₀) \ I ∪ K', w110546, (w080701.w617952.renaming w169809).1⟩
  obtain ⟨g', N', hNN', w965006, w399197⟩ := hF y w674138 (I ∪ N₀)
  obtain ⟨w101995, w789047, h3⟩ := hT S y (g' • y) w285542 (w993872 g')
  obtain ⟨P, w755951, w982678⟩ : ∃ P ∈ S.W, P ∉ w971503 ∪ w101995 := by
    by_contra hno
    push_neg at hno
    have hc1 := Finset.card_le_card (show S.W ⊆ w971503 ∪ w101995 from fun P hP => hno P hP)
    have w009678 := Finset.card_union_le w971503 w101995
    have hc : (S.W.card : ℝ) ≤ w971503.card + w101995.card := by exact_mod_cast hc1.trans w009678
    have h0 : (0 : ℝ) ≤ w101995.card := Nat.cast_nonneg _
    linarith
  rw [Finset.mem_union, not_or] at w982678
  obtain ⟨Γ, E, w, w530810, w418712, hfix, hdist⟩ := hN P w755951 w982678.1
  obtain ⟨-, -, w658379, -⟩ := h3 P w755951 w982678.2
  rw [w495259 P g'] at w658379
  have w393345 := hX E I ((I ∪ N₀) \ I) K' g w110546 w469865 (w569948 w530810 w255330) w169809 w418712
  have w520289 : Indep (w205776 g' E) E := w080701.w188743 (w399197 E w530810) w530810 hNN'.symm
  have heq := hD E w g g' hfix w393345.1 w520289
  have hlip : dist (A.w420401 P y) (A.w420401 P (g • y)) ≤ dist y (g • y) := by
    simpa using (A.w586893 P).dist_le_mul y (g • y)
  rw [w495259 P g] at hlip
  have a1 := dist_triangle4 w (A.w420401 P y) (g • A.w420401 P y) (g • w)
  have a2 := dist_triangle4 (A.w420401 P y) w (g' • w) (g' • A.w420401 P y)
  have w747348 := _root_.dist_smul g (A.w420401 P y) w
  have w583709 := _root_.dist_smul g' w (A.w420401 P y)
  have w462446 := dist_comm w (A.w420401 P y)
  have hd' : Real.sqrt 2 * w225675 y.w219048 ≤ dist y (g' • y) := by
    have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hB : 0 ≤ Real.sqrt 2 * w225675 y.w219048 := mul_nonneg (Real.sqrt_nonneg _) (w903466.w603083 _)
    refine (pow_le_pow_iff_left₀ hB dist_nonneg two_ne_zero).1 ?_
    rw [w965006, mul_pow, hs]
  have hchain : Real.sqrt 2 * w225675 y.w219048 - (4 * e + S.v159054) ≤ dist y (g • y) := by linarith
  have hnorm : w225675 (y ⊞₂ g • y).w219048 ≤ Real.sqrt 2 * w225675 y.w219048 + (4 * e + S.v159054) :=
    w373908 (w903466.w603083 _) (w903466.w603083 _) (by linarith) dist_nonneg
        (w947515 g y) hchain
  obtain ⟨w643057, w347809, h2⟩ := hT S y (g • y) w285542 (w993872 g)
  refine ⟨g, w479898, hnorm, ?_⟩
  unfold v735472 w143928.w953472
  refine ⟨w971503 ∪ w643057, ?_, fun Q hQ w290141 => ?_⟩
  · have hc := Finset.card_union_le w971503 w643057
    have hc' : ((w971503 ∪ w643057).card : ℝ) ≤ w971503.card + w643057.card := by exact_mod_cast hc
    linarith
  · rw [Finset.mem_union, not_or] at w290141
    obtain ⟨Γ, E, w, w530810, w418712, hfix, hdist⟩ := hN Q hQ w290141.1
    obtain ⟨-, h2b, -, -⟩ := h2 Q hQ w290141.2
    rw [w495259 Q g] at h2b
    have w393345 := hX E I ((I ∪ N₀) \ I) K' g w110546 w469865 (w569948 w530810 w255330) w169809 w418712
    refine ⟨Γ × Γ, w080701.v908891 (w205776 g E) E, w ⊞₂ g • w, w393345.2, fun h hh => ?_, ?_⟩
    · have hA : w205776 h (w205776 g E) = w205776 g E := congrArg (fun F : w131897 → Γ × Γ => fun ω => (F ω).1) hh
      have hB : w205776 h E = E := congrArg (fun F : w131897 → Γ × Γ => fun ω => (F ω).2) hh
      have hw : h • w = w := hfix h hB
      have w731111 : h • g • w = g • w := by
        have hc := hfix (g⁻¹ * h * g) (by
          show w205776 g⁻¹ (w205776 h (w205776 g E)) = E
          rw [hA]; exact funext fun ω => congrArg E (g.1.symm_apply_apply ω))
        rw [mul_smul, mul_smul, inv_smul_eq_iff] at hc
        exact hc
      calc h • (w ⊞₂ g • w) = h • w ⊞₂ h • (g • w) := w058570.w648701 (A.res Q) h w (g • w)
        _ = w ⊞₂ g • w := by rw [hw, w731111]
    · have w046396 := w903466.w933315 (A.w420401 Q y) (g • A.w420401 Q y) w (g • w)
      have w747348 := _root_.dist_smul g (A.w420401 Q y) w
      have w881442 := dist_triangle (A.w420401 Q (y ⊞₂ g • y)) (A.w420401 Q y ⊞₂ g • A.w420401 Q y) (w ⊞₂ g • w)
      linarith

theorem w793176 : w820524 := fun _ _ hR hX hD hF => w979076 hR hX hD hF

end w439130.E.v234420.w727035.v645675
