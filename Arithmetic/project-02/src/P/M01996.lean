import P.M45309
import P.M24923

noncomputable section

namespace w439130.w705092.w303889

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open w541206 w742786
open w772194 (v506607 w142498)
open w541206 w742786
open w772194 (v506607 w142498)

namespace w872968

variable {X : Type} {g : ℕ}

theorem w595738 (C : X → w569116 ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (x : X) :
    w439130.w705092.v728589 (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) x =
      w439130.w705092.v728589 (fun (i : Fin P.card) x => (C x).c (P.equivFin.symm i).1.1
        (P.equivFin.symm i).1.2 ^ (W / (P.equivFin.symm i).1.2)) x := by
  simp only [w439130.w705092.v728589, w142498]
  exact (Equiv.sum_comp P.equivFin.symm
    (fun p : P => ‖(C x).c p.1.1 p.1.2 ^ (W / p.1.2)‖ ^ 2)).symm

theorem w852067 [TopologicalSpace X] {m : ℕ} (R : w166840 X m) (hm : w110100)
    (hR : R.w169128) (f : X → ℂ) (hf : R.w418478 f) (k : ℕ) : R.w418478 fun x => f x ^ k := by
  obtain ⟨h1, h2, h3, -⟩ := hm m X R hR
  induction k with
  | zero => exact h3 _ _ (h1 1) (fun x _ => by simp)
  | succ k ih => exact h3 _ _ (h2 _ _ ih hf).2 (fun x _ => by simp [pow_succ])

theorem w983068 [TopologicalSpace X] {m : ℕ} (R : w166840 X m) (hm : w110100)
    (hR : R.w169128) (C : X → w569116 ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ)
    (hc : ∀ j (w : ℤ), R.w418478 fun x => (C x).c j w)
    (hz : ∀ x ∈ R.Ω, ∃ p ∈ P, (C x).c p.1 p.2 ≠ 0) : R.w026923 (w462071 C P W) := by
  refine ⟨P.card, fun i x => (C x).c (P.equivFin.symm i).1.1 (P.equivFin.symm i).1.2 ^
    (W / (P.equivFin.symm i).1.2), fun i => w852067 R hm hR _ (hc _ _) _, fun x hx => ?_⟩
  refine ⟨?_, by simp only [w462071]; rw [w595738]⟩
  rw [← w595738]
  obtain ⟨p, hp, w713276⟩ := hz x hx
  simp only [w439130.w705092.v728589, w142498]
  exact Finset.sum_pos' (fun i _ => by positivity)
    ⟨⟨p, hp⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (pow_ne_zero _ w713276)) 2⟩

theorem w194239 {σ : ℂ → X} {φ χ : X → ℝ} {a b : ℝ} (t : ℝ) (hφ : w253765 σ φ a)
    (hχ : w253765 σ χ b) : w253765 σ (t • φ - χ) (t * a - b) := by
  obtain ⟨c1, h1⟩ := hφ
  obtain ⟨c2, h2⟩ := hχ
  refine ⟨|t| * c1 + c2, (h1.and h2).mono fun s hs => ?_⟩
  obtain ⟨hs1, w344415⟩ := hs
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have e : t * φ (σ s) - χ (σ s) - (t * a - b) * Real.log (‖s‖ ^ 2) =
      t * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) - (χ (σ s) - b * Real.log (‖s‖ ^ 2)) := by ring
  rw [e]
  have w456038 : |t * (φ (σ s) - a * Real.log (‖s‖ ^ 2))| ≤ |t| * c1 := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs1 (abs_nonneg t)
  obtain ⟨w475049, w303567⟩ := abs_le.mp w456038
  obtain ⟨w824431, w353047⟩ := abs_le.mp w344415
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem w225877 (c s : ℂ) (hs : 0 < ‖s‖) (w W : ℕ) (hdvd : w ∣ W) (w128421 M : ℝ)
    (h : ‖c‖ * ‖s‖ ^ ((w : ℝ) * w128421) ≤ M) :
    ‖c ^ (W / w)‖ ^ 2 ≤ (max M 0) ^ (2 * (W / w)) * ‖s‖ ^ (-(2 * (W : ℝ) * w128421)) := by
  have w554065 : (w : ℝ) * ((W / w : ℕ) : ℝ) = W := by exact_mod_cast Nat.mul_div_cancel' hdvd
  have ht : 0 < ‖s‖ ^ ((w : ℝ) * w128421) := Real.rpow_pos_of_pos hs _
  have h1 : ‖c‖ ≤ max M 0 * ‖s‖ ^ (-((w : ℝ) * w128421)) := by
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, le_div_iff₀ ht]
    exact h.trans (le_max_left _ _)
  calc ‖c ^ (W / w)‖ ^ 2 = ‖c‖ ^ (2 * (W / w)) := by rw [norm_pow, ← pow_mul, mul_comm]
    _ ≤ (max M 0 * ‖s‖ ^ (-((w : ℝ) * w128421))) ^ (2 * (W / w)) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (‖s‖ ^ _), ← Real.rpow_mul hs.le]
      congr 2
      push_cast
      linear_combination (-2 * w128421) * w554065

theorem w024598 (σ : ℂ → X) (C : X → w569116 ℂ g) (P : Finset (ℕ × ℕ)) (W : ℕ) (w128421 a : ℝ)
    (hP : ∀ p ∈ P, p.2 ∣ W)
    (w660186 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∃ p ∈ P, (C (σ s)).c p.1 p.2 ≠ 0)
    (hb : ∀ j w : ℕ, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖(C (σ s)).c j w‖ * ‖s‖ ^ ((w : ℝ) * w128421) ≤ M)
    (ha : w253765 σ (w462071 C P W) a) : -((W : ℝ) * w128421) ≤ a := by
  choose M hM using hb
  obtain ⟨c0, hc0⟩ := ha
  have hK0 : 0 < 1 + ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) :=
    add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun p _ => pow_nonneg (le_max_right _ _) _)
  set K := 1 + ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) with hK
  have w264725 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ p : P,
      ‖(C (σ s)).c p.1.1 p.1.2‖ * ‖s‖ ^ ((p.1.2 : ℝ) * w128421) ≤ M p.1.1 p.1.2 :=
    Filter.eventually_all.mpr fun p => hM _ _
  have w137697 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 2 * (a + W * w128421) * Real.log ‖s‖ ≤ Real.log K + c0 := by
    filter_upwards [w264725, w660186, hc0, eventually_mem_nhdsWithin] with s hs w841675 w890153 hs0
    have w936455 : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have w974735 : w439130.w705092.v728589 (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) (σ s) ≤
        K * ‖s‖ ^ (-(2 * (W : ℝ) * w128421)) := by
      simp only [w439130.w705092.v728589, w142498]
      calc ∑ p : P, ‖(C (σ s)).c p.1.1 p.1.2 ^ (W / p.1.2)‖ ^ 2
          ≤ ∑ p : P, (max (M p.1.1 p.1.2) 0) ^ (2 * (W / p.1.2)) * ‖s‖ ^ (-(2 * (W : ℝ) * w128421)) :=
            Finset.sum_le_sum fun p _ => w225877 _ s w936455 p.1.2 W (hP _ p.2) w128421 _ (hs p)
        _ ≤ K * ‖s‖ ^ (-(2 * (W : ℝ) * w128421)) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith)
              (Real.rpow_nonneg w936455.le _)
    have hpos :
        0 < w439130.w705092.v728589 (fun (p : P) x => (C x).c p.1.1 p.1.2 ^ (W / p.1.2)) (σ s) := by
      obtain ⟨p, hp, w713276⟩ := w841675
      simp only [w439130.w705092.v728589, w142498]
      exact Finset.sum_pos' (fun i _ => by positivity)
        ⟨⟨p, hp⟩, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr (pow_ne_zero _ w713276)) 2⟩
    have w463900 := Real.log_le_log hpos w974735
    rw [Real.log_mul hK0.ne' (Real.rpow_pos_of_pos w936455 _).ne', Real.log_rpow w936455] at w463900
    have hc := (abs_le.mp w890153).1
    simp only [w462071] at hc
    rw [Real.log_pow] at hc
    push_cast at hc
    nlinarith
  by_contra hlt
  replace hlt := not_le.mp hlt
  have hd : a + W * w128421 < 0 := by linarith
  have hlim : Tendsto (fun s : ℂ => Real.log ‖s‖) (𝓝[≠] 0) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp tendsto_norm_nhdsNE_zero
  have w000881 := hlim.eventually (eventually_le_atBot ((Real.log K + c0) / (2 * (a + W * w128421)) - 1))
  obtain ⟨s, h1, h2⟩ := (w137697.and w000881).exists
  have h3 : 2 * (a + W * w128421) * ((Real.log K + c0) / (2 * (a + W * w128421)) - 1) ≤
      2 * (a + W * w128421) * Real.log ‖s‖ := mul_le_mul_of_nonpos_left h2 (by linarith)
  have hx : 2 * (a + W * w128421) * ((Real.log K + c0) / (2 * (a + W * w128421))) = Real.log K + c0 := by
    have w713276 : a + W * w128421 ≠ 0 := hd.ne
    field_simp
  rw [mul_sub, hx] at h3
  linarith

theorem w194139 {e : ℕ} {r : ℝ} (he : 0 < e) (hr : 0 < r) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ w940834 e r := by
  have h0 : (fun s : ℂ => ‖s‖ ^ e) 0 < r := by simpa [zero_pow he.ne'] using hr
  have h1 : ∀ᶠ s in 𝓝 (0 : ℂ), ‖s‖ ^ e < r :=
    (continuous_norm.pow e).continuousAt (Iio_mem_nhds h0)
  filter_upwards [nhdsWithin_le_nhds h1, self_mem_nhdsWithin] with s hs hs0
  exact ⟨hs0, hs⟩

theorem w260927 [TopologicalSpace X] (hL : v602443) (hE : w900437) (hX : w913547) {n W : ℕ}
    (U : w166840 X (n + 1)) (C : X → w569116 ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.w712291) (hN : w035260 U C G ψ) (hW : w923476 U C P W)
    (w056596 : w166840 X 1) (w144644 : w056596.w169128) (hsub : w056596.Ω ⊆ U.Ω)
    (hp : ∀ i, w056596.w418478 fun y => U.p y i) :
    0 ≤ w056596.v838020 (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - w462071 C P W) := by
  obtain ⟨w636541, hMod, -, w577631⟩ := (hE.w454279 (n + 1) X U hU.1).2 1 X w056596 id w144644 continuousOn_id
    (fun x hx => hsub hx) hp
  have hc : ∀ j (w : ℤ), w056596.w418478 fun x => (C x).c j w := fun j w => hMod _ (hN.w998366 j w)
  have hψ : w056596.w021741 ψ := w577631 ψ hN.w050328
  have w238911 : w035260 w056596 C G ψ :=
    ⟨hN.pos, hN.fibre, hc, hψ, fun σ hσ => hN.model σ (w636541 σ hσ)⟩
  have w559697 : w056596.w026923 (w462071 C P W) :=
    w983068 w056596 hL.w998366 w144644 C P W hc (fun x hx => hW.2.2 x (hsub hx))
  have hβ : w056596.w021741 ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - w462071 C P W) := by
    unfold w166840.w021741 at hψ ⊢
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span w559697)
  obtain ⟨k, w089251, e, σ, r, w234761⟩ := hL.w076362 X w056596 w144644
  obtain ⟨b, v, hsum, hbv⟩ := hX g X w056596 C G ψ k w089251 e σ r w144644 w234761 w238911
  obtain ⟨-, -, -, w033666, w574061, -, -⟩ := hL.w446309 X w056596 k w089251 e σ r w144644 w234761
  choose a ha using fun i => w033666 (w462071 C P W) i (Submodule.subset_span w559697)
  have hP : ∀ p ∈ P, p.2 ∣ W := hW.2.1
  have w112245 : ∀ i, -((W : ℝ) * (b i + v i)) ≤ a i := by
    intro i
    obtain ⟨he, -, -, hmem⟩ := w234761.2.2.1 i
    refine w024598 (σ i) C P W (b i + v i) (a i) hP ?_ (hbv i).2.2 (ha i)
    filter_upwards [w194139 he w234761.1] with s hs
    exact hW.2.2 _ (hsub (hmem s hs).1)
  have hcont := ((hL.w998366 1 X w056596 w144644).2.2.2.2.2.2.2.2 _ hβ).1
  have w795580 := w574061 _ (fun i => (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * (-b i) - a i) hcont
    (fun i => w194239 _ (hbv i).2.1 (ha i))
  rw [(hL.degree X w056596 w144644).1 _ _ w795580]
  have h1 : ∑ i, (-((W : ℝ) * (b i + v i))) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => w112245 i
  have e1 : ∑ i, ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * (-b i) - a i) =
      -((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) * ∑ i, b i) - ∑ i, a i := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp [mul_neg]
  have e2 : ∑ i, (-((W : ℝ) * (b i + v i))) = -((W : ℝ) * ∑ i, b i) - W * ∑ i, v i := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
  have w448513 : (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) = W * (1 + ((∑ i ∈ G, i : ℕ) : ℝ)) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have w547309 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hsum w547309
  rw [e1, w448513]
  rw [e2] at h1
  nlinarith

theorem w659754 [TopologicalSpace X] (hL : v602443) (hE : w900437) (hX : w913547) {n W : ℕ}
    (U : w166840 X (n + 1)) (C : X → w569116 ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.w712291) (hN : w035260 U C G ψ) (hW : w923476 U C P W)
    (V : w166840 X (n + 1)) (J : X → ℂ) (hV : U.w575226 V J) :
    0 ≤ V.w789529 (((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ) • ψ - w462071 C P W) := by
  unfold w166840.w789529
  apply Real.sSup_nonneg
  intro b hb
  have hb' : ∀ᶠ L in v094498 n,
      (V.v532100 L).v838020 ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - w462071 C P W) = b := hb
  obtain ⟨hVs, -, ⟨h, -, w976298, -⟩, w799711, -⟩ := hV
  have w706694 := (hL.line n).2.2.2.2.2 X V hVs
  have := (hL.line n).1
  obtain ⟨L, w836084, w068228, -, -, w169742, -⟩ := (hb'.and w706694).exists
  rw [← w836084]
  have w262958 : ∀ i, U.w418478 fun x => U.p x i := fun i => by
    simpa using (hL.w998366 (n + 1) X U hU.1).1 (MvPolynomial.X i)
  refine w260927 hL hE hX U C G ψ P hU hN hW (V.v532100 L) w068228 ?_ ?_
  · intro x hx
    have hx' : x ∈ V.Ω := hx.1
    rw [w976298] at hx'
    exact hx'.1
  · intro i
    exact w169742 _ (w799711 _ (w262958 i))

theorem w050328 [TopologicalSpace X] (hL : v602443) {n W : ℕ}
    (U : w166840 X (n + 1)) (C : X → w569116 ℂ g) (G : Finset ℕ) (ψ : X → ℝ) (P : Finset (ℕ × ℕ))
    (hU : U.w712291) (hN : w035260 U C G ψ) (hW : w923476 U C P W) :
    U.w021741 ((((W * (1 + ∑ i ∈ G, i) : ℕ) : ℝ)) • ψ - w462071 C P W) := by
  have w559697 := w983068 U hL.w998366 hU.1 C P W hN.w998366 hW.2.2
  have hψ := hN.w050328
  unfold w166840.w021741 at hψ ⊢
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span w559697)

end w872968

theorem w872968 : w606000 := by
  intro hL hE hX n g W X _ U C G ψ P hU hN hW ε hε
  exact hE.dual n X U _ hU (w872968.w050328 hL U C G ψ P hU hN hW)
    (Or.inr fun V J hV => w872968.w659754 hL hE hX U C G ψ P hU hN hW V J hV) ε hε

end w439130.w705092.w303889
