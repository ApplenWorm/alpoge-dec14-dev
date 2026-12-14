import P.M35730

noncomputable section

namespace w439130.w705092.w494574.v074912

open Set Filter Topology Metric
open w541206 (small w304816)
open w303889 (v015178 v585129 w626629)
open w541206 (small w304816)
open w303889 (v015178 v585129 w626629)

namespace w023916

open w772194 (w142498)

variable {X ι : Type}

theorem w595738 (c : ι → X → ℂ) (wt : ι → ℕ) (W : ℕ) (P : Finset ι) (x : X) :
    ∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p)) =
      w439130.w705092.v728589 (fun (i : Fin P.card) x =>
        c (P.equivFin.symm i).1 x ^ (W / wt (P.equivFin.symm i).1)) x := by
  simp only [w439130.w705092.v728589, w142498]
  rw [← Finset.sum_coe_sort P]
  rw [Equiv.sum_comp P.equivFin.symm (fun p : P => ‖c p.1 x ^ (W / wt p.1)‖ ^ 2)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [norm_pow, ← pow_mul, mul_comm]

theorem w852067 [TopologicalSpace X] {m : ℕ} (R : w166840 X m) (hm : w110100)
    (hR : R.w169128) (f : X → ℂ) (hf : R.w418478 f) (k : ℕ) : R.w418478 fun x => f x ^ k := by
  obtain ⟨h1, h2, h3, -⟩ := hm m X R hR
  induction k with
  | zero => exact h3 _ _ (h1 1) (fun x _ => by simp)
  | succ k ih => exact h3 _ _ (h2 _ _ ih hf).2 (fun x _ => by simp [pow_succ])

theorem w983068 [TopologicalSpace X] {m : ℕ} (R : w166840 X m) (hm : w110100)
    (hR : R.w169128) (c : ι → X → ℂ) (wt : ι → ℕ) (W : ℕ) (P : Finset ι)
    (hc : ∀ p, R.w418478 (c p)) (hz : ∀ x ∈ R.Ω, ∃ p ∈ P, c p x ≠ 0) :
    R.w026923 fun x => Real.log (∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p))) := by
  refine ⟨P.card, fun i x => c (P.equivFin.symm i).1 x ^ (W / wt (P.equivFin.symm i).1),
    fun i => w852067 R hm hR _ (hc _) _, fun x hx => ?_⟩
  rw [← w595738]
  refine ⟨?_, rfl⟩
  obtain ⟨p, hp, w713276⟩ := hz x hx
  exact Finset.sum_pos' (fun i _ => by positivity)
    ⟨p, hp, pow_pos (norm_pos_iff.mpr w713276) _⟩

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
    ‖c‖ ^ (2 * (W / w)) ≤ (max M 0) ^ (2 * (W / w)) * ‖s‖ ^ (-(2 * (W : ℝ) * w128421)) := by
  have w554065 : (w : ℝ) * ((W / w : ℕ) : ℝ) = W := by exact_mod_cast Nat.mul_div_cancel' hdvd
  have ht : 0 < ‖s‖ ^ ((w : ℝ) * w128421) := Real.rpow_pos_of_pos hs _
  have h1 : ‖c‖ ≤ max M 0 * ‖s‖ ^ (-((w : ℝ) * w128421)) := by
    rw [Real.rpow_neg hs.le, ← div_eq_mul_inv, le_div_iff₀ ht]
    exact h.trans (le_max_left _ _)
  calc ‖c‖ ^ (2 * (W / w))
      ≤ (max M 0 * ‖s‖ ^ (-((w : ℝ) * w128421))) ^ (2 * (W / w)) :=
        pow_le_pow_left₀ (norm_nonneg _) h1 _
    _ = _ := by
      rw [mul_pow, ← Real.rpow_natCast (‖s‖ ^ _), ← Real.rpow_mul hs.le]
      congr 2
      push_cast
      linear_combination (-2 * w128421) * w554065

def size (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι) (W : ℕ) : X → ℝ :=
  fun x => Real.log (∑ p ∈ P, ‖c p x‖ ^ (2 * (W / wt p)))

theorem w024598 (σ : ℂ → X) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι) (W : ℕ) (w128421 a : ℝ)
    (hP : ∀ p ∈ P, wt p ∣ W)
    (w660186 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∃ p ∈ P, c p (σ s) ≠ 0)
    (hb : ∀ p, ∃ M, ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖c p (σ s)‖ * ‖s‖ ^ ((wt p : ℝ) * w128421) ≤ M)
    (ha : w253765 σ (size c wt P W) a) : -((W : ℝ) * w128421) ≤ a := by
  choose M hM using hb
  obtain ⟨c0, hc0⟩ := ha
  have hK0 : 0 < 1 + ∑ p ∈ P, (max (M p) 0) ^ (2 * (W / wt p)) :=
    add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun p _ => pow_nonneg (le_max_right _ _) _)
  set K := 1 + ∑ p ∈ P, (max (M p) 0) ^ (2 * (W / wt p)) with hK
  have w264725 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ p ∈ P,
      ‖c p (σ s)‖ * ‖s‖ ^ ((wt p : ℝ) * w128421) ≤ M p :=
    (Filter.eventually_all_finset P).mpr fun p _ => hM p
  have w137697 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), 2 * (a + W * w128421) * Real.log ‖s‖ ≤ Real.log K + c0 := by
    filter_upwards [w264725, w660186, hc0, eventually_mem_nhdsWithin] with s hs w841675 w890153 hs0
    have w936455 : 0 < ‖s‖ := norm_pos_iff.mpr hs0
    have w974735 : ∑ p ∈ P, ‖c p (σ s)‖ ^ (2 * (W / wt p)) ≤
        K * ‖s‖ ^ (-(2 * (W : ℝ) * w128421)) := by
      calc ∑ p ∈ P, ‖c p (σ s)‖ ^ (2 * (W / wt p))
          ≤ ∑ p ∈ P, (max (M p) 0) ^ (2 * (W / wt p)) * ‖s‖ ^ (-(2 * (W : ℝ) * w128421)) :=
            Finset.sum_le_sum fun p hp => w225877 _ s w936455 (wt p) W (hP p hp) w128421 _ (hs p hp)
        _ ≤ K * ‖s‖ ^ (-(2 * (W : ℝ) * w128421)) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right (by rw [hK]; linarith)
              (Real.rpow_nonneg w936455.le _)
    have hpos : 0 < ∑ p ∈ P, ‖c p (σ s)‖ ^ (2 * (W / wt p)) := by
      obtain ⟨p, hp, w713276⟩ := w841675
      exact Finset.sum_pos' (fun i _ => by positivity)
        ⟨p, hp, pow_pos (norm_pos_iff.mpr w713276) _⟩
    have w463900 := Real.log_le_log hpos w974735
    rw [Real.log_mul hK0.ne' (Real.rpow_pos_of_pos w936455 _).ne', Real.log_rpow w936455] at w463900
    have hc := (abs_le.mp w890153).1
    simp only [size] at hc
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

theorem w833018 [TopologicalSpace X] {m : ℕ} (R : w166840 X m) (hm : w110100)
    (hR : R.w169128) (c : ι → X → ℂ) (wt : ι → ℕ) (W : ℕ) (P : Finset ι)
    (hc : ∀ p, R.w418478 (c p)) (hz : ∀ x ∈ R.Ω, ∃ p ∈ P, c p x ≠ 0) :
    R.w026923 (size c wt P W) :=
  w983068 R hm hR c wt W P hc hz

theorem w260927 [TopologicalSpace X] (hL : v602443) (hE : w900437) {k W E : ℕ}
    (U : w166840 X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι)
    (hU : U.w712291) (hψ : U.w021741 ψ) (hc : ∀ p, U.w418478 (c p))
    (hP : ∀ p ∈ P, wt p ∣ W) (hz : ∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0)
    (hC : ∀ C : w166840 X 1, C.w169128 → (∀ f, U.w418478 f → C.w418478 f) →
      (∀ σ, C.w650034 σ → U.w650034 σ) → w807706 C ψ c wt E)
    (w056596 : w166840 X 1) (w144644 : w056596.w169128) (hsub : w056596.Ω ⊆ U.Ω)
    (hp : ∀ i, w056596.w418478 fun y => U.p y i) :
    0 ≤ w056596.v838020 (((W * (1 + E) : ℕ) : ℝ) • ψ - size c wt P W) := by
  obtain ⟨w636541, hMod, -, w577631⟩ := (hE.blocks.w454279 (k + 1) X U hU.1).2 1 X w056596 id w144644
    continuousOn_id (fun x hx => hsub hx) hp
  have w005232 : ∀ p, w056596.w418478 (c p) := fun p => hMod _ (hc p)
  have w837078 : w056596.w021741 ψ := w577631 ψ hψ
  have w559697 : w056596.w026923 (size c wt P W) :=
    w833018 w056596 hL.w998366 w144644 c wt W P w005232 (fun x hx => hz x (hsub hx))
  have hβ : w056596.w021741 ((((W * (1 + E) : ℕ) : ℝ)) • ψ - size c wt P W) := by
    unfold w166840.w021741 at w837078 ⊢
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ w837078) (Submodule.subset_span w559697)
  obtain ⟨m, w089251, e, σ, r, w234761⟩ := hL.w076362 X w056596 w144644
  obtain ⟨b, v, hsum, hbv⟩ :=
    hC w056596 w144644 (fun f hf => hMod f hf) (fun σ hσ => w636541 σ hσ) m w089251 e σ r w234761
  obtain ⟨-, -, -, w033666, w574061, -, -⟩ := hL.w446309 X w056596 m w089251 e σ r w144644 w234761
  choose a ha using fun i => w033666 (size c wt P W) i (Submodule.subset_span w559697)
  have w112245 : ∀ i, -((W : ℝ) * (b i + v i)) ≤ a i := by
    intro i
    obtain ⟨he, -, -, hmem⟩ := w234761.2.2.1 i
    refine w024598 (σ i) c wt P W (b i + v i) (a i) hP ?_ (hbv i).2.2 (ha i)
    filter_upwards [w194139 he w234761.1] with s hs
    exact hz _ (hsub (hmem s hs).1)
  have hcont := ((hL.w998366 1 X w056596 w144644).2.2.2.2.2.2.2.2 _ hβ).1
  have w795580 := w574061 _ (fun i => (((W * (1 + E) : ℕ) : ℝ)) * (-b i) - a i) hcont
    (fun i => w194239 _ (hbv i).2.1 (ha i))
  rw [(hL.degree X w056596 w144644).1 _ _ w795580]
  have h1 : ∑ i, (-((W : ℝ) * (b i + v i))) ≤ ∑ i, a i := Finset.sum_le_sum fun i _ => w112245 i
  have e1 : ∑ i, ((((W * (1 + E) : ℕ) : ℝ)) * (-b i) - a i) =
      -((((W * (1 + E) : ℕ) : ℝ)) * ∑ i, b i) - ∑ i, a i := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]; simp [mul_neg]
  have e2 : ∑ i, (-((W : ℝ) * (b i + v i))) = -((W : ℝ) * ∑ i, b i) - W * ∑ i, v i := by
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]; ring
  have w448513 : (((W * (1 + E) : ℕ) : ℝ)) = W * (1 + (E : ℝ)) := by
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have w547309 : (0 : ℝ) ≤ W := Nat.cast_nonneg _
  have h2 := mul_le_mul_of_nonneg_left hsum w547309
  rw [e1, w448513]
  rw [e2] at h1
  nlinarith

theorem w659754 [TopologicalSpace X] (hL : v602443) (hE : w900437) {k W E : ℕ}
    (U : w166840 X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι)
    (hU : U.w712291) (hψ : U.w021741 ψ) (hc : ∀ p, U.w418478 (c p))
    (hP : ∀ p ∈ P, wt p ∣ W) (hz : ∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0)
    (hC : ∀ C : w166840 X 1, C.w169128 → (∀ f, U.w418478 f → C.w418478 f) →
      (∀ σ, C.w650034 σ → U.w650034 σ) → w807706 C ψ c wt E)
    (V : w166840 X (k + 1)) (J : X → ℂ) (hV : U.w575226 V J) :
    0 ≤ V.w789529 (((W * (1 + E) : ℕ) : ℝ) • ψ - size c wt P W) := by
  unfold w166840.w789529
  apply Real.sSup_nonneg
  intro b hb
  have hb' : ∀ᶠ L in v094498 k,
      (V.v532100 L).v838020 ((((W * (1 + E) : ℕ) : ℝ)) • ψ - size c wt P W) = b := hb
  obtain ⟨hVs, -, ⟨h, -, w976298, -⟩, w799711, -⟩ := hV
  have w706694 := (hL.line k).2.2.2.2.2 X V hVs
  have := (hL.line k).1
  obtain ⟨L, w836084, w068228, -, -, w169742, -⟩ := (hb'.and w706694).exists
  rw [← w836084]
  have w262958 : ∀ i, U.w418478 fun x => U.p x i := fun i => by
    simpa using (hL.w998366 (k + 1) X U hU.1).1 (MvPolynomial.X i)
  refine w260927 hL hE U ψ c wt P hU hψ hc hP hz hC (V.v532100 L) w068228 ?_ ?_
  · intro x hx
    have hx' : x ∈ V.Ω := hx.1
    rw [w976298] at hx'
    exact hx'.1
  · intro i
    exact w169742 _ (w799711 _ (w262958 i))

theorem w050328 [TopologicalSpace X] (hL : v602443) {k W E : ℕ}
    (U : w166840 X (k + 1)) (ψ : X → ℝ) (c : ι → X → ℂ) (wt : ι → ℕ) (P : Finset ι)
    (hU : U.w712291) (hψ : U.w021741 ψ) (hc : ∀ p, U.w418478 (c p))
    (hz : ∀ x ∈ U.Ω, ∃ p ∈ P, c p x ≠ 0) :
    U.w021741 ((((W * (1 + E) : ℕ) : ℝ)) • ψ - size c wt P W) := by
  have w559697 := w833018 U hL.w998366 hU.1 c wt W P hc hz
  unfold w166840.w021741 at hψ ⊢
  exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hψ) (Submodule.subset_span w559697)

end w023916

theorem w023916 : w987206 := by
  intro hL hE k W E X ι _ U ψ c wt P hU hψ hc _ hP hz hC ε hε
  rw [← Nat.cast_smul_eq_nsmul ℝ (W * (1 + E)) ψ]
  exact hE.blocks.dual k X U _ hU (w023916.w050328 (E := E) hL U ψ c wt P hU hψ hc hz)
    (Or.inr fun V J hV =>
      w023916.w659754 hL hE U ψ c wt P hU hψ hc hP hz hC V J hV) ε hε

end w439130.w705092.w494574.v074912
