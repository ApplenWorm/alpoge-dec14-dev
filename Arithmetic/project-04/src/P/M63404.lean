import P.M17190

noncomputable section

open Set Filter Topology

namespace w439130.w705092.v262492

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma w293845 {U V : w166840 X n} {J : X → ℂ} (hV : U.w575226 V J) {B : X → ℝ}
    (hB : U.w026923 B) : V.w026923 B := by
  obtain ⟨r, W, hW, hpos⟩ := hB
  obtain ⟨h, -, w976298, -⟩ := hV.2.2.1
  refine ⟨r, W, fun i => hV.2.2.2.1 _ (hW i), fun x hx => hpos x ?_⟩
  rw [w976298] at hx
  exact hx.1

private lemma w299751 {U : w166840 X n} (hα : U.w026923 U.α) {ι : Type} [Fintype ι]
    (Φ : ι → X → ℝ) (hΦ : ∀ i, U.w021741 (Φ i)) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (k₀ : κ) (F : κ → X → ℝ) (c : ι → κ → ℝ),
      (∀ k, U.w026923 (F k)) ∧ F k₀ = U.α ∧ ∀ i, Φ i = ∑ k, c i k • F k := by
  classical
  choose l hl using fun i => (Finsupp.mem_span_iff_linearCombination ℝ _ _).1 (hΦ i)
  let T := Finset.univ.biUnion fun i => (l i).support
  refine ⟨Option T, inferInstance, inferInstance, none, fun k => k.elim U.α fun g => g.1.1,
    fun i k => k.elim 0 fun g => l i g.1, ?_, rfl, fun i => ?_⟩
  · rintro (_ | g)
    · exact hα
    · exact g.1.2
  · rw [Fintype.sum_option]
    simp only [Option.elim, zero_smul, zero_add]
    rw [Finset.sum_coe_sort T (fun g => l i g • g.1), ← hl i, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset (l i) (Finset.subset_biUnion_of_mem (fun i => (l i).support)
        (Finset.mem_univ i)) (fun g a => a • (g : X → ℝ)) (fun _ _ => zero_smul _ _)]

private lemma w018286 (w950641 : w696459) {V : w166840 X (n + 1)} (hV : V.w169128) {κ : Type} [Fintype κ]
    (F : κ → X → ℝ) (hF : ∀ k, V.w021741 (F k)) (a : κ → ℝ) :
    V.w789529 (∑ k, a k • F k) = ∑ k, a k * V.w789529 (F k) := by
  classical
  have hL := (w950641 n X V hV).1
  have w123776 : ∀ s : Finset κ, V.w021741 (∑ k ∈ s, a k • F k) := fun s =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hF k)
  suffices h : ∀ s : Finset κ, V.w789529 (∑ k ∈ s, a k • F k) = ∑ k ∈ s, a k * V.w789529 (F k) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (hL 0 (Submodule.zero_mem _)).2.1 0
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      (hL _ (Submodule.smul_mem _ _ (hF k))).2.2 _ (w123776 s), (hL _ (hF k)).2.1, ih]

omit [TopologicalSpace X] in
private lemma w747281 {κ : Type} [Fintype κ] [DecidableEq κ] (F : κ → X → ℝ) (y : κ → ℝ) (k : κ)
    (t : ℝ) : ∑ j, (y + Pi.single k t : κ → ℝ) j • F j = ∑ j, y j • F j + t • F k := by
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp

private lemma w931017 (w403742 : w302928) (hSB : w310786) (w594631 : w397753) (w285604 : w534390)
    {U : w166840 X (n + 1)} (hU : U.w712291) {κ : Type} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (F : κ → X → ℝ) (hF : ∀ k, U.w026923 (F k)) (hk₀ : F k₀ = U.α) :
    LocallyLipschitz (fun y : κ → ℝ => U.w907786 (∑ k, y k • F k)) ∧
      ∀ y, 0 < U.w907786 (∑ k, y k • F k) → DifferentiableAt ℝ (fun y : κ → ℝ => U.w907786 (∑ k, y k • F k)) y →
        (fun k => fderiv ℝ (fun y : κ → ℝ => U.w907786 (∑ k, y k • F k)) y (Pi.single k 1)) ∈
          closure {b | ∃ (V : w166840 X (n + 1)) (J : X → ℂ) (c : ℝ), 0 < c ∧ U.w575226 V J ∧
            b = fun k => c * V.w789529 (F k)} := by
  have w123776 : ∀ y : κ → ℝ, U.w021741 (∑ k, y k • F k) := fun y =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (hF k))
  have w424931 : ∀ (y : κ → ℝ) (k : κ) (t : ℝ), 0 ≤ t →
      U.w907786 (∑ j, y j • F j) ≤ U.w907786 (∑ j, (y + Pi.single k t : κ → ℝ) j • F j) := by
    intro y k t ht
    have hL := w403742 n X U _ hU (w123776 y)
    rw [w747281]
    exact hL.2.2.2.1 (F k) (Submodule.subset_span (hF k)) (hL.2.2.2.2.1 (F k) (hF k)) t ht
  have hmono : Monotone fun y : κ → ℝ => U.w907786 (∑ k, y k • F k) := by
    intro y y' hyy'
    have h : ∀ s : Finset κ, U.w907786 (∑ j, y j • F j) ≤
        U.w907786 (∑ j, (y + ∑ k ∈ s, Pi.single k ((y' - y) k)) j • F j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, show y + (Pi.single a ((y' - y) a) + ∑ k ∈ s, Pi.single k ((y' - y) k)) =
          (y + ∑ k ∈ s, Pi.single k ((y' - y) k)) + Pi.single a ((y' - y) a) by abel]
        exact ih.trans (w424931 _ a _ (sub_nonneg.2 (hyy' a)))
    simpa [Finset.univ_sum_single] using h Finset.univ
  refine w285604 κ k₀ _ _ (fun y => (w403742 n X U _ hU (w123776 y)).1) hmono (fun y => ?_) (fun y hy ε hε => ?_)
  · simpa only [w747281, hk₀] using (w403742 n X U _ hU (w123776 y)).2.2.1
  · obtain ⟨V, l, hl, w473158, hvol⟩ := w594631 n X U _ hU (w123776 y) hy ε hε
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    refine ⟨fun i => (n + 1) * V.w789529 (F i) / (l : ℝ) ^ n,
      ⟨V, w473158.1.choose, (n + 1) / (l : ℝ) ^ n, by positivity, w473158.1.choose_spec, by
        funext i; ring⟩, fun i t => ?_⟩
    have hs := hSB n X U V (∑ k, y k • F k + ε • U.α) (F i) l t hU
      (Submodule.add_mem _ (w123776 y) (Submodule.smul_mem _ _ (hk₀ ▸ Submodule.subset_span (hF k₀)))) (hF i) hl'
      w473158
    have w573381 : U.w907786 (∑ k, y k • F k) ≤ V.v957260 / (l : ℝ) ^ (n + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [w747281, w747281, hk₀]
    linarith

theorem w786276 : w373635 := by
  intro w080602 w403742 w950641 hSB w594631 w285604 w875468 n X ι _ _ U B hU hB
  have hα : U.w026923 U.α := (w080602.w998366 (n + 1) X U hU.1).2.2.2.2.2.2.1
  constructor
  · classical
    obtain ⟨κ, _, _, k₀, F, c, hF, hk₀, hc⟩ := w299751 hα B hB
    let A : (ι → ℝ) →L[ℝ] (κ → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of fun k i => c i k))
    have hA : (fun x : ι → ℝ => U.w907786 (∑ i, x i • B i)) = (fun y : κ → ℝ => U.w907786 (∑ k, y k • F k)) ∘ A := by
      funext x
      simp only [Function.comp_apply, A, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply]
      congr 1
      simp only [hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    rw [hA]
    exact (w931017 w403742 hSB w594631 w285604 hU k₀ F hF hk₀).1.comp A.lipschitzWith.locallyLipschitz
  · intro φ β hφ hβ w795580
    obtain ⟨κ, _, _, k₀, F, c, hF, hk₀, hc⟩ :=
      w299751 hα ![φ, β] (fun i => by fin_cases i <;> assumption)
    obtain ⟨w714339, w197245⟩ := w931017 w403742 hSB w594631 w285604 hU k₀ F hF hk₀
    have hφ' : φ = ∑ k, c 0 k • F k := by simpa using hc 0
    have hβ' : β = ∑ k, c 1 k • F k := by simpa using hc 1
    have w123776 : ∀ y : κ → ℝ, U.w021741 (∑ k, y k • F k) := fun y =>
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (hF k))
    have key := w875468 κ (fun y : κ → ℝ => U.w907786 (∑ k, y k • F k)) (c 1) w714339
      (fun y => (w403742 n X U _ hU (w123776 y)).1) (fun y hy hd => ?_) (c 0) 1 zero_le_one
    · simpa [hφ', hβ', add_smul, Finset.sum_add_distrib] using key
    have hD := w197245 y hy hd
    set D := {b | ∃ (V : w166840 X (n + 1)) (J : X → ℂ) (a : ℝ), 0 < a ∧ U.w575226 V J ∧
      b = fun k => a * V.w789529 (F k)}
    have hH : IsClosed {b : κ → ℝ | 0 ≤ ∑ k, c 1 k * b k} :=
      isClosed_le continuous_const (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k))
    have w795290 : D ⊆ {b : κ → ℝ | 0 ≤ ∑ k, c 1 k * b k} := by
      rintro b ⟨V, J, a, ha, hch, rfl⟩
      show 0 ≤ ∑ k, c 1 k * (a * V.w789529 (F k))
      rw [show ∑ k, c 1 k * (a * V.w789529 (F k)) = a * ∑ k, c 1 k * V.w789529 (F k) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring,
        ← w018286 w950641 hch.1 F (fun k => Submodule.subset_span (w293845 hch (hF k))) (c 1), ← hβ']
      exact mul_nonneg ha.le (w795580 V J hch)
    have h1 := closure_minimal w795290 hH hD
    have hc1 : c 1 = ∑ k, c 1 k • Pi.single k (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hc1, map_sum]
    simpa [mul_comm] using h1

end w439130.w705092.v262492
