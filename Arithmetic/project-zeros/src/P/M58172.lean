module

public import P.M22158
public import P.M38689
public import P.M59365
public import P.M88703
public import P.M70893
public import P.M73837
public import P.M52114
public import P.M07574
public import P.M68071
public import P.M67268

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w739628

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter w920300.Filter.w820556


variable {w : w883580.w178017}

theorem w302297 (p : w.A.M.F) : w225675 p = dist p 0 := by
  rw [← w809199 (0 : w.A.M.F) p, w305512, dist_comm]

theorem w354167 : H (w886509 (∅ : Finset v642603)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset v642603)) → Fin (w855532.size (n : v642603))),
      (v780494 fun ω => w886509 (∅ : Finset v642603) ω = c) = 1 := by
    intro c
    have : (fun ω => w886509 (∅ : Finset v642603) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [v780494]
  simp [hs]

theorem w286885 {Γ : Type} (Z : w131897 → Γ) : v050344 Z (0 : w.A.M.F) := w357961.w080701.v887503.w918122 Z

theorem w393104 (θ : ℝ≥0) : w225675 (v036057 w.A.tow058570 θ (0 : w.A.M.F)) = 0 := by
  have hB : (w036615.v114596 (∅ : Finset v642603)).Is (w886509 (∅ : Finset v642603)) := by
    rw [w063112.w420725]
    ext a b
    unfold w357961.w253013
    exact Iff.rfl
  rw [w705388 hB (w286885 _) θ]
  have hneg : w225675 (w457746 w.A.tow058570 (∅ : Finset v642603)) = 0 := by
    have h2 := (w222774 (W := w.A.tow058570) (∅ : Finset v642603)).2
    rw [w354167] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : w036615.v480196 w.A.tow058570 (w036615.v114596 (∅ : Finset v642603)) = w457746 w.A.tow058570 ∅ := by
    simp [w036615.v480196, w036615.v114596]
  refine le_antisymm ?_ (w603083 _)
  calc w225675 (w831599 (w886509 ∅) (0 ⊞₂ θ • w036615.v480196 w.A.tow058570 (w036615.v114596 ∅)))
      ≤ w225675 (0 ⊞₂ θ • w036615.v480196 w.A.tow058570 (w036615.v114596 (∅ : Finset v642603))) := Lift.w775217 _ _
    _ ≤ w225675 (0 : w.A.M.F) + w225675 (θ • w036615.v480196 w.A.tow058570 (w036615.v114596 (∅ : Finset v642603))) :=
        w357961.w080701.v887503.w342624 _ _
    _ = 0 := by rw [w986523, w889675, hB', hneg]; simp

theorem w930351 (θ : ℝ≥0) {Γ : Type} {Z : w131897 → Γ} (w512847 : Loc Z) {u : w.A.M.F} (hu : v050344 Z u) :
    w225675 (v036057 w.A.tow058570 θ u) ≤ w225675 u := by
  have h1 := w538842 (W := w.A.tow058570) (hu.w982659 w512847) ((w286885 (w := w) Z).w982659 w512847) θ
  have h2 := dist_triangle (v036057 w.A.tow058570 θ u) (v036057 w.A.tow058570 θ 0) 0
  rw [w302297, w302297]
  rw [← w302297 (v036057 w.A.tow058570 θ 0), w393104] at h2
  rw [← w302297 u] at h1 ⊢
  linarith

theorem w486095 (R : ℝ) (hR : 0 ≤ R) : w032032 (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [w560912.w767154, show -R ≤ 0 by linarith]
  · intro a ha
    simp [w560912.w767154, show ¬ a ≤ 0 by intro h; linarith]

theorem w489159 : v477383.w318935 (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem w668307 {σ : Type} (s : Finset σ) : w381257 s (fun _ => (0 : w.A.M.F)) = 0 := by
  unfold w381257
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, w305512]

theorem w346077 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    w225675 (w381257 s u) ≤ ∑ i ∈ s, w225675 (u i) := by
  have h := w121177 s u (fun _ => (0 : w.A.M.F))
  rw [w668307] at h
  rw [w302297]
  simpa [← w302297] using h
theorem w133355 {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ) (z : v617641 → w889322 w Γ)
    {F : ℝ} (hz : ∀ v (X : w131897 → Γ), w369767 X → w225675 ((z v).Y X) ≤ F) (X : w131897 → Γ) (hX : w369767 X) :
    w225675 ((w966174 ϖ R z).Y X) ≤ 3 * ((4 * F + 2 / ϖ) + 22 / ϖ) := by
  have h1 : v477383.w623087 (v477383.w482450 w999859 (1, 0) ϖ R fun i => w889322.smul (w364621 (w071925 i)) (z (w071925 i)))
      (v477383.w482450 w999859 (1, 0) ϖ R fun _ => v477383.v665726) (4 * F + 2 / ϖ) := by
    refine v477383.w623087.w482450 w999859 w489159 (by norm_num) hϖ R (fun i Y hY => ?_)
    show dist (w364621 (w071925 i) • (z (w071925 i)).Y Y) 0 ≤ 4 * F
    rw [← w302297, w889675]
    have hc : (w364621 (w071925 i) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [w364621, w071925] <;> norm_num
    have hF := hz (w071925 i) Y hY
    have h0 := w603083 ((z (w071925 i)).Y Y)
    nlinarith [NNReal.coe_nonneg (w364621 (w071925 i))]
  have h2 : v477383.w623087 (v477383.w482450 w999859 (1, 0) ϖ R fun _ => (v477383.v665726 : w889322 w Γ)) v477383.v665726
      (2 * 0 + 22 / ϖ) := by
    refine v477383.w914079 w999859 w489159 (by norm_num) hϖ v477383.v665726 (fun Y hY => ?_)
    exact ⟨0, w486095 _ (by positivity), by simp [v477383.v665726]⟩
  have e1 := h1 X hX
  have e2 := h2 X hX
  show w225675 ((3 : ℝ≥0) • (v477383.w482450 w999859 (1, 0) ϖ R _).Y X) ≤ _
  rw [w889675, w302297]
  have w694113 := dist_triangle ((v477383.w482450 w999859 (1, 0) ϖ R fun i => w889322.smul (w364621 (w071925 i)) (z (w071925 i))).Y X)
    ((v477383.w482450 w999859 (1, 0) ϖ R fun _ => (v477383.v665726 : w889322 w Γ)).Y X) 0
  have : (v477383.v665726 : w889322 w Γ).Y X = 0 := rfl
  rw [this] at e2
  push_cast
  linarith

theorem w656476 {Γ Δ : Type} {X : w131897 → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (fun o => f (X o)) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun a b h => congrArg f (hI h)⟩

theorem w952323 {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : v617641) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : w131897 → Γ) (hX : w369767 X) :
    w225675 ((v211162 (w := w) m v T).Y X) ≤ m * √(Real.log (Fintype.card Γ)) := by
  show w225675 (w381257 (Finset.range m) fun i => w851296 w.A.tow058570 fun o => w694338 v i (T (X o))) ≤ _
  refine (w346077 _ _).trans ?_
  have hi : ∀ i, w225675 (w851296 w.A.tow058570 fun o => w694338 v i (T (X o))) ≤ √(Real.log (Fintype.card Γ)) := by
    intro i
    have hl := w656476 hX.1 (fun x => w694338 v i (T x))
    rw [← Real.sqrt_sq (w603083 _), w761826 hl]
    apply Real.sqrt_le_sqrt
    rw [← w369767.H hX]
    exact w899499 hX.1 (fun a b h => by simp [h])
  calc ∑ i ∈ Finset.range m, w225675 (w851296 w.A.tow058570 fun o => w694338 v i (T (X o)))
      ≤ ∑ _i ∈ Finset.range m, √(Real.log (Fintype.card Γ)) := Finset.sum_le_sum fun i _ => hi i
    _ = m * √(Real.log (Fintype.card Γ)) := by simp

theorem w920410 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (w536022 κ m → ℤ)) (hinj : Function.Injective (w877402 𝓔 N))
    {w223642 : ℝ} (w279686 : ∀ x α, |(w877402 𝓔 N x α : ℝ)| ≤ w223642) (h0 : 0 ≤ w223642) :
    (Fintype.card (w799124 𝓔 N) : ℝ) ≤ (2 * w223642 + 1) ^ (κ * (m + 1)) := by
  set M : ℤ := ⌊w223642⌋ with hM
  have hmem : ∀ x α, w877402 𝓔 N x α ∈ Finset.Icc (-M) M := by
    intro x α
    have h := abs_le.mp (w279686 x α)
    rw [Finset.mem_Icc]
    constructor
    · have : -(w877402 𝓔 N x α) ≤ M := Int.le_floor.mpr (by push_cast; linarith)
      linarith
    · exact Int.le_floor.mpr h.2
  let f : w799124 𝓔 N → (w536022 κ m → ↥(Finset.Icc (-M) M)) := fun x α => ⟨w877402 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    have := congrFun hxy α
    simpa [f] using congrArg Subtype.val this
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc] at hc
  have w646646 : 0 ≤ M := Int.floor_nonneg.mpr h0
  have w126389 : (M : ℝ) ≤ w223642 := Int.floor_le w223642
  have hcard : Fintype.card (w536022 κ m) = κ * (m + 1) := by simp [w536022]
  rw [hcard] at hc
  calc (Fintype.card (w799124 𝓔 N) : ℝ) ≤ (((M + 1 - -M).toNat ^ (κ * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ((2 * M + 1 : ℤ) : ℝ) ^ (κ * (m + 1)) := by
        push_cast
        congr 1
        have : (M + 1 - -M).toNat = ((2 * M + 1 : ℤ)).toNat := by ring_nf
        rw [this]
        have h2 : (0 : ℤ) ≤ 2 * M + 1 := by omega
        rw [show (((2 * M + 1).toNat : ℕ) : ℝ) = (((2 * M + 1).toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg h2]
        push_cast
        ring
    _ ≤ (2 * w223642 + 1) ^ (κ * (m + 1)) := by
        have w839736 : (0 : ℝ) ≤ M := by exact_mod_cast w646646
        apply pow_le_pow_left₀ (by push_cast; linarith)
        push_cast; linarith


theorem w803145 (g : w566519) (i₀ kl w202795 m j : ℕ) (μ : ℝ) :
    Cone.w398937 m ((w019855 g i₀ kl w202795).indicator 1) j μ ≤ 1 := by
  unfold Cone.w398937
  split_ifs
  · by_cases h : μ ∈ w019855 g i₀ kl w202795
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · simp

theorem w331886 (g : w566519) (i₀ kl w202795 : ℕ) : MeasurableSet (w019855 g i₀ kl w202795) :=
  Finset.measurableSet_biUnion _ fun i _ => by unfold w566519.w158275; exact measurableSet_Ioc

theorem w961291 (g : w566519) (i₀ kl w202795 m j : ℕ) :
    Measurable (Cone.w398937 m ((w019855 g i₀ kl w202795).indicator 1) j) := by
  unfold Cone.w398937
  split_ifs
  · exact measurable_const.indicator (w331886 g i₀ kl w202795)
  · exact measurable_const

theorem w713556 {g : w566519} {i₀ kl w202795 i : ℕ} (hi : i ∈ Finset.Ico (i₀ - kl) (i₀ + w202795)) {μ : ℝ}
    (hμ : μ ∈ g.w158275 i) : μ ∈ w019855 g i₀ kl w202795 :=
  Set.mem_iUnion₂.2 ⟨i, hi, hμ⟩

theorem w419518 {g : w566519} {i₀ kl w202795 : ℕ} (w794563 : kl ≤ i₀) (m : ℕ) :
    (w482768.w247373 g i₀ kl w202795).w616240 (Cone.w398937 m ((w019855 g i₀ kl w202795).indicator 1)) := by
  refine ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · have hi' : i < kl + w202795 := hi
    rw [w482768.w256616] at hμ hμ'
    have hmem : i + (i₀ - kl) ∈ Finset.Ico (i₀ - kl) (i₀ + w202795) := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have h1 := w713556 hmem hμ
    have h2 := w713556 hmem hμ'
    unfold Cone.w398937
    split_ifs
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      rfl
    · rfl
  · have hn : μ ∉ w019855 g i₀ kl w202795 := by
      intro h
      obtain ⟨i', hi', hμ'⟩ := Set.mem_iUnion₂.1 h
      have hi'' := Finset.mem_Ico.1 hi'
      have h3 := hμ (i' - (i₀ - kl)) (by show i' - (i₀ - kl) < kl + w202795; omega)
      rw [w482768.w256616, Nat.sub_add_cancel hi''.1] at h3
      exact h3 hμ'
    unfold Cone.w398937
    split_ifs
    · exact Set.indicator_of_notMem hn _
    · rfl

theorem w291413 {g : w566519} {m n i₀ kl w202795 : ℕ} {ε : ℝ} (hmn : m ≤ n) (w794563 : kl ≤ i₀)
    (hε : 0 < ε) (w316566 : ε ≤ 1 / 10) (w407437 : w202795 = ⌈Real.log 2 / g.η⌉₊) (w171090 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    w081091 n (Cone.w398937 m ((w019855 g i₀ kl w202795).indicator 1))
      (Cone.w398937 m ((w019855 g i₀ kl w202795).indicator 1)) ≤ m * ε⁻¹ := by
  have w592256 : w081091 n (Cone.w398937 m ((w019855 g i₀ kl w202795).indicator 1))
      (Cone.w398937 m ((w019855 g i₀ kl w202795).indicator 1)) =
      w081091 m (Cone.w398937 m ((w019855 g i₀ kl w202795).indicator 1))
        (Cone.w398937 m ((w019855 g i₀ kl w202795).indicator 1)) := by
    unfold w081091
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : ¬ j < m := by simpa using hj
    simp [Cone.w398937, hj']
  rw [w592256]
  refine (w796912 (w419518 w794563 m) (w803145 g i₀ kl w202795 m)
    (w961291 g i₀ kl w202795 m)).trans ?_
  have hη := g.w890138
  have w308160 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by
    rw [le_inv_comm₀ (by norm_num) hε]; linarith)
  have w513758 : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  have w239942 : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have w667311 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have w746835 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
    rw [w171090]
    exact Nat.ceil_lt_add_one (div_nonneg w308160 hη.le)
  have w009678 : (w202795 : ℝ) < Real.log 2 / g.η + 1 := by
    rw [w407437]
    exact Nat.ceil_lt_add_one (div_nonneg w746835 hη.le)
  have w387727 := g.w551512
  have hK : ((w482768.w247373 g i₀ kl w202795).K : ℝ) * (w482768.w247373 g i₀ kl w202795).η ≤ ε⁻¹ := by
    show ((kl + w202795 : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  exact mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg m)

end w920300.w739628
