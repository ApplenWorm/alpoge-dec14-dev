module

public import P.M31764

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w560388.w779380
open w322504 v747052

variable {B : Type} [Fintype B]

theorem w736871 (τ : B → ℝ) (c N : ℝ) : MeasurableSet (w799124 τ c N) := by
  have h₁ : MeasurableSet {x : B → ℝ | ∀ β, 0 ≤ x β} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun β => measurableSet_le measurable_const (measurable_pi_apply β)
  have h₂ : MeasurableSet {x : B → ℝ | ∑ β, x β < N} := measurableSet_lt (by fun_prop) measurable_const
  have h₃ : MeasurableSet {x : B → ℝ | ∑ β, τ β * x β ≤ c} := measurableSet_le (by fun_prop) measurable_const
  exact h₁.inter (h₂.inter h₃)

theorem w810282 (τ : B → ℝ) (c N : ℝ) : ∀ x ∈ w799124 τ c N, ∀ β, 0 ≤ x β ∧ x β ≤ N := fun _ hx β =>
  ⟨hx.1 β, (Finset.single_le_sum (fun β _ => hx.1 β) (Finset.mem_univ β)).trans hx.2.1.le⟩

theorem w548577 (τ : B → ℝ) (c N : ℝ) : volume (w799124 τ c N) ≠ ⊤ := by
  have h : w799124 τ c N ⊆ Set.Icc 0 fun _ => N := fun x hx =>
    ⟨fun β => (w810282 τ c N x hx β).1, fun β => (w810282 τ c N x hx β).2⟩
  exact ne_top_of_le_ne_top isCompact_Icc.measure_ne_top (measure_mono h)

theorem w345422 {τ : B → ℝ} {c c' N N' : ℝ} (hc : c ≤ c') (hN : N ≤ N') :
    volume.real (w799124 τ c N) ≤ volume.real (w799124 τ c' N') :=
  measureReal_mono (fun _ hx => ⟨hx.1, hx.2.1.trans_le hN, hx.2.2.trans hc⟩) (w548577 τ c' N')

theorem w410910 {N : ℝ} (hN : 0 < N) : (N / Fintype.card B) ^ Fintype.card B ≤ volume.real (w790592 B N) := by
  have w046396 : volume.real (Set.univ.pi fun _ : B => Set.Ico (0 : ℝ) (N / Fintype.card B)) =
      (N / Fintype.card B) ^ Fintype.card B := by
    rw [measureReal_def, Real.volume_pi_Ico_toReal (a := fun _ => 0) fun _ => by positivity]
    simp only [sub_zero, Finset.prod_const, Finset.card_univ]
  rw [← w046396]
  refine measureReal_mono (fun x hx => ⟨fun β => (hx β trivial).1, ?_, by simp⟩) (w548577 _ _ _)
  rcases isEmpty_or_nonempty B with hB | hB
  · simpa using hN
  · have hb : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc ∑ β, x β < ∑ _β : B, N / Fintype.card B :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun β _ => (hx β trivial).2
      _ = N := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp

theorem w899139 {N : ℝ} (hN : 0 < N) : 0 < volume.real (w790592 B N) := by
  refine lt_of_lt_of_le ?_ (w410910 hN)
  rcases Nat.eq_zero_or_pos (Fintype.card B) with h | h
  · simp [h]
  · positivity

private theorem w766415 {τ : B → ℝ} {c c' N N' t : ℝ} (β : B) (ht : 0 ≤ t) (hN₀ : 0 ≤ N')
    (hc : c' ≤ c + τ β * t) (hN : N' ≤ N + t) :
    volume.real (w799124 τ c' N') ≤ volume.real (w799124 τ c N) + t * N' ^ (Fintype.card B - 1) := by
  classical
  let e : B → ℝ := Pi.single β (-t)
  let w278090 : Set (B → ℝ) := (fun x => x + e) ⁻¹' w799124 τ c N
  let thin : Set (B → ℝ) := Set.Icc 0 (Function.update (fun _ => N') β t)
  have w965006 : volume w278090 = volume (w799124 τ c N) := measure_preimage_add_right _ _ _
  have w223238 : volume.real thin = t * N' ^ (Fintype.card B - 1) := by
    have hle : (0 : B → ℝ) ≤ Function.update (fun _ => N') β t := le_update_iff.mpr ⟨ht, fun _ _ => hN₀⟩
    rw [measureReal_def, Real.volume_Icc_pi_toReal hle]
    simp [Finset.prod_update_of_mem (Finset.mem_univ β), Finset.card_sdiff]
  have hsub : w799124 τ c' N' ⊆ w278090 ∪ thin := by
    intro x hx
    rcases le_total (x β) t with h | h
    · exact Or.inr ⟨hx.1, le_update_iff.mpr ⟨h, fun γ _ => (w810282 τ c' N' x hx γ).2⟩⟩
    · refine Or.inl ⟨fun γ => ?_, ?_, ?_⟩
      · by_cases hγ : γ = β
        · subst hγ
          simpa [e] using h
        · simpa [e, hγ] using hx.1 γ
      · have h₁ : ∑ γ, (x + e) γ = ∑ γ, x γ - t := by
          simp [e, Finset.sum_add_distrib, sub_eq_add_neg]
        have := hx.2.1
        rw [h₁]
        linarith
      · have h₁ : ∑ γ, τ γ * (x + e) γ = ∑ γ, τ γ * x γ - τ β * t := by
          simp [e, mul_add, Finset.sum_add_distrib, sub_eq_add_neg, Pi.single_apply]
        have := hx.2.2
        rw [h₁]
        linarith
  have hfin : volume (w278090 ∪ thin) ≠ ⊤ :=
    measure_union_ne_top (w965006 ▸ w548577 τ c N) isCompact_Icc.measure_ne_top
  calc volume.real (w799124 τ c' N') ≤ volume.real (w278090 ∪ thin) := measureReal_mono hsub hfin
    _ ≤ volume.real w278090 + volume.real thin := measureReal_union_le _ _
    _ = _ := by rw [w223238, measureReal_def, w965006, measureReal_def]

private theorem w461836 [Nonempty B] {N s : ℝ} (hN : 0 < N) (hs : 0 ≤ s) (hsN : s ≤ N) :
    2 * s * (N + s) ^ (Fintype.card B - 1) ≤
      (2 * Fintype.card B) ^ Fintype.card B * (s / N) * volume.real (w790592 B N) := by
  obtain ⟨b, hb⟩ : ∃ b, Fintype.card B = b + 1 := Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have w573381 := w410910 (B := B) hN
  have hb₀ : (Fintype.card B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc 2 * s * (N + s) ^ (Fintype.card B - 1) ≤ 2 * s * (2 * N) ^ (Fintype.card B - 1) := by
        gcongr
        linarith
    _ = s / N * (2 * N) ^ Fintype.card B := by
        rw [hb, Nat.add_sub_cancel, pow_succ]
        field_simp
    _ = (2 * Fintype.card B) ^ Fintype.card B * (s / N) * (N / Fintype.card B) ^ Fintype.card B := by
        rw [mul_right_comm, ← mul_pow, mul_comm (s / N)]
        congr 2
        field_simp
    _ ≤ _ := by gcongr

theorem w293150 (B : Type) [Fintype B] : ∃ C : ℝ, 0 ≤ C ∧ ∀ N s : ℝ, 0 < N → 0 ≤ s → s ≤ N →
    volume.real (w790592 B (N + s)) ≤ (1 + C * (s / N)) * volume.real (w790592 B N) ∧
    ∀ (τ : B → ℝ) (c : ℝ), (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) → (∃ β, 1 / 2 ≤ τ β) →
      volume.real (w799124 τ (c + s) (N + s)) ≤ volume.real (w799124 τ c N) + C * (s / N) * volume.real (w790592 B N) := by
  refine ⟨(2 * Fintype.card B) ^ Fintype.card B, by positivity, fun N s hN hs hsN => ⟨?_, ?_⟩⟩
  · rw [add_mul, one_mul]
    rcases isEmpty_or_nonempty B with hB | hB
    · have h : w790592 B (N + s) ⊆ w790592 B N := fun x hx => ⟨hx.1, by simpa using hN, hx.2.2⟩
      exact (measureReal_mono h (w548577 _ _ _)).trans (le_add_of_nonneg_right (by positivity))
    · have h := w766415 (τ := 0) (c := 0) (c' := 0) (N := N) (N' := N + s) (t := 2 * s) hB.some
        (by positivity) (by positivity) (by simp) (by linarith)
      exact h.trans (add_le_add le_rfl (w461836 hN hs hsN))
  · rintro τ c - ⟨β, hβ⟩
    have : Nonempty B := ⟨β⟩
    have h := w766415 (τ := τ) (c := c) (c' := c + s) (N := N) (N' := N + s) (t := 2 * s) β
      (by positivity) (by positivity) (by nlinarith) (by linarith)
    exact h.trans (add_le_add le_rfl (w461836 hN hs hsN))

private theorem w275024 {σ : Type} [Fintype σ] (n : ℕ) : {a : σ →₀ ℕ | ∀ v, a v ≤ n}.Finite := by
  have h : {f : σ → ℕ | ∀ v, f v ≤ n}.Finite := Set.Finite.pi' fun _ => Set.finite_Iic n
  exact h.preimage DFunLike.coe_injective.injOn

private theorem w495245 {σ : Type} [Fintype σ] (n : ℕ) :
    {a : σ →₀ ℕ | ∀ v, a v ≤ n}.ncard ≤ (n + 1) ^ Fintype.card σ := by
  classical
  have h := Set.ncard_le_ncard_of_injOn (s := {a : σ →₀ ℕ | ∀ v, a v ≤ n})
    (t := ↑(Fintype.piFinset fun _ : σ => Finset.range (n + 1))) (fun a => ⇑a)
    (fun a ha => by simpa [Nat.lt_succ_iff] using ha) DFunLike.coe_injective.injOn (Finset.finite_toSet _)
  rwa [Set.ncard_coe_finset, Fintype.card_piFinset, Finset.prod_const, Finset.card_range, Finset.card_univ] at h

def w715738 (w τ : B → ℝ) (c N : ℝ) : Set (B →₀ ℕ) := {a | (fun β => a β / w β) ∈ w799124 τ c N}

theorem w181864 {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (τ : B → ℝ) (c N : ℝ) : (w715738 w τ c N).Finite := by
  obtain ⟨n, hn⟩ := Finite.exists_le fun β => ⌈N * w β⌉₊
  refine (w275024 n).subset fun a ha β => le_trans ?_ (hn β)
  have h : (a β : ℝ) / w β ≤ N := (w810282 τ c N _ ha β).2
  rw [div_le_iff₀ (one_pos.trans_le (hw β))] at h
  exact_mod_cast h.trans (Nat.le_ceil _)

private def box (w : B → ℝ) (a : B →₀ ℕ) : Set (B → ℝ) :=
  Set.univ.pi fun β => Set.Ico (a β / w β) ((a β + 1) / w β)

omit [Fintype B] in
private theorem v936090 {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) {a : B →₀ ℕ} {x : B → ℝ} :
    x ∈ box w a ↔ ∀ β, (a β : ℝ) ≤ x β * w β ∧ x β * w β < a β + 1 := by
  refine Set.mem_univ_pi.trans (forall_congr' fun β => ?_)
  rw [Set.mem_Ico, div_le_iff₀ (one_pos.trans_le (hw β)), lt_div_iff₀ (one_pos.trans_le (hw β))]

private theorem w792017 {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (a : B →₀ ℕ) : (∏ β, w β) * volume.real (box w a) = 1 := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hle : (fun β => (a β : ℝ) / w β) ≤ fun β => (a β + 1) / w β := fun β =>
    div_le_div_of_nonneg_right (by linarith) (hw₀ β).le
  rw [measureReal_def, box, Real.volume_pi_Ico_toReal hle, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun β _ => ?_
  have := (hw₀ β).ne'
  field_simp
  ring

private theorem w169162 (w : B → ℝ) (a : B →₀ ℕ) : volume (box w a) ≠ ⊤ := by
  rw [box, Real.volume_pi_Ico]
  exact ENNReal.prod_ne_top fun _ _ => ENNReal.ofReal_ne_top

private theorem w790887 {w : B → ℝ} (hw : ∀ β, 1 ≤ w β) (S : Finset (B →₀ ℕ)) :
    (∏ β, w β) * volume.real (⋃ a ∈ S, box w a) = S.card := by
  have hdisj : (S : Set (B →₀ ℕ)).PairwiseDisjoint (box w) := by
    intro a _ a' _ w713276
    refine Set.disjoint_left.mpr fun x hx hx' => w713276 (Finsupp.ext fun β => ?_)
    obtain ⟨h₁, h₂⟩ := (v936090 hw).mp hx β
    obtain ⟨h₃, h₄⟩ := (v936090 hw).mp hx' β
    have h₅ : a β < a' β + 1 := by exact_mod_cast h₁.trans_lt h₄
    have h₆ : a' β < a β + 1 := by exact_mod_cast h₃.trans_lt h₂
    omega
  rw [measureReal_biUnion_finset hdisj (fun a _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico)
    fun a _ => w169162 w a, Finset.mul_sum, Finset.sum_congr rfl fun a _ => w792017 hw a]
  simp

theorem w031988 {w τ : B → ℝ} (hw : ∀ β, 1 ≤ w β) (hτ : ∀ β, 0 ≤ τ β) (c N : ℝ) :
    (∏ β, w β) * volume.real (w799124 τ c N) ≤ (w715738 w τ c N).ncard := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hfin := w181864 hw τ c N
  rw [Set.ncard_eq_toFinset_card _ hfin, ← w790887 hw]
  refine mul_le_mul_of_nonneg_left (measureReal_mono (fun x hx => ?_) ?_) (Finset.prod_nonneg fun β _ => (hw₀ β).le)
  · let a : B →₀ ℕ := Finsupp.equivFunOnFinite.symm fun β => ⌊x β * w β⌋₊
    have ha : ∀ β, (a β : ℝ) ≤ x β * w β ∧ x β * w β < a β + 1 := fun β =>
      ⟨Nat.floor_le (mul_nonneg (hx.1 β) (hw₀ β).le), Nat.lt_floor_add_one _⟩
    have hle : ∀ β, (a β : ℝ) / w β ≤ x β := fun β => (div_le_iff₀ (hw₀ β)).mpr (ha β).1
    have hmem : a ∈ w715738 w τ c N :=
      ⟨fun β => div_nonneg (Nat.cast_nonneg _) (hw₀ β).le,
        (Finset.sum_le_sum fun β _ => hle β).trans_lt hx.2.1,
        (Finset.sum_le_sum fun β _ => mul_le_mul_of_nonneg_left (hle β) (hτ β)).trans hx.2.2⟩
    exact Set.mem_biUnion (hfin.mem_toFinset.mpr hmem) ((v936090 hw).mpr ha)
  · exact (measure_biUnion_lt_top (Finset.finite_toSet _) fun a _ => (w169162 w a).lt_top).ne

theorem w249408 {w τ : B → ℝ} (hw : ∀ β, 1 ≤ w β) (hτ : ∀ β, 0 ≤ τ β ∧ τ β ≤ 1) (c N : ℝ) :
    ((w715738 w τ c N).ncard : ℝ) ≤ (∏ β, w β) * volume.real (w799124 τ (c + Fintype.card B) (N + Fintype.card B)) := by
  have hw₀ : ∀ β, 0 < w β := fun β => one_pos.trans_le (hw β)
  have hfin := w181864 hw τ c N
  rw [Set.ncard_eq_toFinset_card _ hfin, ← w790887 hw]
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_ (w548577 _ _ _))
    (Finset.prod_nonneg fun β _ => (hw₀ β).le)
  refine Set.iUnion₂_subset fun a ha x hx => ?_
  have hmem : a ∈ w715738 w τ c N := hfin.mem_toFinset.mp ha
  have hle : ∀ β, x β ≤ a β / w β + 1 := fun β => by
    have h₁ : x β < (a β + 1) / w β := (hx β trivial).2
    have h₂ : 1 / w β ≤ 1 := (div_le_one (hw₀ β)).mpr (hw β)
    rw [add_div] at h₁
    linarith
  refine ⟨fun β => (hmem.1 β).trans (hx β trivial).1, ?_, ?_⟩
  · calc ∑ β, x β ≤ ∑ β, (a β / w β + 1) := Finset.sum_le_sum fun β _ => hle β
      _ = ∑ β, a β / w β + Fintype.card B := by simp [Finset.sum_add_distrib]
      _ < N + Fintype.card B := add_lt_add_of_lt_of_le hmem.2.1 le_rfl
  · calc ∑ β, τ β * x β ≤ ∑ β, (τ β * (a β / w β) + 1) := Finset.sum_le_sum fun β _ => by
          have h₁ := mul_le_mul_of_nonneg_left (hle β) (hτ β).1
          have h₂ := (hτ β).2
          linarith
      _ = ∑ β, τ β * (a β / w β) + Fintype.card B := by simp [Finset.sum_add_distrib]
      _ ≤ c + Fintype.card B := add_le_add hmem.2.2 le_rfl

private theorem w174959 {f : ℕ → ℝ} {M k : ℕ} {η : ℝ} (hη : 0 < η) (h₀ : 1 ≤ f 0)
    (hf : ∀ i, f i ≤ (i * M + 1) ^ k) : ∃ i, f (i + 1) ≤ (1 + η) * f i := by
  by_contra! hc
  have w112245 : ∀ i, (1 + η) ^ i ≤ f i := fun i => by
    induction i with
    | zero => simpa using h₀
    | succ i ih =>
      rw [pow_succ']
      exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hc i).le
  have hlim := (tendsto_pow_const_div_const_pow_of_one_lt k (lt_add_of_pos_right 1 hη)).const_mul (((M : ℝ) + 1) ^ k)
  rw [mul_zero] at hlim
  obtain ⟨i, hi, hi₁⟩ := ((hlim.eventually (gt_mem_nhds one_pos)).and (eventually_ge_atTop 1)).exists
  rw [← mul_div_assoc, div_lt_one (by positivity), ← mul_pow] at hi
  have hi₂ : (1 : ℝ) ≤ i := by exact_mod_cast hi₁
  have : ((i : ℝ) * M + 1) ^ k ≤ ((M + 1) * i) ^ k := by
    gcongr
    linarith
  linarith [w112245 i, hf i]

omit [Fintype B] in
private theorem w765902 [DecidableEq B] {p : ℕ} (hp : 0 < p) {dep : B → ℕ} (I : w846893.v174850 dep) (v : w846893.v973332 dep) :
    I v ≤ w846893.w731930 p I v.1.1 :=
  Finsupp.le_weight _ (by simp [hp.ne']) I

omit [Fintype B] in
private theorem w449511 [DecidableEq B] {p : ℕ} (hp : 0 < p) {dep s : B → ℕ} {n : ℕ} (hn : ∀ β, s β ≤ n) :
    {I : w846893.v174850 dep | ∀ β, w846893.w731930 p I β ≤ s β} ⊆ {I | ∀ v, I v ≤ n} := fun I hI v =>
  (w765902 hp I v).trans ((hI _).trans (hn _))

theorem w440747 [DecidableEq B] (p : ℕ) (hp : 0 < p) (j s : B → ℕ) :
    {I : w846893.v174850 (w088082 j) | ∀ β, w846893.w731930 p I β ≤ s β}.Finite := by
  obtain ⟨n, hn⟩ := Finite.exists_le s
  exact (w275024 n).subset (w449511 hp hn)

theorem w885466 [DecidableEq B] (p : ℕ) (hp : 0 < p) (j c : B → ℕ) {η : ℝ} (hη : 0 < η) : ∃ s : B → ℕ,
    ({I : w846893.v174850 (w088082 j) | ∀ β, w846893.w731930 p I β ≤ s β + c β}.ncard : ℝ) ≤
      (1 + η) * {I : w846893.v174850 (w088082 j) | ∀ β, w846893.w731930 p I β ≤ s β}.ncard := by
  obtain ⟨M, hM⟩ := Finite.exists_le c
  let f : ℕ → ℝ := fun i => {I : w846893.v174850 (w088082 j) | ∀ β, w846893.w731930 p I β ≤ i * c β}.ncard
  have h₀ : 1 ≤ f 0 := by
    have : 0 < {I : w846893.v174850 (w088082 j) | ∀ β, w846893.w731930 p I β ≤ 0 * c β}.ncard :=
      (Set.ncard_pos (w440747 p hp j _)).mpr ⟨0, fun β => by simp [w846893.w731930]⟩
    exact Nat.one_le_cast.mpr this
  have hf : ∀ i, f i ≤ (i * M + 1) ^ Fintype.card (w846893.v973332 (w088082 j)) := fun i => by
    have h := (Set.ncard_le_ncard (w449511 hp (dep := w088082 j) fun β => Nat.mul_le_mul_left i (hM β))
      (w275024 _)).trans (w495245 _)
    simp only [f]
    exact_mod_cast h
  obtain ⟨i, hi⟩ := w174959 hη h₀ hf
  refine ⟨fun β => i * c β, ?_⟩
  simpa only [f, Nat.succ_mul, add_one_mul] using hi

end w357961.w560388.w779380
