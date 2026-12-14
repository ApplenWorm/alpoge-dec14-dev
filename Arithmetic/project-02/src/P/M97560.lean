import P.M49963
import P.M76739

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

namespace w259263

variable {L Ω K W σ : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K]
  [AddCommGroup W] [Module K W]

theorem w860240 {e : Basis σ K W} {T : Set σ} {z : W} (hz : z ∈ Submodule.span K (e '' T))
    {j : σ} (hj : j ∉ T) : e.repr z j = 0 := by
  by_contra h
  exact hj (e.mem_span_image.mp hz (Finsupp.mem_support_iff.mpr h))

theorem w275366 {e : Basis σ K W} {T : Set σ} {z : W} (h : ∀ j, j ∉ T → e.repr z j = 0) :
    z ∈ Submodule.span K (e '' T) :=
  e.mem_span_image.mpr fun j hj => by
    by_contra hT
    exact (Finsupp.mem_support_iff.mp hj) (h j hT)

variable [Fintype σ] [IsAlgClosed K]

theorem v044035 {o : w078915 σ} {G : Finset W} {e : Basis σ K W} {M : σ → v445937 K}
    (hC : v887503 L Ω o G e M) {V : ValuationSubring K} (hV : Over L Ω V) :
    ∃ w : σ → W, (∀ i, w i ∈ v509008 V 1 (G : Set W) ∧ (∀ j, w790937 o i j → e.repr (w i) j = 0) ∧
      V.valuation (e.repr (w i) i) = v115716 (M i) V) ∧ ∀ g ∈ v509008 V 1 (G : Set W), ∃ c : σ → K,
        (∀ i, c i ∈ V) ∧ g = ∑ i, c i • w i := by
  choose u hu0 hu using fun i => w828199 (M i) V
  choose z hz w382856 using fun i => ((hC i).2 V hV (u i)).mpr (hu i).le
  have hzr : ∀ i j, ¬w790937 o j i → e.repr (z i) j = 0 := fun i j hj => w860240 (hz i) hj
  have hwi : ∀ i, e.repr (u i • e i + z i) i = u i := fun i => by
    simp [hzr i i (w790937.v544266 o i)]
  have w192477 : ∀ i j, w790937 o i j → e.repr (u i • e i + z i) j = 0 := fun i j hij => by
    have w713276 : i ≠ j := fun h => w790937.v544266 o i (h ▸ hij)
    simp [w713276, hzr i j fun h => w790937.v544266 o i (w790937.trans hij h)]
  refine ⟨fun i => u i • e i + z i, fun i => ⟨w382856 i, w192477 i, by rw [hwi, hu]⟩, ?_⟩
  let _ : LinearOrder σ := LinearOrder.lift' (fun i => o.toSyn (Finsupp.single i 1))
    fun a b h => Finsupp.single_left_injective one_ne_zero (o.toSyn.injective h)
  have hlt : ∀ i j : σ, i < j → w790937 o i j := fun _ _ h => h
  let f := (Fintype.orderIsoFinOfCardEq σ rfl).symm
  suffices key : ∀ n : ℕ, ∀ g ∈ v509008 V 1 (G : Set W), (∀ j, n ≤ (f j : ℕ) → e.repr g j = 0) →
      ∃ c : σ → K, (∀ i, c i ∈ V) ∧ g = ∑ i, c i • (u i • e i + z i) from
    fun g hg => key _ g hg fun j hj => absurd hj (not_le.mpr (f j).isLt)
  intro n
  induction n with
  | zero =>
    intro g _ h
    refine ⟨0, fun _ => V.zero_mem, ?_⟩
    have : g = 0 := e.repr.injective (by ext j; simp [h j (Nat.zero_le _)])
    simp [this]
  | succ n ih =>
    intro g hg h
    by_cases hk : ∃ k, (f k : ℕ) = n
    · obtain ⟨k, hk⟩ := hk
      have hgt : ∀ j, j ≠ k → n ≤ (f j : ℕ) → n + 1 ≤ (f j : ℕ) := fun j hjk hj =>
        lt_of_le_of_ne (hk ▸ hj) fun e' => hjk (f.injective (Fin.ext (e'.symm.trans hk.symm ▸ rfl)))
      have hf : ∀ j, j ≠ k → n ≤ (f j : ℕ) → e.repr g j = 0 := fun j hjk hj => h j (hgt j hjk hj)
      have hkj : ∀ j, j ≠ k → n ≤ (f j : ℕ) → w790937 o k j := fun j hjk hj => by
        have := hgt j hjk hj
        exact hlt k j (f.lt_iff_lt.mp (by rw [Fin.lt_def]; omega))
      set c0 := e.repr g k with hc0
      have hA : g - c0 • e k ∈ Submodule.span K (e '' {j | w790937 o j k}) := w275366 fun j hj => by
        by_cases hjk : j = k
        · rw [hjk]; simp [c0]
        · have hn : n ≤ (f j : ℕ) := by
            by_contra hlt'
            exact hj (hlt j k (f.lt_iff_lt.mp (by rw [Fin.lt_def]; omega)))
          simp [hf j hjk hn, Ne.symm hjk]
      have hle : V.valuation c0 ≤ v115716 (M k) V :=
        ((hC k).2 V hV c0).mp ⟨_, hA, by simpa using hg⟩
      set d := c0 / u k with w579870
      have hd : V.valuation d ≤ 1 := by
        rw [w579870, map_div₀, hu k]; exact (div_le_one₀ (w849682 _ _)).mpr hle
      obtain ⟨c, hc, w783857⟩ := ih (g - d • (u k • e k + z k))
        (sub_mem hg (v981480 d (by simpa using hd) (w382856 k))) fun j hj => by
          by_cases hjk : j = k
          · rw [hjk, map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, hwi, smul_eq_mul,
              w579870, div_mul_cancel₀ _ (hu0 k), sub_self]
          · rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, w192477 k j (hkj j hjk hj),
              hf j hjk hj]
            simp
      refine ⟨fun i => c i + if i = k then d else 0, fun i => ?_, ?_⟩
      · show c i + (if i = k then d else 0) ∈ V
        split_ifs
        · exact add_mem (hc i) ((V.valuation_le_one_iff d).mp hd)
        · simpa using hc i
      · simp only [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        rw [← w783857]
        abel
    · exact ih g hg fun j hj => h j (lt_of_le_of_ne hj fun e' => hk ⟨j, e'.symm⟩)

end w259263

theorem w259263 : w295280 := by
  intro L Ω K _ _ _ _ _ t x _ hx W σ _ _ _ o G e M hC V hV
  have := hx.closed
  exact w259263.v044035 hC hV

end w439130.w893729.w657597
