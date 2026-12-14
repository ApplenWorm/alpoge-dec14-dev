import P.M17190

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v262492
open w772194 (v506607 w142498)

variable {X X' : Type} {n : ℕ}

private lemma w599539 (U : w166840 X n) {g g' : X → ℝ≥0∞} (h : ∀ x ∈ U.Ω, g x ≤ g' x) :
    U.v296260 g ≤ U.v296260 g' := by
  unfold w166840.v296260
  exact lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => h x x.2.1

variable [TopologicalSpace X] [TopologicalSpace X']

private lemma w063352 {U : w166840 X n} {f : X → ℂ} (hf : U.w418478 f) (h0 : ∀ x ∈ U.Ω, f x ≠ 0) :
    U.w026923 fun x => Real.log (‖f x‖ ^ 2) := by
  refine ⟨1, fun _ => f, fun _ => hf, fun x hx => ?_⟩
  have hsq : w439130.w705092.v728589 (fun _ : Fin 1 => f) x = ‖f x‖ ^ 2 := by
    simp [w439130.w705092.v728589, w142498]
  rw [hsq]
  exact ⟨pow_pos (norm_pos_iff.2 (h0 x hx)) 2, rfl⟩

private lemma w000170 (l : v602443) {U : w166840 X n} (hU : U.w169128) {ι : Type} (s : Finset ι)
    {B : ι → X → ℝ} (h : ∀ i ∈ s, U.w026923 (B i)) : U.w026923 (∑ i ∈ s, B i) := by
  classical
  obtain ⟨-, -, -, -, -, h0, -, w081924, -⟩ := l.w998366 n X U hU
  induction s using Finset.induction_on with
  | empty => simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact w081924 _ _ (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma w266343 (l : v602443) {U : w166840 X n} (hU : U.w169128) {B : X → ℝ} (h : U.w026923 B)
    (k : ℕ) : U.w026923 ((k : ℝ) • B) := by
  have := w000170 l hU (Finset.range k) (B := fun _ => B) fun _ _ => h
  rwa [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ] at this

private lemma w537973 (l : v602443) {U : w166840 X n} (hU : U.w169128) {B : X → ℝ} (h : U.w026923 B) :
    U.v414791 B :=
  ⟨B, 0, h, (l.w998366 n X U hU).2.2.2.2.2.1, (sub_zero B).symm⟩

private lemma w549491 (l : v602443) {U : w166840 X n} (hU : U.w169128) {φ ψ : X → ℝ} (hφ : U.v414791 φ)
    (hψ : U.v414791 ψ) : U.v414791 (φ + ψ) := by
  obtain ⟨-, -, -, -, -, -, -, w081924, -⟩ := l.w998366 n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C, B' + C', w081924 _ _ hB hC, w081924 _ _ hB' hC', by abel⟩

private lemma w001677 (l : v602443) {U : w166840 X n} (hU : U.w169128) {φ ψ : X → ℝ} (hφ : U.v414791 φ)
    (hψ : U.v414791 ψ) : U.v414791 (φ - ψ) := by
  obtain ⟨-, -, -, -, -, -, -, w081924, -⟩ := l.w998366 n X U hU
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  exact ⟨B + C', B' + C, w081924 _ _ hB hC', w081924 _ _ hB' hC, by abel⟩

private lemma w693908 {U : w166840 X n} {φ : X → ℝ} (h : U.v414791 φ) : U.w021741 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma w680201 {n' : ℕ} {U : w166840 X n} {U' : w166840 X n'} (w559697 : ∀ B, U.w026923 B → U'.w026923 B) {φ : X → ℝ}
    (h : U.v414791 φ) : U'.v414791 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact ⟨B, B', w559697 B hB, w559697 B' hB', rfl⟩

private lemma w707797 {U U' : w166840 X n} (w976298 : U'.Ω ⊆ U.Ω) (w245098 : ∀ f, U.w418478 f → U'.w418478 f)
    {B : X → ℝ} (h : U.w026923 B) : U'.w026923 B := by
  obtain ⟨r, W, hW, hpos⟩ := h
  exact ⟨r, W, fun i => w245098 _ (hW i), fun x hx => hpos x (w976298 hx)⟩

private lemma w306902 (l : v602443) {d m : ℕ} (W : w166840 X' n) (hW : W.w169128)
    (z : X' → v506607 (d + 2)) (hz : ∀ x, Function.Injective (z x) ∧ z x 0 = 0 ∧ z x 1 = 1) (hm : 0 < m)
    (hr : w152567 W z m) : ∃ θ' : X' → ℝ, W.v414791 θ' ∧ ∃ K : ℝ, ∀ x ∈ W.Ω,
      v384309 z x / m ≤ θ' x ∧ θ' x ≤ v384309 z x / m + K := by
  classical
  choose! r w921957 w399598 using hr
  have w944736 : (0 : ℝ) < m := by exact_mod_cast hm
  have w713276 : ∀ i j, i ≠ j → ∀ x ∈ W.Ω, r i j x ≠ 0 := by
    intro i j hij x hx h0
    have h := w399598 i j hij x hx
    rw [h0, zero_pow hm.ne'] at h
    exact hij ((hz x).1 (sub_eq_zero.1 h.symm))
  have hQ : ∀ i j, i ≠ j → ∀ x ∈ W.Ω,
      Real.log (‖r i j x‖ ^ 2) = Real.log (‖z x i - z x j‖ ^ 2) / m := by
    intro i j hij x hx
    have h : ‖z x i - z x j‖ ^ 2 = (‖r i j x‖ ^ 2) ^ m := by
      rw [← w399598 i j hij x hx, norm_pow]
      ring
    rw [h, Real.log_pow (‖r i j x‖ ^ 2) m]
    field_simp
  set a : Fin (d + 1) → X' → ℂ := fun k => r k.succ 0 with ha
  have w495361 : ∀ k, W.w418478 (a k) := fun k => w921957 _ _ (Fin.succ_ne_zero k)
  have w654061 : ∀ x ∈ W.Ω, w142498 (z x) = ∑ k, (‖a k x‖ ^ 2) ^ m := by
    intro x hx
    have hA : ∀ k : Fin (d + 1), ‖z x k.succ‖ ^ 2 = (‖a k x‖ ^ 2) ^ m := by
      intro k
      have h := w399598 k.succ 0 (Fin.succ_ne_zero k) x hx
      rw [(hz x).2.1, sub_zero] at h
      rw [← h, norm_pow]
      ring
    unfold w142498
    rw [Fin.sum_univ_succ, (hz x).2.1, norm_zero]
    simp [hA]
  have w871604 : ∀ x ∈ W.Ω, 0 < w439130.w705092.v728589 a x := by
    intro x hx
    have h0 : a 0 x ≠ 0 := w713276 _ _ (Fin.succ_ne_zero 0) x hx
    unfold w439130.w705092.v728589 w142498
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 h0) 2)
      (Finset.single_le_sum (fun k _ => sq_nonneg ‖a k x‖) (Finset.mem_univ 0))
  have hP : ∀ x ∈ W.Ω, v034202 z x / m ≤ Real.log (w439130.w705092.v728589 a x) ∧
      Real.log (w439130.w705092.v728589 a x) ≤ v034202 z x / m + Real.log (d + 1) := by
    intro x hx
    have hS := w871604 x hx
    have w956764 : w439130.w705092.v728589 a x = ∑ k, ‖a k x‖ ^ 2 := rfl
    have w671926 : ∀ k, 0 ≤ ‖a k x‖ ^ 2 := fun k => sq_nonneg _
    have w001722 : ∀ k, ‖a k x‖ ^ 2 ≤ w439130.w705092.v728589 a x := fun k => by
      rw [w956764]; exact Finset.single_le_sum (fun j _ => w671926 j) (Finset.mem_univ k)
    have w061242 : v034202 z x = Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) := by rw [v034202, w654061 x hx]
    obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have hT : 0 < ∑ k, (‖a k x‖ ^ 2) ^ m := by
      have h0 : a 0 x ≠ 0 := w713276 _ _ (Fin.succ_ne_zero 0) x hx
      exact lt_of_lt_of_le (pow_pos (pow_pos (norm_pos_iff.2 h0) 2) m)
        (Finset.single_le_sum (fun k _ => pow_nonneg (w671926 k) m) (Finset.mem_univ 0))
    have w800715 : ∑ k, (‖a k x‖ ^ 2) ^ m ≤ w439130.w705092.v728589 a x ^ m := by
      rw [hm']
      calc ∑ k, (‖a k x‖ ^ 2) ^ (m' + 1) = ∑ k, (‖a k x‖ ^ 2) ^ m' * ‖a k x‖ ^ 2 := by
            simp only [pow_succ]
        _ ≤ ∑ k, w439130.w705092.v728589 a x ^ m' * ‖a k x‖ ^ 2 := Finset.sum_le_sum fun k _ =>
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (w671926 k) (w001722 k) m') (w671926 k)
        _ = w439130.w705092.v728589 a x ^ (m' + 1) := by rw [← Finset.mul_sum, ← w956764, pow_succ]
    have w974735 : w439130.w705092.v728589 a x ^ m / ((d : ℝ) + 1) ^ m' ≤ ∑ k, (‖a k x‖ ^ 2) ^ m := by
      have h := pow_sum_div_card_le_sum_pow (s := Finset.univ) (f := fun k => ‖a k x‖ ^ 2)
        (fun k _ => w671926 k) m'
      rw [Finset.card_univ, Fintype.card_fin, ← w956764] at h
      rw [hm']
      push_cast at h
      exact h
    have hd : (0 : ℝ) < d + 1 := by positivity
    have hL : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)])
    have h1 : Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) ≤ m * Real.log (w439130.w705092.v728589 a x) := by
      rw [← Real.log_pow]
      exact Real.log_le_log hT w800715
    have h2 : m * Real.log (w439130.w705092.v728589 a x) - m' * Real.log ((d : ℝ) + 1) ≤
        Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) := by
      have h := Real.log_le_log (by positivity) w974735
      rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
      exact h
    have hmm : (m' : ℝ) ≤ m := by rw [hm']; push_cast; linarith
    rw [w061242]
    constructor
    · rw [div_le_iff₀ w944736]
      linarith
    · have h3 : m * Real.log (w439130.w705092.v728589 a x) ≤
          Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) + m * Real.log ((d : ℝ) + 1) := by nlinarith
      calc Real.log (w439130.w705092.v728589 a x) = m * Real.log (w439130.w705092.v728589 a x) / m := by
            field_simp
        _ ≤ (Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) + m * Real.log ((d : ℝ) + 1)) / m := by gcongr
        _ = Real.log (∑ k, (‖a k x‖ ^ 2) ^ m) / m + Real.log ((d : ℝ) + 1) := by field_simp
  have w555250 : W.w026923 fun x => Real.log (w439130.w705092.v728589 a x) :=
    ⟨d + 1, a, w495361, fun x hx => ⟨w871604 x hx, rfl⟩⟩
  refine ⟨fun x => ∑ i, ∑ j ∈ Finset.univ.erase i,
      (Real.log (w439130.w705092.v728589 a x) - Real.log (‖r i j x‖ ^ 2)), ?_,
    ∑ _i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase _i, Real.log ((d : ℝ) + 1), ?_⟩
  · refine ⟨∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, fun x => Real.log (w439130.w705092.v728589 a x),
      ∑ i : Fin (d + 2), ∑ j ∈ Finset.univ.erase i, fun x => Real.log (‖r i j x‖ ^ 2), ?_, ?_, ?_⟩
    · exact w000170 l hW _ fun i _ => w000170 l hW _ fun j _ => w555250
    · exact w000170 l hW _ fun i _ => w000170 l hW _ fun j hj =>
        w063352 (w921957 i j (Finset.ne_of_mem_erase hj).symm) (w713276 i j (Finset.ne_of_mem_erase hj).symm)
    · funext x
      simp [Finset.sum_apply, Finset.sum_sub_distrib]
  · intro x hx
    dsimp only
    have w759487 : (∑ i, ∑ j ∈ Finset.univ.erase i,
        (Real.log (w439130.w705092.v728589 a x) - Real.log (‖r i j x‖ ^ 2))) = v384309 z x / m +
        ∑ i : Fin (d + 2), ∑ _j ∈ Finset.univ.erase i, (Real.log (w439130.w705092.v728589 a x) - v034202 z x / m) := by
      rw [v384309, Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [hQ i j (Finset.ne_of_mem_erase hj).symm x hx]
      ring
    rw [w759487]
    constructor
    · have h := Finset.sum_nonneg fun (i : Fin (d + 2)) (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j
        (_ : j ∈ Finset.univ.erase i) => sub_nonneg.2 (hP x hx).1
      linarith
    · have h := Finset.sum_le_sum fun (i : Fin (d + 2)) (_ : i ∈ Finset.univ) => Finset.sum_le_sum fun j
        (_ : j ∈ Finset.univ.erase i) => (by linarith [(hP x hx).2] :
          Real.log (w439130.w705092.v728589 a x) - v034202 z x / m ≤ Real.log ((d : ℝ) + 1))
      linarith

private lemma w044856 (l : v602443) {e : ℕ} {U V : w166840 X n} {J : X → ℂ} {π : X' → X}
    (hU : U.w712291) (hUV : U.w575226 V J) (hπ : U.v372544 π e) {κ θ : X → ℝ} {θ' : X' → ℝ} {ε : ℝ}
    (w749115 : U.v296260 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) < ⊤)
    (w425588 : ∀ z ∈ (U.pull π).Ω, ε * θ (π z) ≤ θ' z)
    (hcont : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (π ⁻¹' V.Ω)) :
    (V.pull π).v296260 (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z))) < ⊤ := by
  obtain ⟨-, -, -, hcov⟩ := l.change n X U V J hU hUV
  obtain ⟨-, -, -, w690432, -⟩ := hcov X' π e hπ
  obtain ⟨-, -, -, -, -, -, -, w383421, -, -⟩ := l.cover n X X' U π e hU.1 hπ
  have hg : ContinuousOn (fun z => ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      (π ⁻¹' V.Ω) :=
    ENNReal.continuous_ofReal.comp_continuousOn (Real.continuous_exp.comp_continuousOn hcont)
  rw [w690432 _ hg]
  calc (U.pull π).v296260 (fun z => ‖J (π z)‖ₑ ^ 2 *
        ENNReal.ofReal (Real.exp (κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z)))
      ≤ (U.pull π).v296260 (fun z => ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := by
        refine w599539 _ fun z hz => ?_
        by_cases w513829 : J (π z) = 0
        · simp [w513829]
        · have hpos : 0 < ‖J (π z)‖ ^ 2 := pow_pos (norm_pos_iff.2 w513829) 2
          rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul hpos.le]
          apply ENNReal.ofReal_le_ofReal
          rw [show κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z =
              (κ (π z) - θ' z) + -Real.log (‖J (π z)‖ ^ 2) by ring, Real.exp_add, Real.exp_neg,
            Real.exp_log hpos, mul_comm, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]
          exact Real.exp_le_exp.2 (by linarith [w425588 z hz])
    _ = U.v296260 (fun x => ∑' z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z)))) := w383421 _
    _ ≤ U.v296260 (fun x => e * ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        refine w599539 _ fun x hx => ?_
        have hconst : ∀ z : π ⁻¹' {x}, ENNReal.ofReal (Real.exp (κ (π z) - ε * θ (π z))) =
            ENNReal.ofReal (Real.exp (κ x - ε * θ x)) := fun z => by
          have hz : π z = x := z.2
          rw [hz]
        rw [tsum_congr hconst, ENNReal.tsum_set_const, hπ.2 x hx]
        simp
    _ = e * U.v296260 (fun x => ENNReal.ofReal (Real.exp (κ x - ε * θ x))) := by
        unfold w166840.v296260
        simp_rw [ENNReal.tsum_mul_left]
        exact lintegral_const_mul' _ _ (by simp)
    _ < ⊤ := ENNReal.mul_lt_top (by simp) w749115

theorem w834035 : w316606 := by
  intro l c w425870 w024166 n d m e X X' _ _ U V J y κ π hU hy hκ w749115 hUV hπ hm hroots
  have hUs : U.w169128 := hU.1
  have hVs : V.w169128 := hUV.1
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨h, -, w976298, -⟩ := hUV.2.2.1
    rw [w976298]
    exact fun x hx => hx.1
  have w884478 : V.w418478 J := hUV.2.2.2.2.1
  have w632629 : ∀ x ∈ V.Ω, J x ≠ 0 := hUV.2.2.2.2.2.1
  obtain ⟨-, -, w121407, hcov⟩ := l.change (n + 1) X U V J hU hUV
  obtain ⟨w636878, -, w372215, -, -⟩ := hcov X' π e hπ
  obtain ⟨w546025, -, -, -, w444882, -, -, -, -, -⟩ := l.cover (n + 1) X X' U π e hUs hπ
  obtain ⟨hWs, -, -, w414979, -, -, -, -, -, -⟩ := l.cover (n + 1) X X' V π e hVs w636878
  obtain ⟨-, w188311, w534937, -, -, -⟩ := w024166 (n + 1) d X U y hUs hy
  have hWU : (V.pull π).Ω ⊆ (U.pull π).Ω := preimage_mono hVU
  obtain ⟨θ', w681764, K, w425588⟩ := w306902 l (U.pull π) w546025 (y ∘ π)
    (fun x => hy.2.1 (π x)) hm hroots
  have w733842 : (V.pull π).v414791 θ' :=
    w680201 (fun B hB => w707797 hWU w372215 hB) w681764
  have w965219 : (V.pull π).v414791 (κ ∘ π) := by
    obtain ⟨B, B', hB, hB', w934770⟩ := hκ
    refine ⟨B ∘ π, B' ∘ π, w707797 hWU w372215 (w444882 B hB),
      w707797 hWU w372215 (w444882 B' hB'), ?_⟩
    rw [w934770]
    rfl
  have w929143 : (V.pull π).w026923 fun z => Real.log (‖(J ∘ π) z‖ ^ 2) :=
    w063352 (w414979 J w884478) fun z hz => w632629 _ hz
  have w609943 : (V.pull π).v414791 fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z :=
    w001677 l hWs (w001677 l hWs w965219 (w537973 l hWs w929143)) w733842
  have w525378 : ContinuousOn (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) - θ' z) (V.pull π).Ω :=
    ((l.w998366 (n + 1) X' (V.pull π) hWs).2.2.2.2.2.2.2.2 _ (w693908 w609943)).1
  have w179239 := w044856 l hU hUV hπ (w749115 (1 / m) (by positivity)) (θ' := θ')
    (fun z hz => by
      have h : v384309 y (π z) / m ≤ θ' z := (w425588 z hz).1
      calc 1 / (m : ℝ) * v384309 y (π z) = v384309 y (π z) / m := by ring
        _ ≤ θ' z := h) w525378
  have w213021 : V.w021741 κ := w121407 κ (w693908 hκ)
  have w636478 : V.w021741 (v384309 y) := w121407 _ (w693908 w188311)
  filter_upwards [(l.line n).2.2.2.2.2 X V hVs, (l.line n).2.2.2.2.2 X' (V.pull π) hWs,
    ((w425870 n X V hVs).1 κ w213021).1, ((w425870 n X V hVs).1 _ w636478).1,
    c.w437038 n X' (V.pull π) _ hWs w525378 w179239] with L w833823 w676101 w826431 w644369 w944725
  obtain ⟨w965886, w757970, -, -, -, w720437, -, -⟩ := w833823
  obtain ⟨hCs, -, -, w002338, w868348, -, -, -⟩ := w676101
  have hC : (V.pull π).v532100 L = (V.v532100 L).pull π := rfl
  have w205402 : (V.v532100 L).v372544 π e := ⟨fun x hx => w636878.1 x hx.1, fun x hx => w636878.2 x hx.1⟩
  obtain ⟨-, w713593, -, -, -, w232035, -, -, -, -⟩ := l.cover 1 X X' (V.v532100 L) π e w965886 w205402
  obtain ⟨-, -, -, -, w317246⟩ := l.degree X (V.v532100 L) w965886
  obtain ⟨-, w106962, w201533, -, w764252⟩ := l.degree X' ((V.pull π).v532100 L) hCs
  obtain ⟨-, -, -, -, -, -, w248438, -, -⟩ := l.w998366 1 X' ((V.pull π).v532100 L) hCs
  set C := (V.pull π).v532100 L with w517777
  have w131130 : C.w021741 (κ ∘ π) := by rw [hC]; exact w232035 κ (w720437 κ w213021)
  have w703761 : C.w021741 (v384309 y ∘ π) := by rw [hC]; exact w232035 _ (w720437 _ w636478)
  have w609375 : C.v414791 θ' := w680201 w868348 w733842
  have hJC : C.w026923 fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := w868348 _ w929143
  have w018992 : C.v414791 fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z :=
    w549491 l hCs (w001677 l hCs (w680201 w868348 w965219)
      (w537973 l hCs hJC)) (w537973 l hCs (w266343 l hCs w248438 n))
  have w246619 : C.v838020 (κ ∘ π) = e * V.w789529 κ := by
    rw [hC, (w317246 κ (w720437 κ w213021)).2.2.2 X' π e w205402, w826431]
  have w638554 : C.v838020 (v384309 y ∘ π) = e * V.w789529 (v384309 y) := by
    rw [hC, (w317246 _ (w720437 _ w636478)).2.2.2 X' π e w205402, w644369]
  have w950156 : C.v838020 (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) = 0 :=
    w201533 (J ∘ π) (w002338 _ (w414979 J w884478)) fun z hz => w632629 _ hz.1
  have w139507 : C.v838020 C.α = e * V.v957260 := by
    rw [w106962, hC, w713593, w757970]
    push_cast
    ring
  have hJt : C.w021741 fun z => Real.log (‖(J ∘ π) z‖ ^ 2) := w693908 (w537973 l hCs hJC)
  have hαt : C.w021741 ((n : ℝ) • C.α) :=
    w693908 (w537973 l hCs (w266343 l hCs w248438 n))
  have w134998 : C.v838020 (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
      e * V.w789529 κ + e * n * V.v957260 := by
    have h1 := ((w764252 _ (Submodule.sub_mem _ w131130 hJt)).2.2.1 _ hJt).1
    have h2 := ((w764252 _ (Submodule.sub_mem _ w131130 hJt)).2.2.1 _ hαt).1
    have h3 := (w764252 _ (w693908 (w537973 l hCs w248438))).2.1 n
    rw [sub_add_cancel, w246619, w950156] at h1
    have e2 : (fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) =
        κ ∘ π - (fun z => Real.log (‖(J ∘ π) z‖ ^ 2)) + (n : ℝ) • C.α := rfl
    rw [e2, h2, h3, w139507]
    linarith
  have w649543 : C.Le θ' ((1 / (m : ℝ)) • (v384309 y ∘ π)) := ⟨K, fun z hz => by
    have h : θ' z ≤ v384309 y (π z) / m + K := (w425588 z (hWU hz.1)).2
    calc θ' z ≤ v384309 y (π z) / m + K := h
      _ = ((1 / (m : ℝ)) • (v384309 y ∘ π)) z + K := by simp [div_eq_inv_mul]⟩
  have w309981 : C.v838020 θ' ≤ e * V.w789529 (v384309 y) / m := by
    have h1 := ((w764252 _ (w693908 w609375)).2.2.1 _ (Submodule.smul_mem _ (1 / (m : ℝ)) w703761)).2 w649543
    rw [(w764252 _ w703761).2.1, w638554] at h1
    calc C.v838020 θ' ≤ 1 / (m : ℝ) * (e * V.w789529 (v384309 y)) := h1
      _ = e * V.w789529 (v384309 y) / m := by ring
  have w630971 : C.Le 0 θ' := by
    obtain ⟨K₀, hK₀⟩ := w534937
    refine ⟨K₀ / m, fun z hz => ?_⟩
    have h1 : v384309 y (π z) / m ≤ θ' z := (w425588 z (hWU hz.1)).1
    have h2 : 0 ≤ (v384309 y (π z) + K₀) / m := div_nonneg (hK₀ _ (hVU hz.1)) (Nat.cast_nonneg m)
    rw [add_div] at h2
    show (0 : ℝ) ≤ θ' z + K₀ / m
    linarith
  have w685733 : C.v296260 (fun z => ENNReal.ofReal (Real.exp
      ((fun z => κ (π z) - Real.log (‖J (π z)‖ ^ 2) + (n : ℝ) * C.α z) z - 1 * θ' z))) < ⊤ := by
    convert w944725 using 4 with z
    ring_nf
  have hadj := c.adjunction X' C _ θ' 1 hCs w018992 w609375 w630971 zero_le_one w685733
  rw [w134998] at hadj
  have key : (e : ℝ) * (n * V.v957260 + (V.w789529 κ - 2 * V.w789529 (v384309 y) / m)) =
      e * V.w789529 κ + e * n * V.v957260 - 2 * (e * V.w789529 (v384309 y) / m) := by ring
  rw [key]
  linarith

end w439130.w705092.v262492
