import P.M17190

noncomputable section

open Filter Topology

namespace w439130.w705092.v262492
open w772194 (v506607)

private lemma w693908 {X : Type} [TopologicalSpace X] {n : ℕ} {U : w166840 X n} {φ : X → ℝ}
    (h : U.v414791 φ) : U.w021741 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma w372853 (n μ : ℕ) (hμ : 0 < μ) :
    1 ≤ ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ∧
      ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ≤ (1 + n / μ) ^ (n + 1) := by
  have hd : ((n + 1).factorial : ℝ) * ((μ + n).choose (n + 1) : ℝ) = ((μ + n).descFactorial (n + 1) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
  have w800715 : (μ : ℝ) ^ (n + 1) ≤ ((μ + n).descFactorial (n + 1) : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial (μ + n) (n + 1)
    rw [show μ + n + 1 - (n + 1) = μ by omega] at h
    exact_mod_cast h
  have w539582 : ((μ + n).descFactorial (n + 1) : ℝ) ≤ ((μ : ℝ) + n) ^ (n + 1) := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hpos : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
  rw [← mul_div_assoc, hd]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos, ← mul_pow]
    convert w539582 using 2
    field_simp

private lemma w176637 (n : ℕ) :
    Tendsto (fun μ : ℕ => ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1))) atTop
      (𝓝 1) := by
  have w974735 : Tendsto (fun μ : ℕ => (1 + (n : ℝ) / μ) ^ (n + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_add 1).pow (n + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds w974735 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (w372853 n μ hμ).1
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (w372853 n μ hμ).2

private lemma w107143 (w260358 : w599836) (w651147 : w840507) {X : Type} [TopologicalSpace X]
    {n d : ℕ} (U : w166840 X (n + 1)) (y : X → v506607 (d + 2)) (L : X → ℝ) (hU : U.w712291) (hy : U.w919787 y)
    (hL : U.v414791 L) :
    Tendsto (fun t : ℝ => U.w907786 (L - (1 / 2 - t) • v034202 y)) (𝓝 0) (𝓝 (U.w907786 (L - (1 / 2 : ℝ) • v034202 y))) := by
  have hψ : U.w021741 (v034202 y) := Submodule.subset_span (w651147 (n + 1) d X U y hU.1 hy).1
  have w788170 : U.w021741 L := w693908 hL
  have hB : ∀ k, U.w021741 ((![L, v034202 y] : Fin 2 → X → ℝ) k) := by
    intro k
    fin_cases k
    exacts [w788170, hψ]
  have hlip := (w260358 n X (Fin 2) U ![L, v034202 y] hU hB).1
  have w639332 : Continuous fun t : ℝ => (![1, t - 1 / 2] : Fin 2 → ℝ) := by
    refine continuous_pi fun k => ?_
    fin_cases k <;> simp <;> fun_prop
  have key : (fun t : ℝ => U.w907786 (L - (1 / 2 - t) • v034202 y)) =
      (fun x : Fin 2 → ℝ => U.w907786 (∑ k, x k • (![L, v034202 y] : Fin 2 → X → ℝ) k)) ∘ fun t => ![1, t - 1 / 2] := by
    funext t
    simp only [Function.comp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
    congr 1
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h := (hlip.continuous.comp w639332).tendsto 0
  rw [← key] at h
  simpa using h

private lemma w166840.Indep.pull {X X' ι : Type} [TopologicalSpace X] [TopologicalSpace X'] {n e : ℕ}
    {U : w166840 X n} {π : X' → X} (hπ : U.v372544 π e) (he : 0 < e) {f : ι → X → ℂ} {h : X → ℂ}
    (hf : U.Indep f h) : (U.pull π).Indep (fun i z => f i (π z)) (fun z => h (π z)) := by
  intro Q hQ
  obtain ⟨x, hx, hhx, hQx⟩ := hf Q hQ
  have w713276 : (π ⁻¹' {x}).Nonempty := by
    by_contra hcon
    have hcard := hπ.2 x hx
    rw [Set.not_nonempty_iff_eq_empty.1 hcon, Set.encard_empty] at hcard
    exact he.ne' (by exact_mod_cast hcard.symm)
  obtain ⟨z, hz⟩ := w713276
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
  refine ⟨z, ?_, ?_, ?_⟩
  · show π z ∈ U.Ω
    rw [hz]
    exact hx
  · show h (π z) ≠ 0
    rw [hz]
    exact hhx
  · simpa only [hz] using hQx

private lemma w152567.pull (hcover : w875126) {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {n d e m : ℕ} {U : w166840 X n} {π : X' → X} (hU : U.w169128) (hπ : U.v372544 π e) {y : X → v506607 d}
    (hy : w152567 U y m) : w152567 (U.pull π) (y ∘ π) m := by
  intro i j hij
  obtain ⟨r, hr, hrx⟩ := hy i j hij
  exact ⟨r ∘ π, (hcover n X X' U π e hU hπ).2.2.2.1 r hr, fun z hz => hrx (π z) hz⟩

theorem w306390 : w895605 := by
  intro w727006 w719260 _ w872865 w346223 w114024 w337406 w184032 n d m₀ X ι _ _ U y b L w329077 hopen w651147 hind hint η hη
  obtain ⟨E, hE⟩ := w719260 d
  have w450361 : ∀ᶠ μ : ℕ in atTop, 0 < μ ∧ ∀ i, ((n + 1).factorial : ℝ) *
      (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) * U.w907786 (L i - (1 / 2 : ℝ) • v034202 y) <
        U.w907786 (L i - (1 / 2 : ℝ) • v034202 y) + η / 3 := by
    refine (eventually_gt_atTop 0).and (eventually_all.2 fun i => ?_)
    have h := (w176637 n).mul_const (U.w907786 (L i - (1 / 2 : ℝ) • v034202 y))
    rw [one_mul] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨μ, hμ, w853659⟩ := w450361.exists
  set K : ℝ := ((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)
  have hK1 : 1 ≤ ((n + 1).factorial : ℝ) * K := (w372853 n μ hμ).1
  have hK0 : K ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hK1
    linarith
  obtain ⟨δ, hδ, w750954⟩ : ∃ δ > (0 : ℝ), ((n + 1).factorial : ℝ) * K * δ = η / 3 :=
    ⟨η / (3 * (((n + 1).factorial : ℝ) * K)), div_pos hη (by linarith), by field_simp⟩
  have w915726 : ∀ᶠ m : ℕ in atTop, m₀ < m ∧ ∀ i, U.w907786 (L i - (1 / 2 - ((μ : ℝ) + 1) / m) • v034202 y) <
      U.w907786 (L i - (1 / 2 : ℝ) • v034202 y) + δ := by
    refine (eventually_gt_atTop m₀).and (eventually_all.2 fun i => ?_)
    have h := (w107143 w346223 w114024 U y (L i) w329077 w651147 (hint i)).comp
      (tendsto_const_div_atTop_nhds_zero_nat ((μ : ℝ) + 1))
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨m, hm₀, w455733⟩ := w915726.exists
  have hm : 0 < m := by omega
  obtain ⟨X₁, inst₁, π₁, e₁, he₁, w345841, w991664, w593632, w292288, w062846⟩ := w337406 (n + 1) d m X U y w329077 hopen w651147 hm
  obtain ⟨hψ, -, -, -, -, w275348⟩ := w114024 (n + 1) d X U y w329077.1 w651147
  obtain ⟨w786556, w253890⟩ := w275348 X₁ π₁ e₁ w345841 w991664
  obtain ⟨-, -, -, -, w226813, -, -, -, -, hcomp⟩ := w727006.cover (n + 1) X X₁ U π₁ e₁ w329077.1 w345841
  have w596523 : (U.pull π₁).Indep (fun k x => (y ∘ π₁) x (b k)) 1 := w166840.Indep.pull w345841 he₁ hind
  have w322812 : ∀ i, (U.pull π₁).v414791 (L i ∘ π₁) := by
    intro i
    obtain ⟨B, B', hB, hB', h⟩ := hint i
    exact ⟨B ∘ π₁, B' ∘ π₁, w226813 B hB, w226813 B' hB', by rw [h]; rfl⟩
  set η' : ℝ := η / (3 * (n + 1).factorial) with w539508
  have w018422 : 0 < η' := by positivity
  obtain ⟨j, hj⟩ := (eventually_all.2 fun i => w184032 n d μ m E X₁ (U.pull π₁) (y ∘ π₁) b (L i ∘ π₁) hE w593632
    w786556 w596523 (w322812 i) hμ hm w062846 η' w018422).exists
  obtain ⟨-, -, -, -, w858714, -⟩ := w114024 (n + 1) d X₁ (U.pull π₁) (y ∘ π₁) w593632.1 w786556
  have w659929 := (w858714 (E j)).2
  refine ⟨(E j).Over (y ∘ π₁), inferInstance, π₁ ∘ (E j).proj (y ∘ π₁), (E j).deg * e₁, m,
    Nat.mul_pos (E j).deg_pos he₁, hm₀, hcomp _ _ _ w659929, w253890 (E j) w292288,
    w152567.pull w727006.cover w593632.1 w659929 w062846, fun i => ?_⟩
  set c : ℝ := 1 / 2 - ((μ : ℝ) + 1) / m
  have w123776 : U.w021741 (L i - c • v034202 y) :=
    Submodule.sub_mem _ (w693908 (hint i)) (Submodule.smul_mem _ c (Submodule.subset_span hψ))
  have hcover : (U.pull π₁).w907786 (L i ∘ π₁ - c • v034202 (y ∘ π₁)) ≤ e₁ * U.w907786 (L i - c • v034202 y) :=
    w872865 n X X₁ U π₁ e₁ (L i - c • v034202 y) w329077 w345841 w123776
  have h1 : (dim ((U.pull (π₁ ∘ (E j).proj (y ∘ π₁))).v832321 (L i ∘ (π₁ ∘ (E j).proj (y ∘ π₁)))) : ℝ) ≤
      (E j).deg * (K * (U.pull π₁).w907786 (L i ∘ π₁ - c • v034202 (y ∘ π₁)) + η') := hj i
  have hF : (0 : ℝ) < (n + 1).factorial := by positivity
  have hD : (0 : ℝ) ≤ (E j).deg := by positivity
  have he : (1 : ℝ) ≤ e₁ := by exact_mod_cast he₁
  have w254044 : ((n + 1).factorial : ℝ) * η' = η / 3 := by
    rw [w539508]
    field_simp
  have hW : ((n + 1).factorial : ℝ) * K * (U.pull π₁).w907786 (L i ∘ π₁ - c • v034202 (y ∘ π₁)) ≤
      e₁ * (U.w907786 (L i - (1 / 2 : ℝ) • v034202 y) + 2 * η / 3) :=
    calc ((n + 1).factorial : ℝ) * K * (U.pull π₁).w907786 (L i ∘ π₁ - c • v034202 (y ∘ π₁))
        ≤ ((n + 1).factorial : ℝ) * K * (e₁ * U.w907786 (L i - c • v034202 y)) :=
          mul_le_mul_of_nonneg_left hcover (by linarith)
      _ = e₁ * (((n + 1).factorial : ℝ) * K * U.w907786 (L i - c • v034202 y)) := by ring
      _ ≤ e₁ * (((n + 1).factorial : ℝ) * K * (U.w907786 (L i - (1 / 2 : ℝ) • v034202 y) + δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (w455733 i).le (by linarith)) (by linarith)
      _ = e₁ * (((n + 1).factorial : ℝ) * K * U.w907786 (L i - (1 / 2 : ℝ) • v034202 y) + η / 3) := by
          rw [mul_add, w750954]
      _ ≤ e₁ * (U.w907786 (L i - (1 / 2 : ℝ) • v034202 y) + 2 * η / 3) :=
          mul_le_mul_of_nonneg_left (by linarith [w853659 i]) (by linarith)
  calc ((n + 1).factorial : ℝ) * (dim ((U.pull (π₁ ∘ (E j).proj (y ∘ π₁))).v832321 (L i ∘ (π₁ ∘ (E j).proj (y ∘ π₁)))) : ℝ)
      ≤ ((n + 1).factorial : ℝ) * ((E j).deg * (K * (U.pull π₁).w907786 (L i ∘ π₁ - c • v034202 (y ∘ π₁)) + η')) :=
        mul_le_mul_of_nonneg_left h1 hF.le
    _ = (E j).deg * (((n + 1).factorial : ℝ) * K * (U.pull π₁).w907786 (L i ∘ π₁ - c • v034202 (y ∘ π₁)) +
        ((n + 1).factorial : ℝ) * η') := by ring
    _ ≤ (E j).deg * (e₁ * (U.w907786 (L i - (1 / 2 : ℝ) • v034202 y) + 2 * η / 3) + e₁ * (η / 3)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hW ?_) hD
        rw [w254044]
        exact le_mul_of_one_le_left (by linarith) he
    _ = (((E j).deg * e₁ : ℕ) : ℝ) * (U.w907786 (L i - (1 / 2 : ℝ) • v034202 y) + η) := by
        push_cast
        ring

end w439130.w705092.v262492
