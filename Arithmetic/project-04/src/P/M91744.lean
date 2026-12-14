import P.M66415

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.Core
open w772194 (v506607 w142498)

section Weights
variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma w266343 (hM : w110100) {U : w166840 X n} (hU : U.w169128) {B : X → ℝ}
    (hB : U.w026923 B) (k : ℕ) : U.w026923 ((k : ℝ) • B) := by
  obtain ⟨-, -, -, -, -, hz, -, w081924, -⟩ := hM n X U hU
  induction k with
  | zero => simpa using hz
  | succ k ih => rw [Nat.cast_succ, add_smul, one_smul]; exact w081924 _ _ ih hB

private lemma w549491 (hM : w110100) {U : w166840 X n} (hU : U.w169128) {φ ψ : X → ℝ}
    (hφ : U.v414791 φ) (hψ : U.v414791 ψ) : U.v414791 (φ + ψ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨C, C', hC, hC', rfl⟩ := hψ
  obtain ⟨-, -, -, -, -, -, -, w081924, -⟩ := hM n X U hU
  exact ⟨B + C, B' + C', w081924 _ _ hB hC, w081924 _ _ hB' hC', by abel⟩

private lemma w213267 (hM : w110100) {U : w166840 X n} (hU : U.w169128) {φ : X → ℝ}
    (hφ : U.v414791 φ) (k : ℕ) : U.v414791 ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact ⟨(k : ℝ) • B, (k : ℝ) • B', w266343 hM hU hB k, w266343 hM hU hB' k,
    smul_sub _ _ _⟩

private lemma w654215 (hM : w110100) {U : w166840 X n} (hU : U.w169128) {φ : X → ℝ}
    (hφ : U.v414791 φ) (k : ℤ) : U.v414791 ((k : ℝ) • φ) := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  obtain ⟨j, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · exact ⟨(j : ℝ) • B, (j : ℝ) • B', w266343 hM hU hB j, w266343 hM hU hB' j,
      by push_cast; rw [smul_sub]⟩
  · exact ⟨(j : ℝ) • B', (j : ℝ) • B, w266343 hM hU hB' j, w266343 hM hU hB j,
      by push_cast; rw [neg_smul, smul_sub, neg_sub]⟩

private lemma w693908 {U : w166840 X n} {φ : X → ℝ} (hφ : U.v414791 φ) : U.w021741 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := hφ
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma w233211 (hM : w110100) {U : w166840 X n} (hU : U.w169128) {ψ κ : X → ℝ}
    (hψ : U.v414791 ψ) (hκ : U.v414791 κ) (v : ℤ × ℤ × ℤ) : U.v414791 (U.w392675 ψ κ v) := by
  obtain ⟨-, -, -, -, -, hz, hα, -, -⟩ := hM n X U hU
  have hα' : U.v414791 U.α := ⟨U.α, 0, hα, hz, (sub_zero _).symm⟩
  exact w549491 hM hU (w549491 hM hU (w654215 hM hU hα' _)
    (w654215 hM hU hψ _)) (w654215 hM hU hκ _)

end Weights

private lemma w543300 {X : Type} {n : ℕ} (U : w166840 X n) (ψ κ : X → ℝ) (v : ℤ × ℤ × ℤ) (k : ℕ) :
    U.w392675 ψ κ ((k : ℤ) * v.1, (k : ℤ) * v.2.1, (k : ℤ) * v.2.2) = (k : ℝ) • U.w392675 ψ κ v := by
  simp only [w166840.w392675, Int.cast_mul, Int.cast_natCast, mul_smul, smul_add]

private lemma w923182 (f : ℕ → ℤ) (c : ℝ) (n k : ℕ) :
    (fwdDiff 1)^[n] (fun i => (f i : ℝ) / c) k = (((fwdDiff 1)^[n] f k : ℤ) : ℝ) / c := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift, Int.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [zsmul_eq_mul, smul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]
  ring

private lemma w788215 {X : Type} {A B : Set (X → ℂ)} (hAB : A ⊆ B)
    [Module.Finite ℂ (Submodule.span ℂ B)] : dim A ≤ dim B :=
  Submodule.finrank_mono (Submodule.span_mono hAB)

theorem w773515 : w939165 := by
  intro l w361913 w436464 w539082 deep w144795 n m M X _ A U V ψ κ θ v hD w473158 η hη
  obtain ⟨⟨J, hUV⟩, h, hh, w767044⟩ := w473158
  have w656426 : U.w712291 := hD.w023062
  have hUs : U.w169128 := w656426.1
  obtain ⟨-, -, -, -, -, w510741, w072843, -, w868341⟩ := l.w998366 (n + 1) X U hUs
  obtain ⟨c, w275217, w615540⟩ := hD.free
  have w811571 : U.w026923 ((c : ℝ) • U.α) := w266343 l.w998366 hUs w072843 c
  have hκ : U.v414791 κ := ⟨κ + (c : ℝ) • U.α, (c : ℝ) • U.α, w275217, w811571, (add_sub_cancel_right _ _).symm⟩
  have w557488 : U.v414791 ((m : ℝ) • ψ) :=
    ⟨(m : ℝ) • ψ + (c : ℝ) • U.α, (c : ℝ) • U.α, w615540, w811571, (add_sub_cancel_right _ _).symm⟩
  have hψ : U.w021741 ψ := by
    have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hD.pos.ne'
    have := Submodule.smul_mem _ (m : ℝ)⁻¹ (w693908 w557488)
    rwa [smul_smul, inv_mul_cancel₀ hm0, one_smul] at this
  have w895817 : U.v414791 (U.w392675 ((m : ℝ) • ψ) κ v) := w233211 l.w998366 hUs w557488 hκ v
  obtain ⟨w569618, w762130, w121407, w557177⟩ := l.change (n + 1) X U V J w656426 hUV
  have hVs : V.w169128 := w569618.1
  obtain ⟨-, -, -, -, -, -, w841965, -, w737584⟩ := l.w998366 (n + 1) X V hVs
  obtain ⟨T, I, -, w337249, w778637, -⟩ := w436464.common (n + 1) X U V V J J w656426 hUV hUV
  obtain ⟨-, -, w405384, w008332⟩ := l.change (n + 1) X V T I w569618 w778637
  have w845670 : ∀ i : Fin (M + 1), ∀ᶠ j in atTop, ((n + 1).factorial *
      dim ((U.pull (A.proj j)).v832321 ((κ + ((i : ℕ) : ℝ) • U.w392675 ((m : ℝ) • ψ) κ v) ∘ A.proj j)) : ℝ) ≤
      (A.N j).index * (U.w907786 (κ + ((i : ℕ) : ℝ) • U.w392675 ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η) := fun i =>
    deep n X A U ψ _ w656426 hD.bound hD.w998487 hψ
      (w549491 l.w998366 hUs hκ (w213267 l.w998366 hUs w895817 i)) η hη
  have w297803 := w144795 n X A U V J κ θ w656426 hκ hD.boundary.1 hD.w825250 hD.finite hUV η hη
  obtain ⟨j, hdj, w536200⟩ := ((Filter.eventually_all.2 w845670).and w297803).exists
  obtain ⟨w022898, w714477, -⟩ := w539082 X A j
  set π := A.proj j with hπ
  set e := (A.N j).index with he
  have hcov : U.v372544 π e := w714477 (n + 1) U
  obtain ⟨w820068, -, -, -, w833950⟩ := w557177 _ π e hcov
  obtain ⟨w614362, -, -, -, w249589⟩ := w008332 _ π e w820068
  obtain ⟨hWs, w000035, -⟩ := l.cover (n + 1) X _ V π e hVs w820068
  have w681963 : (0 : ℝ) < e := by exact_mod_cast w022898
  refine ⟨fun k => (((dim ((V.pull π).v179057 ((k : ℝ) • (V.pull π).α)) : ℤ) : ℝ) / e), ?_, ?_, ?_⟩
  · obtain ⟨w713276, -, -, -, -, w750111⟩ := l.line n
    obtain ⟨-, -, -, -, -, w937041, -, -, -⟩ := l.w998366 (n + 1) _ (V.pull π) hWs
    have w932139 := w361913.w474804 n _ (V.pull π) 0 hWs w937041
    obtain ⟨L, w831488, hL2, w643367⟩ := (w932139.and ((w750111 _ (V.pull π) hWs).and w536200)).exists
    obtain ⟨hCs, w713593, -⟩ := hL2
    obtain ⟨-, -, -, -, -, w543904, -, -, -⟩ := l.w998366 1 _ ((V.pull π).v532100 L) hCs
    have w819175 : ((V.pull π).v532100 L).v838020 0 = 0 := by
      have := ((l.degree _ _ hCs).2.2.2.2 0 (Submodule.zero_mem _)).2.1 0
      simpa using this
    intro k hk
    have w668683 := w831488 k hk
    simp only [zero_add] at w668683
    have w181890 := w361913.w263489 _ ((V.pull π).v532100 L) 0 k hCs w543904 hk
    simp only [zero_add] at w181890
    rw [w923182 (fun i => (dim ((V.pull π).v179057 ((i : ℝ) • (V.pull π).α)) : ℤ)), w668683,
      Int.cast_natCast, w181890, w819175, w713593, w000035, le_div_iff₀ w681963]
    have w013463 := w643367
    push_cast at w013463 ⊢
    nlinarith
  · intro k hk
    have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
    set t : ℝ := -(2 * n + 4) / k with ht
    have w998389 : V.w026923 U.α := w762130 _ w072843
    have hφ : V.w021741 (V.α + t • U.α) :=
      Submodule.add_mem _ (Submodule.subset_span w841965) (Submodule.smul_mem _ t (Submodule.subset_span w998389))
    have w114966 := (w436464.w966067 n X V w569618).2.2 U.α w998389 t
    have hhom := (w436464.w118515 n X V _ w569618 hφ).2.1 k w532320
    have w879032 := (w436464.w562060 n X V T I _ w569618 w778637 (Submodule.smul_mem _ (k : ℝ) hφ)).1
    have w369418 : T.α = U.α := by
      funext x
      simp only [w166840.α, w337249]
    have w593438 : V.w021741 ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span w841965)
    have w493937 := w436464.lowerBound n e X _ T π ((k : ℝ) • V.α) (w778637.1) w614362 (w405384 _ w593438)
    have hcont : ContinuousOn (((k : ℝ) • V.α) ∘ π) (π ⁻¹' V.Ω) :=
      ((w737584 _ w593438).1.comp w820068.1.continuousOn fun _ hx => hx)
    rw [(w249589 _ hcont).2.2.1] at w493937
    have hsplit : (k : ℝ) • V.α - (2 * n + 4 : ℝ) • T.α = (k : ℝ) • (V.α + t • U.α) := by
      rw [w369418, smul_add, smul_smul, ht, mul_div_cancel₀ _ w532320.ne', neg_smul, sub_eq_add_neg]
    rw [hsplit, w879032, hhom] at w493937
    have key : (k : ℝ) ^ (n + 1) * (V.v957260 + t * ((n + 1) * V.w789529 U.α)) =
        (k : ℝ) ^ (n + 1) * V.v957260 - (2 * n + 4) * k ^ n * ((n + 1) * V.w789529 U.α) := by
      rw [ht, pow_succ]
      field_simp
      ring
    have w462571 : (0 : ℝ) ≤ (k : ℝ) ^ (n + 1) := by positivity
    beta_reduce
    rw [Int.cast_natCast, ← mul_div_assoc, le_div_iff₀ w681963, ← key]
    have := mul_le_mul_of_nonneg_left w114966 w462571
    have hdim : (((V.pull π).v179057 (((k : ℝ) • V.α) ∘ π))) = (V.pull π).v179057 ((k : ℝ) • (V.pull π).α) := rfl
    rw [hdim] at w493937
    nlinarith
  · intro k w433931
    beta_reduce
    have hb := hdj ⟨k, by omega⟩
    simp only at hb
    have w704958 : U.w021741 (U.w392675 ((m : ℝ) • ψ) κ v) := w693908 w895817
    have w593438 : V.w021741 ((k : ℝ) • V.α) := Submodule.smul_mem _ _ (Submodule.subset_span w841965)
    have hβ : V.w021741 (U.w392675 ((m : ℝ) • ψ) κ v - V.α) :=
      Submodule.sub_mem _ (w121407 _ w704958) (Submodule.subset_span w841965)
    have hmul := (w436464.w421679 (n + 1) X _ V π e ((k : ℝ) • V.α) (U.w392675 ((m : ℝ) • ψ) κ v - V.α) h k w569618
      w820068 w593438 hβ hh w767044).2
    rw [← smul_add, add_sub_cancel] at hmul
    have hcont : ContinuousOn (((k : ℝ) • U.w392675 ((m : ℝ) • ψ) κ v) ∘ π) (π ⁻¹' U.Ω) :=
      ((w868341 _ (Submodule.smul_mem _ _ w704958)).1.comp hcov.1.continuousOn fun _ hx => hx)
    rw [(w833950 _ hcont).2.2.1] at hmul
    have hsub := hD.w045661 ((k : ℤ) * v.1, (k : ℤ) * v.2.1, (k : ℤ) * v.2.2) j
    rw [w543300] at hsub
    obtain ⟨w916572, -, -, -, -, w525151, -⟩ := l.cover (n + 1) X _ U π e hUs hcov
    have w564446 : U.w021741 (κ + (k : ℝ) • U.w392675 ((m : ℝ) • ψ) κ v) :=
      Submodule.add_mem _ (w693908 hκ) (Submodule.smul_mem _ _ w704958)
    have := ((l.w329465 (n + 1) _ (U.pull π) w916572).2 _ (w525151 _ w564446)).2.1
    have hle : dim ((V.pull π).v179057 ((k : ℝ) • (V.pull π).α)) ≤
        dim ((U.pull π).v832321 ((κ + (k : ℝ) • U.w392675 ((m : ℝ) • ψ) κ v) ∘ π)) :=
      hmul.trans (w788215 hsub)
    have hle' : ((n + 1).factorial * dim ((V.pull π).v179057 ((k : ℝ) • (V.pull π).α)) : ℝ) ≤
        e * (U.w907786 (κ + (k : ℝ) • U.w392675 ((m : ℝ) • ψ) κ v - (1 / 2 : ℝ) • ψ) + η) :=
      le_trans (by gcongr) hb
    rw [Int.cast_natCast, ← mul_div_assoc, div_le_iff₀ w681963]
    linarith

end w439130.w705092.Core
