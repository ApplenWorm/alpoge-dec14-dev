import P.M16617

noncomputable section

namespace w439130.w705092.v746865

open NumberField Height Module Polynomial

namespace w699824

theorem w574149 (f : ℤ[X]) (d : ℕ) (hf : f.natDegree = d) :
    ∃ α : Fin d → ℂ, w905247 f α := by
  have hinj : Function.Injective (algebraMap ℤ ℂ) := (algebraMap ℤ ℂ).injective_int
  set p := f.map (algebraMap ℤ ℂ) with w218842
  have hcard : Multiset.card p.roots = d := by
    rw [IsAlgClosed.card_roots_eq_natDegree, w218842, natDegree_map_eq_of_injective hinj, hf]
  have hp : C p.leadingCoeff * (p.roots.map fun a => X - C a).prod = p :=
    C_leadingCoeff_mul_prod_multiset_X_sub_C IsAlgClosed.card_roots_eq_natDegree
  set l := p.roots.toList with w004168
  have hl : l.length = d := by rw [w004168, Multiset.length_toList, hcard]
  subst hl
  clear_value l
  have hroots : p.roots = (l : Multiset ℂ) := by rw [w004168, Multiset.coe_toList]
  refine ⟨fun i => l[(i : ℕ)], ?_⟩
  unfold w905247
  rw [← leadingCoeff_map_of_injective hinj]
  show p = C p.leadingCoeff * ∏ i : Fin l.length, (X - C l[(i : ℕ)])
  conv_lhs => rw [← hp]
  congr 1
  rw [hroots, Multiset.map_coe, Multiset.prod_coe, ← Fin.prod_univ_getElem]
  exact Fintype.prod_equiv (finCongr (List.length_map _)) _ _ fun i => by simp

end w699824

open w699824 in
theorem w699824 : w164787 := by
  intro discr hsize transform w803124 w650253 d hd ε hε
  obtain ⟨cs, w521865, hcs⟩ := hsize.2 d
  obtain ⟨cc, w667389, hcc⟩ := w803124 d (by omega)
  obtain ⟨w912355, hBD⟩ := w650253 d ε hε
  refine ⟨cc * cs ^ (d - 2) * w912355, ?_⟩
  intro f hf hD x y V hxy hV hV0
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp at hf
    omega
  obtain ⟨α, hα⟩ := w574149 f d hf
  obtain ⟨w115677, g, β, hg, hgl, w003901, hβ, w794384⟩ := transform f d x y V α hf hα hxy hV hV0
  have w713276 : ∀ i, (x : ℂ) - α i * y ≠ 0 := by
    intro i h
    apply hV0
    have : (V : ℂ) = 0 := by
      rw [w115677, Finset.prod_eq_zero (Finset.mem_univ i) h, mul_zero]
    exact_mod_cast this
  obtain ⟨a, b, hab⟩ := hcc α x y w713276
  obtain ⟨-, hdisc⟩ := discr ℤ ℂ f d α w029106 hα
  set P := ∏ i, ∏ j ∈ Finset.Ioi i, ‖α i - α j‖ with w799076
  have hsq : √|(f.discr : ℝ)| = |(f.leadingCoeff : ℝ)| ^ (d - 1) * P := by
    have h1 : |(f.discr : ℝ)| = (|(f.leadingCoeff : ℝ)| ^ (d - 1) * P) ^ 2 := by
      have := congrArg norm hdisc
      simp only [algebraMap_int_eq, eq_intCast, norm_mul, norm_pow, Complex.norm_intCast,
        norm_prod] at this
      rw [this, mul_pow, ← pow_mul, show 2 * d - 2 = (d - 1) * 2 by omega, w799076]
      simp_rw [Finset.prod_pow]
    rw [h1, Real.sqrt_sq (by positivity)]
  obtain ⟨hs1, -, -, -, hM, -⟩ := hcs f w029106 hf
  have hM' := hM α hα
  have w526322 : g.discr ≠ 0 := w003901 ▸ hD
  have hdiam := (hBD g hg w526322 (β a) (hβ a) (β b) (hβ b)).2
  rw [hgl, w003901] at hdiam
  rw [← w794384 a b, Complex.norm_intCast, Complex.norm_intCast] at hab
  have hVn : |(V : ℝ)| = |(f.leadingCoeff : ℝ)| * ∏ i, ‖(x : ℂ) - α i * y‖ := by
    have := congrArg norm w115677
    rwa [norm_mul, norm_prod, Complex.norm_intCast, Complex.norm_intCast] at this
  set s := √|(f.discr : ℝ)| with w039754
  have hs0 : 0 < s := Real.sqrt_pos.2 (abs_pos.2 (by exact_mod_cast hD))
  have w159613 : min |(f.discr : ℝ)| (w570589 f.discr * s) = s * min (w570589 f.discr) s := by
    rw [← Real.mul_self_sqrt (abs_nonneg (f.discr : ℝ)), ← w039754, mul_comm s (min _ _),
      min_mul_of_nonneg _ _ hs0.le, min_comm, mul_comm (w570589 _) s]
  rw [w159613] at hdiam
  set A := |(f.leadingCoeff : ℝ)|
  set H := max |(x : ℝ)| |(y : ℝ)|
  set w271790 := ∏ i, max 1 ‖α i‖
  set Lp := ∏ i, ‖(x : ℂ) - α i * y‖
  set w809348 := ‖β a - β b‖
  have hA : 0 ≤ A := abs_nonneg _
  have hMp : 0 ≤ w271790 := Finset.prod_nonneg fun i _ => le_trans zero_le_one (le_max_left _ _)
  have w110546 : d - 1 = (d - 2) + 1 := by omega
  have key : s * H ^ (d - 2) ≤ s * (cc * cs ^ (d - 2) * w912355 * w570589 V * min (w570589 f.discr) s *
      w705092.size f ^ (d - 2) * w570589 (V * f.discr) ^ ε) := by
    calc s * H ^ (d - 2) = A ^ (d - 1) * (H ^ (d - 2) * P) := by rw [hsq]; ring
      _ ≤ A ^ (d - 1) * (cc * w271790 ^ (d - 2) * Lp * w809348) := by gcongr
      _ = cc * (A * w271790) ^ (d - 2) * ((A * Lp) * w809348) := by rw [w110546]; ring
      _ ≤ cc * (cs * w705092.size f) ^ (d - 2) * (|(V : ℝ)| * w809348) := by
          rw [← hVn]; gcongr
      _ ≤ cc * (cs * w705092.size f) ^ (d - 2) *
          (w912355 * w570589 V * (s * min (w570589 f.discr) s) * w570589 (V * f.discr) ^ ε) := by
          gcongr
      _ = _ := by ring
  exact le_of_mul_le_mul_left key hs0

end w439130.w705092.v746865
