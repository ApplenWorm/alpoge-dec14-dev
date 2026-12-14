import P.M39739
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology MeasureTheory UniformSpace
open Filter hiding map
open Matrix hiding vec
open scoped ContDiff ComplexOrder InnerProductSpace
open w341306 w341306.w776185
namespace w675311.w776185
theorem w593725 : w248145 → w334738 fun _ J _ _ _ D => w056596.const J D.ν ∧ w056596.v164908 J D.ϑ := by
  intro o σ J J' _ _ D hD
  refine ⟨fun p U G G' P hc y hy => ?_, fun p U G G' P hc y hy z => ?_⟩
  · have h := fun t ht => (hD (G' t) (o.w803503 _ _ _ _ 0 0 J' U G' hc.top t ht)).2.2 (G t) (P t) (hc.patch t ht)
    obtain ⟨O, w983405, w182991, Φ, μ', mt, -, tr⟩ := o.w700015 σ J J' D hD p U G G' P hc y hy
    obtain ⟨k, O', θ', x, w842102, hi, rk⟩ := o.w284653 σ J J' D hD p U G G' P hc y hy
    filter_upwards [tr, mt.isOpen.mem_nhds w983405, hi.isOpen.mem_nhds w842102] with t a b c
    have w309973 := (o.w844658 _ _ _ O (fun t => D.Z (G' t)) Φ μ' _ mt ⟨t, b⟩).1
    rw [v999155.ν, v999155.ν, (rk t c).1, (rk y w842102).1, o.w348495 _ _ D.𝒢 _ (D.K (G' t)) _ (D.K (G' y)) (Φ ⟨t, b⟩) w309973 (mt.cls _) σ.r
      (D.γ (G' y) (P y)) (D.γ (G' t) (P t)) fun i => ⟨o.w491482 _ _ _ _ _ _ _ _ _ ((h y hy).2.2 i) ((h t (w182991 b)).2.2 i) w309973 (a b i),
        fun x => (((h y hy).2.2 i).1 x).1, fun x => (((h t (w182991 b)).2.2 i).1 x).1⟩]
  · obtain ⟨pj, -, h⟩ := hD (G' y) (o.w803503 _ _ _ _ 0 0 J' U G' hc.top y hy)
    obtain ⟨w130284, e⟩ := o.w276141 σ J J' D hD p U G G' P hc y hy
    have v₀ := (D.K (G' y)).w907786.1
    have v₁ := (D.K (G' y)).w907786.2.1
    have w613781 := fun x => ((o.w400965 _).2.1 _ ((D.Z (G' y)).pos x)).1
    rw [z, norm_zero, zero_pow two_ne_zero] at e
    have e1 := (integral_eq_zero_iff_of_nonneg (fun x => div_nonneg (sq_nonneg _) (w613781 x).le)
      (w130284.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 e.symm
    have e2 := (w130284.ae_eq_iff_eq _ continuous_zero).1 e1
    have w694113 : D.Ω (G' y) (P y) = 0 := funext fun x =>
      norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((div_eq_zero_iff.1 (congrFun e2 x)).resolve_right (w613781 x).ne'))
    have t := (h (G y) (P y) (hc.patch y hy)).1
    rw [w694113] at t
    exact (o.w970999 σ J J' (G y) (G' y) (P y) _ _ (hc.patch y hy) pj).2.1 t

end w675311.w776185
