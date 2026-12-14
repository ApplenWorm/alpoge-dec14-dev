import P.M75688
import P.M76620

namespace w595962

open Matrix Submodule w823596.w686899 w823596.w454763

section
variable {F ι : Type} [Field F] [Fintype ι] {R : Set (ι → F)}

theorem w637148 {w : ι → F} : w ∈ span F R ↔ ∀ d, (∀ r ∈ R, d ⬝ᵥ r = 0) → d ⬝ᵥ w = 0 := by
  classical
  refine ⟨fun h d k => span_le (p := LinearMap.ker (dotProductBilin F F d)) |>.2 k h, fun h => by_contra fun o => ?_⟩
  obtain ⟨φ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem o inferInstance
  have e (v) : (fun i => φ (Pi.single i 1)) ⬝ᵥ v = φ v := by
    conv_rhs => rw [pi_eq_sum_univ' v]
    simp [dotProduct, mul_comm]
  exact h₁ (e w ▸ h _ fun r hr => (e r).trans (h₂.le (mem_map_of_mem (subset_span hr))))

theorem w443812 [DecidableEq ι] {W : Submodule F (ι → F)} : (∀ v, (∀ r ∈ R, v ⬝ᵥ r = 0) → v ∈ W) ↔
    ∃ P : Matrix ι ι F, ∀ i, P i ∈ span F R ∧ (fun j => (if j = i then 1 else 0) - P j i) ∈ W := by
  refine ⟨fun h => ?_, fun ⟨P, h⟩ v k => ?_⟩
  · let U : Submodule F (ι → F) := ⨅ r ∈ R, LinearMap.ker (dotProductBilin F F r)
    have mem (v) : v ∈ U ↔ ∀ r ∈ R, v ⬝ᵥ r = 0 := by simp [U, dotProduct_comm v]
    obtain ⟨π, hπ⟩ := U.subtype.exists_leftInverse_of_injective U.ker_subtype
    refine ⟨1 - LinearMap.toMatrix' (U.subtype ∘ₗ π), fun i => ⟨w637148.2 fun d k => ?_, ?_⟩⟩
    · have := congrArg (·.1 i) (LinearMap.congr_fun hπ ⟨d, (mem d).2 k⟩)
      rw [dotProduct_comm]
      change ((1 - LinearMap.toMatrix' (U.subtype ∘ₗ π)) *ᵥ d) i = 0
      rw [sub_mulVec, one_mulVec, LinearMap.toMatrix'_mulVec]
      exact sub_eq_zero.2 this.symm
    · convert h _ ((mem _).1 (π (Pi.single i 1)).2) using 2 with j
      simp [Matrix.one_apply]
  · convert W.sum_mem fun i (_ : i ∈ Finset.univ) => W.smul_mem (v i) (h i).2 using 1
    funext j
    have := w637148.1 (h j).1 v k
    simp only [dotProduct] at this
    simp [mul_sub, this]

end

open w807688

theorem w946450 {t : ℕ} (v : Fin t → w340002) : w151806 t (List.ofFn v) = v := funext fun i => by simp [w151806]

theorem w620265 {t : ℕ} (f : ℕ → w340002) : w151806 t ((List.range t).map f) = fun i : Fin t => f i :=
  funext fun i => by simp [w151806]

theorem w368500 (t : ℕ) (a b : List w340002) :
    w151806 t a ⬝ᵥ w151806 t b = ((List.range t).map fun i => a.getD i 0 * b.getD i 0).sum :=
  Fin.sum_univ_eq_sum_range (fun i => a.getD i 0 * b.getD i 0) t

theorem w295216 {t : ℕ} {p : (Fin t → w340002) → Prop} : (∀ v, p v) ↔ ∀ v, p (w151806 t v) :=
  ⟨fun h _ => h _, fun h v => w946450 v ▸ h _⟩

theorem w536102 {t : ℕ} {w : List w340002} {R : List (List w340002)} :
    w151806 t w ∈ span w340002 (w151806 t '' {r | r ∈ R}) ↔ ∃ c : List (w340002 × List w340002), (∀ x ∈ c, x.2 ∈ R) ∧
      ∀ i ∈ List.range t, w.getD i 0 = (c.map fun x => x.1 * x.2.getD i 0).sum := by
  refine ⟨fun h => ?_, fun ⟨c, h, e⟩ => ?_⟩
  · obtain ⟨n, a, r, e⟩ := mem_span_set'.1 h
    choose s hs w410163 using fun j => (r j).2
    refine ⟨List.ofFn fun j => (a j, s j), List.forall_mem_ofFn_iff.2 hs, fun i hi => ?_⟩
    simpa [← w410163, w151806, List.sum_ofFn] using (congrFun e ⟨i, List.mem_range.1 hi⟩).symm
  · convert list_sum_mem (l := c.map fun x => x.1 • w151806 t x.2) (List.forall_mem_map.2 fun x hx =>
      (span w340002 (w151806 t '' {r | r ∈ R})).smul_mem _ (subset_span ⟨_, h x hx, rfl⟩)) using 1
    funext i
    simpa [w151806, Pi.list_sum_apply, Function.comp_def] using e i (List.mem_range.2 i.2)

theorem w683461 {t : ℕ} {R S : List (List w340002)} :
    (∀ v, (∀ r ∈ R, v ⬝ᵥ w151806 t r = 0) ↔ v ∈ span w340002 (w151806 t '' {r | r ∈ S})) ↔ ∃ P : List (List w340002),
      (∀ i ∈ List.range t, w151806 t (P.getD i []) ∈ span w340002 (w151806 t '' {r | r ∈ R}) ∧
        w151806 t ((List.range t).map fun j => (if j = i then 1 else 0) - (P.getD j []).getD i 0) ∈
          span w340002 (w151806 t '' {r | r ∈ S})) ∧ ∀ r ∈ R, ∀ s ∈ S, w151806 t r ⬝ᵥ w151806 t s = 0 := by
  have k := w443812 (R := w151806 t '' {r | r ∈ R}) (W := span w340002 (w151806 t '' {r | r ∈ S}))
  simp only [w620265, List.mem_range]
  refine ⟨fun h => ?_, fun ⟨P, h, h'⟩ v => ⟨fun o => k.2 ⟨fun i => w151806 t (P.getD i []), fun i =>
    ⟨(h i i.2).1, ?_⟩⟩ v (Set.forall_mem_image.2 o), fun o r hr => (dotProduct_comm _ _).trans
      (w637148.1 o _ (Set.forall_mem_image.2 (h' r hr)))⟩⟩
  · obtain ⟨P, hP⟩ := k.1 fun v o => (h v).1 fun r hr => o _ ⟨r, hr, rfl⟩
    refine ⟨List.ofFn fun i => List.ofFn (P i), fun i hi => ⟨?_, ?_⟩, fun r hr s hs =>
      (dotProduct_comm _ _).trans ((h _).2 (subset_span ⟨s, hs, rfl⟩) r hr)⟩
    · simpa [hi, w946450] using (hP ⟨i, hi⟩).1
    · simpa [hi, Fin.ext_iff] using (hP ⟨i, hi⟩).2
  · simp only [Fin.ext_iff]
    exact (h i i.2).2

variable [Primcodable w340002] [w064767]

theorem w605627 : ComputablePred fun x : ℕ × List w340002 × List (List w340002) =>
    w151806 x.1 x.2.1 ∈ span w340002 (w151806 x.1 '' {r | r ∈ x.2.2}) := by
  have yes : ComputablePred fun y : (ℕ × List w340002 × List (List w340002)) × List (w340002 × List w340002) => (∀ x ∈ y.2, x.2 ∈ y.1.2.2) ∧
      ∀ i ∈ List.range y.1.1, y.1.2.1.getD i 0 = (y.2.map fun x => x.1 * x.2.getD i 0).sum := by w462320
  have no : ComputablePred fun y : (ℕ × List w340002 × List (List w340002)) × List w340002 => ¬ ((∀ r ∈ y.1.2.2,
      w151806 y.1.1 y.2 ⬝ᵥ w151806 y.1.1 r = 0) → w151806 y.1.1 y.2 ⬝ᵥ w151806 y.1.1 y.1.2.1 = 0) := by
    simp only [w368500]
    w462320
  refine ComputablePred.computable_iff_re_compl_re'.2
    ⟨(w751590 yes).of_eq fun x => (w536102 (t := x.1) (w := x.2.1) (R := x.2.2)).symm,
      (w751590 no).of_eq fun x => ?_⟩
  rw [w637148, w295216, not_forall]
  simp only [Set.forall_mem_image]
  rfl

theorem w852685 {A : Type} [Primcodable A] {t : A → ℕ} {w : A → List w340002} {R : A → List (List w340002)}
    (ht : Computable t) (hw : Computable w) (hR : Computable R) :
    ComputablePred fun a => w151806 (t a) (w a) ∈ span w340002 (w151806 (t a) '' {r | r ∈ R a}) :=
  (w536098 w605627 (ht.pair (hw.pair hR)) :)

theorem w414531 : ComputablePred fun x : ℕ × List (List w340002) × List (List w340002) => ∀ v : Fin x.1 → w340002,
    (∀ r ∈ x.2.1, v ⬝ᵥ w151806 x.1 r = 0) ↔ v ∈ span w340002 (w151806 x.1 '' {r | r ∈ x.2.2}) := by
  have yes : ComputablePred fun y : (ℕ × List (List w340002) × List (List w340002)) × List (List w340002) =>
      (∀ i ∈ List.range y.1.1, w151806 y.1.1 (y.2.getD i []) ∈ span w340002 (w151806 y.1.1 '' {r | r ∈ y.1.2.1}) ∧
        w151806 y.1.1 ((List.range y.1.1).map fun j => (if j = i then 1 else 0) - (y.2.getD j []).getD i 0) ∈
          span w340002 (w151806 y.1.1 '' {r | r ∈ y.1.2.2})) ∧
        ∀ r ∈ y.1.2.1, ∀ s ∈ y.1.2.2, w151806 y.1.1 r ⬝ᵥ w151806 y.1.1 s = 0 := by
    refine w912576 (w409585 ?_ (by fun_prop)) (by simp only [w368500]; w462320)
    refine w912576 (w852685 (by fun_prop) (by fun_prop) (by fun_prop))
      (w852685 (by fun_prop) ?_ (by fun_prop))
    refine w823596.w686899.map (by fun_prop) ?_
    exact w477626 (w823596.w686899.v947633 (by w462320) (.const 1) (.const 0)) (by fun_prop)
  have no : ComputablePred fun y : (ℕ × List (List w340002) × List (List w340002)) × List w340002 => ¬ ((∀ r ∈ y.1.2.1,
      w151806 y.1.1 y.2 ⬝ᵥ w151806 y.1.1 r = 0) ↔ w151806 y.1.1 y.2 ∈ span w340002 (w151806 y.1.1 '' {r | r ∈ y.1.2.2})) :=
    (w873789 (by simp only [w368500]; w462320) (w852685 (by fun_prop) .snd (by fun_prop))).not
  exact ComputablePred.computable_iff_re_compl_re'.2 ⟨(w751590 yes).of_eq fun x =>
    (w683461 (t := x.1) (R := x.2.1) (S := x.2.2)).symm,
    (w751590 no).of_eq fun x => by rw [w295216, not_forall]⟩

end w595962
