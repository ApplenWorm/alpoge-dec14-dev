module
public import P.M31020
public import P.M06871
public import P.M01645
public import P.M33825

@[expose] public section

open MeasureTheory Matrix
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w204877.w244590
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

section Frame
variable {R : Type} [CommRing R]

private def w717562 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) : (ℕ →₀ R) →ₗ[R] (ℕ →₀ R) :=
  Finsupp.linearCombination R fun l =>
    if h : l < r + 1 then ∑ k, M ⟨l, h⟩ k • Finsupp.single (k : ℕ) (1 : R) else Finsupp.single l 1

private theorem w172605 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) (l : Fin (r + 1)) :
    w717562 M (Finsupp.single (l : ℕ) 1) = ∑ k, M l k • Finsupp.single (k : ℕ) (1 : R) := by
  simp only [w717562, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · rfl
  · exact absurd l.isLt h

private theorem w262570 (M : Matrix (Fin (r + 1)) (Fin (r + 1)) R) {l : ℕ} (hl : r + 1 ≤ l) :
    w717562 M (Finsupp.single l 1) = Finsupp.single l (1 : R) := by
  simp only [w717562, Finsupp.linearCombination_single, one_smul]
  split_ifs with h
  · exact absurd hl (not_le.2 h)
  · rfl

private theorem w079857 (A B : Matrix (Fin (r + 1)) (Fin (r + 1)) R) :
    w717562 A ∘ₗ w717562 B = w717562 (B * A) := by
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  by_cases hl : l < r + 1
  · obtain ⟨l, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
    rw [w172605, w172605, map_sum]
    simp only [map_smul, w172605, Finset.smul_sum, smul_smul, Matrix.mul_apply, Finset.sum_smul]
    exact Finset.sum_comm
  · rw [w262570 _ (not_lt.1 hl), w262570 _ (not_lt.1 hl), w262570 _ (not_lt.1 hl)]

private theorem w105595 : w717562 (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) R) = LinearMap.id := by
  apply Finsupp.lhom_ext'
  intro l
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, LinearMap.id_apply]
  by_cases hl : l < r + 1
  · obtain ⟨l, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = l := ⟨⟨l, hl⟩, rfl⟩
    rw [w172605]
    simp [Matrix.one_apply]
  · exact w262570 _ (not_lt.1 hl)

end Frame

private def w482464 (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det) : w234091 p 0 :=
  ⟨LinearEquiv.ofLinearMap (w717562 C) (w717562 C⁻¹)
      (by rw [w079857, Matrix.nonsing_inv_mul _ hC, w105595])
      (by rw [w079857, Matrix.mul_nonsing_inv _ hC, w105595]),
    Filter.eventually_atTop.2 ⟨r + 1, fun _ hn => w262570 C hn⟩⟩

omit [Fact p.Prime] in
private theorem w510851 (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det)
    (l : Fin (r + 1)) : w080701.v099498 (w482464 C hC) l = ∑ k, C l k • (v663444 (k : ℕ) : w617383 p 0) :=
  w172605 C l

omit [Fact p.Prime] in
private theorem w249380 {κ : Type} (s : Finset κ) (f : κ → w617383 p 0) (ω : w131897) :
    w357546 ι (∑ k ∈ s, f k) ω = ∑ k ∈ s, w357546 ι (f k) ω := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [w357546, v489398]
  | insert a s ha ih =>
    simp only [w357546] at ih ⊢
    simp only [Finset.sum_insert ha, w964112, ih]

omit [Fact p.Prime] in
private theorem w793993 (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det)
    (l : Fin (r + 1)) (ω : w131897) : w357546 ι (w080701.v099498 (w482464 C hC) l) ω = (C *ᵥ v558972 (p := p) ι r ω) l := by
  rw [w510851, w249380]
  simp only [Matrix.mulVec, dotProduct, w204877.v558972]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [w357546, w246463]

omit [Fact p.Prime] in
private theorem w060097 (C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))) (hC : IsUnit C.det) :
    w560388.v930599 (w482464 C hC) (fun _ : Fin (r + 1) => 1) = low p 0 (r + 1) := by
  have hln : ∀ a : w617383 p 0, v642264 a 1 = Submodule.span _ {a} := fun a => by simp [v642264]
  simp only [w560388.v930599, hln]
  rw [← Submodule.span_iUnion, Set.iUnion_singleton_eq_range, low, Finsupp.supported_eq_span_single]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    dsimp only
    rw [w510851]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k : ℕ), k.isLt, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    obtain ⟨i, rfl⟩ : ∃ k : Fin (r + 1), (k : ℕ) = i := ⟨⟨i, hi⟩, rfl⟩
    have e : Finsupp.single (i : ℕ) (1 : ZMod (p ^ 1)) = ∑ l, C⁻¹ i l • w080701.v099498 (w482464 C hC) l := by
      have h := congrArg (fun f => f (Finsupp.single (i : ℕ) (1 : ZMod (p ^ 1)))) (w079857 C C⁻¹)
      simp only [LinearMap.comp_apply, Matrix.nonsing_inv_mul _ hC, w105595, LinearMap.id_apply] at h
      rw [← h, w172605, map_sum]
      simp only [map_smul]
      rfl
    dsimp only
    rw [e]
    exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)

theorem w506253 (hW : w883580.w356041) (hUo : IsOpen U) (hUI : U ⊆ v383305 p) (w112801 : v364617 p (w868153 U) lam)
    {C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ 1))} (hC : IsUnit C.det) :
    w883580.Cone.v896483 S 1 (w978905 r 1 (w868153 U)) (fun ω => C *ᵥ v558972 (p := p) ι r ω) =
      (r : ℝ≥0) • S.w975828 (w868153 U) ι (low p 0 (r + 1)) := by
  have hF : (fun ω => C *ᵥ v558972 (p := p) ι r ω) =
      fun ω (l : Fin (r + 1)) => w357546 ι (w080701.v099498 (w482464 C hC) l) ω := by
    funext ω l
    exact (w793993 C hC l ω).symm
  have hU : w369767 fun ω (l : Fin (r + 1)) => w357546 ι (w080701.v099498 (w482464 C hC) l) ω :=
    w536483 (w482464 C hC) (r + 1)
  have hV : w978905 r 1 (w868153 U) = (r : ℝ≥0) • fun _ : Fin (r + 1) => w883580.Cone.w398937 1 (w868153 U) := by
    funext i k μ
    simp [w978905, nsmul_eq_mul]
  have hst : ∀ _ : Fin (r + 1), w883580.w849085 1 (w883580.Cone.w398937 1 (w868153 U)) := fun _ =>
    w883580.Cone.w954366.w145082 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl
  rw [hF, hV, w883580.Cone.w273869 S hst _ hU, ← w060097 C hC, S.w561859 w112801.pf (fun _ => le_rfl)]
  congr 1
  simp only [w883580.Cone.v896483, w911996.w595411]
  refine w660159 fun α _ => ?_
  have hc : w883580.v036057 p (w868153 U) = w868153 U := by simpa using w883580.Cone.w954366.w994027 (p := p) hUI 1
  simp [w883580.w255659, w883580.Cone.w398937, hc]

end w920300.w047857.w204877.w244590
