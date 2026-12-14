module

public import Mathlib

@[expose] public section

open Filter Finsupp
open scoped BigOperators
noncomputable section
namespace w357961.w080701.w975521

section Reduction
variable {R K : Type} [CommRing R] [CommRing K] (φ : R →+* K)

def w199037 (a : ℕ →₀ R) : ℕ →₀ K := a.mapRange φ φ.map_zero
def w627893 (f : Module.End R (ℕ →₀ R)) : Module.End K (ℕ →₀ K) :=
  linearCombination K fun l => w199037 φ (f (single l 1))

theorem w484490 (a b : ℕ →₀ R) : w199037 φ (a + b) = w199037 φ a + w199037 φ b := by ext; simp [w199037]
theorem w186861 (c : R) (a : ℕ →₀ R) : w199037 φ (c • a) = φ c • w199037 φ a := by ext; simp [w199037]
theorem w407788 (l : ℕ) (c : R) : w199037 φ (single l c) = single l (φ c) := mapRange_single
theorem w356734 (f : Module.End R (ℕ →₀ R)) (l : ℕ) : w627893 φ f (single l 1) = w199037 φ (f (single l 1)) := by
  simp [w627893]
theorem w169074 (f : Module.End R (ℕ →₀ R)) (a : ℕ →₀ R) : w627893 φ f (w199037 φ a) = w199037 φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [w199037]
  | add a b ha hb => rw [w484490, map_add, ha, hb, map_add, w484490]
  | single l c =>
    rw [w407788, ← smul_single_one, map_smul, w356734, ← smul_single_one l c, map_smul, w186861]
theorem w514334 : w627893 φ 1 = 1 := by
  ext l : 2
  simp [w356734, w407788]
theorem w823815 (f f' : Module.End R (ℕ →₀ R)) : w627893 φ (f * f') = w627893 φ f * w627893 φ f' := by
  ext l : 2
  simp [w356734, w169074]
theorem w957924 {f f' : Module.End R (ℕ →₀ R)} (h : f ∘ₗ f' = LinearMap.id) :
    w627893 φ f ∘ₗ w627893 φ f' = LinearMap.id :=
  (w823815 φ f f').symm.trans ((congrArg (w627893 φ) h).trans (w514334 φ))
def w317159 (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (w627893 φ g.toLinearMap) (w627893 φ g.symm.toLinearMap)
    (w957924 φ g.comp_symm) (w957924 φ g.symm_comp)
theorem w064293 (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) (a : ℕ →₀ K) : w317159 φ g a = w627893 φ g.toLinearMap a := rfl

structure w739545 where
  sec : K → R
  w494454 : sec 0 = 0
  w009431 : sec 1 = 1
  w807209 : ∀ c, φ (sec c) = c
  π : R
  nil : IsNilpotent π
  dvd : ∀ x, φ x = 0 → π ∣ x

variable {φ} (T : w739545 φ)
def w739545.lift (a : ℕ →₀ K) : ℕ →₀ R := a.mapRange T.sec T.w494454
theorem w739545.w708723 (a : ℕ →₀ K) : w199037 φ (T.lift a) = a := by ext; simp [w199037, w739545.lift, T.w807209]
theorem w739545.v139913 (l : ℕ) : T.lift (single l 1) = single l 1 := by simp [w739545.lift, T.w009431]
theorem w739545.w362377 (a : ℕ →₀ K) : (T.lift a).support ⊆ a.support := support_mapRange

theorem w739545.w317189 {a : ℕ →₀ R} (h : w199037 φ a = 0) : ∃ b, a = T.π • b := by
  have dvd : ∀ l, ∃ c, a l = T.π * c := fun l => T.dvd _ (by simpa [w199037] using DFunLike.congr_fun h l)
  choose c hc using dvd
  classical
  refine ⟨onFinset a.support (fun l => if l ∈ a.support then c l else 0) fun l hl => by_contra fun h =>
    hl (ite_eq_right h), Finsupp.ext fun l => ?_⟩
  rw [Finsupp.smul_apply, onFinset_apply]
  split_ifs with hl
  · exact hc l
  · rw [smul_zero, notMem_support_iff.1 hl]

include T in
theorem w739545.v839741 {f : Module.End R (ℕ →₀ R)} (h : w627893 φ f = 1) : IsUnit f := by
  have step : ∀ a, ∃ b, (f - 1) a = T.π • b := fun a => T.w317189 <| by
    have := w169074 φ f a
    rw [h] at this
    ext l
    simpa [w199037, sub_eq_zero] using (DFunLike.congr_fun this l).symm
  have pow : ∀ k a, ∃ b, ((f - 1) ^ k) a = T.π ^ k • b := fun k a => by
    induction k with
    | zero => exact ⟨a, by simp⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      obtain ⟨c, hc⟩ := step b
      exact ⟨c, by rw [pow_succ', Module.End.mul_apply, hb, map_smul, hc, smul_smul, pow_succ]⟩
  obtain ⟨k, hk⟩ := T.nil
  have nil : IsNilpotent (f - 1) := ⟨k, LinearMap.ext fun a => by
    obtain ⟨b, hb⟩ := pow k a
    rw [hb, hk, zero_smul, LinearMap.zero_apply]⟩
  simpa using nil.isUnit_add_one

include T in
theorem w739545.w867373 (h : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v : ℕ → ℕ →₀ R) (w573381 : ∀ l, w199037 φ (v l) = h (single l 1)) :
    ∃ g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), w317159 φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let f : Module.End R (ℕ →₀ R) := linearCombination R v
  let f' : Module.End R (ℕ →₀ R) := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hf : w627893 φ f = h.toLinearMap := by
    ext l : 2
    simp [w356734, f, w573381]
  have hf' : w627893 φ f' = h.symm.toLinearMap := by
    ext l : 2
    simp [w356734, f', T.w708723]
  have right : IsUnit (f * f') := T.v839741 (by rw [w823815, hf, hf']; ext; simp)
  have left : IsUnit (f' * f) := T.v839741 (by rw [w823815, hf, hf']; ext; simp)
  rw [Module.End.isUnit_iff] at right left
  have bij : Function.Bijective f := ⟨.of_comp (f := f') left.1, .of_comp (g := f') right.2⟩
  refine ⟨LinearEquiv.ofBijective f bij, LinearEquiv.toLinearMap_injective hf, fun l => by simp [f]⟩
end Reduction

theorem w013038 {K σ : Type} [Field K] [Finite σ] (a : σ → ℕ →₀ K) (h : LinearIndependent K a)
    (i : σ ↪ ℕ) : ∃ g : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K), (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧
      ∀ l, g (single (i l) 1) = a l := by
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, ∀ l, (a l).support ⊆ s ∧ i l ∈ s := by
    cases nonempty_fintype σ
    refine ⟨Finset.univ.biUnion fun l => insert (i l) (a l).support, fun l => ⟨fun k hk => ?_, ?_⟩⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_of_mem hk⟩
    · exact Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, Finset.mem_insert_self _ _⟩
  let V := supported K K (s : Set ℕ)
  let C := supported K K (s : Set ℕ)ᶜ
  have compl : IsCompl V C := ⟨disjoint_supported_supported disjoint_compl_right, by
    rw [codisjoint_iff, ← supported_union, Set.union_compl_self, supported_univ]⟩
  let v : σ → V := fun l => ⟨single (i l) 1, single_mem_supported K 1 (hs l).2⟩
  let w : σ → V := fun l => ⟨a l, (hs l).1⟩
  have w573381 : LinearIndependent K v :=
    .of_comp V.subtype ((linearIndependent_single_one K ℕ).comp i i.injective)
  have hw : LinearIndependent K w := .of_comp V.subtype h
  have : FiniteDimensional K (Submodule.span K (Set.range v)) := .span_of_finite _ (Set.finite_range v)
  obtain ⟨g₀, hg₀⟩ := Submodule.exists_linearEquiv_restrict_eq
    ((Module.Basis.span w573381).equiv (Module.Basis.span hw) (Equiv.refl σ))
  have move : ∀ l, g₀ (v l) = w l := fun l => by
    have := hg₀ (Module.Basis.span w573381 l)
    rw [Module.Basis.equiv_apply, Module.Basis.span_apply, Module.Basis.span_apply] at this
    exact this.symm
  let E := V.prodEquivOfIsCompl C compl
  refine ⟨E.symm ≪≫ₗ g₀.prodCongr (.refl K C) ≪≫ₗ E, ?_, fun l => ?_⟩
  · filter_upwards [s.eventually_cofinite_notMem.filter_mono Nat.cofinite_eq_atTop.ge] with n hn
    have := Submodule.prodEquivOfIsCompl_symm_apply_right V C compl ⟨single n 1, single_mem_supported K 1 hn⟩
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp
  · have := Submodule.prodEquivOfIsCompl_symm_apply_left V C compl (v l)
    simp only [LinearEquiv.trans_apply, E]
    rw [this]
    simp [move, w]

end w357961.w080701.w975521
