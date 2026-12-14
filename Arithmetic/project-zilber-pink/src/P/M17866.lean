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

theorem w186861 (c : R) (a : ℕ →₀ R) : w199037 φ (c • a) = φ c • w199037 φ a := by
  ext; simp [w199037]

theorem w407788 (l : ℕ) (c : R) : w199037 φ (single l c) = single l (φ c) := by
  simp [w199037]

theorem w356734 (f : Module.End R (ℕ →₀ R)) (l : ℕ) :
    w627893 φ f (single l 1) = w199037 φ (f (single l 1)) := by
  simp [w627893]

theorem w169074 (f : Module.End R (ℕ →₀ R)) (a : ℕ →₀ R) :
    w627893 φ f (w199037 φ a) = w199037 φ (f a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp [w199037]
  | add x y hx hy => rw [w484490, map_add, hx, hy, map_add, w484490]
  | single l c =>
    rw [w407788, ← smul_single_one, map_smul, w356734, ← smul_single_one _ c, map_smul,
      w186861]

theorem w514334 : w627893 φ 1 = 1 :=
  Finsupp.basisSingleOne.ext fun l => by simp [w356734, w407788]

theorem w823815 (f f' : Module.End R (ℕ →₀ R)) : w627893 φ (f * f') = w627893 φ f * w627893 φ f' :=
  Finsupp.basisSingleOne.ext fun l => by simp [w356734, w169074]

theorem w957924 {f f' : Module.End R (ℕ →₀ R)} (h : f ∘ₗ f' = LinearMap.id) :
    w627893 φ f ∘ₗ w627893 φ f' = LinearMap.id :=
  (w823815 φ f f').symm.trans (by rw [show f * f' = 1 from h, w514334]; rfl)

def w317159 (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K) :=
  LinearEquiv.ofLinearMap (w627893 φ g.toLinearMap) (w627893 φ g.symm.toLinearMap)
    (w957924 φ g.comp_symm) (w957924 φ g.symm_comp)

theorem w064293 (g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R)) (a : ℕ →₀ K) :
    w317159 φ g a = w627893 φ g.toLinearMap a := by
  rfl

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

theorem w739545.w708723 (a : ℕ →₀ K) : w199037 φ (T.lift a) = a := by
  ext; simp [w199037, w739545.lift, T.w807209]

theorem w739545.v139913 (l : ℕ) : T.lift (single l 1) = single l 1 := by
  simp [w739545.lift, T.w009431]

theorem w739545.w362377 (a : ℕ →₀ K) : (T.lift a).support ⊆ a.support :=
  support_mapRange

theorem w739545.w317189 {a : ℕ →₀ R} (h : w199037 φ a = 0) : ∃ b, a = T.π • b := by
  choose c hc using fun n => T.dvd (a n) (by simpa [w199037] using congr(($h) n))
  refine ⟨a.sum fun n _ => single n (c n), ?_⟩
  conv_lhs => rw [← a.sum_single]
  rw [Finsupp.smul_sum]; exact Finsupp.sum_congr fun n _ => by rw [smul_single, hc n, smul_eq_mul]

include T in
theorem w739545.v839741 {f : Module.End R (ℕ →₀ R)} (h : w627893 φ f = 1) : IsUnit f := by
  choose g hg using fun a => T.w317189 (a := (f - 1) a) <| by
    have e := w169074 φ f a; rw [h] at e; ext n; simpa [w199037, sub_eq_zero] using congr($e n).symm
  have e : f - 1 = T.π • linearCombination R fun l => g (single l 1) :=
    Finsupp.basisSingleOne.ext fun l => (hg _).trans (by simp)
  simpa using (show IsNilpotent (f - 1) by
    rw [e, Algebra.smul_def]
    exact (Algebra.commute_algebraMap_left _ _).isNilpotent_mul_right (T.nil.map _)).isUnit_one_add

include T in
theorem w739545.w867373 (h : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K)) (v : ℕ → ℕ →₀ R)
    (w573381 : ∀ l, w199037 φ (v l) = h (single l 1)) :
    ∃ g : (ℕ →₀ R) ≃ₗ[R] (ℕ →₀ R), w317159 φ g = h ∧ ∀ l, g (single l 1) = v l := by
  let F := linearCombination R v
  let G := linearCombination R fun l => T.lift (h.symm (single l 1))
  have hF : w627893 φ F = h.toLinearMap :=
    Finsupp.basisSingleOne.ext fun l => by simp [w356734, F, w573381]
  have hG : w627893 φ G = h.symm.toLinearMap :=
    Finsupp.basisSingleOne.ext fun l => by simp [w356734, G, T.w708723]
  have u1 := T.v839741 (f := G * F) (by rw [w823815, hG, hF]; ext; simp)
  have w780697 := T.v839741 (f := F * G) (by rw [w823815, hG, hF]; ext; simp)
  rw [Module.End.isUnit_iff] at u1 w780697
  let g := LinearEquiv.ofBijective F ⟨Function.Injective.of_comp (f := ⇑G) u1.injective,
    Function.Surjective.of_comp (g := ⇑G) w780697.surjective⟩
  exact ⟨g, LinearEquiv.ext fun a => congr($hF a), fun l => show F (single l 1) = v l by simp [F]⟩

end Reduction

private theorem w827829 {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] {v : ι → V}
    (hs : LinearIndependent K v) (l : ι) : Module.Basis.sumExtend hs (Sum.inl l) = v l := by
  simp [Module.Basis.sumExtend]; rfl

theorem w013038 {K σ : Type} [Field K] [Finite σ] (a : σ → ℕ →₀ K)
    (h : LinearIndependent K a) (i : σ ↪ ℕ) : ∃ g : (ℕ →₀ K) ≃ₗ[K] (ℕ →₀ K),
      (∀ᶠ n in atTop, g (single n 1) = single n 1) ∧ ∀ l, g (single (i l) 1) = a l := by
  classical
  obtain ⟨M, hM⟩ :=
    (Set.finite_iUnion fun l => ((a l).support.finite_toSet).insert (i l)).bddAbove
  set W := supported K K (Set.Iic M)
  set U := supported K K (Set.Iic M)ᶜ
  have : Module.Finite K W := by
    have := (Set.finite_Iic M).to_subtype
    exact Module.Finite.equiv (supportedEquivFinsupp _).symm
  have hWU : IsCompl W U := ⟨disjoint_supported_supported disjoint_compl_right,
    codisjoint_iff.2 (by rw [← supported_union, Set.union_compl_self, supported_univ])⟩
  let A : σ → W := fun l => ⟨a l, (mem_supported _ _).2 fun n hn =>
    hM (Set.mem_iUnion.2 ⟨l, Set.mem_insert_of_mem _ hn⟩)⟩
  let B : σ → W := fun l => ⟨single (i l) 1,
    single_mem_supported K 1 (hM (Set.mem_iUnion.2 ⟨l, Set.mem_insert ..⟩))⟩
  have hA : LinearIndependent K A := .of_comp W.subtype h
  have hB : LinearIndependent K B := .of_comp W.subtype
    (Finsupp.basisSingleOne.linearIndependent.comp i i.injective)
  let w427540 := Module.Basis.sumExtend hA
  let w490702 := Module.Basis.sumExtend hB
  have := Module.Finite.finite_basis w427540; have := Module.Finite.finite_basis w490702
  have := Finite.sum_right σ (β := Module.Basis.sumExtendIndex hA)
  have := Finite.sum_right σ (β := Module.Basis.sumExtendIndex hB)
  have hc := Nat.card_congr (w490702.indexEquiv w427540)
  rw [Nat.card_sum, Nat.card_sum, Nat.add_left_cancel_iff] at hc
  obtain ⟨τ⟩ := Finite.card_eq.1 hc
  let P := W.prodEquivOfIsCompl U hWU
  let f := w490702.equiv w427540 ((Equiv.refl σ).sumCongr τ)
  refine ⟨P.symm.trans ((f.prodCongr (LinearEquiv.refl K U)).trans P),
    eventually_atTop.2 ⟨M + 1, fun n hn => ?_⟩, fun l => ?_⟩
  · have e := Submodule.prodEquivOfIsCompl_symm_apply_right W U hWU
      ⟨single n 1, single_mem_supported K 1 (by simp; omega)⟩
    simp only [LinearEquiv.trans_apply] at e ⊢; rw [e]; simp [P]
  · have e := Submodule.prodEquivOfIsCompl_symm_apply_left W U hWU (B l)
    have hf : f (B l) = A l := by
      rw [← w827829 hB, Module.Basis.equiv_apply]; exact w827829 _ l
    simp only [LinearEquiv.trans_apply] at e ⊢; rw [e]; simp [P, hf, A]

end w357961.w080701.w975521
