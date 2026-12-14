import P.M83051
import P.M32220

namespace w439130.w902588

open scoped Classical

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

private theorem w695454 (hM : w458836) (hA : w290944) (hC : w620385) (E : v211053 k F)
    (α : w877358 k F → F) : α ∈ w119155 E ↔ ∀ P : w877358 k F, P.v494659 (-(E P)) (α P) := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => exact fun P => P.w919951 _
  | add x y _ _ hx hy => exact fun P => hA k F P _ _ _ (hx P) (hy P)
  | smul c x _ hx =>
    intro P
    have h := P.w058150 hM (P.w133803 hC c) (hx P)
    rw [zero_add] at h
    simpa [Algebra.smul_def] using h

private theorem w010878 {E E' : v211053 k F} (h : E ≤ E') : w119155 E ≤ w119155 E' :=
  Submodule.span_mono fun _ hα P => P.w826404 (by have := h P; omega) (hα P)

omit [w030724 k F] in
private theorem w073840 {D : v211053 k F} (h : 0 ≤ D) : 0 ≤ D.v957260 := by
  unfold v211053.v957260 Finsupp.sum
  exact Finset.sum_nonneg fun P _ => by simpa using h P

omit [w030724 k F] in
private theorem w221478 (P : w877358 k F) : v211053.v957260 (Finsupp.single P 1 : v211053 k F) = 1 := by
  unfold v211053.v957260
  exact Finsupp.sum_single_index rfl

private theorem w032279 (hM : w458836) (hA : w290944) (hC : w620385) (hV : w424825)
    (hP : w478370) (E : v211053 k F) (P : w877358 k F) :
    ∃ e : w877358 k F → F,
      w119155 (E + Finsupp.single P 1) ≤ w119155 E ⊔ Submodule.span k {e} := by
  have hz : P.v121985 P.v901826 = 1 := P.w768506 hP
  have w333658 : P.v901826 ≠ 0 := P.w211839 hP
  set e : w877358 k F → F := Pi.single P (P.v901826 ^ (-(E P + 1))) with he
  refine ⟨e, ?_⟩
  rw [w119155, Submodule.span_le]
  intro α hα
  have w688398 : P.v494659 (-(E P + 1)) (α P) := by simpa using hα P
  have w172296 : P.v494659 (E P + 1) (P.v901826 ^ (E P + 1)) :=
    Or.inr (by rw [P.w674486 hM w333658, hz, mul_one])
  have w815141 : P.v494659 (-(E P + 1)) (P.v901826 ^ (-(E P + 1))) :=
    Or.inr (by rw [P.w674486 hM w333658, hz, mul_one])
  have h0 : P.v494659 0 (α P * P.v901826 ^ (E P + 1)) := by simpa using P.w058150 hM w688398 w172296
  have h1 := P.w086193 hV h0
  set c := P.val (α P * P.v901826 ^ (E P + 1))
  have hmem : α - c • e ∈ w119155 E := by
    rw [w695454 hM hA hC]
    intro Q
    by_cases hQ : Q = P
    · rw [hQ]
      have heq : (α - c • e) P =
          (α P * P.v901826 ^ (E P + 1) - algebraMap k F c) * P.v901826 ^ (-(E P + 1)) := by
        rw [Pi.sub_apply, Pi.smul_apply, he, Pi.single_eq_same, Algebra.smul_def, sub_mul, mul_assoc,
          ← zpow_add₀ w333658, add_neg_cancel, zpow_zero, mul_one]
      rw [heq]
      have h2 := P.w058150 hM h1 w815141
      rwa [show (1 : ℤ) + -(E P + 1) = -(E P) by ring] at h2
    · have w420744 : Q.v494659 (-((E + Finsupp.single P 1 : v211053 k F) Q)) (α Q) := hα Q
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hQ, add_zero] at w420744
      simpa [he, Pi.single_eq_of_ne hQ] using w420744
  have hsplit : α = (α - c • e) +
      c • e := by abel
  rw [hsplit]
  exact Submodule.add_mem_sup hmem
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

private theorem w146274 (hM : w458836) (hA : w290944) (hC : w620385) (hV : w424825)
    (hP : w478370) (n : ℕ) : ∀ E B : v211053 k F, E ≤ B → (B - E).v957260 = n →
      ∃ s : Finset (w877358 k F → F), (s.card : ℤ) ≤ (B - E).v957260 ∧
        w119155 B ≤ w119155 E ⊔ Submodule.span k (s : Set (w877358 k F → F)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro E B w374189 w795580
  by_cases w550553 : B = E
  · subst w550553
    exact ⟨∅, by simp [v211053.v957260], le_sup_left⟩
  obtain ⟨P, hP'⟩ : ∃ P, E P < B P := by
    by_contra hno
    push Not at hno
    exact w550553 (Finsupp.ext fun Q => le_antisymm (hno Q) (w374189 Q))
  have w461238 : E + Finsupp.single P 1 ≤ B := by
    intro Q
    rw [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · simpa using w374189 Q
  have w237745 : (B - (E + Finsupp.single P 1)).v957260 = (B - E).v957260 - 1 := by
    rw [v211053.w670036, v211053.w763942, w221478, v211053.w670036]; ring
  have hnn := w073840 (sub_nonneg.mpr w461238)
  obtain ⟨s, hs, hle⟩ := ih (B - (E + Finsupp.single P 1)).v957260.toNat (by omega) _ B w461238
    (by omega)
  obtain ⟨e, he⟩ := w032279 hM hA hC hV hP E P
  refine ⟨insert e s, ?_, ?_⟩
  · have := Finset.card_insert_le e s
    have : ((insert e s).card : ℤ) ≤ s.card + 1 := by exact_mod_cast this
    omega
  · calc w119155 B ≤ w119155 (E + Finsupp.single P 1) ⊔ Submodule.span k (s : Set _) := hle
      _ ≤ (w119155 E ⊔ Submodule.span k {e}) ⊔ Submodule.span k (s : Set _) := sup_le_sup_right he _
      _ = w119155 E ⊔ Submodule.span k ((insert e s : Finset _) : Set (w877358 k F → F)) := by
        rw [Finset.coe_insert, Submodule.span_insert, sup_assoc]

private theorem w214406 (hM : w458836) (hA : w290944) (hC : w620385)
    {α : w877358 k F → F} (hα : α ∈ w165370 k F) (B : v211053 k F) :
    ∃ B₁ : v211053 k F, B ≤ B₁ ∧ α ∈ w119155 B₁ := by
  induction hα using Submodule.span_induction with
  | mem x hx =>
    have hfin : (Function.support fun P : w877358 k F => max 0 (-(P.v121985 (x P)))).Finite := by
      refine Set.Finite.subset hx fun P hP => ?_
      simp only [Function.mem_support] at hP
      show ¬ P.v494659 0 (x P)
      rintro (h | h)
      · rw [h, P.v511322] at hP
        simp at hP
      · exact hP (max_eq_left (by omega))
    refine ⟨B ⊔ v211053.v588356 fun P : w877358 k F => max 0 (-(P.v121985 (x P))), le_sup_left, ?_⟩
    rw [w695454 hM hA hC]
    intro P
    have hB : max 0 (-(P.v121985 (x P))) ≤ (B ⊔ v211053.v588356 fun P : w877358 k F =>
        max 0 (-(P.v121985 (x P)))) P := by
      rw [Finsupp.sup_apply, v211053.w436091 _ hfin]
      exact le_sup_right
    have := le_max_right 0 (-(P.v121985 (x P)))
    exact Or.inr (by omega)
  | zero => exact ⟨B, le_rfl, Submodule.zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨B₁, h₁, hx⟩ := hx
    obtain ⟨B₂, -, hy⟩ := hy
    exact ⟨B₁ ⊔ B₂, le_sup_of_le_left h₁,
      Submodule.add_mem _ (w010878 le_sup_left hx) (w010878 le_sup_right hy)⟩
  | smul c x _ hx =>
    obtain ⟨B₁, h₁, hx⟩ := hx
    exact ⟨B₁, h₁, Submodule.smul_mem _ c hx⟩

private theorem w712707 {V : Type} [AddCommGroup V] [Module k V]
    {M N W : Submodule k V} [FiniteDimensional k W] (h : M ≤ N ⊔ W) :
    FiniteDimensional k (M ⧸ Submodule.comap M.subtype N) := by
  let f : M →ₗ[k] V ⧸ N := N.mkQ ∘ₗ M.subtype
  have w441061 : LinearMap.ker f = Submodule.comap M.subtype N := by
    ext x
    simp [f, Submodule.Quotient.mk_eq_zero]
  have hr : LinearMap.range f ≤ W.map N.mkQ := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (h x.2)
    refine ⟨b, hb, ?_⟩
    have ha0 : N.mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
    simp only [f, LinearMap.coe_comp, Function.comp_apply, Submodule.subtype_apply, ← hab,
      map_add, ha0, zero_add]
  have : FiniteDimensional k (LinearMap.range f) := Submodule.finiteDimensional_of_le hr
  exact LinearEquiv.finiteDimensional
    ((Submodule.quotEquivOfEq _ _ w441061.symm).trans f.quotKerEquivRange).symm

private theorem w546485 (hM : w458836) (hA : w290944) (hC : w620385) (hV : w424825)
    (hP : w478370) (hI : w312677) (hL : w246001) {B B₁ : v211053 k F} (w808111 : B ≤ B₁)
    (w795580 : (B₁ - B).v957260 ≤ (Module.finrank k (w169090 k B₁) : ℤ) - Module.finrank k (w169090 k B))
    {α : w877358 k F → F} (hα : α ∈ w119155 B₁) : α ∈ w119155 B ⊔ v930599 k F := by
  obtain ⟨s, hs, hle⟩ := w146274 hM hA hC hV hP _ B B₁ w808111
    (Int.toNat_of_nonneg (w073840 (sub_nonneg.mpr w808111))).symm
  let c : F →ₗ[k] (w877358 k F → F) := LinearMap.pi fun _ => LinearMap.id
  let T := (Submodule.span k (s : Set (w877358 k F → F))).map (w119155 B).mkQ
  have hT : ∀ x ∈ w119155 B₁, (w119155 B).mkQ x ∈ T := by
    intro x hx
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp (hle hx)
    refine ⟨b, hb, ?_⟩
    have ha0 : (w119155 B).mkQ a = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ha
    rw [← hab, map_add, ha0, zero_add]
  have w536415 : ∀ (D : v211053 k F) (f : F), c f ∈ w119155 D ↔ f ∈ w169090 k D := by
    intro D f
    rw [w695454 hM hA hC, hI k F]
    rfl
  let ψ : w169090 k B₁ →ₗ[k] (w877358 k F → F) ⧸ w119155 B := (w119155 B).mkQ ∘ₗ c ∘ₗ (w169090 k B₁).subtype
  have hrange : LinearMap.range ψ ≤ T := by
    rintro _ ⟨f, rfl⟩
    exact hT _ ((w536415 B₁ f).mpr f.2)
  have := hL k F B₁
  have := hL k F B
  have w441061 : (LinearMap.ker ψ).map (w169090 k B₁).subtype ≤ w169090 k B := by
    rintro _ ⟨f, hf, rfl⟩
    have hf' : (w119155 B).mkQ (c f) = 0 := hf
    exact (w536415 B f).mp ((Submodule.Quotient.mk_eq_zero _).mp hf')
  have w373900 := Submodule.finrank_mono w441061
  rw [Submodule.finrank_map_subtype_eq] at w373900
  have hrk := LinearMap.finrank_range_add_finrank_ker ψ
  have w438916 : Module.finrank k T ≤ s.card :=
    (Submodule.finrank_map_le _ _).trans (finrank_span_finset_le_card s)
  have heq : LinearMap.range ψ = T := Submodule.eq_of_le_of_finrank_le hrange (by omega)
  obtain ⟨f, hf⟩ : (w119155 B).mkQ α ∈ LinearMap.range ψ := heq ▸ hT α hα
  have hdiff : α - c f ∈ w119155 B := by
    rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub]
    have : (w119155 B).mkQ (c f) = (w119155 B).mkQ α := hf
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply] at this
    rw [this, sub_self]
  have hsplit : α = (α - c f) + c f := by abel
  rw [hsplit]
  exact Submodule.add_mem_sup hdiff (LinearMap.mem_range_self c f)

theorem w657324 : w824828 := by
  intro hAI w889387 hL w878374 _ hI _ hM hA hC _ hV hP k F _ _ _ _
  obtain ⟨γ, hγ⟩ := w889387 k F
  obtain ⟨g, ⟨B₀, hB₀⟩, hmax⟩ := Int.exists_greatest_of_bdd
    (P := fun z => ∃ E : v211053 k F, z = E.v957260 + 1 - Module.finrank k (w169090 k E))
    ⟨γ, by rintro _ ⟨E, rfl⟩; have := hγ E; omega⟩ ⟨_, 0, rfl⟩
  have w342299 : ∀ B, B₀ ≤ B → (Module.finrank k (w169090 k B) : ℤ) = B.v957260 + 1 - g := by
    intro B hB
    have h1 := w878374 k F B₀ B hB
    have h2 := hmax _ ⟨B, rfl⟩
    rw [v211053.w670036] at h1
    omega
  have w307406 : ∀ B, B₀ ≤ B → w165370 k F ≤ w119155 B ⊔ v930599 k F := by
    intro B hB α hα
    obtain ⟨B₁, w575534, hα₁⟩ := w214406 hM hA hC hα B
    refine w546485 hM hA hC hV hP hI hL w575534 ?_ hα₁
    have := w342299 B hB
    have := w342299 B₁ (hB.trans w575534)
    rw [v211053.w670036]
    omega
  refine ⟨g, fun E => ?_⟩
  obtain ⟨s, -, hle⟩ := w146274 hM hA hC hV hP _ E (E ⊔ B₀) le_sup_left
    (Int.toNat_of_nonneg (w073840 (sub_nonneg.mpr le_sup_left))).symm
  have hfd : FiniteDimensional k (w377109 k E) := by
    have h : w165370 k F ≤ (w119155 E ⊔ v930599 k F) ⊔ Submodule.span k (s : Set (w877358 k F → F)) :=
      (w307406 _ le_sup_right).trans (sup_le (hle.trans (sup_le_sup_right le_sup_left _))
        (le_sup_right.trans le_sup_left))
    exact w712707 h
  refine ⟨hfd, ?_⟩
  obtain ⟨-, hidx⟩ := hAI k F E (E ⊔ B₀) le_sup_left hfd
  have w579418 : w249839 k (E ⊔ B₀) = 0 := by
    unfold w249839
    have htop := Submodule.comap_subtype_eq_top.mpr (w307406 (E ⊔ B₀) le_sup_right)
    have : Subsingleton (w377109 k (E ⊔ B₀)) := ⟨fun a b => by
      induction a using Submodule.Quotient.induction_on with | _ a =>
      induction b using Submodule.Quotient.induction_on with | _ b =>
      rw [Submodule.Quotient.eq, htop]
      exact Submodule.mem_top⟩
    exact Module.finrank_zero_of_subsingleton
  have := w342299 (E ⊔ B₀) le_sup_right
  rw [v211053.w670036, w579418] at hidx
  push_cast at hidx
  omega

end w439130.w902588
