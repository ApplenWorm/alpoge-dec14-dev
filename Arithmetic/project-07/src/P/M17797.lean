module

public import P.M27058
import P.M12953

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w357961.w080701
variable {Γ Δ Θ : Type}

namespace w063112
abbrev w934409 (I : Finset v642603) : Type := (n : I) → Fin (w855532.size (n : v642603))

theorem w465715 (I : Finset v642603) (x : w934409 I) : w886509 I (v973109 I x) = x :=
  funext fun n => dite_eq_left n.2

theorem w977548 {Z : w131897 → Γ} {I : Finset v642603} (h : DependsOn Z (I : Set v642603)) (ω : w131897) :
    Z (v973109 I (w886509 I ω)) = Z ω :=
  h fun _ hn => dite_eq_left hn

theorem w866709 (I : Finset v642603) : DependsOn (w886509 I) (I : Set v642603) :=
  fun _ _ h => funext fun n => h n n.2

theorem w977788 (I : Finset v642603) : Loc (w886509 I) := ⟨I, w866709 I⟩

theorem w366782 {Z : w131897 → Γ} {Z' : w131897 → Δ} {S : Set v642603} (h : DependsOn Z S) (h' : w704569 Z' Z) :
    DependsOn Z' S := fun _ _ e => h' _ _ (h e)

theorem w020749 {Z : w131897 → Γ} {Z' : w131897 → Δ} {I I' : Finset v642603} (h : DependsOn Z (I : Set v642603))
    (h' : DependsOn Z' (I' : Set v642603)) : DependsOn (v908891 Z Z') ((I ∪ I' : Finset v642603) : Set v642603) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [show n ∈ I from hn]))
    (h' fun n hn => e n (by simp [show n ∈ I' from hn]))

theorem w733382 (Z : w131897 → Γ) (f : Γ → Δ) : w704569 (fun ω => f (Z ω)) Z := fun _ _ e => congrArg f e

theorem w016047 {Z : w131897 → Γ} {A : w131897 → Prop} (h : w704569 A Z) : ∃ P : Γ → Prop, A = fun ω => P (Z ω) :=
  ⟨fun c => ∃ ω, Z ω = c ∧ A ω, funext fun ω => propext
    ⟨fun a => ⟨ω, rfl, a⟩, fun ⟨ω', e, a⟩ => h ω' ω e ▸ a⟩⟩
end w063112

theorem w736670 {Z : w131897 → Γ} {I : Finset v642603} :
    DependsOn Z (I : Set v642603) ↔ v973332.w662836 (Setoid.ker Z) I :=
  ⟨fun h _ _ e => h (w359708.w947243.1 e), fun h _ _ e => h (w359708.w947243.2 e)⟩

theorem Loc.w966344 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : w704569 Z' Z) : Loc Z' :=
  h.imp fun _ hI => w063112.w366782 hI h'
theorem Loc.comp {Z : w131897 → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) := h.w966344 (w063112.w733382 Z f)
theorem Loc.v908891 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') : Loc (v908891 Z Z') :=
  let ⟨_, hI⟩ := h
  let ⟨_, hI'⟩ := h'
  ⟨_, w063112.w020749 hI hI'⟩
theorem Loc.v361912 {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α => Z α ω := by
  have := Fintype.ofFinite σ
  choose I hI using h
  refine ⟨Finset.univ.biUnion I, fun ω ω' e => funext fun α => hI α fun n hn => e n ?_⟩
  exact Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hn⟩
theorem Loc.v328050 {Z : w131897 → Γ} (h : Loc Z) : (Set.range Z).Finite := by
  obtain ⟨I, hI⟩ := h
  refine (Set.finite_range fun x => Z (v973109 I x)).subset ?_
  rintro _ ⟨ω, rfl⟩
  exact ⟨w886509 I ω, w063112.w977548 hI ω⟩

theorem w651897 (g : w328301) (Z : w131897 → Γ) : Setoid.ker (w205776 g Z) = v973332.move g.1 (Setoid.ker Z) := rfl
theorem w787874 (I : Finset v642603) : Setoid.ker (w886509 I) = w253013 I := rfl
theorem w361524 {g : w328301} {Z : w131897 → Γ} : w205776 g Z = Z ↔ g ∈ w006465 (Setoid.ker Z) := by
  refine ⟨fun h ω => ?_, fun h => funext fun ω => ?_⟩
  · simpa using (congrFun h (g.1 ω)).symm
  · simpa using (h (g.1.symm ω)).symm

namespace w063112
theorem w514767 (g h : w328301) (Z : w131897 → Γ) : w205776 (g * h) Z = w205776 g (w205776 h Z) := rfl
theorem w099624 (g : w328301) (Z : w131897 → Γ) : w205776 g (w205776 g⁻¹ Z) = Z :=
  funext fun ω => congrArg Z (g.1.apply_symm_apply ω)

theorem w482408 {g : w328301} {I : Finset v642603} (hg : Renaming g.1 I) {Z : w131897 → Γ}
    (h : DependsOn Z (I : Set v642603)) : DependsOn (w205776 g Z) (I : Set v642603) :=
  fun _ _ e => h (w359708.w947243.1 (hg.v308409.2 _ _ (w359708.w947243.2 e)))

theorem w181075 {Z : w131897 → Γ} (h : Loc Z) (g : w328301) :
    ∃ I : Finset v642603, DependsOn Z (I : Set v642603) ∧ Renaming g.1 I := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨J, w513829⟩ := g.2
  exact ⟨I ∪ J, hI.mono (by simp), w513829.mono Finset.subset_union_right⟩

theorem w334028 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset v642603, DependsOn Z (I : Set v642603) ∧ DependsOn Z' (I : Set v642603) :=
  let ⟨I, hI⟩ := h.v908891 h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem w357407 (I : Finset v642603) : Measurable (w886509 I) :=
  Measurable.of_eval fun n => measurable_pi_apply n.1

theorem w629870 (I : Finset v642603) (x : w934409 I) :
    (w682678.map (w886509 I)).real {x} = 1 / Fintype.card (w934409 I) := by
  have h : w682678.map (w886509 I) = _ := Measure.infinitePi_map_restrict _
  rw [h, measureReal_def, Measure.pi_singleton]
  simp [ENNReal.toReal_prod]

theorem w836704 {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    w932335.v780494 (fun x => p (e x)) = w932335.v780494 p := by
  classical
  unfold w932335.v780494
  rw [Fintype.card_congr e]
  congr 2
  exact Finset.card_equiv e fun x => by simp
end w063112

theorem Loc.w205776 {Z : w131897 → Γ} (h : Loc Z) (g : w328301) : Loc (w205776 g Z) :=
  let ⟨I, hI, hg⟩ := w063112.w181075 h g
  ⟨I, w063112.w482408 hg hI⟩

theorem w432888 {A : w131897 → Prop} {I : Finset v642603} (h : DependsOn A (I : Set v642603)) : v780494 A = w631387 I A := by
  classical
  have e : {ω | A ω} = w886509 I ⁻¹' (Finset.univ.filter fun x => A (v973109 I x) : Finset (w063112.w934409 I)) := by
    ext ω
    simp [w063112.w977548 h]
  rw [v780494, e, ← map_measureReal_apply (w063112.w357407 I) MeasurableSet.of_discrete, ← sum_measureReal_singleton]
  simp only [w063112.w629870, Finset.sum_const, nsmul_eq_mul, mul_one_div]
  unfold w631387 w932335.v780494
  congr

theorem w428642 (g : w328301) {A : w131897 → Prop} (h : Loc A) : v780494 (w205776 g A) = v780494 A := by
  obtain ⟨I, hI, hg⟩ := w063112.w181075 h g
  let f : w063112.w934409 I → w063112.w934409 I := fun x => w886509 I (g.1.symm (v973109 I x))
  have inj : Function.Injective f := fun x y e => by
    have := hg.2 _ _ e
    rw [g.1.apply_symm_apply, g.1.apply_symm_apply] at this
    exact (w063112.w465715 I x).symm.trans (Eq.trans this (w063112.w465715 I y))
  rw [w432888 hI, w432888 (w063112.w482408 hg hI), w631387, w631387,
    ← w063112.w836704 (Equiv.ofBijective f inj.bijective_of_finite) fun x => A (v973109 I x)]
  exact congrArg w932335.v780494 (funext fun x => (w063112.w977548 hI _).symm)

namespace w063112
theorem w814336 (A : w131897 → Prop) : 0 ≤ v780494 A := measureReal_nonneg
theorem w019106 (A : w131897 → Prop) : v780494 A ≤ 1 := measureReal_le_one
theorem w262259 {A B : w131897 → Prop} (h : ∀ ω, A ω ↔ B ω) : v780494 A = v780494 B :=
  congrArg v780494 (funext fun ω => propext (h ω))
theorem w147101 {A : w131897 → Prop} (h : ∀ ω, A ω) : v780494 A = 1 := by
  rw [v780494, Set.eq_univ_of_forall (s := {ω | A ω}) h, probReal_univ]
theorem w030168 {A : w131897 → Prop} (h : ∀ ω, ¬ A ω) : v780494 A = 0 := by
  rw [v780494, Set.eq_empty_of_forall_notMem (s := {ω | A ω}) h, measureReal_empty]

theorem w794093 {A : w131897 → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  have e : {ω | A ω} = w886509 I ⁻¹' {x | A (v973109 I x)} := by
    ext ω
    simp [w977548 hI]
  exact e ▸ w357407 I MeasurableSet.of_discrete

theorem w712618 {A : w131897 → Prop} (h : Loc A) {ω : w131897} (hω : A ω) : 0 < v780494 A := by
  classical
  obtain ⟨I, hI⟩ := h
  rw [w432888 hI, w631387, w932335.v780494]
  refine div_pos (Nat.cast_pos.2 (Finset.card_pos.2 ⟨w886509 I ω, ?_⟩)) (Nat.cast_pos.2 Fintype.card_pos)
  simpa [w977548 hI] using hω

theorem w266787 {Z : w131897 → Γ} {A : w131897 → Prop} (w512847 : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, v780494 (fun ω => Z ω = c ∧ A ω) = v780494 A := by
  have e : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := by
    ext ω
    simpa using hs ω
  rw [v780494, e, measureReal_biUnion_finset]
  · rfl
  · exact fun c _ c' _ ne => Set.disjoint_left.2 fun ω h h' => ne (h.1.symm.trans h'.1)
  · exact fun c _ => w794093 ((w512847.v908891 hA).comp fun x => x.1 = c ∧ x.2)

open Classical in
theorem w744597 {Z : w131897 → Γ} (w512847 : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    v780494 (fun ω => P (Z ω)) = ∑ c ∈ s.filter P, v780494 fun ω => Z ω = c := by
  rw [← w266787 (A := fun ω => P (Z ω)) w512847 (w512847.comp P) (s := s.filter P) fun ω h => Finset.mem_filter.2 ⟨hs ω, h⟩]
  refine Finset.sum_congr rfl fun c hc => w262259 fun ω => ⟨And.left, fun e => ⟨e, ?_⟩⟩
  exact (e ▸ (Finset.mem_filter.1 hc).2 : P (Z ω))

theorem w620169 {Z : w131897 → Γ} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.v328050.toFinset, fun ω => by simp⟩

theorem w710407 {Z : w131897 → Γ} (w512847 : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, v780494 (fun ω => Z ω = c) = 1 := by
  have h := w266787 (A := fun _ => True) w512847 (w512847.comp fun _ => True) (s := s) fun ω _ => hs ω
  rw [w147101 fun _ => trivial] at h
  simpa using h

theorem w134808 [Fintype Γ] {E : w131897 → Γ} (h : w369767 E) (P : Γ → Prop) : v780494 (fun ω => P (E ω)) = w932335.v780494 P := by
  rw [w744597 h.1 P (s := Finset.univ) fun _ => Finset.mem_univ _, w932335.v780494]
  simp [h.2, div_eq_mul_inv]

theorem w473642 {A A' : w131897 → Prop} {I I' : Finset v642603} (h : DependsOn A (I : Set v642603))
    (h' : DependsOn A' (I' : Set v642603)) (hd : Disjoint I I') : v780494 (fun ω => A ω ∧ A' ω) = v780494 A * v780494 A' := by
  have coords : ProbabilityTheory.iIndepFun (fun n (ω : w131897) => ω n) w682678 :=
    ProbabilityTheory.iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have ind := (coords.indepFun_finset I I' hd measurable_pi_apply).measure_inter_preimage_eq_mul
    {x | A (v973109 I x)} {x | A' (v973109 I' x)} MeasurableSet.of_discrete MeasurableSet.of_discrete
  have e : (fun (ω : w131897) (n : I) => ω n) ⁻¹' {x | A (v973109 I x)} = {ω | A ω} :=
    Set.ext fun ω => (w977548 h ω).to_iff
  have e' : (fun (ω : w131897) (n : I') => ω n) ⁻¹' {x | A' (v973109 I' x)} = {ω | A' ω} :=
    Set.ext fun ω => (w977548 h' ω).to_iff
  rw [e, e'] at ind
  exact (congrArg ENNReal.toReal ind).trans ENNReal.toReal_mul
end w063112

end w357961.w080701
