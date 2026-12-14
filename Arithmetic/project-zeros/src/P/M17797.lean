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
  funext fun n => by simp [w886509, v973109, n.2]

theorem w977548 {Z : w131897 → Γ} {I : Finset v642603} (h : DependsOn Z (I : Set v642603)) (ω : w131897) :
    Z (v973109 I (w886509 I ω)) = Z ω :=
  h fun i hi => by simp [w886509, v973109, Finset.mem_coe.mp hi]

theorem w866709 (I : Finset v642603) : DependsOn (w886509 I) (I : Set v642603) :=
  fun _ _ h => funext fun n => h n n.2

theorem w977788 (I : Finset v642603) : Loc (w886509 I) := ⟨I, w866709 I⟩

theorem w366782 {Z : w131897 → Γ} {Z' : w131897 → Δ} {S : Set v642603} (h : DependsOn Z S)
    (h' : w704569 Z' Z) : DependsOn Z' S :=
  fun _ _ e => h' _ _ (h e)

theorem w020749 {Z : w131897 → Γ} {Z' : w131897 → Δ} {I I' : Finset v642603}
    (h : DependsOn Z (I : Set v642603)) (h' : DependsOn Z' (I' : Set v642603)) :
    DependsOn (v908891 Z Z') ((I ∪ I' : Finset v642603) : Set v642603) :=
  fun _ _ e => Prod.ext (h fun i hi => e i (by simp [hi])) (h' fun i hi => e i (by simp [hi]))

theorem w733382 (Z : w131897 → Γ) (f : Γ → Δ) : w704569 (fun ω => f (Z ω)) Z :=
  fun _ _ h => congrArg f h

theorem w016047 {Z : w131897 → Γ} {A : w131897 → Prop} (h : w704569 A Z) :
    ∃ P : Γ → Prop, A = fun ω => P (Z ω) :=
  ⟨fun c => ∃ ω, Z ω = c ∧ A ω, funext fun ω => propext
    ⟨fun hA => ⟨ω, rfl, hA⟩, fun ⟨ω', h₁, h₂⟩ => (h ω' ω h₁).mp h₂⟩⟩

theorem w514767 (g h : w328301) (Z : w131897 → Γ) : w205776 (g * h) Z = w205776 g (w205776 h Z) := rfl

theorem w099624 (g : w328301) (Z : w131897 → Γ) : w205776 g (w205776 g⁻¹ Z) = Z := by
  rw [← w514767, mul_inv_cancel]; rfl

private theorem w349138 {p : v642603 → Prop} {x y : w131897} :
    (fun n : {n // p n} => x n) = (fun n : {n // p n} => y n) ↔ ∀ n, p n → x n = y n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

theorem w482408 {g : w328301} {I : Finset v642603} (hg : Renaming g.1 I) {Z : w131897 → Γ}
    (h : DependsOn Z (I : Set v642603)) : DependsOn (w205776 g Z) (I : Set v642603) :=
  fun x y hxy => h (w349138.1 (hg.v308409.2 x y (w349138.2 hxy)))

theorem w181075 {Z : w131897 → Γ} (h : Loc Z) (g : w328301) :
    ∃ I : Finset v642603, DependsOn Z (I : Set v642603) ∧ Renaming g.1 I :=
  let ⟨J, w513829⟩ := h; let ⟨K, hK⟩ := g.2; ⟨J ∪ K, w513829.mono (by simp), hK.mono (by simp)⟩

theorem w334028 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset v642603, DependsOn Z (I : Set v642603) ∧ DependsOn Z' (I : Set v642603) :=
  let ⟨J, w513829⟩ := h; let ⟨K, hK⟩ := h'; ⟨J ∪ K, w513829.mono (by simp), hK.mono (by simp)⟩

theorem w357407 (I : Finset v642603) : Measurable (w886509 I) :=
  Measurable.of_eval fun _ => measurable_pi_apply _

theorem w629870 (I : Finset v642603) (x : w934409 I) :
    (w682678.map (w886509 I)).real {x} = 1 / Fintype.card (w934409 I) := by
  rw [show w682678.map (w886509 I) = Measure.pi fun n : I =>
    (PMF.uniformOfFintype (Fin (w855532.size (n : v642603)))).toMeasure from
      Measure.infinitePi_map_restrict _, measureReal_def, ← Set.univ_pi_singleton, Measure.pi_pi]
  simp [PMF.uniformOfFintype_apply, ENNReal.toReal_prod, Fintype.card_pi, Finset.prod_inv_distrib]

theorem w836704 {X Y : Type} [Fintype X] [Fintype Y] (e : X ≃ Y) (p : Y → Prop) :
    w932335.v780494 (fun x => p (e x)) = w932335.v780494 p := by
  classical simp [w932335.v780494, Fintype.card_congr e, Finset.card_equiv e (t := Finset.univ.filter p)]

theorem w814336 (A : w131897 → Prop) : 0 ≤ v780494 A := measureReal_nonneg

theorem w019106 (A : w131897 → Prop) : v780494 A ≤ 1 := measureReal_le_one

theorem w262259 {A B : w131897 → Prop} (h : ∀ ω, A ω ↔ B ω) : v780494 A = v780494 B :=
  congrArg v780494 (funext fun ω => propext (h ω))

theorem w147101 {A : w131897 → Prop} (h : ∀ ω, A ω) : v780494 A = 1 := by simp [v780494, h]

theorem w030168 {A : w131897 → Prop} (h : ∀ ω, ¬ A ω) : v780494 A = 0 := by simp [v780494, h]

end w063112

theorem w736670 {Z : w131897 → Γ} {I : Finset v642603} :
    DependsOn Z (I : Set v642603) ↔ v973332.w662836 (Setoid.ker Z) I :=
  ⟨fun h _ _ e => h fun i hi => congrFun e ⟨i, hi⟩, fun h _ _ e => h (funext fun n => e n n.2)⟩

theorem Loc.w966344 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : w704569 Z' Z) : Loc Z' :=
  let ⟨I, hI⟩ := h; ⟨I, w063112.w366782 hI h'⟩

theorem Loc.comp {Z : w131897 → Γ} (h : Loc Z) (f : Γ → Δ) : Loc (f ∘ Z) :=
  h.w966344 (w063112.w733382 Z f)

theorem Loc.v908891 {Z : w131897 → Γ} {Z' : w131897 → Δ} (h : Loc Z) (h' : Loc Z') : Loc (v908891 Z Z') :=
  let ⟨I, hI⟩ := h; let ⟨I', hI'⟩ := h'; ⟨I ∪ I', w063112.w020749 hI hI'⟩

theorem Loc.v361912 {σ : Type} [Finite σ] {Γ : σ → Type} {Z : ∀ α, w131897 → Γ α} (h : ∀ α, Loc (Z α)) :
    Loc fun ω α => Z α ω := by
  classical
  have := Fintype.ofFinite σ
  choose I hI using h
  exact ⟨Finset.univ.biUnion I, fun x y e => funext fun α => hI α fun i hi =>
    e i (Finset.mem_biUnion.2 ⟨α, Finset.mem_univ α, hi⟩)⟩

theorem Loc.v328050 {Z : w131897 → Γ} (h : Loc Z) : (Set.range Z).Finite :=
  let ⟨I, hI⟩ := h
  (Set.finite_range fun x : w063112.w934409 I => Z (v973109 I x)).subset
    (Set.range_subset_iff.2 fun ω => ⟨w886509 I ω, w063112.w977548 hI ω⟩)

theorem w651897 (g : w328301) (Z : w131897 → Γ) : Setoid.ker (w205776 g Z) = v973332.move g.1 (Setoid.ker Z) := rfl

theorem w787874 (I : Finset v642603) : Setoid.ker (w886509 I) = w253013 I := rfl

theorem w361524 {g : w328301} {Z : w131897 → Γ} : w205776 g Z = Z ↔ g ∈ w006465 (Setoid.ker Z) :=
  ⟨fun h ω => Setoid.ker_def.2 <| Eq.symm <| by simpa [w205776] using congrFun h (g.1 ω),
    fun h => funext fun ω => by simpa [w205776] using (Setoid.ker_def.1 (h (g.1.symm ω))).symm⟩

theorem Loc.w205776 {Z : w131897 → Γ} (h : Loc Z) (g : w328301) : Loc (w205776 g Z) :=
  (w063112.w181075 h g).imp fun _ h => w063112.w482408 h.2 h.1

theorem w432888 {A : w131897 → Prop} {I : Finset v642603} (h : DependsOn A (I : Set v642603)) :
    v780494 A = w631387 I A := by
  classical rw [v780494, w631387, w932335.v780494, show {ω | A ω} = w886509 I ⁻¹' ↑({x | A (v973109 I x)} : Finset _)
    by ext ω; simp [w063112.w977548 h ω],
    ← map_measureReal_apply (w063112.w357407 I) (Set.toFinite _).measurableSet,
    ← sum_measureReal_singleton]
  simp only [w063112.w629870, Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem w428642 (g : w328301) {A : w131897 → Prop} (h : Loc A) : v780494 (w205776 g A) = v780494 A := by
  open w063112 in
  obtain ⟨I, hAI, hg⟩ := w181075 h g
  let e : w934409 I → w934409 I := fun x => w205776 g (w886509 I) (v973109 I x)
  have he : Function.Surjective e := fun y => ⟨w886509 I ((g : Equiv.Perm w131897) (v973109 I y)), by
    change w205776 g (w886509 I) (v973109 I (w886509 I _)) = y
    rw [w977548 (w482408 hg (w866709 I))]; simp [w205776, w465715]⟩
  rw [w432888 (w482408 hg hAI), w432888 hAI, w631387, w631387, ← w836704
    (.ofBijective e ⟨Finite.injective_iff_surjective.mpr he, he⟩) fun y => A (v973109 I y)]
  exact congrArg _ (funext fun x => (w977548 hAI _).symm)

namespace w063112

theorem w794093 {A : w131897 → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  convert w357407 I (Set.toFinite {x | A (v973109 I x)}).measurableSet
  exact Set.ext fun ω => by simp [w977548 hI ω]

theorem w712618 {A : w131897 → Prop} (h : Loc A) {ω : w131897} (hω : A ω) : 0 < v780494 A := by
  obtain ⟨I, hI⟩ := h
  rw [w432888 hI, w631387, w932335.v780494]
  refine div_pos ?_ (by exact_mod_cast Fintype.card_pos_iff.mpr ⟨w886509 I ω⟩)
  exact_mod_cast Finset.card_pos.mpr ⟨w886509 I ω, by simp [w977548 hI ω, hω]⟩

theorem w266787 {Z : w131897 → Γ} {A : w131897 → Prop} (w512847 : Loc Z) (hA : Loc A) {s : Finset Γ}
    (hs : ∀ ω, A ω → Z ω ∈ s) : ∑ c ∈ s, v780494 (fun ω => Z ω = c ∧ A ω) = v780494 A := by
  have hU : {ω | A ω} = ⋃ c ∈ s, {ω | Z ω = c ∧ A ω} := Set.ext fun ω => by simpa using hs ω
  simp only [v780494]
  rw [hU, measureReal_biUnion_finset _ fun c _ =>
    w794093 (A := fun ω => Z ω = c ∧ A ω) ((w512847.v908891 hA).comp fun p => p.1 = c ∧ p.2)]
  exact fun c _ d _ hcd => Set.disjoint_left.mpr fun ω h h' => hcd (h.1.symm.trans h'.1)

open Classical in
theorem w744597 {Z : w131897 → Γ} (w512847 : Loc Z) (P : Γ → Prop) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    v780494 (fun ω => P (Z ω)) = ∑ c ∈ s.filter P, v780494 fun ω => Z ω = c := by
  rw [← w266787 w512847 (A := fun ω => P (Z ω)) (w512847.comp P) (s := s.filter P)
    fun ω h => Finset.mem_filter.mpr ⟨hs ω, h⟩]
  refine Finset.sum_congr rfl fun c hc => w262259 fun ω => ?_
  exact ⟨And.left, fun h => ⟨h, h ▸ (Finset.mem_filter.mp hc).2⟩⟩

theorem w620169 {Z : w131897 → Γ} (h : Loc Z) : ∃ s : Finset Γ, ∀ ω, Z ω ∈ s :=
  ⟨h.v328050.toFinset, fun ω => by simp⟩

theorem w710407 {Z : w131897 → Γ} (w512847 : Loc Z) {s : Finset Γ} (hs : ∀ ω, Z ω ∈ s) :
    ∑ c ∈ s, v780494 (fun ω => Z ω = c) = 1 := by
  simpa [w147101] using
    w266787 w512847 (A := fun _ => True) (w512847.comp fun _ => True) fun ω _ => hs ω

theorem w134808 [Fintype Γ] {E : w131897 → Γ} (h : w369767 E) (P : Γ → Prop) :
    v780494 (fun ω => P (E ω)) = w932335.v780494 P := by
  rw [w744597 h.1 P fun _ => Finset.mem_univ _]
  simp only [h.2, Finset.sum_const, nsmul_eq_mul, w932335.v780494, mul_one_div]

theorem w473642 {A A' : w131897 → Prop} {I I' : Finset v642603}
    (h : DependsOn A (I : Set v642603)) (h' : DependsOn A' (I' : Set v642603)) (hd : Disjoint I I') :
    v780494 (fun ω => A ω ∧ A' ω) = v780494 A * v780494 A' := by
  have hind : ProbabilityTheory.IndepFun (w886509 I) (w886509 I') w682678 := by
    have : ProbabilityTheory.iIndepFun (fun n (ω : w131897) => id (ω n)) w682678 := by
      unfold w682678; exact ProbabilityTheory.iIndepFun_infinitePi fun _ => measurable_id
    exact this.indepFun_finset I I' hd fun n => measurable_pi_apply n
  have hpre {B : w131897 → Prop} {J : Finset v642603} (hB : DependsOn B (J : Set v642603)) :
      {ω | B ω} = w886509 J ⁻¹' {x | B (v973109 J x)} := by
    ext ω; simp [w977548 hB ω]
  simp only [v780494, Measure.real, Set.ofPred_and, hpre h, hpre h']
  rw [hind.measure_inter_preimage_eq_mul _ _ (Set.toFinite _).measurableSet
    (Set.toFinite _).measurableSet, ENNReal.toReal_mul]

end w063112

end w357961.w080701
