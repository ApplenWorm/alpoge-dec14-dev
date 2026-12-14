module
public import P.M94844

@[expose] public section

noncomputable section
namespace w387988.w430892.w785084
open Module

variable {E L : Type} [Field E] [Field L] [Algebra E L] {g : ℕ} (w : Derivation E L L →ₗ[L] (Fin g → L))

theorem w541454 (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D u : Derivation E L L} (hs : ∃ s : Derivation E L L, (fun i => D (w u i)) = w s) :
    ∃ s : Derivation E L L, (fun i => u (w D i)) = w s := by
  obtain ⟨s, hs⟩ := hs
  refine ⟨s - ⁅D, u⁆, funext fun i => ?_⟩
  have h1 := hC D u i
  have h2 : D (w u i) = w s i := congrFun hs i
  rw [map_sub, Pi.sub_apply, ← h1, ← h2]
  ring

theorem w101723 (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D : Derivation E L L} :
    w243684 (⇑w) D ↔ ∀ t : Derivation E L L, ∃ s : Derivation E L L, (fun i => t (w D i)) = w s :=
  ⟨fun hD t => w541454 w hC (hD t), fun hD u => w541454 w hC (hD u)⟩

theorem w777529 (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    {D u s : Derivation E L L} (hD : w243684 (⇑w) D) (hu : w243684 (⇑w) u)
    (hs : (fun i => D (w u i)) = w s) : w243684 (⇑w) s := by
  rw [w101723 w hC] at hu ⊢
  intro t
  obtain ⟨s1, h1⟩ := hu t
  obtain ⟨s2, h2⟩ := hD s1
  obtain ⟨w624511, h3⟩ := hu ⁅t, D⁆
  refine ⟨s2 + w624511, funext fun i => ?_⟩
  have e1 : t (w u i) = w s1 i := congrFun h1 i
  have e2 : D (w s1 i) = w s2 i := congrFun h2 i
  have w694113 : ⁅t, D⁆ (w u i) = w w624511 i := congrFun h3 i
  have w410163 : D (w u i) = w s i := congrFun hs i
  rw [map_add, Pi.add_apply, ← w410163, ← e2, ← e1, ← w694113, Derivation.commutator_apply]
  ring

def v836133 : Submodule L (Derivation E L L) where
  carrier := {D | w243684 (⇑w) D}
  add_mem' {D D'} hD hD' u := by
    obtain ⟨s, hs⟩ := hD u
    obtain ⟨s', hs'⟩ := hD' u
    exact ⟨s + s', funext fun i => by simp [← congrFun hs i, ← congrFun hs' i]⟩
  zero_mem' u := ⟨0, funext fun i => by simp⟩
  smul_mem' f D hD u := by
    obtain ⟨s, hs⟩ := hD u
    exact ⟨f • s, funext fun i => by simp [← congrFun hs i]⟩

theorem w323766 [CharZero E] [IsAlgClosed E]
    (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    (w986768 : ∀ (C : IntermediateField E L) (s : L) (μ : Fin g → C),
      (∀ v : Derivation C L L, v s = ∑ i, μ i • w (v.restrictScalars E) i) → ∀ v : Derivation C L L, v s = 0)
    (C : IntermediateField E L) (hN : ∀ D : Derivation E L L, w243684 (⇑w) D ↔ ∀ f ∈ C, D f = 0)
    (w357194 : ∀ f, (∀ D : Derivation E L L, w243684 (⇑w) D → D f = 0) → f ∈ C) :
    w405644 (⇑w) (w243684 (⇑w)) := by
  classical
  obtain ⟨W, hW⟩ : ∃ W : Submodule L (Fin g → L), W = (v836133 w).map w := ⟨_, rfl⟩
  have w413239 : ∀ x, x ∈ W ↔ ∃ D : Derivation E L L, w243684 (⇑w) D ∧ w D = x := by
    intro x
    rw [hW]
    exact Submodule.mem_map
  have hstab : ∀ D : Derivation E L L, w243684 (⇑w) D → ∀ x ∈ W, (fun i => D (x i)) ∈ W := by
    intro D hD x hx
    obtain ⟨u, hu, rfl⟩ := (w413239 x).1 hx
    obtain ⟨s, hs⟩ := hD u
    exact (w413239 _).2 ⟨s, w777529 w hC hD hu hs, hs.symm⟩
  obtain ⟨m, e, σ, he, hδ, w477261⟩ := w671996.w131125 W
  have heC : ∀ s a, e s a ∈ C := fun s a =>
    w357194 _ fun D hD => w196361.w090181 he hδ w477261 D (hstab D hD) s a
  have w225853 : ∀ (D' : Derivation E C C) (t : Fin m) (j : Fin g), D' ⟨e t j, heC t j⟩ = 0 := by
    intro D' t j
    obtain ⟨w063846, w378312⟩ := w671996.w924966 (K := L) D'
    obtain ⟨w967907, w746533⟩ : ∃ f : Fin g → C, ∀ a,
        f a = (if a = j then 1 else 0) - ∑ s, if a = σ s then (⟨e s j, heC s j⟩ : C) else 0 := ⟨_, fun _ => rfl⟩
    obtain ⟨μ, hμ⟩ : ∃ f : Fin g → C, ∀ a,
        f a = ∑ s, if a = σ s then D' ⟨e s j, heC s j⟩ else 0 := ⟨_, fun _ => rfl⟩
    have w483123 : ∀ a, D' (w967907 a) = -μ a := by
      intro a
      rw [w746533, hμ, map_sub, map_sum]
      simp only [apply_ite D', D'.map_one_eq_zero, map_zero, ite_self, zero_sub]
    have w629422 : ∀ x ∈ W, ∑ a, algebraMap C L (w967907 a) * x a = 0 := by
      intro x hx
      have hxj := congrFun (w477261 x hx) j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hxj
      simp only [w746533, map_sub, map_sum, apply_ite (algebraMap C L), map_one, map_zero, sub_mul,
        Finset.sum_sub_distrib, Finset.sum_mul, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
      rw [Finset.sum_comm]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, IntermediateField.algebraMap_apply]
      rw [sub_eq_zero, hxj]
      exact Finset.sum_congr rfl fun s _ => mul_comm _ _
    obtain ⟨s0, hs0⟩ : ∃ s0 : L, s0 = ∑ a, algebraMap C L (w967907 a) * w w063846 a := ⟨_, rfl⟩
    have key : ∀ v : Derivation C L L, v s0 = ∑ a, μ a • w (v.restrictScalars E) a := by
      intro v
      set w694725 : Derivation E L L := v.restrictScalars E with w357609
      have w402475 : ∀ f ∈ C, w694725 f = 0 := fun f hf => v.map_algebraMap ⟨f, hf⟩
      have w974297 : w243684 (⇑w) w694725 := (hN w694725).2 w402475
      have w751357 : w243684 (⇑w) ⁅w694725, w063846⁆ := (hN _).2 fun f hf => by
        rw [Derivation.commutator_apply, w402475 f hf, map_zero, sub_zero]
        have : w063846 f = algebraMap C L (D' ⟨f, hf⟩) := w378312 ⟨f, hf⟩
        rw [this]
        exact w402475 _ (SetLike.coe_mem _)
      have hw1 := w629422 _ ((w413239 _).2 ⟨w694725, w974297, rfl⟩)
      have w503105 := w629422 _ ((w413239 _).2 ⟨_, w751357, rfl⟩)
      have w167635 : ∀ a, v (algebraMap C L (w967907 a) * w w063846 a) =
          w063846 (algebraMap C L (w967907 a) * w w694725 a) + μ a • w w694725 a +
            algebraMap C L (w967907 a) * w ⁅w694725, w063846⁆ a := by
        intro a
        have hc : v (w w063846 a) - w063846 (w w694725 a) = w ⁅w694725, w063846⁆ a := hC w694725 w063846 a
        have hl : w063846 (algebraMap C L (w967907 a)) = -algebraMap C L (μ a) := by rw [w378312, w483123, map_neg]
        rw [Derivation.leibniz, Derivation.leibniz, v.map_algebraMap, hl, ← hc]
        simp only [smul_eq_mul]
        rw [Algebra.smul_def]
        ring
      rw [hs0, map_sum, Finset.sum_congr rfl fun a _ => w167635 a, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← map_sum, hw1, w503105, map_zero, zero_add, add_zero]
    have h0 := w986768 C s0 μ key
    obtain ⟨D, hD, w739702⟩ := (w413239 _).1 (he t)
    obtain ⟨v, w573381⟩ := w671996.w141057 (C := C) D (fun f => (hN D).1 hD _ f.2)
    have w889214 : v.restrictScalars E = D := Derivation.ext fun x => w573381 x
    have h1 := h0 v
    rw [key, w889214] at h1
    have hsum : ∑ a, μ a • w D a = algebraMap C L (D' ⟨e t j, heC t j⟩) := by
      have w681963 : ∀ a, w D a = e t a := fun a => congrFun w739702 a
      simp only [w681963, hμ, Finset.sum_smul, ite_smul, zero_smul]
      rw [Finset.sum_comm]
      simp [Finset.sum_ite_eq', hδ, Algebra.smul_def]
    rw [hsum] at h1
    exact (algebraMap C L).injective (h1.trans (map_zero _).symm)
  choose e' w681963 using fun s a => w196361.w785329 (C := C)
    (w671996.w832477 (K := C) fun D' => w225853 D' s a)
  have hee : ∀ s, (fun a => algebraMap E L (e' s a)) = e s := fun s => funext fun a => by
    rw [IsScalarTower.algebraMap_apply E C L, w681963]
    rfl
  refine ⟨m, e', fun t => ⟨?_, fun ht => ?_⟩⟩
  · rintro ⟨D, hD, rfl⟩
    have ht := w477261 _ ((w413239 _).2 ⟨D, hD, rfl⟩)
    rw [ht]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, hee s⟩)
  · have hle : Submodule.span L (Set.range fun j a => algebraMap E L (e' j a)) ≤ W := by
      rw [Submodule.span_le]
      rintro _ ⟨s, rfl⟩
      show (fun a => algebraMap E L (e' s a)) ∈ (W : Set (Fin g → L))
      rw [hee s]
      exact he s
    exact (w413239 t).1 (hle ht)

theorem w019569 [CharZero E] [IsAlgClosed E]
    (hC : ∀ (t u : Derivation E L L) (i : Fin g), t (w u i) - u (w t i) = w ⁅t, u⁆ i)
    (w986768 : ∀ (C : IntermediateField E L) (s : L) (μ : Fin g → C),
      (∀ v : Derivation C L L, v s = ∑ i, μ i • w (v.restrictScalars E) i) → ∀ v : Derivation C L L, v s = 0) :
    ∃ Y : Finset L, (∀ s : L ≃+* L, (∀ D, ∃ D', (fun i => s (w D i)) = w D') → ∀ y ∈ Y, s y = y) ∧
      ∀ μ : Fin g → E, (∀ v : Fin g → E, (∃ D, w D = fun i => algebraMap E L (v i)) → ∑ i, μ i * v i = 0) →
        ∃ (N : ℕ) (t y : Fin N → L), (∀ j, IsAlgebraic (IntermediateField.adjoin E (Y : Set L)) (t j) ∧
          IsAlgebraic (IntermediateField.adjoin E (Y : Set L)) (y j)) ∧
          ∀ D, ∑ i, μ i • w D i = ∑ j, t j * D (y j) := by
  classical
  obtain ⟨m, e, σ, he, hδ, w477261⟩ := w671996.w131125 (LinearMap.range w)
  set Y : Finset L := Finset.univ.image fun p : Fin m × Fin g => e p.1 p.2
  have w925119 : ∀ s a, e s a ∈ Y := fun s a => Finset.mem_image.2 ⟨(s, a), Finset.mem_univ _, rfl⟩
  refine ⟨Y, ?_, ?_⟩
  · intro τ hτ y hy
    obtain ⟨⟨s, a⟩, -, rfl⟩ := Finset.mem_image.1 hy
    obtain ⟨D, hD⟩ := he s
    obtain ⟨D', hD'⟩ := hτ D
    have hmem : (fun i => τ (e s i)) ∈ LinearMap.range w := ⟨D', by rw [← hD', hD]⟩
    have h := congrFun (w477261 _ hmem) a
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hδ, apply_ite τ, map_one, map_zero, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
    exact h
  · intro μ hμ
    have hst : ∀ D : Derivation E L L, w243684 (⇑w) D ↔ ∀ s a, D (e s a) = 0 := by
      intro D
      constructor
      · intro hD
        refine w196361.w090181 he hδ w477261 D ?_
        rintro x ⟨u, rfl⟩
        obtain ⟨s, hs⟩ := hD u
        exact ⟨s, hs.symm⟩
      · intro hD u
        obtain ⟨s, hs⟩ := w196361.w061880 he w477261 D hD (LinearMap.mem_range_self _ u)
        exact ⟨s, hs.symm⟩
    set F := IntermediateField.adjoin E (Y : Set L)
    haveI : CharZero F := charZero_of_injective_algebraMap (algebraMap E F).injective
    have w013210 : ∀ s a, e s a ∈ F := fun s a => IntermediateField.subset_adjoin E _ (w925119 s a)
    have w216356 : ∀ D : Derivation E L L, w243684 (⇑w) D ↔ ∀ y ∈ Y, D y = 0 := by
      intro D
      rw [hst]
      constructor
      · intro hD y hy
        obtain ⟨⟨s, a⟩, -, rfl⟩ := Finset.mem_image.1 hy
        exact hD s a
      · intro hD s a
        exact hD _ (w925119 s a)
    let C : IntermediateField E L := (algebraicClosure F L).restrictScalars E
    have hN : ∀ D : Derivation E L L, w243684 (⇑w) D ↔ ∀ f ∈ C, D f = 0 := by
      intro D
      rw [w216356]
      constructor
      · intro hD f hf
        rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff] at hf
        exact w671996.w715105 D (S := (Y : Set L)) hD hf
      · intro hD y hy
        apply hD
        rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
        exact isAlgebraic_algebraMap (⟨y, IntermediateField.subset_adjoin E _ hy⟩ : F)
    have w357194 : ∀ f, (∀ D : Derivation E L L, w243684 (⇑w) D → D f = 0) → f ∈ C := by
      intro f hf
      rw [IntermediateField.mem_restrictScalars, mem_algebraicClosure_iff]
      refine w671996.w832477 fun D => ?_
      refine hf (D.restrictScalars E) ((w216356 _).2 fun y hy => ?_)
      exact D.map_algebraMap ⟨y, IntermediateField.subset_adjoin E _ hy⟩
    obtain ⟨m', c, hc⟩ := w323766 w hC w986768 C hN w357194
    let φ : (Fin g → L) →ₗ[L] L := ∑ i, algebraMap E L (μ i) • LinearMap.proj i
    have hφ : ∀ x, φ x = ∑ i, μ i • x i := fun x => by
      simp [φ, Algebra.smul_def]
    have w579418 : ∀ D, w243684 (⇑w) D → ∑ i, μ i • w D i = 0 := by
      intro D hD
      have hle : Submodule.span L (Set.range fun j a => algebraMap E L (c j a)) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        obtain ⟨w665140, -, w319989⟩ := (hc _).2 (Submodule.subset_span ⟨j, rfl⟩)
        have h := hμ (c j) ⟨w665140, w319989⟩
        change φ _ = 0
        rw [hφ]
        simp only [Algebra.smul_def, ← map_mul, ← map_sum, h, map_zero]
      have h := hle ((hc (w D)).1 ⟨D, hD, rfl⟩)
      rw [LinearMap.mem_ker, hφ] at h
      exact h
    obtain ⟨N, y, hy⟩ : ∃ (N : ℕ) (y : Fin N → F), IsTranscendenceBasis E y := by
      have hgen : IntermediateField.adjoin E
          (Set.range fun p : (Y : Set L) => (⟨p, IntermediateField.subset_adjoin E _ p.2⟩ : F)) = ⊤ := by
        apply F.lift_injective
        rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
        refine congrArg (IntermediateField.adjoin E) ?_
        ext x
        constructor
        · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
          exact p.2
        · intro hx
          exact ⟨_, ⟨⟨x, hx⟩, rfl⟩, rfl⟩
      exact w671996.w741882 (C := F) (K := F) hgen
    obtain ⟨b, hb⟩ := w671996.w996701 (K := L) hy
    choose u hu using fun j => w671996.v883496 (K := L) (b j)
    have huy : ∀ j k, u j (y k : L) = if j = k then 1 else 0 := fun j k => by
      rw [← hb j k, ← hu j]
      rfl
    have w728535 : ∀ D : Derivation E L L, (∀ k, D (y k : L) = 0) → w243684 (⇑w) D := by
      intro D hD
      rw [hst]
      intro s a
      have h := w671996.w715105 (D.compAlgebraMap F) (S := Set.range y)
        (x := ⟨e s a, w013210 s a⟩) (by rintro _ ⟨k, rfl⟩; exact hD k) (hy.isAlgebraic_field.isAlgebraic _)
      simpa [Derivation.compAlgebraMap_apply] using h
    refine ⟨N, fun j => ∑ i, μ i • w (u j) i, fun j => (y j : L), fun j => ⟨?_, ?_⟩, fun D => ?_⟩
    · refine w671996.w832477 (E := F) fun D => ?_
      set w939101 : Derivation E L L := D.restrictScalars E
      have w215061 : ∀ k, w939101 (y k : L) = 0 := fun k => D.map_algebraMap (y k)
      have w751357 : w243684 (⇑w) ⁅w939101, u j⁆ := w728535 _ fun k => by
        rw [Derivation.commutator_apply, huy, w215061, map_zero, sub_zero]
        split_ifs <;> simp
      have h1 := w579418 w939101 (w728535 w939101 w215061)
      have h2 := w579418 _ w751357
      show w939101 (∑ i, μ i • w (u j) i) = 0
      have h4 : ∀ i, w939101 (μ i • w (u j) i) = μ i • (u j (w w939101 i)) + μ i • w ⁅w939101, u j⁆ i := fun i => by
        rw [Derivation.map_smul, ← smul_add]
        congr 1
        rw [← hC w939101 (u j) i]
        ring
      rw [map_sum, Finset.sum_congr rfl fun i _ => h4 i, Finset.sum_add_distrib, h2, add_zero]
      have h3 : ∑ i, μ i • u j (w w939101 i) = u j (∑ i, μ i • w w939101 i) := by
        rw [map_sum]
        simp only [Derivation.map_smul]
      rw [h3, h1, map_zero]
    · exact isAlgebraic_algebraMap (y j)
    · set D' : Derivation E L L := D - ∑ j, D (y j : L) • u j with hD'
      have w675526 : ∀ k, D' (y k : L) = 0 := fun k => by
        simp [hD', huy]
      have h := w579418 D' (w728535 D' w675526)
      have hw : w D' = w D - ∑ j, D (y j : L) • w (u j) := by
        rw [hD', map_sub, map_sum]
        simp only [map_smul]
      rw [hw] at h
      simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_sub,
        Finset.sum_sub_distrib] at h
      rw [sub_eq_zero] at h
      rw [h]
      simp only [Finset.smul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      simp only [Algebra.smul_def]
      ring

end w387988.w430892.w785084
