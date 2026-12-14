import P.M29088

noncomputable section
namespace w439130.v240138
open w563048.V Module IsLocalRing w961285
open scoped Classical

theorem v220345 (h : w858297) : Lift := by
  intro K L _ _ _ _ _ _ W hW f m Q ν c S hS w962639 hd y hy
  obtain ⟨w674330, w399631, hV, -, -⟩ := h.basic K L W hW
  have w514551 : ∀ V : v005280 L W, w523590 (ResidueField W) V.v760515 := fun V => (hV V).1
  have hfin := (h.closure K L W hW f ν.tr).1
  have := hfin.fintype
  obtain ⟨hg, huniq, w795580, -⟩ := h.exact K L W hW f m Q ν
  obtain ⟨e, -, w477261, hind, hmem⟩ := h.lattice K L W hW f ν.tr (w169090 c.D) inferInstance
  have he : ∀ i, e i ∈ w169090 c.D ∧ ∀ V ∈ w037300 W f, e i ∈ V.V := fun i =>
    (hmem _).1 ⟨Pi.single i 1, fun j => by
      rw [Pi.single_apply]; split_ifs
      exacts [one_mem _, zero_mem _], by simp [Pi.single_apply]⟩
  have hgl : ∀ i, c.w650763 fun V => V.v040221 (e i) := fun i =>
    (((h.sections K L W hW f ν.tr).1 c).2 _ (he i).1 (he i).2).2
  have ht : ∀ b : v782116 L W, b.1 ∈ w037300 W f → b.1.v040221 (c.t (b.v807956 f)) ≠ 0 := fun b hb =>
    b.1.w341591.2 (c.unit b hb)
  have pick : ∀ O : ν.N.image fun b => b.v807956 f, ∃ τ ∈ ν.N, ∃ σ ∈ ν.N, τ.v807956 f = O ∧ σ.v807956 f = O ∧ τ ≠ σ ∧
      τ.1 ∉ S := by
    rintro ⟨O, hO⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨b', hb', ne, eq⟩ := ν.pair b hb
    by_cases s : b.1 ∈ S
    · exact ⟨b', hb', b, hb, eq, rfl, ne, fun s' => ne (w962639 _ hb' _ hb s' s eq)⟩
    · exact ⟨b, hb, b', hb', rfl, eq, ne.symm, s⟩
  choose τ w588336 σ w563784 w875748 w530884 ne τS using pick
  let val : ∀ b ∈ ν.N, (∀ V : w037300 W f, w169090 (c.E V.1)) →ₗ[ResidueField W] ResidueField W := fun b hb =>
    v080867 (c.E b.1) b.2 _ (ht b (ν.on b hb)) (c.closed b (ν.on b hb)) ∘ₗ
      LinearMap.proj (φ := fun V : w037300 W f => w169090 (c.E V.1)) ⟨b.1, ν.on b hb⟩
  let δ := LinearMap.pi fun O => val _ (w588336 O) - val _ (w563784 O)
  have ker : ∀ z (hz : c.w650763 z), δ (fun V => ⟨z V.1, hz.1 V.1 V.2⟩) = 0 := fun z hz => funext fun O =>
    sub_eq_zero.2 (hz.2 _ _ (ν.on _ (w588336 O)) (ν.on _ (w563784 O)) ((w875748 O).trans (w530884 O).symm))
  have surj : Function.Surjective δ := fun a => by
    let w : v782116 L W → ResidueField W := Function.extend τ a 0
    have inj : Function.Injective τ := fun O O' e => Subtype.ext (by rw [← w875748, e, w875748])
    have w247127 : ∀ O, w (τ O) = a O := inj.extend_apply a 0
    have w579066 : ∀ b, (¬ ∃ O, τ O = b) → w b = 0 := fun b hb => Function.extend_apply' _ _ _ hb
    have : ∀ V : w037300 W f, ∃ z ∈ w169090 (c.E V.1), ∀ P ∈ v288850 ν.N V.1,
        P.ev (z / V.1.v040221 (c.t (v782116.v807956 ⟨V.1, P⟩ f))) = w ⟨V.1, P⟩ := fun V => by
      by_cases s : V.1 ∈ S
      · refine ⟨0, zero_mem _, fun P _ => ?_⟩
        rw [w579066 _ fun ⟨O, e⟩ => τS O (by rw [e]; exact s)]
        exact P.w362701 (by simp)
      · exact w620169 h.w515110 _ _ _ (fun P => ht ⟨V.1, P⟩ V.2) (fun P => c.closed ⟨V.1, P⟩ V.2)
          (le_trans (add_le_add_right (w597778 ν V.1) _) (hd V.1 V.2 s)) fun P => w ⟨V.1, P⟩
    choose z hz hw using this
    refine ⟨fun V => ⟨z V, hz V⟩, funext fun O => ?_⟩
    have e1 := hw ⟨_, ν.on _ (w588336 O)⟩ (τ O).2 (w324934.2 (w588336 O))
    have e2 := hw ⟨_, ν.on _ (w563784 O)⟩ (σ O).2 (w324934.2 (w563784 O))
    have w694113 := w579066 (σ O) fun ⟨O', e⟩ => ne O (by
      rw [← e, show O' = O from Subtype.ext (by rw [← w875748, e, w530884])])
    exact (congrArg₂ (· - ·) (e1.trans (w247127 O)) (e2.trans w694113)).trans (sub_zero _)
  have card : ν.N.card ≤ 2 * Fintype.card (ν.N.image fun b => b.v807956 f) := by
    refine le_trans (Finset.card_le_card (t := Finset.univ.image τ ∪ Finset.univ.image σ) fun b hb => ?_)
      ((Finset.card_union_le _ _).trans (by
        rw [two_mul]; exact add_le_add Finset.card_image_le Finset.card_image_le))
    let O : ν.N.image fun b => b.v807956 f := ⟨b.v807956 f, Finset.mem_image_of_mem _ hb⟩
    rcases (huniq _ _ (ν.on _ (w588336 O)) (ν.on _ (w563784 O)) ((w875748 O).trans (w530884 O).symm) (ne O)).2 b (ν.on b hb) (w875748 O)
      with e | e
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨O, Finset.mem_univ _, e.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨O, Finset.mem_univ _, e.symm⟩)
  have dim : finrank (ResidueField W) (∀ V : w037300 W f, w169090 (c.E V.1)) ≤
      finrank K (w169090 c.D) + Fintype.card (ν.N.image fun b => b.v807956 f) := by
    have e1 := w199792 c.D
    have e2 := w795580 c
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype] at e2 hg
    have w694113 : ∑ V : w037300 W f, (2 * (v750528 (c.E V.1) : ℤ) + (2 * V.1.g - 2)) =
        ∑ V : w037300 W f, 2 * (c.E V.1).degree := Finset.sum_congr rfl fun V _ => by
      have := (h.w515110 _ V.1.v760515).1 (c.E V.1) (by
        by_cases s : V.1 ∈ S
        · have := (hS _ s).1
          rw [(hS _ s).2, map_zero]
          unfold v005280.g at this
          omega
        · have := hd _ V.2 s
          unfold v005280.g w984841.v259673 at this
          omega)
      unfold v005280.g
      omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum] at w694113
    rw [finrank_pi_fintype]
    unfold v750528 at e1 w694113
    omega
  have := w235068 δ surj (fun i V => ⟨V.1.v040221 (e i), (hgl i).1 V.1 V.2⟩)
    (LinearIndependent.of_comp (LinearMap.pi fun V : w037300 W f => (w169090 (c.E V.1)).subtype ∘ₗ
      LinearMap.proj (φ := fun V : w037300 W f => w169090 (c.E V.1)) V) hind) (fun i => ker _ (hgl i)) dim (ker y hy)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
  choose a' ha' using fun i => residue_surjective (a i)
  refine ⟨∑ i, (a' i : K) • e i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i).1, fun V hV => ?_⟩
  obtain ⟨e1, e2⟩ := w503447 V e (fun i => (he i).2 V hV) a'
  refine ⟨e1, e2.trans ?_⟩
  simpa [ha'] using congrArg Subtype.val (congrFun ha ⟨V, hV⟩)

end w439130.v240138
