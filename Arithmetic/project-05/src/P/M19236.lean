module
public import P.M82260
public import P.M60378
public import P.M03936

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial

namespace w670128

theorem w846343 {K : Type} [Field K] {m g : ℕ} {e : Fin m → Fin g → K}
    {σ : Fin m → Fin g} (h : ∀ s s', e s (σ s') = if s = s' then 1 else 0) : LinearIndependent K e := by
  rw [Fintype.linearIndependent_iff]
  intro c hc s
  have := congrFun hc (σ s)
  simpa [Finset.sum_apply, h] using this

theorem w190846 {K V : Type} [Field K] [AddCommGroup V] [Module K V]
    {a b : ℕ} {v : Fin a → V} (w573381 : LinearIndependent K v) (w : Fin b → V)
    (h : ∀ i, v i ∈ Submodule.span K (Set.range w)) : a ≤ b := by
  classical
  have h1 := linearIndependent_le_span' v w573381 (Set.range w) (by rintro _ ⟨i, rfl⟩; exact h i)
  rw [Cardinal.mk_fin] at h1
  have h2 := Fintype.card_range_le w
  rw [Fintype.card_fin] at h2
  exact (Nat.cast_le.mp h1).trans h2

theorem w217085 {E L M : Type} [Field E] [CharZero E] [Field L] [Field M] [Algebra E L] [Algebra E M]
    [Algebra L M] [IsScalarTower E L M] {n : Type} [Finite n] {ξ : n → L}
    (hξ : IntermediateField.adjoin E (Set.range ξ) = ⊤) {g r : ℕ} (W : Derivation E L L →ₗ[L] (Fin g → L))
    (hW : Function.Injective W) (w : Fin r → Fin g → M)
    (hw : ∀ D, (fun a => algebraMap L M (W D a)) ∈ Submodule.span M (Set.range w)) :
    Algebra.trdeg E L ≤ r := by
  classical
  obtain ⟨t, y, hy⟩ := w671996.w741882 (C := L) hξ
  obtain ⟨b, -⟩ := w671996.w996701 (K := L) hy
  obtain ⟨m, e, σ, he, hδ, w217862⟩ := w671996.w131125 (LinearMap.range W)
  have htm : t ≤ m := by
    refine w190846 (b.linearIndependent.map' W (LinearMap.ker_eq_bot.mpr hW)) e
      fun i => ?_
    show W (b i) ∈ _
    rw [w217862 _ (LinearMap.mem_range_self W (b i))]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  have w670618 : m ≤ r := by
    refine w190846 (K := M) (v := fun s a => algebraMap L M (e s a))
      (w846343 (σ := σ) fun s s' => ?_) w fun s => ?_
    · show algebraMap L M (e s (σ s')) = _
      rw [hδ]
      split_ifs <;> simp
    · obtain ⟨D, hD⟩ := he s
      show (fun a => algebraMap L M (e s a)) ∈ _
      rw [← hD]
      exact hw D
  rw [← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
  exact_mod_cast htm.trans w670618

theorem w563119 {E K M : Type} [CommRing E] [Field K] [Field M] [Algebra E K] [Algebra E M]
    (f : K →ₐ[E] M) {g n : ℕ} (u : Fin n → Fin g → K) {v : Fin g → K} (w573381 : v ∈ Submodule.span K (Set.range u)) :
    (fun a => f (v a)) ∈ Submodule.span M (Set.range fun t a => f (u t a)) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 w573381
  refine (Submodule.mem_span_range_iff_exists_fun M).2 ⟨fun t => f (c t), ?_⟩
  funext a
  simp [Finset.sum_apply, map_sum, map_mul]

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}

theorem w497284 (ω : w473788 ρ) {E K M : Type} [Field E] [CharZero E] [Field K] [Field M] [Algebra k E]
    [Algebra k K] [Algebra k M] [Algebra E K] [Algebra E M] [IsScalarTower k E K] [IsScalarTower k E M]
    (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) {n : ℕ} {y : Fin n → K} (hy : IsTranscendenceBasis E y)
    (bas : Fin n → Derivation E K K) (w156263 : ∀ i j, bas i (y j) = if i = j then 1 else 0)
    (j : K →ₐ[E] M) (D : Derivation E M M) :
    (fun a => ω.v080867 a o (fun l => j (ξ l)) D) ∈
      Submodule.span M (Set.range fun t a => j (ω.v080867 a o ξ (bas t))) := by
  classical
  let _ : Algebra K M := j.toRingHom.toAlgebra
  have : IsScalarTower E K M := .of_algebraMap_eq fun c => (j.commutes c).symm
  have w354342 := w883088.w973886 (M := M) hy bas w156263 D
  have hsum : (fun a => ω.v080867 a o (fun l => j (ξ l)) D) =
      ∑ t, D (j (y t)) • fun a => algebraMap K M (ω.v080867 a o ξ (bas t)) := by
    funext a
    simp only [w473788.v080867, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
    have hc : ∀ l, aeval (fun l => j (ξ l)) (ω.c a o l) = algebraMap K M (aeval ξ (ω.c a o l)) :=
      fun l => w883088.w075495 (j.restrictScalars k) ξ _
    have hD : ∀ l, D (j (ξ l)) = ∑ t, D (j (y t)) * algebraMap K M (bas t (ξ l)) := fun l => w354342 (ξ l)
    simp only [hc, hD, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hsum]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

theorem w574982 {ω : w473788 ρ} {E K K' : Type} [Field E] [Field K] [Field K'] [Algebra k E] [Algebra k K]
    [Algebra k K'] [Algebra E K] [Algebra E K'] [IsScalarTower k E K'] (G : ω.w606158) (hρ : v178736 ρ)
    {P : G.v294081 K} {p : G.v294081 E} (h : P.w440010 E p) :
    P.w440010 E (G.map hρ (IsScalarTower.toAlgHom k E K') p) := by
  intro q e hq h0
  have hm := G.w508735 hρ (IsScalarTower.toAlgHom k E K') (w473788.v294081.w627354 p)
  obtain ⟨u, -, hrep⟩ := hm.w317189 (w473788.v294081.w627354 (G.map hρ (IsScalarTower.toAlgHom k E K') p))
  rw [hrep, w883088.w465852 hq]
  have : aeval (fun l => (IsScalarTower.toAlgHom k E K') (p.1.rep l)) q = algebraMap E K' (aeval p.1.rep q) :=
    w883088.w075495 (Algebra.ofId E K') _ q
  rw [this, h q e hq h0, map_zero, mul_zero]

variable (S : w192698) {K L : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K]
  [Field L] [Algebra S.k L] [Algebra S.E L] [IsScalarTower S.k S.E L]

theorem w544127 {P : S.G.v294081 K} {δ : S.G.v294081 L} (w789970 : S.w788159 P δ) {m p : ℕ}
    {e : Fin m → Fin S.ω.g → S.E} {lam : Fin p → Fin S.ω.g → S.E}
    (hN : ∀ v, (∃ D, S.w911943 D P = fun a => algebraMap S.E K (v a)) ↔ v ∈ Submodule.span S.E (Set.range e))
    (w605702 : ∀ (M : Type) [Field M] [Algebra S.E M] (v : Fin S.ω.g → M), (∀ i, ∑ a, lam i a • v a = 0) ↔
      v ∈ Submodule.span M (Set.range fun j a => algebraMap S.E M (e j a)))
    {M : Type} [Field M] [Algebra S.k M] [Algebra S.E M] [IsScalarTower S.k S.E M] (j : L →ₐ[S.E] M)
    (D : Derivation S.E M M) :
    S.w911943 D (S.G.map S.homogeneous (j.restrictScalars S.k) δ) ∈
      Submodule.span M (Set.range fun s a => algebraMap S.E M (e s a)) := by
  have hδ : ∀ (D' : Derivation S.E L L) i, ∑ a, lam i a • S.w911943 D' δ a = 0 := by
    intro D' i
    refine w789970 (lam i) (fun v w573381 => ?_) D'
    have h1 := (w605702 S.E v).2 (by simpa using (hN v).1 w573381)
    simpa only [smul_eq_mul] using h1 i
  have w573381 := (S.w252547 j (fun _ : Unit => δ)
    (fun _ => S.w911943 D (S.G.map S.homogeneous (j.restrictScalars S.k) δ))).1 ⟨D, fun _ => rfl⟩
  have hv' := Submodule.mem_map_of_mem (f := (LinearMap.proj () : (Unit → Fin S.ω.g → M) →ₗ[M] _)) w573381
  rw [Submodule.map_span] at hv'
  refine Submodule.span_le.2 ?_ hv'
  rintro _ ⟨_, ⟨D', rfl⟩, rfl⟩
  refine (w605702 M _).1 fun i => ?_
  have := congrArg j (hδ D' i)
  simpa only [LinearMap.proj_apply, map_sum, map_smul, AlgHom.map_smul_of_tower, map_zero] using this

theorem w605013 {P : S.G.v294081 K} {δ : S.G.v294081 L} (hgen : S.v129616 P) (w789970 : S.w788159 P δ)
    {c c' : S.G.v294081 S.E} (hc : δ.w440010 S.E c) (hc' : δ.w440010 S.E c') :
    (P - S.const K c).w440010 S.E (P - S.const K c') := by
  classical
  obtain ⟨o, ξ, hξ, hP, w728969⟩ := hgen
  obtain ⟨m, p, e, lam, -, hN, w605702⟩ := S.w308571 P
  obtain ⟨n, y, hy⟩ := w671996.w741882 (C := K) w728969
  obtain ⟨bas, w156263⟩ := w671996.w996701 (C := K) (K := K) hy
  obtain ⟨M, _, _, _, _, i, j, hi⟩ := w883088.w384627 S.k S.E K L
  have hci : S.ω.w402805 o fun l => i (ξ l) :=
    ⟨hξ.1, by simp [hξ.2.1], fun i' =>
      (w883088.w075495 (i.restrictScalars S.k) ξ (S.ρ i')).trans (by rw [hξ.2.2 i', map_zero])⟩
  have w865760 : ∀ s, (fun a => algebraMap S.E M (e s a)) ∈
      Submodule.span M (Set.range fun t a => i (S.ω.v080867 a o ξ (bas t))) := by
    intro s
    obtain ⟨D, hD⟩ := (hN (e s)).2 (Submodule.subset_span ⟨s, rfl⟩)
    have w573381 : ∀ a, S.ω.v080867 a o ξ D = algebraMap S.E K (e s a) := fun a =>
      (S.G.w326862 S.homogeneous a (D.restrictScalars S.k) hP hξ).symm.trans (congrFun hD a)
    have h3 : (fun a => algebraMap S.E M (e s a)) = fun a => i (S.ω.v080867 a o ξ D) := by
      funext a
      rw [w573381 a, i.commutes]
    rw [h3]
    simpa only [AlgHom.id_apply] using
      w563119 i _ (w497284 S.ω o ξ hy (fun t => bas t) w156263 (AlgHom.id S.E K) D)
  have w717890 : P.w440010 S.E P := fun _ _ _ h => h
  have S1 := S.G.w897823 S.homogeneous i j hi w717890 (w574982 (K' := K) S.G S.homogeneous hc)
  have w649985 := S.G.w897823 S.homogeneous i j hi w717890 (w574982 (K' := K) S.G S.homogeneous hc')
  obtain ⟨b, δ', x, w256083, hx, w943137, hxc, -⟩ := S1.w196662 S.homogeneous
  have w229497 : IntermediateField.adjoin S.E (Set.range x) = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← w728969]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨l, rfl⟩
    let F := IntermediateField.adjoin S.E (Set.range x)
    let w943003 : Fin (S.r + 1) → F := fun l => ⟨x l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
    let w616670 : Fin (S.r + 1) → F := fun l => algebraMap S.E F ((-c).1.rep l)
    have hPx : (P - S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) c).v753664
        fun l => (F.val.restrictScalars S.k) (w943003 l) := hx
    have hsy : (S.G.map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (-c)).v753664
        fun l => (F.val.restrictScalars S.k) (w616670 l) :=
      S.G.w508735 S.homogeneous (IsScalarTower.toAlgHom S.k S.E K) (w473788.v294081.w627354 (-c))
    obtain ⟨z, hz, -⟩ := S.G.w518514 (F.val.restrictScalars S.k) Subtype.val_injective
      (F.val.restrictScalars S.k) w943003 w616670 hPx hsy hPx hsy
    rw [map_neg, sub_neg_eq_add, sub_add_cancel] at hz
    obtain ⟨u, -, w995904⟩ := hz.w317189 hP
    have ho : u * ((z o : F) : K) = 1 := by
      have := congrFun w995904 o
      rw [hξ.2.1] at this
      simpa using this.symm
    have huF : u ∈ F := by
      rw [eq_inv_of_mul_eq_one_left ho]
      exact inv_mem (z o).2
    rw [congrFun w995904 l]
    exact mul_mem huF (z l).2
  have w790760 : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range δ')) ≤ n := by
    let F := IntermediateField.adjoin S.E (Set.range δ')
    let w811247 : Fin (S.r + 1) → F := fun l => ⟨δ' l, IntermediateField.subset_adjoin S.E _ ⟨l, rfl⟩⟩
    have w191601 : IntermediateField.adjoin S.E (Set.range w811247) = ⊤ := by
      apply IntermediateField.lift_injective
      rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
      rfl
    have w916902 : S.ω.w402805 b w811247 := ⟨w943137.1, Subtype.ext w943137.2.1, fun i' => Subtype.val_injective
      ((w883088.w075495 (F.val.restrictScalars S.k) w811247 (S.ρ i')).symm.trans (w943137.2.2 i'))⟩
    let W := w883088.w689550 (E := S.E) S.ω b w811247
    have hW : Function.Injective W := by
      rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro D hD
      rw [LinearMap.mem_ker] at hD
      have hl := S.spanning F b w811247 w916902 (D.restrictScalars S.k) fun a => congrFun hD a
      rw [Submodule.mem_bot]
      refine Derivation.ext fun f => ?_
      rw [Derivation.zero_apply]
      exact w671996.w715105 D (S := Set.range w811247)
        (by rintro _ ⟨l, rfl⟩; exact hl l)
        (isAlgebraic_algebraMap (⟨f, w191601 ▸ IntermediateField.mem_top⟩ : IntermediateField.adjoin S.E (Set.range w811247)))
    obtain ⟨o', ζ, w745958, hζ⟩ := w473788.v294081.w940428 S.homogeneous δ
    have w726577 : S.ω.w402805 o' fun l => j (ζ l) :=
      ⟨w745958.1, by simp [w745958.2.1], fun i' =>
        (w883088.w075495 (j.restrictScalars S.k) ζ (S.ρ i')).trans (by rw [w745958.2.2 i', map_zero])⟩
    have w857003 : ∀ D, (fun a => algebraMap F M (W D a)) ∈
        Submodule.span M (Set.range fun t a => i (S.ω.v080867 a o ξ (bas t))) := by
      intro D
      obtain ⟨D₂, w027689⟩ := w671996.w924966 (C := F) (K := M) D
      have w146387 := S.G.w508735 S.homogeneous (i.restrictScalars S.k) hP
      have w376242 := S.G.w508735 S.homogeneous (j.restrictScalars S.k) hζ
      have w619250 : (fun a => algebraMap F M (W D a)) =
          (fun a => S.ω.v080867 a o (fun l => i (ξ l)) D₂) - fun a => S.ω.v080867 a o' (fun l => j (ζ l)) D₂ := by
        funext a
        refine Eq.trans ?_ (S.G.invariant M _ _ _ _ δ' o o' b w146387 w376242 w256083 hci w726577 w943137 a (D₂.restrictScalars S.k))
        simp only [W, w883088.w689550, LinearMap.coe_mk, AddHom.coe_mk, w473788.v080867, map_sum, map_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        congr 1
        · exact (w883088.w075495 (F.val.restrictScalars S.k) w811247 _).symm
        · exact (w027689 (w811247 l)).symm
      rw [w619250]
      refine Submodule.sub_mem _ (w497284 S.ω o ξ hy (fun t => bas t) w156263 i D₂) ?_
      have h1 := w544127 S w789970 hN w605702 j D₂
      have h2 : S.w911943 D₂ (S.G.map S.homogeneous (j.restrictScalars S.k) δ) =
          fun a => S.ω.v080867 a o' (fun l => j (ζ l)) D₂ :=
        funext fun a => S.G.w326862 S.homogeneous a _ w376242 w726577
      rw [h2] at h1
      exact Submodule.span_le.2 (Set.range_subset_iff.2 w865760) h1
    exact w217085 w191601 W hW _ w857003
  have ht : Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range δ')) ≤
      Algebra.trdeg S.E (IntermediateField.adjoin S.E (Set.range x)) := by
    rw [w229497, IntermediateField.topEquiv.trdeg_eq, ← hy.cardinalMk_eq_trdeg, Cardinal.mk_fin]
    exact w790760
  exact (S1.w025440 w256083 hx w943137.2.1 hxc.2.1 ht).trans w649985

end w670128

theorem w295096 : w670128 := by
  intro S K _ _ _ _ L _ _ _ _ P δ hgen w789970 c hc c' hc'
  rw [w192698.w594019]
  intro p hp
  have h2 := S.G.w487056 S.homogeneous (w670128.w605013 S hgen w789970 hc hc') (-c)
  have h3 := S.G.w487056 S.homogeneous (show P.w440010 S.E p from hp) (-(c - c'))
  simp only [w192698.const, map_neg, sub_neg_eq_add, sub_add_cancel, S.G.v999108 S.homogeneous] at h2 h3
  show P.w440010 S.E (p + (c - c'))
  refine h2.trans ?_
  convert h3 using 2
  rw [map_sub]
  abel_nf

end w387988.w430892
