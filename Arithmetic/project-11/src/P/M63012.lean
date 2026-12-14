import P.M23824

open scoped BigOperators
noncomputable section

namespace w403962.w785832

open w357961 w357961.w560388.w846893 MvPolynomial

def w347241 {σ ι : Type} (n : ℕ) (e : σ → ι) (v : v973332 fun _ : σ => n) : v973332 fun _ : ι => n :=
  ⟨(e v.1.1, v.1.2), v.2⟩

private theorem w082368 {σ ι : Type} {n : ℕ} {e : σ → ι} (he : Function.Injective e) :
    Function.Injective (w347241 n e) := fun v w h => by
  have h₁ := congrArg (fun u : v973332 fun _ : ι => n => u.1.1) h
  have h₂ := congrArg (fun u : v973332 fun _ : ι => n => u.1.2) h
  exact Subtype.ext (Prod.ext (he h₁) h₂)

theorem w705017 (p : ℕ) {σ ι : Type} {n : ℕ} (e : σ → ι) (ω : ι → ℝ)
    (a : v174850 fun _ : σ => n) : v957260 p ω (Finsupp.mapDomain (w347241 n e) a) = v957260 p (ω ∘ e) a := by
  simp only [v957260, Finsupp.weight_apply]
  rw [Finsupp.sum_mapDomain_index
    (h := fun (i : v973332 fun _ : ι => n) (c : ℕ) => c • (ω i.1.1 * w269440 p i))
    (fun _ => zero_smul _ _) (fun _ _ _ => add_smul _ _ _)]
  rfl

theorem w164061 {R : Type} [CommRing R] {σ ι : Type} {n : ℕ}
    {e : σ → ι} (he : Function.Injective e) {A : MvPolynomial (v973332 fun _ : σ => n) R}
    {b : v174850 fun _ : ι => n} (hb : b ∈ (rename (w347241 n e) A).support) :
    ∃ a ∈ A.support, b = Finsupp.mapDomain (w347241 n e) a := by
  classical
  rw [support_rename_of_injective (w082368 he)] at hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
  exact ⟨a, ha, rfl⟩

section

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {n : ℕ} {σ ι : Type}

theorem w701161 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ)
    {A : w759676.w330045 K n σ} (hA : A ∈ w271546 p _ K (ω ∘ e) γ) : rename (w347241 n e) A ∈ w271546
        p _ K ω γ := by
  refine w606670.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := w164061 he hb
  rw [w705017]
  exact w606670.1 hA a ha

private theorem w550806 {e : σ → ι} (he : Function.Injective e) (ω : ι → ℝ) (γ : ℝ)
    {A : w759676.w330045 K n σ} (hA : A ∈ w360719 p _ K (ω ∘ e) γ) : rename (w347241 n e) A ∈ w360719
        p _ K ω γ := by
  refine w910113.2 fun b hb => ?_
  obtain ⟨a, ha, rfl⟩ := w164061 he hb
  rw [w705017]
  exact w910113.1 hA a ha

omit [Fact p.Prime] in
private theorem w932967 {R : Type} [CommRing R] (e : σ → ι) (s : σ) (j : ℕ) :
    rename (w347241 n e) ((w317477 p (fun _ : σ => n) R s).coeff j) =
      (w317477 p (fun _ : ι => n) R (e s)).coeff j := by
  by_cases hj : j < n
  · simp only [w317477, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact rename_X _ _
  · simp only [w317477, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
private theorem w619889 {R R' : Type} [CommRing R] [CommRing R'] (g : R →+* R') (s : σ)
    (j : ℕ) : MvPolynomial.map g ((w317477 p (fun _ : σ => n) R s).coeff j) =
      (w317477 p (fun _ : σ => n) R' s).coeff j := by
  by_cases hj : j < n
  · simp only [w317477, WittVector.coeff_mk, hj, ↓reduceDIte]
    exact map_X _ _
  · simp only [w317477, WittVector.coeff_mk, hj, ↓reduceDIte, map_zero]

omit [Fact p.Prime] in
theorem w626043 (e : σ → ι) : w759676.v576004 p K n e = rename (w347241 n e) := by
  refine algHom_ext fun v => ?_
  have w573381 : v.1.2 < n := v.2
  simp only [w759676.v576004, ev, aeval_X, rename_X, w317477, WittVector.coeff_mk, w573381, ↓reduceDIte]
  rfl

omit [Fact p.Prime] in
theorem w394340 {S : Type} [CommRing S] [Algebra K S] (e : σ → ι) (x : w300491 p ι S)
    (A : w759676.w330045 K n σ) : ev K _ x (rename (w347241 n e) A) = ev K _ (x ∘ e) A := by
  simp only [ev, aeval_rename]
  rfl

private theorem w084816 {κ : Type} (e : σ → ι) (r : w300491 p κ (w759676.w330045 K n σ)) (F :
    w759676.w330045 K n κ) :
    w759676.v576004 p K n e (ev K _ r F) =
      ev K _ (fun i => WittVector.map (w759676.v576004 p K n e).toRingHom (r i)) F := by
  have key : (w759676.v576004 p K n e).comp (ev K (fun _ : κ => n) r) =
      ev K (fun _ : κ => n) fun i =>
        WittVector.map (w759676.v576004 p K n e).toRingHom (r i) := by
    refine algHom_ext fun v => ?_
    simp only [AlgHom.comp_apply, ev, aeval_X, WittVector.map_coeff]
    rfl
  exact DFunLike.congr_fun key F

private def w593535 (e : σ → ι) :
    v129527 (w759676.w330045 K n σ)
        (fun _ : σ => n) →+* v129527 (w759676.w330045 K n ι) (fun _ : ι => n) :=
  (rename (R := w759676.w330045 K n ι) (w347241 n e)).toRingHom.comp
    (MvPolynomial.map (rename (R := K) (w347241 n e)).toRingHom)

private theorem w440039 (e : σ → ι) (A : w759676.w330045 K n σ) :
    w073250 p _ K (rename (w347241 n e) A) = w593535 K e (w073250 p _ K A) := by
  have h₁ (s : σ) : WittVector.map (w593535 K e)
      (w300491.map (C : w759676.w330045 K n σ →+* v129527 (w759676.w330045 K n σ)
          (fun _ : σ => n)) (w317477 p (fun _ : σ => n) K) s) =
      w300491.map (C : w759676.w330045 K n ι →+* v129527 (w759676.w330045 K n ι)
          (fun _ : ι => n)) (w317477 p (fun _ : ι => n) K)
        (e s) := by
    ext j
    simp only [w300491.map, WittVector.map_coeff, w593535, RingHom.comp_apply,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_C, rename_C, w932967]
  have h₂ (s : σ) : WittVector.map (w593535 K e) (w317477 p
      (fun _ : σ => n) (w759676.w330045 K n σ) s) =
      w317477 p (fun _ : ι => n) (w759676.w330045 K n ι) (e s) := by
    ext j
    simp only [WittVector.map_coeff, w593535, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe]
    rw [w619889, w932967]
  have key : (w073250 p (fun _ : ι => n) K).toRingHom.comp (rename (w347241 n e)).toRingHom =
      (w593535 K e).comp (w073250 p (fun _ : σ => n) K).toRingHom := by
    refine ringHom_ext (fun r => ?_) (fun v => ?_)
    · simp [w593535, w073250, ev, MvPolynomial.algebraMap_apply]
    · simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, rename_X, w073250, ev,
        aeval_X]
      rw [← WittVector.map_coeff (w593535 K e), Pi.add_apply, Pi.add_apply, map_add, h₁, h₂]
      rfl
  exact DFunLike.congr_fun key A

theorem w635461 {e : σ → ι} (he : Function.Injective e) (I : v174850 fun _ : σ => n)
    (A : w759676.w330045 K n σ) :
    w759676.v576004 p K n e (D p K I A) = D p K (Finsupp.mapDomain (w347241 n e) I)
        (w759676.v576004 p K n e A) := by
  rw [w626043]
  change rename (w347241 n e) ((w073250 p _ K A).coeff I) = (w073250 p _ K (rename (w347241 n e) A)).coeff _
  rw [w440039]
  simp only [w593535, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [coeff_rename_mapDomain _ (w082368 he), coeff_map]
  rfl

omit [Fact p.Prime] in
theorem w312490 (e : σ → ι) (h : MvPolynomial σ K) :
    w759676.v576004 p K n e (w199037 p _ K h) = w199037 p _ K (rename e h) := by
  rw [w626043]
  have key : (rename (w347241 n e)).comp (w199037 p (fun _ : σ => n) K) =
      (w199037 p (fun _ : ι => n) K).comp (rename e) := by
    refine algHom_ext fun s => ?_
    simp only [AlgHom.comp_apply, w199037, aeval_X, rename_X, map_pow, w932967]
  exact DFunLike.congr_fun key h

private theorem w933498 {κ κ' : Type} (e : σ → ι) (e' : κ → κ') (r : w300491 p κ
    (w759676.w330045 K n σ))
    (r' : w300491 p κ' (w759676.w330045 K n ι)) (k : ℕ) (w681963 : Function.Injective e')
    (hr : ∀ i, w759676.w931022 n (WittVector.map (w759676.v576004 p K n e).toRingHom (r i)) (r'
        (e' i))) :
    (w439130.w783971 p K n k r).map (w759676.v576004 p K n e).toLinearMap ≤ w439130.w783971 p
        K n k r' := by
  rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
  obtain ⟨hF₁, hF₂⟩ := Submodule.mem_inf.1 hF
  refine ⟨rename (w347241 n e') F, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · exact w550806 p K w681963 1 1 (by rwa [Pi.one_comp])
  · exact w701161 p K w681963 1 k (by rwa [Pi.one_comp])
  · simp only [AlgHom.toLinearMap_apply]
    rw [w394340, w084816]
    exact congrArg (fun f => aeval f F) (funext fun v => (hr v.1.1 v.1.2 v.2).symm)

end

theorem w572395 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) :
    w759676.w465536 p K n := by
  intro σ ι _ _ e he
  refine ⟨fun τ γ A hA => ?_, fun I => ⟨Finsupp.mapDomain (w347241 n e) I, ?_, w635461 p K he I⟩,
    fun S _ _ x A => by rw [w626043]; exact w394340 p K e x A, w312490 p K e,
    fun e' r r' k w681963 hr => w933498 p K e e' r r' k w681963 hr⟩
  · rw [w626043]
    exact w701161 p K he τ γ hA
  · rw [w705017, Pi.one_comp]

end w403962.w785832
