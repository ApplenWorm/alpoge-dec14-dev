module
public import P.M12422
public import P.M13652
public import P.M59562
public import P.M50149

@[expose] public section

noncomputable section

namespace w439130.w611278

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace w864268

variable {F : Type} [Field F] (A : w864268 F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.v566686 σ)

private lemma w504374 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    {U U' : Y.Opens} (hle : U' ≤ U) (s : Γ(Y, U)) (h : ⊤ ≤ P ⁻¹ᵁ U') :
    w331436 P U' (Y.presheaf.map (homOfLE hle).op s) = w331436 P U s := by
  have h' : ⊤ ≤ P ⁻¹ᵁ U := h.trans fun x hx => hle hx
  unfold w331436
  simp only [h, h', ↓reduceDIte]
  congr 1
  rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]

private lemma w422939 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) (s s' : Γ(Y, U)) :
    w331436 P U (s * s') = w331436 P U s * w331436 P U s' := by
  unfold w331436
  split_ifs <;> simp

private lemma w727760 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) (s s' : Γ(Y, U)) :
    w331436 P U (s + s') = w331436 P U s + w331436 P U s' := by
  unfold w331436
  split_ifs <;> simp

private lemma w751112 {R : Type} [CommRing R] {Y : Scheme} (P : Spec (.of R) ⟶ Y)
    (U : Y.Opens) : w331436 P U 0 = 0 := by
  unfold w331436
  split_ifs <;> simp

private lemma w185108 (U U' : A.toOver.left.Opens) [hU : Nonempty U] [hU' : Nonempty U'] :
    Nonempty (U ⊓ U' : A.toOver.left.Opens) := by
  obtain ⟨x, -, hx, hx'⟩ := (PreirreducibleSpace.isPreirreducible_univ (X := A.toOver.left))
    U U' U.isOpen U'.isOpen ⟨hU.some.1, trivial, hU.some.2⟩ ⟨hU'.some.1, trivial, hU'.some.2⟩
  exact ⟨⟨x, hx, hx'⟩⟩

private lemma w077339 {f f' : A.v777681} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.w754741 ψ f h V) (hf' : A.w754741 ψ f' h' V) :
    A.w754741 ψ (f * f') (fun z => h z * h' z) V := by
  obtain ⟨U, hU, s, hs, w573381⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  have := A.w185108 U U'
  refine ⟨U ⊓ U', this, A.toOver.left.presheaf.map (homOfLE inf_le_left).op s *
    A.toOver.left.presheaf.map (homOfLE inf_le_right).op s', ?_, fun z hz => ?_⟩
  · rw [map_mul, ← hs, ← hs']
    simp only [Scheme.germToFunctionField]
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  · have hle : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(w573381 z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨hle, ?_⟩
    show h z * h' z = _
    rw [w422939, w504374 _ _ _ hle, w504374 _ _ _ hle, (w573381 z hz).2,
      (hv' z hz).2]

private lemma w337350 {f f' : A.v777681} {h h' : (Fin n → ℂ) → ℂ}
    {V : Set (Fin n → ℂ)} (hf : A.w754741 ψ f h V) (hf' : A.w754741 ψ f' h' V) :
    A.w754741 ψ (f + f') (fun z => h z + h' z) V := by
  obtain ⟨U, hU, s, hs, w573381⟩ := hf
  obtain ⟨U', hU', s', hs', hv'⟩ := hf'
  have := A.w185108 U U'
  refine ⟨U ⊓ U', this, A.toOver.left.presheaf.map (homOfLE inf_le_left).op s +
    A.toOver.left.presheaf.map (homOfLE inf_le_right).op s', ?_, fun z hz => ?_⟩
  · rw [map_add, ← hs, ← hs']
    simp only [Scheme.germToFunctionField]
    rw [TopCat.Presheaf.germ_res_apply, TopCat.Presheaf.germ_res_apply]
  · have hle : ⊤ ≤ (Additive.toMul (ψ z)).left ⁻¹ᵁ (U ⊓ U') :=
      fun x hx => ⟨(w573381 z hz).1 hx, (hv' z hz).1 hx⟩
    refine ⟨hle, ?_⟩
    show h z + h' z = _
    rw [w727760, w504374 _ _ _ hle, w504374 _ _ _ hle, (w573381 z hz).2,
      (hv' z hz).2]

private lemma w304918 (P : Spec (.of ℂ) ⟶ A.toOver.left)
    (hP : P ≫ A.toOver.hom = Spec.map (CommRingCat.ofHom σ)) (a : F) :
    w331436 P ⊤ (A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a)) = σ a := by
  have ht : ⊤ ≤ P ⁻¹ᵁ ⊤ := by simp
  unfold w331436
  simp only [ht, ↓reduceDIte]
  have e : P.appLE ⊤ ⊤ ht = P.appTop := P.appLE_eq_app
  have key : (Scheme.ΓSpecIso (.of F)).inv ≫ A.toOver.hom.appTop ≫ P.appTop ≫
      (Scheme.ΓSpecIso (.of ℂ)).hom = CommRingCat.ofHom σ := by
    rw [← Category.assoc A.toOver.hom.appTop, ← Scheme.Hom.comp_appTop, hP,
      Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rw [e]
  have := congrArg (fun φ => φ.hom a) key
  simpa using this

private lemma w503452 (a : F) (V : Set (Fin n → ℂ)) :
    A.w754741 ψ (algebraMap F A.v777681 a) (fun _ => σ a) V := by
  refine ⟨⊤, inferInstance, A.toOver.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a), rfl,
    fun z _ => ⟨le_top, ?_⟩⟩
  exact (A.w304918 _ (Over.w (Additive.toMul (ψ z))) a).symm

private lemma w754741.v500185 {h : (Fin n → ℂ) → ℂ} {V : Set (Fin n → ℂ)}
    (hf : A.w754741 ψ 0 h V) : ∀ z ∈ V, h z = 0 := by
  obtain ⟨U, hU, s, hs, w573381⟩ := hf
  have hs0 : s = 0 := A.toOver.left.germToFunctionField_injective U (by rw [hs, map_zero])
  intro z hz
  rw [(w573381 z hz).2, hs0, w751112]

end w864268

section Combination

variable {F : Type} [Field F] (A : w864268 F) {σ : F →+* ℂ} {n : ℕ}
  (ψ : (Fin n → ℂ) → A.v566686 σ) {L : Type} [Field L] [Algebra F L] (i : L →+* ℂ) {d : ℕ}
  (b : Module.Basis (Fin d) F L) (V : Set (Fin n → ℂ))

private def w065651 (φ : (Fin n → ℂ) → ℂ) : Prop :=
  ∃ (f : Fin d → A.v777681) (h : Fin d → (Fin n → ℂ) → ℂ),
    (∀ l, A.w754741 ψ (f l) (h l) V) ∧ ∀ z ∈ V, φ z = ∑ l, i (b l) * h l z

variable {A ψ i b V}

private lemma w065651.congr {φ φ' : (Fin n → ℂ) → ℂ}
    (hφ : w065651 A ψ i b V φ) (he : ∀ z ∈ V, φ z = φ' z) :
    w065651 A ψ i b V φ' := by
  obtain ⟨f, h, hf, hφ⟩ := hφ
  exact ⟨f, h, hf, fun z hz => (he z hz).symm.trans (hφ z hz)⟩

private lemma w902718 (hσ : i.comp (algebraMap F L) = σ) {f : A.v777681}
    {h : (Fin n → ℂ) → ℂ} (hf : A.w754741 ψ f h V) (a : L) :
    w065651 A ψ i b V fun z => i a * h z := by
  refine ⟨fun l => algebraMap F _ (b.repr a l) * f, fun l z => σ (b.repr a l) * h z,
    fun l => A.w077339 ψ (A.w503452 ψ _ V) hf, fun z _ => ?_⟩
  dsimp only
  conv_lhs => rw [← b.sum_repr a]
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Algebra.smul_def, map_mul, ← hσ, RingHom.comp_apply]
  ring

private lemma w065651.add {φ φ' : (Fin n → ℂ) → ℂ}
    (hφ : w065651 A ψ i b V φ) (hφ' : w065651 A ψ i b V φ') :
    w065651 A ψ i b V fun z => φ z + φ' z := by
  obtain ⟨f, h, hf, he⟩ := hφ
  obtain ⟨f', h', hf', w681963⟩ := hφ'
  refine ⟨fun l => f l + f' l, fun l z => h l z + h' l z,
    fun l => A.w337350 ψ (hf l) (hf' l), fun z hz => ?_⟩
  dsimp only
  rw [he z hz, w681963 z hz, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

private lemma w768551 : w065651 A ψ i b V fun _ => 0 := by
  have h0 := A.w503452 ψ (0 : F) V
  rw [map_zero, map_zero] at h0
  exact ⟨fun _ => 0, fun _ _ => 0, fun _ => h0, fun z _ => by simp⟩

private lemma w856183 {ι : Type} (s : Finset ι) {φ : ι → (Fin n → ℂ) → ℂ}
    (hφ : ∀ k ∈ s, w065651 A ψ i b V (φ k)) :
    w065651 A ψ i b V fun z => ∑ k ∈ s, φ k z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w768551
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hφ a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hφ k (Finset.mem_insert_of_mem hk))

private lemma w065651.mul (hσ : i.comp (algebraMap F L) = σ)
    {φ φ' : (Fin n → ℂ) → ℂ} (hφ : w065651 A ψ i b V φ)
    (hφ' : w065651 A ψ i b V φ') :
    w065651 A ψ i b V fun z => φ z * φ' z := by
  obtain ⟨f, h, hf, he⟩ := hφ
  obtain ⟨f', h', hf', w681963⟩ := hφ'
  have hs : w065651 A ψ i b V
      fun z => ∑ l, ∑ l', i (b l * b l') * (h l z * h' l' z) :=
    w856183 _ fun l _ => w856183 _ fun l' _ =>
      w902718 hσ (A.w077339 ψ (hf l) (hf' l')) _
  refine hs.congr fun z hz => ?_
  rw [he z hz, w681963 z hz, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => by rw [map_mul]; ring

private lemma w458191 (hσ : i.comp (algebraMap F L) = σ)
    {f : A.v777681} {h : (Fin n → ℂ) → ℂ} (hf : A.w754741 ψ f h V) :
    w065651 A ψ i b V h :=
  (w902718 hσ hf 1).congr fun z _ => by simp

private lemma w296922 (hσ : i.comp (algebraMap F L) = σ) (a : L) :
    w065651 A ψ i b V fun _ => i a := by
  have h1 := A.w503452 ψ (1 : F) V
  rw [map_one, map_one] at h1
  exact (w902718 hσ h1 a).congr fun z _ => by simp

private lemma w010925 (hσ : i.comp (algebraMap F L) = σ) {ι : Type}
    {r : ι → (Fin n → ℂ) → ℂ} (hr : ∀ c, w065651 A ψ i b V (r c))
    (Q : MvPolynomial ι L) :
    w065651 A ψ i b V fun z => eval₂ i (fun c => r c z) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simpa using w296922 hσ a
  | add p q hp hq => simpa [eval₂_add] using hp.add hq
  | mul_X p c hp => simpa [eval₂_mul] using hp.mul hσ (hr c)

end Combination

section Theta

variable {g M : ℕ}

private lemma w835182 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (w935068 g M) L) (z : Fin g → ℂ) :
    eval₂Hom ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => w304546 M τ z c) P z =
      eval₂ i (fun c => w304546 M τ z c) P := by
  have h := MvPolynomial.eval₂_comp_left (Pi.evalRingHom (fun _ : Fin g → ℂ => ℂ) z)
    ((Pi.constRingHom (Fin g → ℂ) ℂ).comp i) (fun c z => w304546 M τ z c) P
  exact h

private lemma w619381 {L : Type} [Field L] (i : L →+* ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (P : MvPolynomial (w935068 g M) L) :
    P ∈ w798904 L i τ M ↔ ∀ z, eval₂ i (fun c => w304546 M τ z c) P = 0 := by
  rw [w798904, RingHom.mem_ker, funext_iff]
  simp only [w835182, Pi.zero_apply]

private lemma w088022 {ι L : Type} [Field L] (i : L →+* ℂ) {r : ι → ℂ → ℂ}
    (hr : ∀ c, Differentiable ℂ (r c)) (Q : MvPolynomial ι L) :
    Differentiable ℂ fun t => eval₂ i (fun c => r c t) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [eval₂_C]; exact differentiable_const (i a)
  | add p q hp hq => simp only [eval₂_add]; exact hp.add hq
  | mul_X p c hp => simp only [eval₂_mul, eval₂_X]; exact hp.mul (hr c)

private lemma w018471 (w706694 : w581263) {L : Type} [Field L]
    (i : L →+* ℂ) {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ)
    (Q : MvPolynomial (w935068 g M) L) {V : Set (Fin g → ℂ)} (hV : IsOpen V) {z₀ : Fin g → ℂ}
    (hz₀ : z₀ ∈ V) (h0 : ∀ z ∈ V, eval₂ i (fun c => w304546 M τ z c) Q = 0)
    (w : Fin g → ℂ) : eval₂ i (fun c => w304546 M τ w c) Q = 0 := by
  set φ : ℂ → ℂ := fun t => eval₂ i (fun c => w304546 M τ (z₀ + t • (w - z₀)) c) Q
  have hφ : Differentiable ℂ φ :=
    w088022 i (fun c => w706694 g M τ hτ c z₀ (w - z₀)) Q
  have w541093 : Filter.Tendsto (fun t : ℂ => z₀ + t • (w - z₀)) (nhds 0) (nhds z₀) := by
    have hc : Continuous fun t : ℂ => z₀ + t • (w - z₀) := by fun_prop
    simpa using hc.tendsto 0
  have w000881 : φ =ᶠ[nhds 0] 0 :=
    (w541093.eventually (hV.mem_nhds hz₀)).mono fun t ht => h0 _ ht
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hφ.analyticAt t
  have hon := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) w000881 (Set.mem_univ 1)
  simpa [φ] using hon

private lemma w709611 {ι L : Type} [Field L] (i : L →+* ℂ)
    {Q : MvPolynomial ι L} {e : ℕ} (hQ : Q.IsHomogeneous e) (a : ℂ) (x : ι → ℂ) :
    eval₂ i (fun c => a * x c) Q = a ^ e * eval₂ i x Q := by
  rw [eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have w795580 : ∑ c ∈ m.support, m c = e := by
    have := hQ (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using this
  rw [Finset.prod_congr rfl fun c _ => mul_pow a (x c) (m c), Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, w795580]
  ring

private lemma w827734 (hg : g = 0) (τ : Matrix (Fin g) (Fin g) ℂ)
    (z : Fin g → ℂ) (c : w935068 g M) : w304546 M τ z c = 1 := by
  subst hg
  simp [w304546, dotProduct, tsum_fintype]

end Theta

private lemma w007682 {ι L : Type} [Field L] (i : L →+* ℂ) (P : MvPolynomial ι ℂ) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (Q : Fin m → MvPolynomial ι L),
      (letI := i.toAlgebra; LinearIndependent L c) ∧
      (∀ k α, (Q k).coeff α ≠ 0 → P.coeff α ≠ 0) ∧ P = ∑ k, C (c k) * map i (Q k) := by
  classical
  let _ := i.toAlgebra
  set W : Submodule L ℂ := Submodule.span L ((fun α => P.coeff α) '' (↑P.support : Set (ι →₀ ℕ)))
  have : FiniteDimensional L W :=
    FiniteDimensional.span_of_finite L (P.support.finite_toSet.image _)
  have hmem : ∀ α, P.coeff α ∈ W := by
    intro α
    by_cases h : P.coeff α = 0
    · rw [h]; exact W.zero_mem
    · exact Submodule.subset_span ⟨α, by simpa [mem_support_iff] using h, rfl⟩
  set c := Module.finBasis L W
  set κ : (ι →₀ ℕ) → Fin (Module.finrank L W) → L := fun α => c.repr ⟨P.coeff α, hmem α⟩
  have hκ : ∀ α k, κ α k ≠ 0 → P.coeff α ≠ 0 := by
    intro α k h hc
    apply h
    have h0 : (⟨P.coeff α, hmem α⟩ : W) = 0 := Subtype.ext hc
    simp [κ, h0]
  set Q : Fin (Module.finrank L W) → MvPolynomial ι L :=
    fun k => ∑ α ∈ P.support, monomial α (κ α k)
  have hQ : ∀ k β, (Q k).coeff β = κ β k := by
    intro k β
    simp only [Q, coeff_sum, coeff_monomial, Finset.sum_ite_eq', mem_support_iff]
    split_ifs with h
    · rfl
    · by_contra h'
      exact h (hκ β k (Ne.symm h'))
  refine ⟨Module.finrank L W, fun k => c k, Q, ?_, ?_, ?_⟩
  · exact c.linearIndependent.map' W.subtype W.ker_subtype
  · intro k α h
    rw [hQ] at h
    exact hκ α k h
  · ext α
    rw [coeff_sum]
    simp only [coeff_C_mul, coeff_map]
    have hs := congrArg Subtype.val (c.sum_repr ⟨P.coeff α, hmem α⟩)
    rw [Submodule.coe_sum] at hs
    refine hs.symm.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [Submodule.coe_smul, Algebra.smul_def, RingHom.algebraMap_toAlgebra, mul_comm, hQ]

private lemma w861484 {F L : Type} [Field F] [Field L] [Algebra F L]
    (i : L →+* ℂ) {σ : F →+* ℂ} (hσ : i.comp (algebraMap F L) = σ) {d m : ℕ}
    (b : Module.Basis (Fin d) F L) {c : Fin m → ℂ}
    (hc : letI := i.toAlgebra; LinearIndependent L c) :
    letI := σ.toAlgebra; LinearIndependent F fun p : Fin d × Fin m => i (b p.1) * c p.2 := by
  let _ := i.toAlgebra
  let _ := σ.toAlgebra
  have : IsScalarTower F L ℂ := IsScalarTower.of_algebraMap_eq fun x => by
    simp only [RingHom.algebraMap_toAlgebra, ← hσ, RingHom.comp_apply]
  have h := linearIndependent_smul b.linearIndependent hc
  simpa only [Algebra.smul_def, RingHom.algebraMap_toAlgebra] using h

private lemma w864268.w754741.mono {F : Type} [Field F] {A : w864268 F}
    {σ : F →+* ℂ} {n : ℕ} {ψ : (Fin n → ℂ) → A.v566686 σ} {f : A.v777681}
    {h : (Fin n → ℂ) → ℂ} {V W : Set (Fin n → ℂ)} (hf : A.w754741 ψ f h V) (hW : W ⊆ V) :
    A.w754741 ψ f h W := by
  obtain ⟨U, hU, s, hs, w573381⟩ := hf
  exact ⟨U, hU, s, hs, fun z hz => w573381 z (hW hz)⟩

private lemma w402293 {ι E : Type} [TopologicalSpace E] [Finite ι]
    (D : ι → Set E → Prop) (hmono : ∀ c V W, W ⊆ V → D c V → D c W)
    (hex : ∀ c V₀, IsOpen V₀ → V₀.Nonempty → ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ D c V)
    {V₀ : Set E} (w846249 : IsOpen V₀) (w713276 : V₀.Nonempty) :
    ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ c, D c V := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ V ⊆ V₀, IsOpen V ∧ V.Nonempty ∧ ∀ c ∈ s, D c V by
    obtain ⟨V, h1, h2, h3, h4⟩ := h Finset.univ
    exact ⟨V, h1, h2, h3, fun c => h4 c (Finset.mem_univ c)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨V₀, subset_rfl, w846249, w713276, by simp⟩
  | insert a s ha ih =>
    obtain ⟨V, hV, hVo, w536982, hD⟩ := ih
    obtain ⟨W, hW, w909655, w339715, w838079⟩ := hex a V hVo w536982
    refine ⟨W, hW.trans hV, w909655, w339715, fun c hc => ?_⟩
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact w838079
    · exact hmono c V W hW (hD c hc)

private lemma w765933 {F : Type} [Field F] {A : w864268 F} {σ : F →+* ℂ}
    {ψ : (Fin A.dim → ℂ) → A.v566686 σ} {L : Type} [Field L] [Algebra F L] {i : L →+* ℂ}
    (hσ : i.comp (algebraMap F L) = σ) {d : ℕ} {b : Module.Basis (Fin d) F L} {M : ℕ}
    (hM : 0 < M) {Ω : Matrix (Fin A.dim) (Fin A.dim) ℂ} (w976298 : w137641 Ω)
    (w706694 : w581263)
    (hdisj : ∀ (n : ℕ) (c : Fin n → ℂ) (f : Fin n → A.v777681)
      (h : Fin n → (Fin A.dim → ℂ) → ℂ) (V : Set (Fin A.dim → ℂ)), IsOpen V → V.Nonempty →
      (letI := σ.toAlgebra; LinearIndependent F c) → (∀ k, A.w754741 ψ (f k) (h k) V) →
      (∀ z ∈ V, ∑ k, c k * h k z = 0) → ∀ k, f k = 0)
    {V : Set (Fin A.dim → ℂ)} (hVo : IsOpen V) (w536982 : V.Nonempty)
    (hr : ∀ c, w065651 A ψ i b V fun z => w518980 hM Ω c z)
    {P : MvPolynomial (w935068 A.dim M) ℂ} (hP : P ∈ w798904 ℂ (RingHom.id ℂ) Ω M)
    (w : (Fin A.dim → ℂ) → ℂ) (hw : ∀ z ∈ V, w z ≠ 0)
    (w269974 : ∀ Q : MvPolynomial (w935068 A.dim M) L, (∀ α, Q.coeff α ≠ 0 → P.coeff α ≠ 0) →
      ∀ z ∈ V, eval₂ i (fun c => w304546 M Ω z c) Q =
        w z * eval₂ i (fun c => w518980 hM Ω c z) Q) :
    P ∈ Ideal.map (MvPolynomial.map i) (w798904 L i Ω M) := by
  obtain ⟨m, c, Q, hc, hsupp, w788995⟩ := w007682 i P
  have w895817 : ∀ k, w065651 A ψ i b V
      fun z => eval₂ i (fun c => w518980 hM Ω c z) (Q k) :=
    fun k => w010925 hσ hr (Q k)
  choose G H hGH w528251 using w895817
  have w528251 : ∀ k, ∀ z ∈ V, eval₂ i (fun c => w518980 hM Ω c z) (Q k) =
      ∑ l, i (b l) * H k l z := w528251
  have hrel : ∀ z, ∑ k, c k * eval₂ i (fun c => w304546 M Ω z c) (Q k) = 0 := by
    intro z
    have h := (w619381 _ _ _).1 hP z
    rw [w788995] at h
    simpa [eval₂_sum, eval₂_mul, eval₂_C, eval₂_map] using h
  have hsum : ∀ z ∈ V, ∑ p : Fin d × Fin m, i (b p.1) * c p.2 * H p.2 p.1 z = 0 := by
    intro z hz
    have h1 : ∑ k, c k * (w z * ∑ l, i (b l) * H k l z) = 0 := by
      rw [← hrel z]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [w269974 (Q k) (hsupp k) z hz, w528251 k z hz]
    have h2 : w z * ∑ k, c k * ∑ l, i (b l) * H k l z = 0 := by
      rw [Finset.mul_sum, ← h1]
      exact Finset.sum_congr rfl fun k _ => by ring
    have h3 := (mul_eq_zero.mp h2).resolve_left (hw z hz)
    rw [← h3, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have w579418 : ∀ k l, G k l = 0 := by
    intro k l
    let _ := σ.toAlgebra
    have w745081 := (w861484 i hσ b hc).comp _ finProdFinEquiv.symm.injective
    have := hdisj (d * m) (fun j => i (b (finProdFinEquiv.symm j).1) * c (finProdFinEquiv.symm j).2)
      (fun j => G (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1)
      (fun j => H (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1) V hVo w536982 w745081
      (fun j => hGH _ _)
      (fun z hz => (finProdFinEquiv.symm.sum_comp
        (fun p => i (b p.1) * c p.2 * H p.2 p.1 z)).trans (hsum z hz))
      (finProdFinEquiv (l, k))
    simpa using this
  have w307406 : ∀ k, ∀ z ∈ V, eval₂ i (fun c => w304546 M Ω z c) (Q k) = 0 := by
    intro k z hz
    rw [w269974 (Q k) (hsupp k) z hz, w528251 k z hz]
    have hH : ∀ l, H k l z = 0 := fun l =>
      w864268.w754741.v500185 A ψ (w579418 k l ▸ hGH k l) z hz
    simp [hH]
  obtain ⟨z₀, hz₀⟩ := w536982
  have hQ : ∀ k, Q k ∈ w798904 L i Ω M := fun k =>
    (w619381 _ _ _).2 (w018471 w706694 i w976298 (Q k) hVo hz₀ (w307406 k))
  rw [w788995]
  exact Ideal.sum_mem _ fun k _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hQ k))

public theorem w011599 : w435550 := by
  intro w706694 hhom w483853 w775088 _ M hM w376869 K _ A σ Ω U t u N w976298 hA L _ _ _ j i y hσ hy w796801
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro P hP
    rw [Ideal.mem_comap, w619381]
    rw [w619381] at hP
    intro z
    simpa [eval₂_map] using hP z
  · intro P hP
    have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
    have hcont : Continuous fun z => w304546 M Ω z (w450659 hM) :=
      (w429382.w093723 w976298.2 _).continuous
    obtain ⟨z₁, hz₁⟩ := w982218 A.dim M Ω w976298 (w450659 hM)
    have w846249 : IsOpen {z | w304546 M Ω z (w450659 hM) ≠ 0} :=
      isOpen_ne_fun hcont continuous_const
    obtain ⟨V, w430636, hVo, w536982, hD⟩ := w402293
      (fun c V => ∃ (n : ℕ) (a : Fin n → L) (f : Fin n → A.v777681)
        (h : Fin n → (Fin A.dim → ℂ) → ℂ), (∀ k, A.w754741 (A.w679184 u N M) (f k) (h k) V) ∧
        ∀ z ∈ V, w518980 hM Ω c z = ∑ k, i (a k) * h k z)
      (fun c V W hW ⟨n, a, f, h, hf, he⟩ =>
        ⟨n, a, f, h, fun k => (hf k).mono hW, fun z hz => he z (hW hz)⟩)
      (fun c V₀ ho w713276 => by
        obtain ⟨n, a, f, w264725⟩ := w775088 M hM w376869 K A σ Ω U t u N w976298 hA L j i y hσ hy w796801 c
        obtain ⟨h, V, hV, hVo, w536982, hf, he⟩ := w264725 V₀ ho w713276
        exact ⟨V, hV, hVo, w536982, n, a, f, h, hf, he⟩)
      w846249 ⟨z₁, hz₁⟩
    have hr : ∀ c, w065651 A (A.w679184 u N M) i (Module.finBasis K L) V
        fun z => w518980 hM Ω c z := by
      intro c
      obtain ⟨n, a, f, h, hf, he⟩ := hD c
      exact (w856183 Finset.univ fun k _ =>
        w902718 hσ (hf k) (a k)).congr fun z hz => (he z hz).symm
    have hdisj := (w483853 _ A σ U t u N M hM hA.1 hA.2.1).2.2
    have hθ : ∀ z ∈ V, w304546 M Ω z (w450659 hM) ≠ 0 := fun z hz => w430636 hz
    rcases Nat.eq_zero_or_pos A.dim with hg | hg
    · refine w765933 hσ hM w976298 w706694 hdisj hVo w536982 hr hP (fun _ => 1)
        (fun _ _ => one_ne_zero) fun Q _ z _ => ?_
      simp only [w518980, w827734 hg, div_one, one_mul]
    · rw [← sum_homogeneousComponent P]
      refine Ideal.sum_mem _ fun e _ => ?_
      refine w765933 hσ hM w976298 w706694 hdisj hVo w536982 hr
        (hhom A.dim M hg ℂ (RingHom.id ℂ) Ω w976298 P hP e)
        (fun z => w304546 M Ω z (w450659 hM) ^ e)
        (fun z hz => pow_ne_zero _ (hθ z hz)) fun Q hQ z hz => ?_
      have w261472 : Q.IsHomogeneous e := fun α hα =>
        homogeneousComponent_isHomogeneous e P (hQ α hα)
      rw [← w709611 i w261472]
      congr 1
      funext c
      rw [w518980, mul_div_cancel₀ _ (hθ z hz)]

end w439130.w611278
