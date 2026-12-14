import P.M19154
import P.M32617

set_option autoImplicit false
noncomputable section
namespace w803620.w217887
open IntermediateField GT w955610 w740347.w196953.J Set
open w848704 (w687479)
section
variable {k Ω R L B Λ S I I' : Type} [Field k] [Field Ω] [Field R] [Field L] [Field B] [Algebra Ω R] [Algebra Ω L] [Algebra Ω B] {r : ℕ} (ψ : Fin r → R)
theorem w407911 [Fintype I] [Fintype I'] {ι : I → R →ₐ[Ω] L} (h : v499093 ι) (e : I' ≃ I) : v499093 (ι ∘ e) :=
  ⟨(e.iSup_comp (g := fun i => (ι i).fieldRange)).trans h.1, by rw [Fintype.card_congr e]; exact h.2⟩
variable [Fintype Λ]
theorem w609303 [Fintype S] (ι : (Λ × S) × Fin r → R →ₐ[Ω] L) : w059037 ψ ι = ∏ l, w059037 ψ (ι ∘ v641011 l) := Fintype.prod_prod_type _
theorem w123544 [Fintype S] (ι : (Λ × S) × Fin r → R →ₐ[Ω] L) (π : Λ → Equiv.Perm (S × Fin r)) : w059037 ψ (ι ∘ v057790 π) = ∏ l, w059037 ψ ((ι ∘ v641011 l) ∘ π l) :=
  (w609303 ψ _).trans (Finset.prod_congr rfl fun l _ => congrArg (w059037 ψ) (w415180 π ι l))
theorem w983049 (F : Type) [Field F] [Algebra k F] [Algebra F L] [Algebra k L] [IsScalarTower k F L] (ι : Λ × Fin r → R →ₐ[Ω] L) : ∀ x ∈ Φ k ψ ι, x ∈ Φ F ψ ι :=
  show Φ k ψ ι ≤ (Φ F ψ ι).restrictScalars k from adjoin_le_iff.2 (subset_adjoin F _)
variable [Algebra k B] [Algebra k L] (α : B →ₐ[k] L) {j : Λ × Fin r → R →ₐ[Ω] B} {j' : Λ × Fin r → R →ₐ[Ω] L}
theorem w608453 (h : ∀ i a, α (j i a) = j' i a) : α (w059037 ψ j) = w059037 ψ j' :=
  v797047 (α : B →+* L) (fun l a b => j (l, a) (ψ b)) (fun l a b => j' (l, a) (ψ b)) fun l a b => h (l, a) (ψ b)
theorem w974397 (h : ∀ i a, α (j i a) = j' i a) (π : Equiv.Perm (Λ × Fin r)) : α (w059037 ψ (j ∘ π) / w059037 ψ j) = w059037 ψ (j' ∘ π) / w059037 ψ j' := by
  rw [map_div₀, w608453 ψ α h, w608453 ψ α (j := j ∘ π) (j' := j' ∘ π) fun i => h (π i)]
theorem w533356 (h : ∀ i a, α (j i a) = j' i a) : ∀ x ∈ Φ k ψ j, α x ∈ Φ k ψ j' :=
  show Φ k ψ j ≤ (Φ k ψ j').comap α from adjoin_le_iff.2 (range_subset_iff.2 fun π =>
    show α (w059037 ψ (j ∘ π) / w059037 ψ j) ∈ Φ k ψ j' from subset_adjoin _ _ ⟨π, (w974397 ψ α h π).symm⟩)
end

theorem w113447 {F L B σ Λ P Q T : Type} [Field F] [Field L] [Field B] [Algebra F L] [Algebra F B] [Fintype σ] [DecidableEq σ] [Fintype Λ] [Fintype Q] [Fintype T]
    {D : σ → Derivation F L L} {O : ValuationSubring L} (o : Over F O) {m c C : ℕ} (α : Λ ⊕ Fin (c * C + c) → B →ₐ[F] L) (ρ : P → B) (x : Q → L) (w₀ : T → B)
    (w : Λ ⊕ Fin (c * C + c) → T → L) (w784294 : ∀ l a, w l a = α l (w₀ a)) {f : B} (hf : f ∈ Submodule.span F (range ρ) ^ C) (hw : ∀ a, f * w₀ a ∈ Submodule.span F (range ρ) ^ C)
    {G : L} {h : O.ValueGroup} (g1 : w588642 D O m G (h ^ c)) (g2 : ∀ q, w588642 D O m (G * x q) (h ^ c)) (w731638 : ∀ π : _ → P, w588642 D O m (G * ∏ l, α l (ρ (π l))) (h ^ c))
    (hb : ∀ l, h ≤ ht (w l) O) : w588642 D O (C * m + m) (G ^ C * (∏ l, α l f) * G) (ht x O * ∏ l, ht (w (.inl l)) O)⁻¹ := by
  obtain ⟨u, hu, u0, w012213⟩ := w549013 x O
  choose v w573381 v0 ev using fun l => w549013 (w l) O
  have h1 : w588642 D O m (G * u) (h ^ c) := by
    rcases hu with e | ⟨π, e⟩
    · rw [e, mul_one]; exact g1
    · rw [← e]; exact g2 π
  have h2 : ∀ l, ∃ f' ∈ Submodule.span F (range ρ) ^ C, α l f' = α l f * v l := fun l => by
    rcases w573381 l with e | ⟨a, e⟩
    · exact ⟨f, hf, by rw [e, mul_one]⟩
    · exact ⟨_, hw a, by rw [map_mul, ← e, w784294]⟩
  choose f' hf' w160708 using h2
  have h3 : w588642 D O (C * m) (G ^ C * ∏ l, α l (f' l)) ((h ^ c) ^ C) := w601208 (o := o) le_rfl C (w683382 α ρ G (w404386 D m (h ^ c) F o) w731638 C f' hf')
  have h4 := (h3.mul h1).smul (g' := (u * ∏ l, v l)⁻¹) (γ' := (ht x O * ∏ l, ht (w (.inl l)) O)⁻¹) (by
    rw [map_inv₀, map_mul, map_prod, w012213, Finset.prod_congr rfl fun l _ => ev l, Fintype.prod_sum_type, ← pow_mul, ← pow_add]
    refine v759039 ?_ (Finset.prod_ne_zero_iff.2 fun l _ => (w414510 _ _).ne')
    have := Finset.pow_card_le_prod Finset.univ (fun l => ht (w (.inr l)) O) _ fun l _ => hb (.inr l)
    rwa [Finset.card_univ, Fintype.card_fin] at this)
  rwa [Finset.prod_congr rfl fun l _ => w160708 l, w661896 _ _ _ u0 v0] at h4

section
variable {F Ω R B L Λ : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Field L] [Algebra F Ω] [Algebra Ω R] [Algebra F R] [IsScalarTower F Ω R]
  [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] [Algebra Ω L] [Algebra F L] [IsScalarTower F Ω L] [Fintype Λ] {r s : ℕ} {ψ : Fin r → R}
theorem gen (hC : w224932) (w971688 : v021549 Ω R) (ge : v775441 Ω R) (bi : w450223 Ω ψ) (hs : 4 ≤ s) {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (w360757 : v499093 ι) (l : Λ)
    (E₀ : IntermediateField (Φ F ψ ι) L) (h : ∀ i a, ι (v641011 l i) a ∈ E₀) : E₀ = ⊤ := by
  obtain ⟨-, -, cr⟩ := hC F Ω R w971688 ge r ψ bi _ L ι w360757
  obtain ⟨e⟩ := v602423 (s := s) (by omega) bi.1
  obtain ⟨E, hE⟩ : ∃ E : IntermediateField Ω L, ∀ x, x ∈ E ↔ x ∈ E₀ := ⟨E₀.toSubfield.toIntermediateField fun a => by
    rw [← (ι (v641011 l (e none))).commutes a]; exact h _ _, fun _ => Iff.rfl⟩
  have cd : 4 ≤ Fintype.card (Λ × Fin s) := hs.trans ((Fintype.card_fin s).ge.trans (Fintype.card_le_of_injective (Prod.mk l) (Prod.mk_right_injective l)))
  obtain ⟨A, -, hA, hz⟩ := cr cd (e.trans (v641011 l))
  have h1 : ⨆ i, (ι ((e.trans (v641011 l)) i)).fieldRange ≤ E := iSup_le fun i => by
    rintro _ ⟨a, rfl⟩
    exact (hE _).2 (h (e i) a)
  have h2 : ⊤ ≤ E := w360757.1.ge.trans (iSup_le fun p => by
    obtain ⟨c', ν, hν, h⟩ := hz p
    exact v749107 bi.2.2 E (ι p) A (fun a b => h1 (hA a b)) c' ν (fun a => (hE _).2 (E₀.algebraMap_mem ⟨ν a, hν a⟩)) h)
  exact eq_top_iff.2 fun x _ => (hE x).1 (h2 trivial)

theorem v357690 (hP : w896348) (hC : w224932) (w971688 : v021549 Ω R) (ge : v775441 Ω R) (bi : w450223 Ω ψ) {j : Fin s × Fin r → R →ₐ[Ω] B} (pj : v499093 j)
    {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (w360757 : v499093 ι) (l : Λ) : ∃ (α : B →ₐ[F] L) (β : Φ F ψ j →+* Φ F ψ ι), (∀ i a, α (j i a) = (ι ∘ v641011 l) i a) ∧
      (∀ a, α (algebraMap Ω B a) = algebraMap Ω L a) ∧ ∀ a, algebraMap _ L (β a) = (α : B →+* L) (algebraMap _ B a) := by
  have := w684624 F Ω
  obtain ⟨-, -, -, -, -, -, pB⟩ := hP.2 Ω R w971688 ge B _ j pj
  obtain ⟨-, le, -⟩ := hC F Ω R w971688 ge r ψ bi _ L ι w360757
  obtain ⟨α, hα⟩ := pB L _ ι (v641011 l) w360757
  exact ⟨α.restrictScalars F, ((α : B →+* L).comp (algebraMap (Φ F ψ j) B)).codRestrict _ fun a =>
    le _ (v641011 l) (w533356 ψ (α.restrictScalars F) (j' := ι ∘ v641011 l) hα a a.2), hα, α.commutes, fun _ => rfl⟩

omit [CharZero F] [Algebra F Ω] [Algebra F R] [IsScalarTower F Ω R] [IsScalarTower F Ω B] [IsScalarTower F Ω L] in
theorem w938532 {j : Fin s × Fin r → R →ₐ[Ω] B} {ι : (Λ × Fin s) × Fin r → R →ₐ[Ω] L} (α : Λ → B →ₐ[F] L) (hα : ∀ l i a, α l (j i a) = (ι ∘ v641011 l) i a)
    (π : Λ → Equiv.Perm (Fin s × Fin r)) : ∏ l, α l (w059037 ψ (j ∘ π l) / w059037 ψ j) = w059037 ψ (ι ∘ v057790 π) / w059037 ψ ι := by
  rw [Finset.prod_congr rfl fun l _ => w974397 ψ (α l) (hα l) (π l), Finset.prod_div_distrib, w123544, w609303 ψ ι]
end

theorem w551484 {K L : Type} [Field K] [Field L] [Algebra K L] {θ : L} {χ : Polynomial K} (h : adjoin K {θ} = ⊤) (m : χ.Monic) (e : Polynomial.aeval θ χ = 0) :
    Algebra.IsAlgebraic K L := ⟨fun x => w249451 (F := K) (RingHom.id L) (S := {θ}) (fun a => isAlgebraic_algebraMap a) (by
    rintro _ rfl
    exact ⟨_, m.ne_zero, e⟩) ((w547571 h).isAlgebraic x)⟩

set_option maxHeartbeats 400000 in
theorem v044035 (hP : w896348) (hD : w164138) (hC : w224932) {F Ω R B : Type} [Field F] [CharZero F] [Field Ω] [Field R] [Field B] [Algebra F Ω] [Algebra Ω R] [Algebra F R]
    [IsScalarTower F Ω R] [Algebra Ω B] [Algebra F B] [IsScalarTower F Ω B] (w442252 : v021549 F Ω) (w971688 : v021549 Ω R) (ge : v775441 Ω R) {r : ℕ} {ψ : Fin r → R} (bi : w450223 Ω ψ)
    {m l s : ℕ} (c : ℕ) (hm : 0 < m) (b : Fin l → Ω) (hs : 4 ≤ s) (j : Fin s × Fin r → R →ₐ[Ω] B) (pj : v499093 j) (al : Algebra.IsAlgebraic (Φ F ψ j) B) :
    ∃ M M' : ℕ, 0 < M ∧ w225957 F Ω R (((Fin M ⊕ Fin M') × Fin s) × Fin r) fun L _ _ _ _ ι => ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (z : σ → L) (D : σ → Derivation F L L)
      (g : Ω), g ≠ 0 → w387038 z D → (∀ π : Equiv.Perm (((Fin M ⊕ Fin M') × Fin s) × Fin r), w161820 D m (fun O => ht (algebraMap Ω L ∘ b) O ^ c) (g • w059037 ψ (ι ∘ π))) →
      w909576 F (Φ F ψ ι) ∧ Algebra.IsAlgebraic (Φ F ψ ι) L := by
  have := w684624 F Ω
  have := w684624 F (Φ F ψ j)
  obtain ⟨w953869, -⟩ := hP.2 Ω R w971688 ge B _ j pj
  obtain ⟨w271445, -⟩ := hC F Ω R w971688 ge r ψ bi _ B j pj
  have : FiniteDimensional (Φ F ψ j) B := v021549.fin (v021549.top (Φ F ψ j) (v021549.trans w442252 w953869))
  obtain ⟨θ, χ, T, hT⟩ := w228561 (K := Φ F ψ j) (algebraMap Ω B ∘ b)
  obtain ⟨C, f, w085608, hf, hw⟩ := den (F := F) (fun π : Equiv.Perm (Fin s × Fin r) => w059037 ψ (j ∘ π) / w059037 ψ j)
    ⟨1, by simp only [Equiv.Perm.coe_one, Function.comp_id, div_self w271445]⟩ (fun a : T => algebraMap _ B a.1) fun a => a.1.2
  have pos : 0 < C * m + m := Nat.add_pos_right _ hm
  refine ⟨C * m + m, c * C + c, pos, fun L _ _ _ _ ι w360757 σ _ _ z D g w586492 w357546 hg => ?_⟩
  obtain ⟨w277002, -⟩ := hC F Ω R w971688 ge r ψ bi _ L ι w360757
  choose α β hα cα hβ using v357690 (F := F) hP hC w971688 ge bi pj w360757
  choose l1 w079641 w166225 w285968 using fun l => hT (Φ F ψ ι) L (β l) (α l) (hβ l)
  have top : ∀ l, adjoin (Φ F ψ ι) {(α l : B →+* L) θ} = ⊤ := fun l => gen hC w971688 ge bi hs w360757 l _ fun i a =>
    (congrArg (· ∈ adjoin (Φ F ψ ι) {(α l : B →+* L) θ}) (hα l i a)).mp (l1 l (j i a))
  have w452268 := w551484 (top (.inl ⟨0, pos⟩)) (w079641 _) (w166225 _)
  obtain ⟨x, hx⟩ : ∃ x : Equiv.Perm (((Fin (C * m + m) ⊕ Fin (c * C + c)) × Fin s) × Fin r) → Φ F ψ ι, ∀ π, algebraMap _ L (x π) = w059037 ψ (ι ∘ π) / w059037 ψ ι :=
    ⟨fun π => ⟨w059037 ψ (ι ∘ π) / w059037 ψ ι, subset_adjoin _ _ ⟨π, rfl⟩⟩, fun _ => rfl⟩
  have w541791 : adjoin F (range x) = ⊤ := w018858 (E := Φ F ψ ι) rfl x (range_subset_iff.2 fun π => ⟨π, hx π⟩)
  have w400965 : g • w059037 ψ ι ≠ 0 := smul_ne_zero w586492 w277002
  have w979360 : (g • w059037 ψ ι) ^ C * (∏ l, α l f) * (g • w059037 ψ ι) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ w400965) (Finset.prod_ne_zero_iff.2 fun l _ => (map_ne_zero (α l)).2 w085608)) w400965
  have w368920 : ∀ l, ∃ (θ : L) (χ : Polynomial (Φ F ψ ι)), adjoin (Φ F ψ ι) {θ} = ⊤ ∧ ∀ O, Over F O → (∀ a : T, algebraMap _ L (β l a) ∈ O) → w862183 O θ χ :=
    fun l => ⟨_, _, top l, fun O _ h => ⟨w079641 l, w166225 l, (w285968 l O).2 h⟩⟩
  refine ⟨hD F (Φ F ψ ι) L σ T _ z D x _ (fun l a => β (.inl l) a) _ w357546 (w547571 w541791) w452268 pos w979360 (fun l => w368920 (.inl l)) fun O o => ?_, w452268⟩
  have h0 : ∀ π : Equiv.Perm _, w588642 D O m (g • w059037 ψ ι * (w059037 ψ (ι ∘ π) / w059037 ψ ι)) (ht (algebraMap Ω L ∘ b) O ^ c) := fun π => by
    rw [smul_mul_assoc, mul_div_cancel₀ _ w277002]
    exact hg π O o
  have h1 : w588642 D O m (g • w059037 ψ ι) (ht (algebraMap Ω L ∘ b) O ^ c) := by
    have := hg 1 O o
    rwa [Equiv.Perm.coe_one, Function.comp_id] at this
  exact w113447 o.2 α _ (algebraMap _ L ∘ x) _ (fun l => algebraMap _ L ∘ fun a : T => β l a) (fun l a => hβ l a) hf hw h1
    (fun π => by rw [Function.comp_apply, hx]; exact h0 π) (fun π => by rw [w938532 α hα π]; exact h0 _) fun l => w161048 (w017923 _ _) fun i =>
      (congrArg O.valuation (cα l (b i))).ge.trans ((w285968 l O).1 _ (w017923 _ O) (w647261 (algebraMap _ L ∘ fun a : T => β l a) O) i)

theorem w926698 : w803620.w793860 := by
  intro hF _ hR hP hD hN hC hU hB Ω R τ κ _ _ _ _ _ _ _ _ _ _ t y D w442252 tb w357546 ge gt
  classical
  have := w684624 w687479 Ω
  obtain ⟨m, hm, c, l, r, b, ψ, bi, hb⟩ := hB Ω R τ κ t y D w442252 tb w357546 ge gt
  let p : Set τ → Prop := fun A => ∀ (Λ : Type) [Fintype Λ], w225957 w687479 Ω R (Λ × Fin r) fun L _ _ _ _ ι => AlgebraicIndepOn (Φ w687479 ψ ι) (algebraMap Ω L ∘ t) A
  obtain ⟨A, -, w382937⟩ := Finite.exists_le_maximal (p := p) (a := ∅) fun Λ _ L _ _ _ _ ι _ => algebraicIndependent_empty_type
  obtain ⟨F, n, s, e, hs, top, w580646, w995763⟩ := v036057 tb A
  have := w684624 w687479 F
  have w563421 : ∀ (L : Type) [Field L] [Algebra Ω L], ∀ i ∈ A, algebraMap Ω L (t i) ∈ range (algebraMap F L) := fun L _ _ i hi =>
    ⟨s (e.symm ⟨i, hi⟩), congrArg (algebraMap Ω L) ((hs _).trans (by rw [e.apply_symm_apply]))⟩
  have w735378 : ∀ (L : Type) [Field L] [Algebra Ω L] (E : IntermediateField F L), ∀ i ∈ A, IsAlgebraic E (algebraMap Ω L (t i)) := fun L _ _ E i hi => by
    obtain ⟨a, ha⟩ := w563421 L i hi
    exact w817848 (ha ▸ E.algebraMap_mem a)
  have ev : ∀ i, ∃ s₀, ∀ s ≥ s₀, ∀ (L : Type) [Field L] [Algebra Ω L] (ι : Fin s × Fin r → R →ₐ[Ω] L), v499093 ι → IsAlgebraic (Φ F ψ ι) (algebraMap Ω L (t i)) := fun i => by
    by_cases hi : i ∈ A
    · exact ⟨0, fun s _ L _ _ ι _ => w735378 L _ i hi⟩
    by_contra q
    refine hi (w382937.2 (y := insert i A) (fun Λ _ L _ _ _ _ ι w360757 => by_contra fun nd => q ⟨Fintype.card Λ, fun s hs L' _ _ ι' w903052 => ?_⟩) (subset_insert _ _) (mem_insert _ _))
    obtain ⟨ε⟩ : Nonempty (Λ × Fin r ↪ Fin s × Fin r) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin s]; exact Nat.mul_le_mul_right _ hs)
    obtain ⟨-, -, -, -, -, -, w066048⟩ := hP.2 Ω R w357546.fg ge L _ ι w360757
    obtain ⟨α, hα⟩ := w066048 L' _ ι' ε w903052
    obtain ⟨-, le, -⟩ := hC F Ω R w357546.fg ge r ψ bi (Fin s) L' ι' w903052
    have n1 : IsAlgebraic (adjoin (Φ w687479 ψ ι) ((algebraMap Ω L ∘ t) '' A)) (algebraMap Ω L (t i)) :=
      isAlgebraic_adjoin_iff.2 (by_contra fun h => nd ((AlgebraicIndepOn.insert_iff hi).2 ⟨w382937.1 Λ L ι w360757, h⟩))
    have a1 : ∀ a : Φ w687479 ψ ι, IsAlgebraic (Φ F ψ ι') ((α : L →+* L') (algebraMap _ L a)) := fun a =>
      w817848 (le Λ ε (w533356 ψ (α.restrictScalars F) (j' := ι' ∘ ε) hα a (w983049 ψ F ι a a.2)))
    have a2 : ∀ a ∈ (algebraMap Ω L ∘ t) '' A, IsAlgebraic (Φ F ψ ι') ((α : L →+* L') a) := by
      rintro _ ⟨i', h, rfl⟩
      exact (congrArg (IsAlgebraic (Φ F ψ ι')) (α.commutes (t i'))).mpr (w735378 L' _ i' h)
    exact (congrArg (IsAlgebraic (Φ F ψ ι')) (α.commutes (t i))).mp (w249451 (α : L →+* L') a1 a2 n1)
  choose s₀ h₀ using ev
  obtain ⟨s₁, h₁⟩ := hU F Ω R w357546.fg ge r ψ bi gt
  obtain ⟨N, h4, h5, w911673⟩ : ∃ N, 4 ≤ N ∧ s₁ ≤ N ∧ ∀ i, s₀ i ≤ N :=
    ⟨4 + s₁ + Finset.univ.sup s₀, by omega, by omega, fun i => (Finset.le_sup (Finset.mem_univ i)).trans (Nat.le_add_left _ _)⟩
  obtain ⟨B, _, _, j, pj⟩ := hP.1 Ω R w357546.fg (Fin N × Fin r)
  have al : Algebra.IsAlgebraic (Φ F ψ j) B := by
    have a1 : ∀ d : w687479, IsAlgebraic (Φ F ψ j) (algebraMap Ω B (algebraMap w687479 Ω d)) := fun d => w817848 ((Φ F ψ j).algebraMap_mem (algebraMap w687479 F d))
    have a2 : ∀ a ∈ range t, IsAlgebraic (Φ F ψ j) (algebraMap Ω B a) := forall_mem_range.2 fun i => h₀ i N (w911673 i) B j pj
    have a3 : ∀ a : Ω, IsAlgebraic (Φ F ψ j) (RingHom.id B (algebraMap Ω B a)) := fun a => w249451 (algebraMap Ω B) a1 a2 (tb.isAlgebraic_field.isAlgebraic a)
    have w560602 : Algebra.IsAlgebraic (adjoin Ω (Φ F ψ j : Set B)) B := h₁ N h5 B j pj
    exact ⟨fun x => w249451 (RingHom.id B) a3 (fun x hx => w817848 hx) (w560602.isAlgebraic x)⟩
  obtain ⟨M, M', hM, w544947⟩ := v044035 hP hD hC (v021549.top F w442252) w357546.fg ge bi c hm b h4 j pj al
  obtain ⟨g, w586492, hg⟩ := hb ((Fin M ⊕ Fin M') × Fin N)
  refine ⟨Fintype.card (((Fin M ⊕ Fin M') × Fin N) × Fin r), Fintype.card_pos_iff.2 ⟨((.inl ⟨0, hM⟩, ⟨0, by omega⟩), ⟨0, bi.1⟩)⟩, fun L _ _ _ _ ι₀ p₀ => ?_⟩
  obtain ⟨ι, w360757⟩ : ∃ ι : ((Fin M ⊕ Fin M') × Fin N) × Fin r → R →ₐ[Ω] L, v499093 ι := ⟨_, w407911 p₀ (Fintype.equivFin _)⟩
  obtain ⟨fL, -, -, w951282, -⟩ := hP.2 Ω R w357546.fg ge L _ ι w360757
  have w268104 : v021549 w687479 L := v021549.trans w442252 fL
  obtain ⟨D', w608077, -⟩ := (hF F L (v021549.top F w268104) _ (Z (fun i : ↥Aᶜ => t i) y ι) (w398686 w995763 (w951282 κ y w357546.tb))).1
  obtain ⟨g1, g2⟩ := w544947 L ι w360757 _ _ D' g w586492 w608077 fun π O o => by
    obtain ⟨-, -, -, w517820, -⟩ := hP.2 Ω R w357546.fg ge L _ (ι ∘ π) (w407911 w360757 π)
    obtain ⟨D₁, f₁, -⟩ := (hF w687479 L w268104 _ (Z t y (ι ∘ π)) (w398686 tb (w517820 κ y w357546.tb))).1
    let ε := (Function.Embedding.subtype (· ∈ Aᶜ)).sumMap (π.symm.toEmbedding.prodMap (Function.Embedding.refl κ))
    have e1 : Z t y (ι ∘ π) ∘ ε = Z (fun i : ↥Aᶜ => t i) y ι := funext (by
      rintro (i | ⟨q, a⟩)
      · rfl
      · exact congrArg (fun q => ι q (y a)) (π.apply_symm_apply q))
    have e2 : ∀ i ∉ range ε, Z t y (ι ∘ π) i ∈ range (algebraMap F L) := by
      rintro (i | ⟨q, a⟩) h
      · exact w563421 L i (by_contra fun hi => h ⟨.inl ⟨i, hi⟩, rfl⟩)
      · exact (h ⟨.inr (π q, a), congrArg (fun q => Sum.inr (q, a)) (π.symm_apply_apply q)⟩).elim
    exact ((hR w687479 F L _ _ _ D₁ D' ε f₁ (by rw [e1]; exact w608077) e2).2 O o _ _ _).1 (hg L _ (w407911 w360757 π) D₁ f₁ O o.v105279)
  have w465623 : AlgebraicIndependent (Φ w687479 ψ ι) (algebraMap F L ∘ s) := by
    have := AlgebraicIndependent.comp (w382937.1 _ L ι w360757) e e.injective
    rwa [show algebraMap F L ∘ s = _ from funext fun i => congrArg (algebraMap Ω L) (hs i)]
  obtain ⟨φ, w143137, w864767⟩ := v456095 (W := Φ w687479 ψ ι) (E := Φ F ψ ι) rfl rfl w580646 w465623
  refine ⟨Φ w687479 ψ ι, hN w687479 F (Φ F ψ ι) (Φ w687479 ψ ι) φ n s w580646.1 top (w349861 (E := Φ w687479 ψ ι) rfl) ⟨w143137, w864767⟩ g1, ⟨fun x => ?_⟩⟩
  have a1 : ∀ a : F, IsAlgebraic (adjoin Ω (Φ w687479 ψ ι : Set L)) (RingHom.id L (algebraMap F L a)) := fun a => w817848 (IntermediateField.algebraMap_mem _ (a : Ω))
  have a2 : ∀ a ∈ range fun π : Equiv.Perm _ => w059037 ψ (ι ∘ π) / w059037 ψ ι, IsAlgebraic (adjoin Ω (Φ w687479 ψ ι : Set L)) (RingHom.id L a) :=
    fun a h => w817848 (subset_adjoin Ω _ (subset_adjoin w687479 _ h))
  exact w249451 (RingHom.id L) a1 a2 (g2.isAlgebraic x)
end w803620.w217887
