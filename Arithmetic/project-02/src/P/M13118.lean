module
public import P.M79385
public import P.M16898
public import P.M37804
public import P.M28989
public import P.M78684
public import P.M94844
public import P.M35996
public import P.M57073
public import P.M56140

@[expose] public section

noncomputable section
namespace w387988.w430892
open MvPolynomial w439130.V.w618655

namespace w444178

section Linear
variable {E : Type} [Field E] {g m : ℕ}

def w071253 (e : Fin m → Fin g → E) (σ : Fin m → Fin g) (i a : Fin g) : E :=
  (if a = i then 1 else 0) - ∑ s, e s i * if a = σ s then 1 else 0

theorem w836760 (e : Fin m → Fin g → E) (σ : Fin m → Fin g)
    (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0) (M : Type) [Field M] [Algebra E M] (v : Fin g → M) :
    (∀ i, ∑ a, w071253 e σ i a • v a = 0) ↔
      v ∈ Submodule.span M (Set.range fun j a => algebraMap E M (e j a)) := by
  classical
  have w605702 : ∀ i, ∑ a, w071253 e σ i a • v a = v i - ∑ s, e s i • v (σ s) := by
    intro i
    simp only [w071253, sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [w605702, sub_eq_zero]
  constructor
  · intro h
    have w573381 : v = ∑ s, v (σ s) • fun a => algebraMap E M (e s a) := by
      funext a
      rw [h a]
      simp [Finset.sum_apply, Algebra.smul_def, mul_comm]
    rw [w573381]
    exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
  · intro w573381
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun M).1 w573381
    have hc : ∀ s', (∑ s, c s • fun a => algebraMap E M (e s a)) (σ s') = c s' := by
      intro s'
      simp [Finset.sum_apply, hδ]
    intro a
    simp only [hc]
    simp [Finset.sum_apply, Algebra.smul_def, mul_comm]

end Linear

theorem w910200 {R A M ι : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] [AddCommMonoid M]
    [Module A M] [Module R M] (t : Finset ι) (f : ι → Derivation R A M) (x : A) :
    (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  induction t using Finset.cons_induction with
  | empty => simp
  | cons i t hi ih => rw [Finset.sum_cons, Finset.sum_cons, Derivation.add_apply, ih]

theorem w257707 (S : w192698) {Ω : Type} [Field Ω] [CharZero Ω] [Algebra S.k Ω] [Algebra S.E Ω]
    [IsScalarTower S.k S.E Ω] (θ : S.k) (ξ : Fin (S.r + 1) → Ω) {x : Ω}
    (hx : x ∈ gen fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) :
    x ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have hle : gen (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k Ω θ) ξ) ≤
      (IntermediateField.adjoin S.E (Set.range ξ)).restrictScalars ℚ := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    rcases j with _ | l
    · change algebraMap S.k Ω θ ∈ IntermediateField.adjoin S.E (Set.range ξ)
      rw [IsScalarTower.algebraMap_apply S.k S.E Ω]
      exact IntermediateField.algebraMap_mem _ _
    · change ξ l ∈ IntermediateField.adjoin S.E (Set.range ξ)
      exact IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩
  exact hle hx

theorem w680849 {E K : Type} [Field E] [Field K] [Algebra E K] {g m q : ℕ} (f : Fin m → Fin g → E)
    (e' : Fin q → Fin g → E) (σ' : Fin q → Fin g) (hf : ∀ j, f j = ∑ s, f j (σ' s) • e' s) {v : Fin g → K}
    (w573381 : v ∈ Submodule.span K (Set.range fun j a => algebraMap E K (f j a))) :
    v = ∑ s, v (σ' s) • fun a => algebraMap E K (e' s a) := by
  induction w573381 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    funext a
    have ha := congrArg (algebraMap E K) (congrFun (hf j) a)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul] at ha ⊢
    exact ha
  | zero => simp
  | add x y _ _ hx hy =>
    calc x + y = (∑ s, x (σ' s) • fun a => algebraMap E K (e' s a)) +
          ∑ s, y (σ' s) • fun a => algebraMap E K (e' s a) := congrArg₂ (· + ·) hx hy
      _ = _ := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  | smul c x _ hx =>
    calc c • x = c • ∑ s, x (σ' s) • fun a => algebraMap E K (e' s a) := congrArg _ hx
      _ = _ := by simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem w111186 {F K : Type} [Field F] [Field K] [CharZero F] [Algebra F K] {σ : Type} [Fintype σ] [DecidableEq σ]
    {y : σ → K} (hy : IsTranscendenceBasis F y) (b : σ → Derivation F K K)
    (hb : ∀ i j, b i (y j) = if i = j then 1 else 0) (D : Derivation F K K) : D = ∑ i, D (y i) • b i := by
  classical
  ext f
  have h := w671996.w715105 (D - ∑ i, D (y i) • b i) (S := Set.range y) (by
    rintro _ ⟨j, rfl⟩
    simp [Finset.sum_apply, hb]) (hy.isAlgebraic_field.isAlgebraic f)
  rw [Derivation.sub_apply, sub_eq_zero] at h
  exact h

theorem w311258 {K : Type} [Field K] [CharZero K] {τ : Type} (y : τ → K) {n : ℕ} (hn : 3 ≤ n)
    {c : K} (hc : c * c = c) : w854558 n y c := by
  refine ⟨X none * X none - X none, fun h => ?_, ?_, by simp [hc]⟩
  · have := congrArg (eval fun _ => (2 : ℤ)) h
    simp at this
  · exact (((w721313 _).mul (w721313 _)).v121055 ((w721313 _).mono (by norm_num))).mono (by omega)

variable (S : w192698) {Ω : Type} [Field Ω] [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω]
  {P : S.G.v294081 Ω} {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → Ω}

theorem w128779 (hP : P.v753664 ξ) (ho : S.ω.w402805 o ξ) (D : Derivation S.E Ω Ω) :
    S.w911943 D P = w196361.w594367 (E := S.E) S.ω o ξ D := by
  funext a
  rw [w192698.w911943, w473788.w606158.w326862 S.G S.homogeneous a _ hP ho]
  rfl

theorem w348631 (hP : P.v753664 ξ) (ho : S.ω.w402805 o ξ) {q : ℕ} (e : Fin q → Fin S.ω.g → Ω)
    (σ : Fin q → Fin S.ω.g) (he : ∀ s, e s ∈ LinearMap.range (w196361.w594367 (E := S.E) S.ω o ξ))
    (hδ : ∀ s s', e s (σ s') = if s = s' then 1 else 0)
    (w477261 : ∀ v ∈ LinearMap.range (w196361.w594367 (E := S.E) S.ω o ξ), v = ∑ s, v (σ s) • e s)
    (D : Derivation S.E Ω Ω) :
    w243684 (fun D : Derivation S.E Ω Ω => S.w911943 D P) D ↔ ∀ s a, D (e s a) = 0 := by
  have hw : (fun D : Derivation S.E Ω Ω => S.w911943 D P) = ⇑(w196361.w594367 (E := S.E) S.ω o ξ) :=
    funext fun D => w128779 S hP ho D
  rw [hw]
  constructor
  · intro hD s a
    refine w196361.w090181 he hδ w477261 D (fun x hx => ?_) s a
    obtain ⟨U, rfl⟩ := hx
    obtain ⟨s', hs'⟩ := hD U
    exact ⟨s', hs'.symm⟩
  · intro hD U
    obtain ⟨s', hs'⟩ := w196361.w061880 he w477261 D hD (LinearMap.mem_range_self _ U)
    exact ⟨s', hs'.symm⟩

theorem w012652 (hP : P.v753664 ξ) (ho : S.ω.w402805 o ξ) (D : Derivation S.E Ω Ω)
    (v : Fin S.ω.g → S.E) (w573381 : S.w911943 D P = fun a => algebraMap S.E Ω (v a)) :
    w243684 (fun D : Derivation S.E Ω Ω => S.w911943 D P) D := by
  have hw : (fun D : Derivation S.E Ω Ω => S.w911943 D P) = ⇑(w196361.w594367 (E := S.E) S.ω o ξ) :=
    funext fun D => w128779 S hP ho D
  rw [hw, w196361.w101723 S.closed ho]
  intro t
  refine ⟨0, funext fun a => ?_⟩
  rw [← w128779 S hP ho, w573381, map_zero]
  simp

theorem w788473 (D : Derivation S.E Ω Ω)
    (h : ∀ l, D (ξ l) ∈ IntermediateField.adjoin S.E (Set.range ξ)) {x : Ω}
    (hx : x ∈ IntermediateField.adjoin S.E (Set.range ξ)) : D x ∈ IntermediateField.adjoin S.E (Set.range ξ) := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx =>
    obtain ⟨l, rfl⟩ := hx
    exact h l
  | algebraMap x => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | inv x hx' hx =>
    rw [Derivation.leibniz_inv, smul_eq_mul]
    exact mul_mem (neg_mem (pow_mem (inv_mem hx') 2)) hx
  | mul x y hx' hy' hx hy =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem hy' hx)

end w444178

open w444178 in
theorem w767199 : w444178 := by
  classical
  intro hCK G G' w513829 w252203 S g θ hS Ω _ _ _ _ _ _ P o ξ T hP hT
  obtain ⟨_, w196031, -⟩ := id hS
  have hr : S.r + 1 ≤ g := w196031.2.2.2.1
  have w695476 : S.ω.g ≤ g := w196031.2.2.2.2.2.1
  have hL : v074912.v602443 G := w252203.1
  have hG : w767388 G := w513829.1
  have w922230 : Lift G G' := w513829.lift
  have hfin : ∀ {x : ℕ} (k : ℕ), x = G^[k] g → k ≤ 99 → x ≤ G' g := fun k hx hk => w922230.le hx.le hk
  have w974735 : ∀ {x : ℕ} (k : ℕ), 1 ≤ k → x ≤ g + 1 → x ≤ G^[k] g := fun k hk hx =>
    hx.trans ((hG.w877084 1 g).trans (hG.w324033 hk le_rfl))
  have hgk : ∀ k : ℕ, g ≤ G^[k] g := fun k => hG.w016201 k g
  obtain ⟨hch, w411594, -, w240261⟩ := hP
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have w082438 : IsTranscendenceBasis ℚ (fun t : T => ξ t) := w244035 hT
  have hy₁ : AlgebraicIndependent ℚ (fun t : T => ξ t) := w082438.1
  have hTcard : Fintype.card T ≤ S.r + 1 := by
    rw [Fintype.card_coe]
    simpa using T.card_le_univ
  let W : Option (Fin (S.r + 1)) → Ω := fun j => j.elim (algebraMap S.k Ω θ) ξ
  let K0 : IntermediateField ℚ Ω := gen W
  have w933696 : algebraMap S.k Ω θ ∈ K0 := IntermediateField.subset_adjoin _ _ ⟨none, rfl⟩
  have w285392 : ∀ l, ξ l ∈ K0 := fun l => IntermediateField.subset_adjoin _ _ ⟨some l, rfl⟩
  have hg3 : 3 ≤ G g := by have := hG.w188650 g; omega
  obtain ⟨b, hb⟩ := w671996.w996701 (K := Ω) hT
  have hd : ∀ t l, b t (ξ l) ∈ K0 ∧ w854558 (G (G g)) (fun t : T => ξ t) (b t (ξ l)) := by
    intro t l
    refine w902306 hL hy₁ (g := G g) (w974735 1 le_rfl (by omega)) K0 (fun s => w285392 s)
      ((b t).restrictScalars ℚ) (fun s => ?_) (w285392 l) ((w240261 l).mono (hG.v269580 g).le)
    show b t (ξ s) ∈ K0 ∧ w854558 (G g) (fun t : T => ξ t) (b t (ξ s))
    rw [hb t s]
    split_ifs
    · exact ⟨one_mem _, w311258 _ hg3 (mul_one 1)⟩
    · exact ⟨zero_mem _, w311258 _ hg3 (mul_zero 0)⟩
  let w340883 := w196361.w594367 (E := S.E) S.ω o ξ
  have w863052 : ∀ D, S.w911943 D P = w340883 D := w128779 S w411594 hch
  have hV₁ : ∀ (t : T) a, S.w911943 (b t) P a ∈ K0 ∧
      w854558 (G^[2] (G (G g))) (fun t : T => ξ t) (S.w911943 (b t) P a) := by
    intro t a
    have h := w438028 hL hG S hS hy₁ (m := G (G g)) (hgk 2) K0 w933696 o ξ
      (fun l => ⟨w285392 l, (w240261 l).mono (hgk 2)⟩) (b t) (hd t) a
    rw [w863052]
    exact h
  have w944578 : ∀ D : Derivation S.E Ω Ω, D = ∑ t : T, D (ξ t) • b t := fun D => w111186 hT (fun t => b t) hb D
  have hrange : LinearMap.range w340883 = Submodule.span Ω (Set.range fun (t : T) a => S.w911943 (b t) P a) := by
    apply le_antisymm
    · rintro _ ⟨D, rfl⟩
      rw [w944578 D, map_sum]
      refine Submodule.sum_mem _ fun t _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [w863052]⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact ⟨b t, by funext a; simp only [w863052]⟩
  obtain ⟨q, e, σ, he, hδ, w217862⟩ := w671996.w131125 (LinearMap.range w340883)
  obtain ⟨hc, hY⟩ := w970359 hL hG hy₁ (m := G^[2] (G (G g))) K0
    (fun (t : T) a => S.w911943 (b t) P a) (w974735 4 (by norm_num) (by omega)) hV₁ e σ
    (fun s => by rw [← hrange]; exact he s) hδ (fun v w573381 => w217862 v (by rw [hrange]; exact w573381))
  obtain ⟨A, T', w933929, hcard, hB, halg⟩ :=
    w472767 (fun p : Fin q × Fin S.ω.g => e p.1 p.2) ξ T w082438
  let a := A.card
  let w249967 : Fin a → Ω := fun i => e (A.equivFin.symm i).1.1 (A.equivFin.symm i).1.2
  have hgen : gen w249967 = gen (fun j : A => e j.1.1 j.1.2) := by
    show IntermediateField.adjoin ℚ (Set.range w249967) = IntermediateField.adjoin ℚ (Set.range fun j : A => e j.1.1 j.1.2)
    congr 1
    exact A.equivFin.symm.surjective.range_comp (fun j : A => e j.1.1 j.1.2)
  have w067769 : ∀ s a', IsAlgebraic (gen w249967) (e s a') := fun s a' => hgen ▸ halg (s, a')
  have w225853 : ∀ D : Derivation S.E Ω Ω, (∀ i, D (w249967 i) = 0) → ∀ s a', D (e s a') = 0 := by
    intro D hD s a'
    exact w671996.w715105 (D.restrictScalars ℚ) (S := Set.range w249967)
      (by rintro _ ⟨i, rfl⟩; exact hD i) (w067769 s a')
  have w860526 : ∀ D : Derivation S.E Ω Ω,
      w243684 (fun D : Derivation S.E Ω Ω => S.w911943 D P) D ↔ ∀ i, D (w249967 i) = 0 := by
    intro D
    rw [w348631 S w411594 hch e σ he hδ w217862 D]
    exact ⟨fun h i => h _ _, w225853 D⟩
  have w998288 : ∀ x : S.E, algebraMap S.E Ω x ∈ (algebraicClosure (gen w249967) Ω).toSubfield := by
    intro x
    show algebraMap S.E Ω x ∈ algebraicClosure (gen w249967) Ω
    rw [mem_algebraicClosure_iff]
    exact IsAlgebraic.tower_top (gen w249967) (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic x))
  let C : IntermediateField S.E Ω := (algebraicClosure (gen w249967) Ω).toSubfield.toIntermediateField w998288
  have w402071 : ∀ x, x ∈ C ↔ IsAlgebraic (gen w249967) x := fun x => mem_algebraicClosure_iff
  let u : Fin a → C := fun i => ⟨w249967 i, (w402071 _).2 (isAlgebraic_algebraMap
    (⟨w249967 i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩ : gen w249967))⟩
  have hB' : IsTranscendenceBasis ℚ (Sum.elim w249967 fun t : T' => ξ t) := by
    have := hB.comp_equiv (Equiv.sumCongr A.equivFin.symm (Equiv.refl T'))
    convert this using 1
    funext x
    cases x <;> rfl
  let y₂ : Fin a ⊕ T' → Ω := Sum.elim w249967 fun t : T' => ξ t
  have hy₂ : AlgebraicIndependent ℚ y₂ := hB'.1
  have w853999 : a + Fintype.card T' = Fintype.card T := by simpa [Fintype.card_coe] using hcard
  have w941674 : Fintype.card (Fin a ⊕ T') ≤ S.r + 1 := by simp only [Fintype.card_sum, Fintype.card_fin]; omega
  have w636121 : ∀ l, w854558 (G (G^[7] g)) y₂ (ξ l) := by
    intro l
    refine (hL.2.2.1 : v074912.v834387 G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[7] g)
      (Option (Fin a ⊕ T')) (fun o => o.elim (ξ l) y₂) ⟨w974735 7 (by norm_num) (show Fintype.card T ≤ g + 1 by omega), ?_, ?_⟩ ?_
    · rw [Fintype.card_option]
      exact w974735 7 (by norm_num) (by omega)
    · rintro (_ | i | t)
      · exact (w240261 l).mono (hgk 7)
      · exact (hY _ _).2
      · exact (w240261 t).mono (hgk 7)
    · intro h
      haveI := hB'.isAlgebraic
      exact ((hy₂.option_iff_transcendental (ξ l)).1 h) (Algebra.IsAlgebraic.isAlgebraic (ξ l))
  obtain ⟨β, hβ⟩ := w671996.w996701 (E := ℚ) (K := Ω) hB'
  have w152810 : ∀ j (c : S.E), β j (algebraMap S.E Ω c) = 0 := fun j c =>
    w671996.w787316 (β j)
      (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω) (Algebra.IsAlgebraic.isAlgebraic c))
  choose b₂ hb₂ using fun j => w671996.w141057 (E := ℚ) (C := S.E) (K := Ω) (β j) (w152810 j)
  have w366973 : ∀ D : Derivation S.E Ω Ω, (∀ i, D (w249967 i) = 0) → D = ∑ t : T', D (ξ t) • b₂ (Sum.inr t) := by
    intro D hD
    have h := w111186 hB' (fun j => β j) hβ (D.restrictScalars ℚ)
    ext x
    have hx : D x = ∑ j, D (y₂ j) * β j x := by
      have := congrArg (fun D' : Derivation ℚ Ω Ω => D' x) h
      simpa only [w910200, Derivation.smul_apply, smul_eq_mul, Derivation.coe_restrictScalars]
        using this
    rw [Fintype.sum_sum_type] at hx
    simp only [y₂, Sum.elim_inl, Sum.elim_inr, hD, zero_mul, Finset.sum_const_zero, zero_add] at hx
    rw [w910200]
    simp only [Derivation.smul_apply, smul_eq_mul, hb₂]
    exact hx
  have w667046 : ∀ j j', b₂ j (y₂ j') = if j = j' then 1 else 0 := fun j j' => (hb₂ j _).trans (hβ j j')
  have w372624 : ∀ j, y₂ j ∈ K0 := by
    rintro (i | t)
    · exact (hY _ _).1
    · exact w285392 _
  let n₂ := G (G^[7] g)
  have w189242 : g ≤ n₂ := hgk 8
  have w954500 : 3 ≤ n₂ := hg3.trans (hG.w324033 (i := 1) (j := 8) (by norm_num) le_rfl)
  have hd₂ : ∀ (t : T') l, b₂ (Sum.inr t) (ξ l) ∈ K0 ∧ w854558 (G n₂) y₂ (b₂ (Sum.inr t) (ξ l)) := by
    intro t l
    rw [hb₂]
    refine w902306 hL hy₂ (g := n₂) (w941674.trans (by omega)) K0 w372624 (β (Sum.inr t))
      (fun j => ?_) (w285392 l) (w636121 l)
    rw [hβ]
    split_ifs
    · exact ⟨one_mem _, w311258 _ w954500 (mul_one 1)⟩
    · exact ⟨zero_mem _, w311258 _ w954500 (mul_zero 0)⟩
  have w959414 : Fintype.card T' ≤ g := by
    simp only [Fintype.card_sum, Fintype.card_fin] at w941674
    omega
  have hV₂ : ∀ (t : T') a, S.w911943 (b₂ (Sum.inr t)) P a ∈ K0 ∧
      w854558 (G^[2] (G n₂)) y₂ (S.w911943 (b₂ (Sum.inr t)) P a) := by
    intro t a
    have h := w438028 hL hG S hS hy₂ (m := G n₂) (w189242.trans (hG.v269580 _).le) K0 w933696 o ξ
      (fun l => ⟨w285392 l, (w636121 l).mono (hG.v269580 _).le⟩) (b₂ (Sum.inr t)) (hd₂ t) a
    rw [w863052]
    exact h
  let K' := IntermediateField.adjoin S.E (Set.range ξ)
  have w535313 : ∀ x ∈ K0, x ∈ K' := fun x hx => w257707 S θ ξ hx
  have hpres : ∀ D : Derivation S.E Ω Ω, (∀ l, D (ξ l) ∈ K0) → ∀ x ∈ K', D x ∈ K' :=
    fun D h x hx => w788473 S D (fun l => w535313 _ (h l)) hx
  obtain ⟨w187845, f, hfv, w090064⟩ := w231252 hCK S hch w411594 e σ (fun s => by
      obtain ⟨c, w982931, hce⟩ := hc s
      refine ⟨∑ t, c t • b t, hpres _ (fun l => ?_), ?_⟩
      · rw [w910200]
        simp only [Derivation.smul_apply, smul_eq_mul]
        exact sum_mem fun t _ => mul_mem (w982931 t) (hd t l).1
      · rw [w863052, map_sum, hce]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [map_smul]
        congr 1
        funext a'
        simp only [w863052])
    (fun D => by rw [w863052]; exact w217862 _ (LinearMap.mem_range_self _ _))
  have w442226 : ∀ (t : T') i, b₂ (Sum.inr t) (w249967 i) = 0 := by
    intro t i
    have := w667046 (Sum.inr t) (Sum.inl i)
    simpa [y₂] using this
  have w903572 : ∀ t : T', S.w911943 (b₂ (Sum.inr t)) P ∈
      Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)) :=
    fun t => w090064 _ (hpres _ fun l => (hd₂ t l).1) (w225853 _ (w442226 t))
  let w295602 : Submodule S.E (Fin S.ω.g → S.E) :=
    { carrier := {v | ∃ D : Derivation S.E Ω Ω, S.w911943 D P = fun a => algebraMap S.E Ω (v a)}
      add_mem' := by
        rintro v w ⟨D, hD⟩ ⟨D', hD'⟩
        refine ⟨D + D', ?_⟩
        rw [w863052, map_add, ← w863052, ← w863052, hD, hD']
        funext a
        simp
      zero_mem' := ⟨0, by rw [w863052, map_zero]; funext a; simp⟩
      smul_mem' := by
        rintro c v ⟨D, hD⟩
        refine ⟨algebraMap S.E Ω c • D, ?_⟩
        rw [w863052, map_smul, ← w863052, hD]
        funext a
        simp [Algebra.smul_def] }
  obtain ⟨q', e', σ', w285341, w472162, w592597⟩ := w671996.w131125 w295602
  have hconst : ∀ (D : Derivation S.E Ω Ω) (v : Fin S.ω.g → S.E),
      S.w911943 D P = (fun a => algebraMap S.E Ω (v a)) → ∀ i, D (w249967 i) = 0 :=
    fun D v w573381 => (w860526 D).1 (w012652 S w411594 hch D v w573381)
  have w236439 : ∀ s, (fun a => algebraMap S.E Ω (e' s a)) ∈
      Submodule.span Ω (Set.range fun (t : T') a => S.w911943 (b₂ (Sum.inr t)) P a) := by
    intro s
    obtain ⟨D, hD⟩ := w285341 s
    rw [← hD, w366973 D (hconst D _ hD), w863052, map_sum]
    refine Submodule.sum_mem _ fun t _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [w863052]⟩)
  have w616547 : ∀ s s', (fun a => algebraMap S.E Ω (e' s a)) (σ' s') = if s = s' then 1 else 0 := by
    intro s s'
    simp only [w472162]
    split_ifs <;> simp
  have w036682 : ∀ v ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (f j a)),
      v = ∑ s, v (σ' s) • fun a => algebraMap S.E Ω (e' s a) :=
    fun v w573381 => w680849 f e' σ' (fun j => w592597 (f j) (hfv j)) w573381
  have w063443 : ∀ v ∈ Submodule.span Ω (Set.range fun (t : T') a => S.w911943 (b₂ (Sum.inr t)) P a),
      v = ∑ s, v (σ' s) • fun a => algebraMap S.E Ω (e' s a) := fun v w573381 =>
    w036682 v (Submodule.span_le.2 (by rintro _ ⟨t, rfl⟩; exact w903572 t) w573381)
  obtain ⟨-, w745764⟩ := w970359 hL hG hy₂ (m := G^[2] (G n₂)) K0
    (fun (t : T') a => S.w911943 (b₂ (Sum.inr t)) P a) (w959414.trans (hgk 11)) hV₂
    (fun s a => algebraMap S.E Ω (e' s a)) σ' w236439 w616547 w063443
  have w460497 : Function.Injective σ' := by
    intro s s' h
    by_contra w713276
    have := w472162 s s'
    rw [← h, w472162 s s, if_pos rfl, if_neg w713276] at this
    exact one_ne_zero this
  have hq' : q' ≤ S.ω.g := by simpa using Fintype.card_le_of_injective σ' w460497
  let m₃ := G^[3] (G^[2] (G n₂))
  have w134523 : g + 14 ≤ m₃ := hG.w877084 14 g
  let w827429 : Fin S.ω.g → Fin S.ω.g → MvPolynomial (Fin q' × Fin S.ω.g) ℤ := fun i c =>
    MvPolynomial.C (if c = i then 1 else 0) - ∑ s, if c = σ' s then X (s, i) else 0
  have w346315 : ∀ i c, v992012 m₃ (w827429 i c) := by
    intro i c
    have h1 := v992012.v078602 Finset.univ
      (fun s => if c = σ' s then (X (s, i) : MvPolynomial (Fin q' × Fin S.ω.g) ℤ) else 0) (g := 1)
      (fun s _ => by split_ifs; exacts [w721313 _, w231464 1])
    rw [Finset.card_univ, Fintype.card_fin] at h1
    have h0 : v992012 (1 + q') (MvPolynomial.C (if c = i then (1 : ℤ) else 0) : MvPolynomial (Fin q' × Fin S.ω.g) ℤ) :=
      w191211 _ (by split_ifs <;> simp [Nat.one_le_two_pow])
    exact (h0.v121055 h1).mono (by omega)
  have w845210 : ∀ i c, algebraMap S.E Ω (w071253 e' σ' i c) =
      aeval (fun p : Fin q' × Fin S.ω.g => algebraMap S.E Ω (e' p.1 p.2)) (w827429 i c) := by
    intro i c
    simp [w827429, w071253, apply_ite, mul_ite]
  have w069389 : ∀ i c, algebraMap S.E Ω (w071253 e' σ' i c) ∈ K0 := by
    intro i c
    rw [w845210]
    exact w561725 K0 (fun p : Fin q' × Fin S.ω.g => algebraMap S.E Ω (e' p.1 p.2))
      (fun p => (w745764 p.1 p.2).1) (w827429 i c)
  have w544533 : ∀ i c, w854558 (G m₃) y₂ (algebraMap S.E Ω (w071253 e' σ' i c)) := by
    intro i c
    refine ((hL.2.1 : v074912.v801307 G) { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } m₃
      (Fin q' × Fin S.ω.g)).1 (fun p => algebraMap S.E Ω (e' p.1 p.2)) (algebraMap S.E Ω (w071253 e' σ' i c))
      (fun p => (w745764 p.1 p.2).2)
      ⟨w827429 i c, 1, w346315 i c, w002415 _, by simp, by rw [map_one, one_mul, w845210]⟩
  have hW : ∀ {τ : Type} [Fintype τ] (y : τ → Ω) (m : ℕ), g ≤ m → (∀ l, w854558 m y (ξ l)) → ∀ j, w854558 m y (W j) := by
    intro τ _ y m hm hξ j
    rcases j with _ | l
    · exact (w192698.w794694 S hS y).mono hm
    · exact hξ l
  have w614280 : Fintype.card (Option (Fin (S.r + 1))) ≤ g + 1 := by simp; omega
  have hquot : ∀ i, w913216 (G (G^[7] g)) W (w249967 i) := fun i =>
    (hL.2.2.2.2.1 : v074912.Quot G) { K := Ω, τ := T, y := fun t : T => ξ t, indep := hy₁ } (G^[7] g)
      (Option (Fin (S.r + 1))) W (w249967 i)
      ⟨w974735 7 (by norm_num) (show Fintype.card T ≤ g + 1 by omega), w974735 7 (by norm_num) w614280,
        hW _ _ (hgk 7) fun l => (w240261 l).mono (hgk 7)⟩ (hY _ _).2 (hY _ _).1
  have w480896 : Fintype.card (Fin a ⊕ T') ≤ G m₃ := by
    have : Fintype.card (Fin a ⊕ T') ≤ g := by omega
    exact this.trans (hgk 15)
  have w647923 : ∀ i c, w536890 (G (G m₃)) (fun _ : Unit => w071253 e' σ' i c) := by
    intro i c
    obtain ⟨H, hH, w954584, w387121⟩ := (hL.2.2.1 : v074912.v834387 G)
      { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } (G m₃) Unit
      (fun _ => algebraMap S.E Ω (w071253 e' σ' i c))
      ⟨w480896, by simp; exact (hgk 15).trans' (by omega), fun _ => w544533 i c⟩
      (fun h => (algebraicIndependent_unique_type_iff.1 h)
        (IsAlgebraic.algHom (IsScalarTower.toAlgHom ℚ S.E Ω)
          (Algebra.IsAlgebraic.isAlgebraic (w071253 e' σ' i c))))
    refine ⟨H, hH, w954584, (algebraMap S.E Ω).injective ?_⟩
    rw [map_zero, ← w387121, ← MvPolynomial.aeval_algebraMap_apply]
    rfl
  have w376972 : ∀ i c, w913216 (G (G m₃)) W (algebraMap S.E Ω (w071253 e' σ' i c)) := fun i c =>
    (hL.2.2.2.2.1 : v074912.Quot G) { K := Ω, τ := Fin a ⊕ T', y := y₂, indep := hy₂ } (G m₃)
      (Option (Fin (S.r + 1))) W _
      ⟨w480896, w614280.trans (((by omega : g + 1 ≤ g + 14).trans w134523).trans (hG.v269580 _).le), hW _ _ (hgk 15)
        fun l => (w636121 l).mono (hG.w324033 (i := 8) (j := 15) (by norm_num) le_rfl)⟩
      (w544533 i c) (w069389 i c)
  have w709898 : G (G^[7] g) ≤ G' g := hfin 8 rfl (by norm_num)
  have w388893 : G (G m₃) ≤ G' g := hfin 16 rfl (by norm_num)
  have w633204 : a + S.ω.g + S.r + 1 ≤ G' g := by
    have ha : a ≤ g := by omega
    have h1 : a + S.ω.g ≤ G^[1] g := hG.v707039 (i := 0) ha w695476
    have h2 : (a + S.ω.g) + (S.r + 1) ≤ G^[2] g := hG.v707039 (i := 1) h1 ((hr.trans (hgk 1)))
    have := hfin 2 rfl (by norm_num) |>.trans' h2
    omega
  refine ⟨C, ⟨w192698.w778601.mk a u T' S.ω.g (w071253 e' σ') hch w411594 w633204 hB' ?_
    (fun l => (w636121 l).mono w709898) (fun i => (hquot i).mono w709898)
    (fun i b => ⟨(w647923 i b).mono w388893, (w376972 i b).mono w388893⟩) w860526 ?_ ?_⟩⟩
  · intro x
    constructor
    · rintro ⟨c, rfl⟩
      exact (w402071 _).1 c.2
    · intro hx
      exact ⟨⟨x, (w402071 x).2 hx⟩, rfl⟩
  · intro D
    constructor
    · intro hD i
      have h1 : S.w911943 D P ∈
          Submodule.span Ω (Set.range fun (t : T') a => S.w911943 (b₂ (Sum.inr t)) P a) := by
        rw [w366973 D hD, w863052, map_sum]
        refine Submodule.sum_mem _ fun t _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by funext a; simp only [w863052]⟩)
      have h2 : S.w911943 D P ∈ Submodule.span Ω (Set.range fun j a => algebraMap S.E Ω (e' j a)) := by
        rw [w063443 _ h1]
        exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)
      exact (w836760 e' σ' w472162 Ω _).2 h2 i
    · intro h
      obtain ⟨c, hc'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1
        ((w836760 e' σ' w472162 Ω (S.w911943 D P)).1 h)
      choose w878712 hDs using fun s => (w285341 s : ∃ D : Derivation S.E Ω Ω, _)
      have h0 : w340883 (D - ∑ s, c s • w878712 s) = 0 := by
        have h1 : w340883 D = ∑ s, c s • w340883 (w878712 s) := by
          rw [← w863052 D, ← hc']
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [← w863052 (w878712 s), hDs s]
        rw [map_sub, map_sum, h1]
        simp only [map_smul, sub_self]
      have w918091 : S.w911943 (D - ∑ s, c s • w878712 s) P = fun a => algebraMap S.E Ω ((0 : Fin S.ω.g → S.E) a) := by
        rw [w863052, h0]
        funext a
        simp
      intro i
      have hi := hconst _ _ w918091 i
      rw [Derivation.sub_apply, w910200] at hi
      simp only [Derivation.smul_apply, smul_eq_mul, fun s => hconst _ _ (hDs s) i, mul_zero,
        Finset.sum_const_zero, sub_zero] at hi
      exact hi
  · intro v
    have h1 := w836760 e' σ' w472162 S.E v
    simp only [smul_eq_mul, Algebra.algebraMap_self, RingHom.id_apply] at h1
    rw [h1]
    constructor
    · intro w573381
      exact (Submodule.span_le.2 (by rintro _ ⟨s, rfl⟩; exact w285341 s) : Submodule.span S.E (Set.range e') ≤ w295602) w573381
    · intro w573381
      rw [w592597 v w573381]
      exact Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩)

end w387988.w430892
