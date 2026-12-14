module
public import P.M66245

@[expose] public section

noncomputable section
namespace w439130.V.w618655.Field
open MvPolynomial
open Fintype (card)

namespace w966245

section w991617

variable {σ τ : Type}

theorem w586498 {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial σ ℤ} (h : v992012 g P) : v992012 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem w903527 {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (h : v992012 g P) : v992012 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa [coeff_rename_mapDomain f hf] using h.2

theorem w968506 {K : Type} [CommRing K] {g g' : ℕ} (hg : g ≤ g') {y : τ → K} {x : K}
    (h : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, w586498 hg hb, hx⟩

theorem w446235 {K : Type} [CommRing K] {g : ℕ} {y : τ → K} {x : K} (e : σ ≃ τ)
    (h : w854558 g y x) : w854558 g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  refine ⟨rename (Option.map e.symm) H, ?_, w903527 (Option.map_injective e.symm.injective) hb, ?_⟩
  · exact (rename_injective _ (Option.map_injective e.symm.injective)).ne_iff' (map_zero _) |>.mpr hH
  · have hcomp : (fun o : Option σ => o.elim x (y ∘ e)) ∘ Option.map e.symm = fun o => o.elim x y := by
      funext o
      cases o <;> simp
    rw [aeval_rename, hcomp]
    exact hx

theorem w592472 {K : Type} [Field K] [CharZero K] {g : ℕ} {y : τ → K} {x : K}
    (hy : AlgebraicIndependent ℚ y) (h : w854558 g y x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff]
  by_contra hx
  obtain ⟨H, hH, -, w579418⟩ := h
  have hind := (hy.option_iff_transcendental x).mpr hx
  apply hH
  apply map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  apply hind
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact w579418

end w991617

section w639649

variable {σ τ R : Type} [CommRing R]

theorem w041111 {f : σ → τ} (hf : Function.Injective f) (k : σ) (p : MvPolynomial σ R) :
    pderiv (f k) (rename f p) = rename f (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, hp, smul_eq_mul, Pi.single_apply, hf.eq_iff]
    split_ifs <;> simp

theorem w828257 {f : σ → τ} {l : τ} (hl : ∀ k, f k ≠ l) (p : MvPolynomial σ R) :
    pderiv l (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp [Derivation.leibniz, hp, (hl i).symm]

theorem w859042 {F : Type} [Field F] [Fintype σ] [Fintype τ] {f : σ → τ} (hf : Function.Injective f)
    (u z : τ → F) (P : MvPolynomial σ ℤ) :
    ∑ l, u l * aeval z (pderiv l (rename f P)) = ∑ k, u (f k) * aeval (z ∘ f) (pderiv k P) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun l _ hl => ?_,
    Finset.sum_image fun a _ b _ hab => hf hab]
  · simp [w041111 hf, aeval_rename]
  · rw [w828257 fun k hk => hl (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩), map_zero, mul_zero]

variable {γ F : Type} [Field F]

theorem w420331 (c : γ → F) (t : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) = aeval (Sum.elim c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp only [map_mul, aeval_X, hp, Sum.elim_inl, Sum.elim_inr, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem w492357 (c : γ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) (l : σ) :
    pderiv l (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) =
      aeval (Sum.elim (fun j => C (c j)) X) (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl j => simp [Derivation.leibniz, hp]
    | inr s =>
      simp only [map_mul, aeval_X, Sum.elim_inr, Derivation.leibniz, pderiv_X, hp, smul_eq_mul, Pi.single_apply,
        Sum.inr.injEq, map_add]
      split_ifs <;> simp

end w639649

section w552288

variable {σ : Type} (S : v750023 σ) (ν : Type)

def w739980 : S.γ ⊕ σ → S.γ ⊕ (σ ⊕ ν) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

theorem w848600 : Function.Injective (w739980 S ν) := by
  rintro (a | a) (b | b) h <;> simp_all [w739980]

theorem w196026 {K : Type} (c : S.γ → K) (x : σ ⊕ ν → K) :
    Sum.elim c x ∘ w739980 S ν = Sum.elim c (x ∘ Sum.inl) := by
  funext a
  cases a <;> rfl

def w686932 : Finset (S.γ ⊕ (σ ⊕ ν)) := S.U.disjSum (S.T.disjSum ∅)

variable {ν}

def w270959 (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : S.γ ⊕ (σ ⊕ ν) → MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ
  | .inl j => rename Sum.inl (S.H j)
  | .inr (.inl s) => rename (w739980 S ν) (S.R s)
  | .inr (.inr n) => rename Sum.inr (ρ n)

variable {S}

theorem w010552 {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, v992012 g (ρ i)) (hS : S.v074912 g) :
    ∀ i, v992012 g (w270959 S ρ i)
  | .inl j => w903527 Sum.inl_injective (hS.2.1 j)
  | .inr (.inl s) => w903527 (w848600 S ν) (hS.2.2 s)
  | .inr (.inr n) => w903527 Sum.inr_injective (hρ n)

theorem w845185 [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {F : Type} [Field F]
    {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {c : S.γ → F} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hx : v732650 ρ x v) (hS : S.w588642 c (x ∘ Sum.inl)) :
    w991101 (w686932 S ν) (w270959 S ρ) (Sum.elim c x) := by
  refine ⟨?_, fun u hu w745081 => ?_⟩
  · rintro (j | s | n) hi
    · simpa [w270959, aeval_rename] using hS.1.1 j (by simpa [w686932] using hi)
    · rw [w270959, aeval_rename, w196026, ← w420331]
      exact hS.2.1 s (by simpa [w686932] using hi)
    · simpa [w270959, aeval_rename] using hx.1 n
  have h1 : ∀ j, u (.inl j) = 0 := by
    have := hS.1.2 (u ∘ Sum.inl) (fun j hj => hu _ (by simp [w686932, hj])) fun j hj => by
      have h := w745081 (.inl j) (by simp [w686932, hj])
      rw [w270959, w859042 Sum.inl_injective] at h
      simpa using h
    exact fun j => congrFun this j
  have h2 : ∀ s, u (.inr (.inl s)) = 0 := by
    have := hS.2.2 (fun s => u (.inr (.inl s))) (fun s hs => hu _ (by simp [w686932, hs])) fun s hs => by
      have h := w745081 (.inr (.inl s)) (by simp [w686932, hs])
      rw [w270959, w859042 (w848600 S ν), w196026, Fintype.sum_sum_type] at h
      simpa [w739980, h1, w492357, w420331] using h
    exact fun s => congrFun this s
  have h3 : ∀ n, u (.inr (.inr n)) = 0 := by
    have := Matrix.eq_zero_of_mulVec_eq_zero hx.2.1 (v := fun n => u (.inr (.inr n))) (funext fun n => by
      have h := w745081 (.inr (.inr n)) (by simp [w686932])
      rw [w270959, w859042 Sum.inr_injective, Fintype.sum_sum_type] at h
      simpa [Matrix.mulVec, dotProduct, h2, mul_comm] using h)
    exact fun n => congrFun this n
  funext i
  rcases i with j | s | n
  exacts [h1 j, h2 s, h3 n]

end w552288

section Bounds

variable {G G' : ℕ → ℕ}

theorem w566054 (hG : w767388 G) (b : ℕ) : 5 * b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc 5 * b ≤ (b + 2) ^ 2 := by nlinarith [Nat.le_mul_self b]
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem w496146 (hG : w767388 G) {m n : ℕ} (h : m ≤ n) (b : ℕ) : G^[m] b ≤ G^[n] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun b => (by omega : b ≤ 5 * b).trans (w566054 hG b)) k _

theorem w058211 (h : Lift G G') (g : ℕ) : 5 * g ≤ G' g :=
  (w566054 h.1 g).trans ((w496146 h.1 (by norm_num : 1 ≤ 99) g).trans (h.2 g))

theorem w821093 (h : Lift G G') (g : ℕ) : G (2 * g) ≤ G' g := by
  have h2 : G (2 * g) ≤ G^[2] g :=
    h.1.1 ((by omega : 2 * g ≤ 5 * g).trans (w566054 h.1 g))
  exact h2.trans ((w496146 h.1 (by norm_num : 2 ≤ 99) g).trans (h.2 g))

end Bounds

section w597018

variable {σ : Type} (S : v750023 σ) (ν : Type)

def w768681 : S.U ⊕ S.T ≃ w686932 S ν :=
  Equiv.ofBijective (Sum.elim (fun j => ⟨.inl j.1, by simp [w686932]⟩) fun s => ⟨.inr (.inl s.1), by simp [w686932]⟩)
    ⟨by rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h <;> simp_all [Subtype.ext_iff], by
      rintro ⟨j | s | n, h⟩
      · exact ⟨.inl ⟨j, by simpa [w686932] using h⟩, rfl⟩
      · exact ⟨.inr ⟨s, by simpa [w686932] using h⟩, rfl⟩
      · simp [w686932] at h⟩

theorem w374576 {K : Type} (w : S.γ ⊕ (σ ⊕ ν) → K) :
    (fun t : w686932 S ν => w t) ∘ w768681 S ν = S.v456095 (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl) := by
  funext a
  cases a <;> rfl

end w597018

section Basis

variable {K α β γ ι : Type} [Field K] [CharZero K]

theorem w258120 [Finite ι] (a : α → K) (b : β → K) (c : γ → K) (w : ι → K)
    (hind : AlgebraicIndependent ℚ (Sum.elim a b)) (ha : ∀ i, a i ∈ gen c)
    (hc : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) (c j)) (hw : gen w = ⊤)
    (hK : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim a b))) (w l)) :
    IsTranscendenceBasis (gen c) b := by
  set w568087 := IntermediateField.adjoin ℚ (Set.range a)
  have hswap : Sum.elim a b ∘ Sum.swap = Sum.elim b a := by
    funext z
    cases z <;> rfl
  have hb₀ : AlgebraicIndependent w568087 b := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp (hswap ▸ hind.comp Sum.swap (Function.LeftInverse.injective Sum.swap_swap))).2
  have hle : w568087 ≤ gen c := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact ha i)
  let _ : Algebra w568087 (gen c) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower w568087 (gen c) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic w568087 (gen c) := ⟨fun z => by
    have w005232 : gen c ≤ (algebraicClosure w568087 K).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact mem_algebraicClosure_iff.mpr (hc j))
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom w568087 (gen c) K) Subtype.val_injective).mp
      (mem_algebraicClosure_iff.mp (w005232 z.2))⟩
  have hb : AlgebraicIndependent (gen c) b := hb₀.extendScalars (gen c)
  refine hb.isTranscendenceBasis_iff_isAlgebraic.mpr (IntermediateField.isAlgebraic_adjoin_iff_top.mp ?_)
  set L := IntermediateField.adjoin (gen c) (Set.range b)
  set κ₁ := IntermediateField.adjoin ℚ (Set.range (Sum.elim a b))
  have hle₁ : κ₁ ≤ L.restrictScalars ℚ := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i | i, rfl⟩
    · show a i ∈ L
      exact L.algebraMap_mem ⟨a i, ha i⟩
    · show b i ∈ L
      exact IntermediateField.subset_adjoin (gen c) (Set.range b) (Set.mem_range_self i))
  let φ : κ₁ →+* L :=
    { toFun := fun z => ⟨z, hle₁ z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let _ : Algebra κ₁ L := φ.toAlgebra
  have : IsScalarTower κ₁ L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w005232 : gen w ≤ (algebraicClosure κ₁ K).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨l, rfl⟩; exact mem_algebraicClosure_iff.mpr (hK l))
  refine ⟨fun z => ?_⟩
  have hz : IsAlgebraic κ₁ z := mem_algebraicClosure_iff.mp (w005232 (by rw [hw]; trivial))
  have hinj : Function.Injective (algebraMap κ₁ L) := fun x y h => Subtype.ext (congrArg Subtype.val h :)
  exact hz.extendScalars hinj

end Basis

end w966245

open w966245 in
theorem w390934 : w966245 := by
  intro dual lift etale G G' hGG' hL g σ ν F _ _ _ _ _ _ ρ S x v c hcard hρ w712974 htan hat
  classical
  have w553300 : v074912.v961944 G := hL.2.2.2.2.2.2.2.2.2.1
  have w035851 := w845185 htan hat
  obtain ⟨K, _, _, w, hgen, hspec, w579418, hind⟩ :=
    lift (S.γ ⊕ (σ ⊕ ν)) F (w686932 S ν) (w270959 S ρ) (Sum.elim c x) w035851
  have w010195 : w991101 (w686932 S ν) (w270959 S ρ) w :=
    etale _ K F (w686932 S ν) (w270959 S ρ) w (Sum.elim c x) hspec w579418 w035851
  have w559697 : AlgebraicIndependent ℚ (S.v456095 (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)) := by
    rw [← w374576]
    exact hind.comp _ (w768681 S ν).injective
  have w332771 : card (S.γ ⊕ (σ ⊕ ν)) ≤ 2 * g := by
    rw [Fintype.card_sum]
    have := w712974.1
    omega
  have hsize : ∀ l, w854558 (G' g) (S.v456095 (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)) (w l) := fun l => by
    have h := w553300 (2 * g) _ K (w686932 S ν) (w270959 S ρ) w w332771
      (fun i _ => w586498 (by omega) (w010552 hρ w712974 i)) w010195 l
    have h' := w446235 (w768681 S ν) h
    rw [w374576] at h'
    exact w968506 (w821093 hGG' g) h'
  have w745414 : w440010 (w ∘ Sum.inl) c := fun f hf => by
    have := hspec (rename Sum.inl f) (by rwa [aeval_rename])
    rwa [aeval_rename, Sum.elim_comp_inl] at this
  have w243353 : ∀ j ∉ S.U, aeval (w ∘ Sum.inl) (S.H j) = 0 := fun j hj => by
    have := w579418 (.inl j) (by simpa [w686932] using hj)
    rwa [w270959, aeval_rename] at this
  have w839265 : w991101 S.U S.H (w ∘ Sum.inl) := etale S.γ K F S.U S.H (w ∘ Sum.inl) c w745414 w243353 hat.1
  let eT : Fin (card S.T) ≃ S.T := (Fintype.equivFin S.T).symm
  let a : S.U → K := fun j => w (.inl j)
  let b : Fin (card S.T) → K := fun i => w (.inr (.inl (eT i)))
  have hab : Sum.elim a b = S.v456095 (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl) ∘ Equiv.sumCongr (Equiv.refl _) eT := by
    funext z
    cases z <;> rfl
  have w917918 : AlgebraicIndependent ℚ (Sum.elim a b) := by
    rw [hab]
    exact w559697.comp _ (Equiv.injective _)
  have hbasis : IsTranscendenceBasis (gen (w ∘ Sum.inl)) b := by
    refine w258120 a b (w ∘ Sum.inl) w w917918
      (fun j => IntermediateField.subset_adjoin ℚ _ ⟨j.1, rfl⟩) (fun j => ?_) hgen fun l => ?_
    · exact w592472 (w917918.comp Sum.inl Sum.inl_injective)
        (w553300 g S.γ K S.U S.H (w ∘ Sum.inl) w712974.1 (fun i _ => w712974.2.1 i) w839265 j)
    · rw [hab] at w917918 ⊢
      exact w592472 w917918 (w446235 _ (hsize l))
  obtain ⟨D, w363338, w637352⟩ := dual K (gen (w ∘ Sum.inl)) _ b hbasis
  have hfg : (⊤ : IntermediateField (gen (w ∘ Sum.inl)) K).FG := by
    have htop : IntermediateField.adjoin (gen (w ∘ Sum.inl)) (Set.range w) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hle : gen w ≤ (IntermediateField.adjoin (gen (w ∘ Sum.inl)) (Set.range w)).restrictScalars ℚ :=
        IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin _ _)
      exact hle (by rw [hgen]; trivial)
    rw [← htop]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range w)
  let X : v386368 :=
    { K := K, κ := gen (w ∘ Sum.inl), w775708 := IntermediateField.fg_adjoin_of_finite (Set.finite_range _),
      fg := hfg, s := card S.T, T := b, basis := hbasis, D := D, vertical := w363338, dual := w637352 }
  refine ⟨X, w ∘ Sum.inl, w ∘ Sum.inr, eT, fun i => rfl, ⟨w559697, rfl, ?_, ?_, ?_⟩, ?_, fun i => ?_⟩
  · rw [Sum.elim_comp_inl_inr]
    exact hgen
  · have hU : card S.U ≤ card S.γ := by
      rw [Fintype.card_coe]
      exact S.U.card_le_univ
    have hT : card S.T ≤ card σ := by
      rw [Fintype.card_coe]
      exact S.T.card_le_univ
    have h5 := w058211 hGG' g
    have := w712974.1
    simp only [Fintype.card_sum] at hcard ⊢
    show card S.U + card S.T + card S.γ + (card σ + card ν) + card S.T ≤ G' g
    omega
  · exact ⟨fun j => hsize _, fun l => hsize _, fun i => hsize _⟩
  · rw [Sum.elim_comp_inl_inr]
    exact hspec
  · have := w579418 (.inr (.inr i)) (by simp [w686932])
    rwa [w270959, aeval_rename] at this

end w439130.V.w618655.Field
