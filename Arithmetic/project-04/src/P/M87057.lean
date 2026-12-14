import P.M63038
import P.M90400
import P.M71471
import P.M60002
import P.M99259

set_option autoImplicit false
noncomputable section
namespace w258468.w967378.Y
open MvPolynomial Set IntermediateField
open w848704 (w687479)
open w756626 (v071449 w943200 U)
open Fintype (card)
open w258468.w758792.S (gen w611470)
open w258468.S (w022064 w390524)
open w258468.W (w199358 w488775)

section fn
variable {L ω μ : Type} [Field L] [Algebra w687479 L] {g j j' : ℕ} {f f' : (ω → L) → L}
def w727035 (g j : ℕ) (f : (ω → L) → L) : Prop := ∃ P, v071449 (U j g) P ∧ ∀ z, aeval z P = f z
theorem w727035.mono (h : w727035 g j f) (e : j ≤ j' := by omega) : w727035 g j' f := h.imp fun _ p => ⟨p.1.mono (w756626.w185369 e le_rfl), p.2⟩
theorem w727035.v910903 (h : 2 ≤ g) (i : ω) : w727035 g j fun z : ω → L => z i := ⟨X i, w756626.w913296 (h.trans (w756626.w187501 _ _)) i, fun z => aeval_X z i⟩
theorem w727035.w942729 (h : w727035 g j f) {z z' : ω → L} (s : w943200 (U j g) z z') : f z = 0 ↔ f z' = 0 := let ⟨P, a, b⟩ := h; b z ▸ b z' ▸ s P a
variable [Fintype ω] (w455305 : w756626.w316072)
include w455305
theorem w727035.w641148 [Fintype μ] (c : card ω + card μ ≤ g) {f : μ → (ω → L) → L} (h : ∀ l, w727035 g j (f l)) :
    w727035 g (j + 1) (fun z => ∑ l, f l z) ∧ w727035 g (j + 1) fun z => ∏ l, f l z := by
  choose P a b using h
  have := (w455305 L ω μ _ (c.trans (w756626.w187501 j g))).2.1 P a
  exact ⟨⟨_, this.1.mono (w756626.w018871 le_rfl), fun z => by simp only [map_sum, b]⟩, _, this.2.mono (w756626.w018871 le_rfl), fun z => by simp only [map_prod, b]⟩
theorem w727035.mul (c : card ω + 2 ≤ g) (h : w727035 g j f) (h' : w727035 g j f') : w727035 g (j + 1) fun z => f z * f' z := by
  simpa using (w727035.w641148 (μ := Fin 2) w455305 (by simpa) (f := ![f, f']) (Fin.forall_fin_two.2 ⟨h, h'⟩)).2
theorem w727035.pow {n : ℕ} (c : card ω + n ≤ g) (h : w727035 g j f) : w727035 g (j + 1) fun z => f z ^ n := by
  simpa using (w727035.w641148 (μ := Fin n) w455305 (by simpa) (f := fun _ => f) fun _ => h).2
end fn

section w613781
variable {K L ν : Type} [Field K] [Field L] [Algebra K L] (V : Finset (ν →₀ ℕ))
abbrev w320200 (ξ : ν → L) (l : V) : L := l.1.prod fun i e => ξ i ^ e
def w613781 (c : V → K) : MvPolynomial ν K := ∑ l : V, monomial l.1 (c l)
theorem w315219 (c : V → K) (ξ : ν → L) : aeval ξ (w613781 V c) = ∑ l, c l • w320200 V ξ l := by
  simp only [w613781, map_sum, aeval_monomial, Algebra.smul_def]
theorem w006429 (c : V → K) (l : V) : (w613781 V c).coeff l = c l := by
  classical
  simp [w613781, coeff_monomial]
theorem w426424 (c : V → K) {α : ν →₀ ℕ} (h : α ∉ V) : (w613781 V c).coeff α = 0 := by
  classical
  rw [w613781, coeff_sum]
  exact Finset.sum_eq_zero fun l _ => (coeff_monomial _ _ _).trans (ite_eq_right fun e : l.1 = α => h (e ▸ l.2))
theorem w656088 [Fintype ν] (c : V → K) {n : ℕ} (h : ∀ l ∈ V, ∑ i, l i ≤ n) : (w613781 V c).totalDegree ≤ n :=
  totalDegree_finsetSum_le fun l _ => (totalDegree_monomial_le _ _).trans ((Finsupp.sum_fintype _ _ fun _ => rfl).trans_le (h _ l.2))
theorem w824205 (c : V → K) {i : ν} {n : ℕ} (h : ∀ l ∈ V, l i ≤ n) : (w613781 V c).degreeOf i ≤ n :=
  degreeOf_le_iff.2 fun m a => h m (by_contra fun r => mem_support_iff.1 a (w426424 V c r))
theorem v479243 [Fintype ν] {a : MvPolynomial ν K} {n : ℕ} (h : a.totalDegree ≤ n) : ∀ γ ∈ a.support, ∑ i, γ i ≤ n := fun γ m =>
  (Finsupp.sum_fintype γ (fun _ e => e) fun _ => rfl).ge.trans ((le_totalDegree m).trans h)

theorem fin [Fintype ν] {N d n : ℕ} (h : d ≤ N) (hV : ∀ l ∈ V, ∑ i, l i ≤ n) (ξ : ν → L) (c : Option (Option (Fin d)) → V → K) (b : ∑ l, c none l • w320200 V ξ l ≠ 0) {Φ : K → Prop}
    (z : Φ 0) (y : ∀ o l, Φ (c o l)) : ∃ a : Option (Fin (N + 1)) → MvPolynomial ν K, (∀ o, (a o).totalDegree ≤ n ∧ ∀ α, Φ ((a o).coeff α)) ∧ aeval ξ (a none) ≠ 0 ∧
      adjoin K (range (w022064 (w320200 V ξ) c)) = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := Option (Fin d)) (β := Fin (N + 1)) (by simpa)
  refine ⟨fun o => w613781 V (c (o.map (Function.invFun e))), fun o => ⟨w656088 V _ hV, fun α => ?_⟩, (w315219 V _ ξ).trans_ne b, congrArg _ ?_⟩
  · by_cases m : α ∈ V
    exacts [(congrArg Φ (w006429 V _ ⟨α, m⟩)).mpr (y _ _), (congrArg Φ (w426424 V _ m)).mpr z]
  · simp only [w315219]
    exact ((Function.invFun_surjective e.injective).range_comp _).symm

theorem w847820 [IsAlgClosed K] [Finite ν] {S : Set (ν → K)} {p : ν → K} (m : p ∈ S) : ∃ q ∈ (vanishingIdeal K S).minimalPrimes, p ∈ zeroLocus K q ∧ w848704.w508020 univ (zeroLocus K q) := by
  obtain ⟨q, a, b⟩ := Ideal.exists_minimalPrimes_le (vanishingIdeal_anti_mono (k := K) (singleton_subset_iff.2 m))
  have n : p ∈ zeroLocus K q := fun A r => b r p rfl
  have h := a.1.1
  exact ⟨q, a, n, ⟨q, Set.ext fun x => ⟨fun r => ⟨trivial, r⟩, fun r => r.2⟩⟩, ⟨p, n⟩, fun A A' r =>
    (h.mem_or_mem ((IsPrime.vanishingIdeal_zeroLocus (K := K) q).le r)).imp (fun a x r => r A a) fun a x r => r A' a⟩

theorem v040221 [CharZero K] (sub : w803620.w456900) {μ : Type} {Γ : MvPolynomial ν K → Prop} {Ψ : (Option μ → MvPolynomial ν K) → Prop}
    (H : ∀ (L : Type) [Field L] [Algebra K L] (ξ : ν → L), (∀ P, aeval ξ P = 0 ↔ Γ P) → adjoin K (range ξ) = ⊤ → ∀ W : IntermediateField K L, GT.w909576 K W →
      ∃ a, Ψ a ∧ aeval ξ (a none) ≠ 0 ∧ W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)))
    (ξ : ν → L) (w902116 : ∀ P, aeval ξ P = 0 ↔ Γ P) (W : IntermediateField K L) (le : W ≤ adjoin K (range ξ)) (gt : GT.w909576 K W) :
    ∃ a, Ψ a ∧ aeval ξ (a none) ≠ 0 ∧ W = adjoin K (range fun i => aeval ξ (a (some i)) / aeval ξ (a none)) := by
  let η : ν → adjoin K (range ξ) := fun i => ⟨ξ i, subset_adjoin _ _ ⟨i, rfl⟩⟩
  have e : ∀ P : MvPolynomial ν K, (aeval η P).1 = aeval ξ P := fun P => comp_aeval_apply η (adjoin K (range ξ)).val P
  have j := restrictAlgEquiv le
  have t : adjoin K (range (j : W →ₐ[K] restrict le)) = ⊤ := (congrArg _ j.surjective.range_eq).trans (adjoin_univ _ _)
  obtain ⟨a, a1, a2, a3⟩ := H _ η (fun P => by rw [← w902116, ← e, ZeroMemClass.coe_eq_zero]) (lift_injective _ (by rw [lift_adjoin, lift_top, ← range_comp]; rfl)) (restrict le)
    (sub K K _ W j gt (by
      obtain ⟨s, hs⟩ := gt.1
      rw [w803620.v021549, ← show (⊤ : IntermediateField K W).map (j : W →ₐ[K] restrict le) = ⊤ from top_le_iff.1 fun x _ => ⟨j.symm x, trivial, j.apply_symm_apply x⟩, ← hs, adjoin_map]
      exact fg_adjoin_of_finite (s.finite_toSet.image _)) ⟨fun x => isAlgebraic_algebraMap (⟨x, t.ge trivial⟩ : adjoin K _)⟩)
  refine ⟨a, a1, fun z => a2 (Subtype.ext ((e _).trans z)), ?_⟩
  rw [← lift_restrict le, a3, lift_adjoin, ← range_comp]
  exact congrArg _ (congrArg _ (funext fun i => by simp only [← e]; rfl))
theorem nz {σ : Type} {v : σ → L} {R : MvPolynomial σ K} (r : w955610.w001567 K v = Ideal.span {R}) (n : ¬ AlgebraicIndependent K v) : R ≠ 0 ∧ aeval v R = 0 :=
  ⟨fun o => n ((RingHom.injective_iff_ker_eq_bot _).2 (r.trans (Ideal.span_singleton_eq_bot.2 o))), r.ge (Ideal.mem_span_singleton_self _)⟩
theorem v585129 {w : Option ν → L} {R : MvPolynomial (Option ν) K} (i : AlgebraicIndependent K (w ∘ some)) (n : R ≠ 0) (z : aeval w R = 0) : 0 < R.degreeOf none := by
  refine Nat.pos_of_ne_zero fun e => ?_
  obtain ⟨Q, rfl⟩ := exists_rename_eq_of_vars_subset_range R some (Option.some_injective _) (by
    rintro (_ | o) m
    exacts [(mem_vars_iff_degreeOf_ne_zero.1 m e).elim, ⟨o, rfl⟩])
  exact n (by rw [algebraicIndependent_iff.1 i Q ((aeval_rename _ _ _).symm.trans z), map_zero])
theorem v777704 {d D e : ℕ} {w : Option (Fin d) → L} (w072722 : ∀ m (f : Option (Fin m) → Option (Fin d)), AlgebraicIndependent K ((w ∘ f) ∘ some) → ¬ AlgebraicIndependent K (w ∘ f) →
      ∃ R, w955610.w001567 K (w ∘ f) = Ideal.span {R} ∧ R.degreeOf none = w390524 K (w ∘ f) ∧ R.totalDegree ≤ D) (e0 : 0 < e) (n : ¬ AlgebraicIndependent K w)
    (h : ∀ Q ≠ (0 : MvPolynomial _ K), Q.totalDegree ≤ D → aeval w Q = 0 → e ≤ Q.degreeOf none) : AlgebraicIndependent K (w ∘ some) ∧ e ≤ w390524 K w := by
  classical
  have i : ∀ m (f : Fin m → Fin d), f.Injective → AlgebraicIndependent K (w ∘ some ∘ f) := by
    intro m
    induction m with
    | zero => exact fun _ _ => algebraicIndependent_empty_type
    | succ m ih =>
      intro f j
      by_contra c
      have j' := j.comp (_root_.finSuccEquiv m).symm.injective
      have j'' := (Option.some_injective _).comp j'
      have c' : ¬ AlgebraicIndependent K (w ∘ some ∘ f ∘ (_root_.finSuccEquiv m).symm) := fun a => c ((algebraicIndependent_equiv (_root_.finSuccEquiv m).symm).1 a)
      obtain ⟨R, r1, -, w080042⟩ := w072722 m (some ∘ f ∘ (_root_.finSuccEquiv m).symm) (ih ((f ∘ (_root_.finSuccEquiv m).symm) ∘ some) (j'.comp (Option.some_injective _))) c'
      refine (e0.trans_le (h _ ((map_ne_zero_iff _ (rename_injective _ j'')).2 (nz r1 c').1) ((totalDegree_rename_le _ _).trans w080042)
        ((aeval_rename _ _ _).trans (nz r1 c').2))).not_ge (degreeOf_le_iff.2 fun γ a => ?_)
      rw [support_rename_of_injective j''] at a
      obtain ⟨γ, -, rfl⟩ := Finset.mem_image.1 a
      exact (Finsupp.mapDomain_of_notMem_range _ _ (by simp)).le
  obtain ⟨R, r1, r2, w080042⟩ := w072722 d id (i d id Function.injective_id) n
  exact ⟨i d id Function.injective_id, (h R (nz r1 n).1 w080042 (nz r1 n).2).trans r2.le⟩
end w613781

variable {K L ι : Type} [Field K] [Field L] [Algebra w687479 K] [Algebra K L] [Algebra w687479 L] [IsScalarTower w687479 K L]
theorem ev {ν : Type} (z : ι → K) (x : ν → L) (A : MvPolynomial (ι ⊕ ν) w687479) :
    aeval x (aeval (Sum.elim (C ∘ z) X : _ → MvPolynomial ν K) A) = aeval (Sum.elim (algebraMap K L ∘ z) x) A :=
  (comp_aeval_apply _ ((aeval x : _ →ₐ[K] L).restrictScalars w687479) A).trans (congrArg (aeval · A) (funext fun o => by cases o <;> simp))
theorem v036057 {N s : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) w687479)} (hT : ∀ A ∈ T, v071449 s A) (κ : ι → K) : w803620.v893965.v468098 s {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0} := by
  refine ⟨aeval (Sum.elim (C ∘ κ) X) '' T, forall_mem_image.2 fun A m => le_trans ?_ (hT A m).1, Set.ext fun x =>
    ⟨fun h => forall_mem_image.2 fun A m => (ev κ x A).trans (h A m), fun h A m => (ev κ x A).symm.trans (h _ ⟨A, m, rfl⟩)⟩⟩
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun m a => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (mul_le_of_le_one_right' (by cases i <;> simp))).trans (le_totalDegree a))

variable [IsAlgClosed K] [Fintype ι] {N g : ℕ} {T : Set (MvPolynomial (ι ⊕ Fin N) w687479)} {κ : ι → K} {ξ : Fin N → L} (w455305 : w756626.w316072) (w296653 : w756626.w126738) (hT : ∀ A ∈ T, v071449 g A)
  (w902116 : ∀ P : MvPolynomial (Fin N) K, aeval ξ P = 0 ↔ ∀ x ∈ {x | ∀ A ∈ T, aeval (Sum.elim κ x) A = 0}, eval x P = 0)
include w296653 hT w902116
theorem w124429 {π : Type} [Fintype π] (c : card (ι ⊕ π) + card (Fin N) ≤ g) (o : 1 ≤ g) {p p' : π → K} (h : w943200 (U 9 g) (Sum.elim κ p) (Sum.elim κ p')) :
    w943200 g (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) (Sum.elim (algebraMap K L ∘ Sum.elim κ p') ξ) := by
  have key : ∀ {p p' : π → K}, w943200 (U 9 g) (Sum.elim κ p) (Sum.elim κ p') → ∀ P, v071449 g P → aeval (Sum.elim (algebraMap K L ∘ Sum.elim κ p') ξ) P = 0 →
      aeval (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) P = 0 := fun {p p'} h P a e => by
    obtain ⟨x, s⟩ := (w296653 K _ _ g c ‹_›).1 L (algebraMap K L ∘ Sum.elim κ p) _ ξ ((w756626.w943200.map (IsScalarTower.toAlgHom w687479 K L) _).symm.trans h)
    refine (s P a).2 ((ev (Sum.elim κ p') x P).symm.trans ((w902116 _).1 ((ev (Sum.elim κ p') ξ P).trans e) x fun A m => ?_))
    have := (s _ ((hT A m).w876644 o (f := Sum.map .inl id) (Sum.inl_injective.sumMap Function.injective_id))).1
    rw [aeval_rename, aeval_rename, Sum.elim_comp_map, Sum.elim_comp_map] at this
    exact this ((ev κ ξ A).symm.trans ((w902116 _).2 fun y r => (ev κ y A).trans (r A m)))
  exact fun P a => ⟨key h.symm P a, key h P a⟩

include w455305
theorem v159054 {σ : Type} [Fintype σ] (V : Finset (Fin N →₀ ℕ)) (τ : Finset (σ →₀ ℕ)) {D : ℕ} (hV : ∀ l ∈ V, ∑ i, l i ≤ D) (hτ : ∀ γ ∈ τ, ∑ i, γ i ≤ D)
    (c : card ((ι ⊕ (Option σ × V) ⊕ τ) ⊕ Fin N) + (card V + card τ + card σ + card (Fin N) + D + 2) ≤ g) {p p' : (Option σ × V) ⊕ τ → K}
    (h : w943200 (U 18 g) (Sum.elim κ p) (Sum.elim κ p')) (b : ∑ l, p (.inl (none, l)) • w320200 V ξ l ≠ 0) (n : w613781 τ (p ∘ .inr) ≠ 0)
    (r : aeval (w022064 (w320200 V ξ) fun o l => p (.inl (o, l))) (w613781 τ (p ∘ .inr)) = 0) :
    ∑ l, p' (.inl (none, l)) • w320200 V ξ l ≠ 0 ∧ w613781 τ (p' ∘ .inr) ≠ 0 ∧ aeval (w022064 (w320200 V ξ) fun o l => p' (.inl (o, l))) (w613781 τ (p' ∘ .inr)) = 0 := by
  have u := w756626.w187501 9 g
  have s := w124429 w296653 (fun A m => (hT A m).mono u) w902116 (by rw [← Fintype.card_sum]; omega) (by omega) (h.v034485 (w756626.w018871 le_rfl))
  have l1 : ∀ {ν : Type} [Fintype ν] {γ : ν →₀ ℕ}, ∑ i, γ i ≤ D → ∀ i, γ i ≤ D := fun h i => (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans h
  obtain ⟨a, ha, w986238⟩ : ∃ a : Option σ → ((ι ⊕ (Option σ × V) ⊕ τ) ⊕ Fin N → L) → L, (∀ o, w727035 g 4 (a o)) ∧
      ∀ o (p : _ → K), a o (Sum.elim (algebraMap K L ∘ Sum.elim κ p) ξ) = ∑ l, p (.inl (o, l)) • w320200 V ξ l :=
    ⟨fun o z => ∑ l : V, z (.inl (.inr (.inl (o, l)))) * ∏ i, z (.inr i) ^ l.1 i, fun o => (w727035.w641148 w455305 (by omega) fun l => .mul w455305 (by omega) (.v910903 (by omega) _)
      (w727035.w641148 w455305 (by omega) fun i => .pow w455305 (by have := l1 (hV _ l.2) i; omega) (.v910903 (by omega) _)).2).1, fun o p => by simp [w320200, Algebra.smul_def, Finsupp.prod_pow]⟩
  have hH : w727035 g 9 fun z => ∑ γ : τ, z (.inl (.inr (.inr γ))) * ((∏ o, a (some o) z ^ γ.1 o) * a none z ^ (D - ∑ o, γ.1 o)) :=
    (w727035.w641148 w455305 (by omega) fun γ => .mul w455305 (by omega) (.v910903 (by omega) _) (.mul w455305 (by omega)
      (w727035.w641148 w455305 (by omega) fun o => .pow w455305 (by have := l1 (hτ _ γ.2) o; omega) (ha _)).2 (.pow w455305 (by omega) (ha _).mono))).1
  have w239445 : ∀ p : (Option σ × V) ⊕ τ → K, ∑ l, p (.inl (none, l)) • w320200 V ξ l ≠ 0 → (∑ γ : τ, algebraMap K L (p (.inr γ)) * ((∏ o, (∑ l, p (.inl (some o, l)) • w320200 V ξ l) ^ γ.1 o) *
      (∑ l, p (.inl (none, l)) • w320200 V ξ l) ^ (D - ∑ o, γ.1 o)) = 0 ↔ aeval (w022064 (w320200 V ξ) fun o l => p (.inl (o, l))) (w613781 τ (p ∘ .inr)) = 0) := fun p b => by
    rw [← mul_eq_zero_iff_left (pow_ne_zero D b) (b := aeval _ _), w315219, Finset.mul_sum]
    refine Eq.congr_left (Finset.sum_congr rfl fun γ _ => ?_)
    rw [Algebra.smul_def, w320200, Finsupp.prod_pow]
    simp only [w022064, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Function.comp_apply, pow_sub₀ _ b (hτ _ γ.2)]
    ring
  have b' := ((ha none).mono.w942729 s).not
  have r' := hH.w942729 s
  simp only [w986238] at b' r'
  refine ⟨b'.1 b, fun z => n (Finset.sum_eq_zero fun γ _ => monomial_eq_zero.2 ?_), (w239445 p' (b'.1 b)).1 (r'.1 ((w239445 p b).2 r))⟩
  exact ((w727035.v910903 (by omega) (Sum.inr (Sum.inr γ))).w942729 h).2 ((w006429 τ (p' ∘ .inr) γ).symm.trans (by rw [z]; rfl))

theorem v537254 (w613083 : w258468.S.w665212) (w471864 : w258468.S.w803537) (va : w258468.w872511.w380666) (c0 : card ι + N ≤ g) (top : adjoin K (range ξ) = ⊤) {W : IntermediateField K L} (gt : GT.w909576 K W) :
    ∃ d ≤ N, ∃ (V : Finset (Fin N →₀ ℕ)) (τ : Finset (Option (Fin d) →₀ ℕ)) (p₀ : (Option (Option (Fin d)) × V) ⊕ τ → K), card ι + card ((Option (Option (Fin d)) × V) ⊕ τ) ≤ w199358 7 12 g ∧
      (∀ l ∈ V, ∑ i, l i ≤ w199358 7 12 g) ∧ (∀ γ ∈ τ, ∑ i, γ i ≤ w199358 7 12 g) ∧ adjoin K (range (w022064 (w320200 V ξ) fun o l => p₀ (.inl (o, l)))) = W ∧
      ∀ p, w943200 (U 27 (w199358 7 12 g)) (Sum.elim κ p₀) (Sum.elim κ p) → let w := w022064 (w320200 V ξ) fun o l => p (.inl (o, l)); (∑ l, p (.inl (none, l)) • w320200 V ξ l ≠ 0 ∧ map (eval p) (gen K _ τ) ≠ 0 ∧
        AlgebraicIndependent K (w ∘ some) ∧ (gen K (Option (Option (Fin d)) × V) τ).degreeOf none ≤ w390524 K w) ∧ aeval w (map (eval p) (gen K _ τ)) = 0 := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap w687479 K).injective
  obtain ⟨d, w225860, w, tb, w504903, hw⟩ := w471864 va K L N g _ ξ (v036057 hT κ) w902116 top W gt ⟨W.val⟩
  obtain ⟨a, b, a1, w747348, w277002, e⟩ := hw W.val
  obtain ⟨f1, f2, w207706⟩ := w258468.w758792.S.v075138 tb w504903
  rw [show W.val ∘ w = _ from funext e] at f1 f2 w207706
  clear hw e tb w504903
  have c1 : w488775 7 4 g ((g + 2) ^ 2 ^ (N + 16)) := .pow (.v639272 .v570375) (.pow .v952775 (.add .v570375 .v952775))
  have w072722 := w613083 K L N g _ ξ (v036057 hT κ) w902116 top _ (le_self_add.trans (Nat.le_self_pow (Nat.two_pow_pos (N + 16)).ne' (g + 2)))
  generalize (g + 2) ^ 2 ^ (N + 16) = c at a1 w747348 c1 w072722
  have d1 : w488775 7 7 g ((N + 1) * (c + 2) ^ N) := .mul (.v639272 .v570375) (.pow (.v639272 c1) .v570375)
  generalize (N + 1) * (c + 2) ^ N = D at d1 w072722
  obtain ⟨V, v1, v2⟩ := w258468.w758792.S.box (Fin N) c
  obtain ⟨B, u1, w780697⟩ := w258468.w758792.S.box (Option (Fin d)) D
  simp only [Fintype.card_option, Fintype.card_fin] at w780697 v2
  have v3 : w488775 7 9 g V.card := (v2.trans_le (Nat.choose_le_pow _ _)).trans (w488775.pow (.add c1.mono .v570375) .v570375)
  have w991243 : w488775 7 9 g B.card := (w780697.trans_le (Nat.choose_le_pow _ _)).trans (w488775.pow (.add d1 (.v639272 .v570375)) (.v639272 .v570375))
  have z : w488775 7 12 g ((d + 1 + 1) * V.card + 20 * w199358 7 9 g + 9) := .add (.add (.mul (.v639272 (.v639272 .v570375)) v3) (.mul .v952775 le_rfl)) .v952775
  have c2 : w488775 7 9 g c := c1.mono
  have d2 : w488775 7 9 g D := d1.mono
  have g2 : w488775 7 9 g g := .v570375
  dsimp only [w488775] at v3 w991243 z c2 d2 g2
  generalize w199358 7 12 g = G at z ⊢
  generalize w199358 7 9 g = y at v3 w991243 z c2 d2 g2
  have k : ∀ Q : MvPolynomial (Option (Fin d)) K, Q.totalDegree ≤ D → card Q.support ≤ y := fun Q h =>
    (Fintype.card_coe _).trans_le ((Finset.card_le_card fun γ m => (u1 γ).2 (v479243 h γ m)).trans w991243)
  have t := fun Q (h : totalDegree Q ≤ D) => @v159054 K L ι _ _ _ _ _ _ _ _ N G T κ ξ w455305 w296653 (fun A m => (hT A m).mono (by omega)) w902116 _ _ V Q.support y (fun l m => ((v1 l).1 m).trans c2)
    (v479243 (h.trans d2)) (by have := k Q h; simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe V]; omega)
  obtain ⟨R, r1, r2, w080042⟩ := w072722 _ a b a1 w747348 f1 f2
  have w085426 : ∀ o : Option (Option (Fin d)), (o.elim b a).totalDegree ≤ c := by
    rintro (_ | o)
    exacts [w747348, a1 o]
  obtain ⟨p, p1, p2⟩ : ∃ p : (Option (Option (Fin d)) × V) ⊕ R.support → K, (∀ o, ∑ l : V, p (.inl (o, l)) • w320200 V ξ l = aeval ξ (o.elim b a)) ∧ w613781 _ (p ∘ .inr) = R :=
    ⟨Sum.elim (fun q => (q.1.elim b a).coeff q.2) fun γ => R.coeff γ, fun o => w258468.w758792.S.w177215 V (R := o.elim b a) (fun γ m => (v1 γ).2 (v479243 (w085426 o) γ m)) ξ,
      w258468.w758792.S.rep _ subset_rfl⟩
  have q : w022064 (w320200 V ξ) (fun o l => p (.inl (o, l))) = fun o => aeval ξ (a o) / aeval ξ b := funext fun o => congrArg₂ (· / ·) (p1 (some o)) (p1 none)
  rw [← q] at f1 f2 w207706 r1
  have k' : card (ι ⊕ (Option (Option (Fin d)) × V) ⊕ R.support) + y ≤ G := by
    have := k R w080042
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_coe V]
    omega
  refine ⟨d, w225860, V, _, p, Fintype.card_sum.ge.trans (le_self_add.trans k'), fun l m => ((v1 l).1 m).trans (by omega), v479243 (w080042.trans (by omega)), w207706, fun p' h => ?_⟩
  obtain ⟨n0, n1⟩ := nz r1 f2
  obtain ⟨b', n', r'⟩ := t R w080042 (h.v034485 w756626.w185369) ((p1 none).trans_ne w277002) (p2.trans_ne n0) (p2.symm ▸ n1)
  have := v777704 (D := D) (fun m f => ?_) (v585129 f1 n0 n1) (fun i => n' (algebraicIndependent_iff.1 i _ r')) fun Q n h' r => ?_
  · rw [w611470]
    exact ⟨⟨b', n', this.1, (w258468.w758792.S.w792774 _ fun γ m => monomial_le_degreeOf none m).trans this.2⟩, r'⟩
  · have := w072722 _ (fun o => w613781 V fun l => p' (.inl (some (f o), l))) (w613781 V fun l => p' (.inl (none, l))) (fun o => w656088 V _ fun l => (v1 l).1) (w656088 V _ fun l => (v1 l).1)
    simp only [w315219] at this
    exact this
  obtain ⟨x, s⟩ := (w296653 K _ Q.support (U 18 G) ((Nat.add_le_add_left (k Q h') _).trans (k'.trans (w756626.w187501 _ _))) ‹_›).1 K _ _ (fun γ => Q.coeff γ) (h.symm.v034485 (w756626.w018871 le_rfl))
  have e := w258468.w758792.S.rep (R := Q) _ subset_rfl
  obtain ⟨-, m, m'⟩ := t Q h' (p := Sum.elim (p' ∘ .inl) fun γ => Q.coeff γ) (p' := Sum.elim (p ∘ .inl) x) (fun P a => by
    have := s _ (a.w876644 (le_trans (by omega) (w756626.w187501 _ G)) (f := Sum.elim (.inl ∘ .inl) (Sum.elim (.inl ∘ .inr ∘ .inl) .inr)) (by rintro (_ | _ | _) (_ | _ | _) <;> simp))
    rwa [aeval_rename, aeval_rename, Sum.comp_elim, Sum.comp_elim, Sum.comp_elim, Sum.comp_elim] at this) b' (e.trans_ne n) ((congrArg _ e).trans r)
  obtain ⟨H, hH⟩ := Ideal.mem_span_singleton.1 (r1.le m')
  refine le_trans ?_ (w824205 _ (Sum.elim (p ∘ .inl) x ∘ .inr) fun γ a => monomial_le_degreeOf none a)
  rw [hH, degreeOf_mul_eq n0 (right_ne_zero_of_mul (hH ▸ m))]
  exact le_self_add
end w258468.w967378.Y
