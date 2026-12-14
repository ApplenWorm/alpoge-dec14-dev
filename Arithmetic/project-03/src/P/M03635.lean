module
public import P.M12419
import P.M14909

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial w439130.V w439130.V.w618655 w351061 w387988.w233111 w196202

private theorem w302445 {R σ τ S : Type} [CommRing R] [CommRing S] [Algebra R S]
    (f : σ → MvPolynomial τ S) (hf : ∀ i, (f i).totalDegree ≤ 1) (p : MvPolynomial σ R) :
    (MvPolynomial.aeval f p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
  rw [MvPolynomial.aeval_monomial]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  refine Finset.sum_le_sum fun i _ => ?_
  refine (MvPolynomial.totalDegree_pow _ _).trans ?_
  simpa using Nat.mul_le_mul_left (m i) (hf i)

private theorem w279711 {F K σ : Type} [Field F] [Field K] [Algebra F K]
    (p : MvPolynomial σ K) :
    ∃ (r : ℕ) (e : Fin r → K) (C : Fin r → MvPolynomial σ F), LinearIndependent F e ∧
      p = ∑ k, MvPolynomial.C (e k) * MvPolynomial.map (algebraMap F K) (C k) ∧
      ∀ k, (C k).totalDegree ≤ p.totalDegree := by
  classical
  set V : Submodule F K := Submodule.span F (↑(p.support.image fun m => p.coeff m) : Set K) with hV
  have hmem : ∀ m, p.coeff m ∈ V := by
    intro m
    by_cases hm : m ∈ p.support
    · exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hm))
    · rw [MvPolynomial.notMem_support_iff.mp hm]
      exact V.zero_mem
  have : FiniteDimensional F V := FiniteDimensional.span_finset F _
  let b := Module.finBasis F V
  let c : (σ →₀ ℕ) → V := fun m => ⟨p.coeff m, hmem m⟩
  let C : Fin (finrank F V) → MvPolynomial σ F := fun k =>
    ∑ m ∈ p.support, MvPolynomial.monomial m (b.repr (c m) k)
  have hC : ∀ k m, (C k).coeff m = if m ∈ p.support then b.repr (c m) k else 0 := by
    intro k m
    simp only [C, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
  refine ⟨finrank F V, fun k => (b k : K), C, ?_, ?_, fun k => ?_⟩
  · exact b.linearIndependent.map' V.subtype (Submodule.ker_subtype V)
  · ext m
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, hC]
    by_cases hm : m ∈ p.support
    · simp only [hm, ite_true]
      have h := congrArg Subtype.val (b.sum_repr (c m))
      rw [Submodule.coe_sum] at h
      have h' : ∑ i, ((b.repr (c m) i • b i : V) : K) = p.coeff m := h
      rw [← h']
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Submodule.coe_smul, Algebra.smul_def, mul_comm]
    · simp [hm, MvPolynomial.notMem_support_iff.mp hm]
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    exact (MvPolynomial.totalDegree_monomial_le _ _).trans (MvPolynomial.le_totalDegree hm)

section Choice
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem w331018 (hV : w189488) {ψ : Type} (Ψ : ψ → K) (O : v566686 F K)
    (hO : ∀ f, Ψ f ∈ O.1)
    (q : MvPolynomial ψ F) :
    v080867 O (MvPolynomial.aeval Ψ q) = MvPolynomial.eval (fun f => v080867 O (Ψ f)) q := by
  obtain ⟨φ, hφ, hc, -⟩ := (hV F K).1 O
  have hmem : ∀ q : MvPolynomial ψ F, MvPolynomial.aeval Ψ q ∈ O.1 := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simpa [MvPolynomial.aeval_C] using O.2.1 c
    | add p q hp hq => simpa using add_mem hp hq
    | mul_X p i hp => simpa using mul_mem hp (hO i)
  have w081924 : ∀ a b : K, a ∈ O.1 → b ∈ O.1 → v080867 O (a + b) = v080867 O a + v080867 O b := by
    intro a b ha hb
    have h1 : φ ⟨a + b, add_mem ha hb⟩ = v080867 O (a + b) := hφ _
    have h2 : φ ⟨a, ha⟩ = v080867 O a := hφ _
    have h3 : φ ⟨b, hb⟩ = v080867 O b := hφ _
    rw [← h1, ← h2, ← h3, ← map_add]
    rfl
  have hmul : ∀ a b : K, a ∈ O.1 → b ∈ O.1 → v080867 O (a * b) = v080867 O a * v080867 O b := by
    intro a b ha hb
    have h1 : φ ⟨a * b, mul_mem ha hb⟩ = v080867 O (a * b) := hφ _
    have h2 : φ ⟨a, ha⟩ = v080867 O a := hφ _
    have h3 : φ ⟨b, hb⟩ = v080867 O b := hφ _
    rw [← h1, ← h2, ← h3, ← map_mul]
    rfl
  induction q using MvPolynomial.induction_on with
  | C c => simpa [MvPolynomial.aeval_C] using hc c
  | add p q hp hq => rw [map_add, w081924 _ _ (hmem p) (hmem q), hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, MvPolynomial.aeval_X, hmul _ _ (hmem p) (hO i), hp]; simp

omit [NumberField F] in
private theorem w739677 {D : Derivation F K K} {A M : Type} [DecidableEq A] [DecidableEq M]
    (P : v499093 D (A ⊕ M)) {ψ : Type} (Ψ : ψ → K) (t : K) (T : Set (v566686 F K)) (w713276 : T.Nonempty)
        (w802580 N : ℕ)
    (step : ∀ (q : MvPolynomial ψ F) (p : F[X]), q.totalDegree ≤ w802580 → MvPolynomial.aeval Ψ q ≠ 0 →
        p ≠ 0 →
      p.natDegree ≤ N → ∃ O ∈ T, MvPolynomial.eval (fun f => v080867 O (Ψ f)) q ≠ 0 ∧ p.eval
          (v080867 O t) ≠ 0) :
    ∀ (n : ℕ) (e : Fin n → M) (Q : MvPolynomial (Fin n × ψ) F) (R : MvPolynomial (Fin n) F),
      Q.totalDegree ≤ w802580 → R.totalDegree ≤ N →
      MvPolynomial.aeval (fun v => P.x (.inr (e v.1)) (Ψ v.2)) Q ≠ 0 → R ≠ 0 →
      ∃ x : Fin n → v566686 F K, (∀ i, x i ∈ T) ∧
        MvPolynomial.eval (fun v => v080867 (x v.1) (Ψ v.2)) Q ≠ 0 ∧
        MvPolynomial.eval (fun i => v080867 (x i) t) R ≠ 0 := by
  intro n
  induction n with
  | zero =>
    intro e Q R _ _ hQ hR
    obtain ⟨O, hO⟩ := w713276
    refine ⟨fun _ => O, fun _ => hO, ?_, ?_⟩
    · rw [MvPolynomial.eq_C_of_isEmpty Q] at hQ ⊢
      rw [MvPolynomial.eval_C]
      intro h0
      exact hQ (by rw [MvPolynomial.aeval_C, h0, map_zero])
    · rw [MvPolynomial.eq_C_of_isEmpty R] at hR ⊢
      rw [MvPolynomial.eval_C]
      intro h0
      exact hR (by rw [h0, map_zero])
  | succ n ih =>
    intro e Q R w308868 w528665 hQ hR
    classical
    let sub : Fin (n + 1) × ψ → MvPolynomial (Fin n × ψ) K := fun v =>
      Fin.cases (MvPolynomial.C (Ψ v.2)) (fun a => MvPolynomial.X (a, v.2)) v.1
    have hsub : ∀ v, (sub v).totalDegree ≤ 1 := by
      rintro ⟨i, f⟩
      cases i using Fin.cases with
      | zero => simp [sub]
      | succ a => simp [sub, MvPolynomial.totalDegree_X]
    obtain ⟨r, w779527, C, w758808, hsum, w742565⟩ := w279711 (F := F) (MvPolynomial.aeval sub Q)
    have w944617 : (MvPolynomial.aeval sub Q).totalDegree ≤ w802580 :=
        (w302445 sub hsub Q).trans w308868
    let w358629 : MvPolynomial (Fin n × ψ) K →+* P.L :=
      MvPolynomial.eval₂Hom (P.x (.inr (e 0))).toRingHom fun v => P.x (.inr (e v.1.succ)) (Ψ v.2)
    have hL : ∀ Q' : MvPolynomial (Fin (n + 1) × ψ) F,
        w358629 (MvPolynomial.aeval sub Q') = MvPolynomial.aeval (fun v => P.x (.inr (e v.1)) (Ψ v.2))
                Q' := by
      intro Q'
      induction Q' using MvPolynomial.induction_on with
      | C c => simp [w358629]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v hp =>
        rw [map_mul, map_mul, map_mul, hp, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
        congr 1
        obtain ⟨i, f⟩ := v
        cases i using Fin.cases with
        | zero => simp [w358629, sub]
        | succ a => simp [w358629, sub]
    have w274997 : ∀ C' : MvPolynomial (Fin n × ψ) F, w358629 (MvPolynomial.map (algebraMap F K) C') =
        MvPolynomial.aeval (fun v => P.x (.inr (e v.1.succ)) (Ψ v.2)) C' := by
      intro C'
      induction C' using MvPolynomial.induction_on with
      | C c => simp [w358629]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v hp =>
        rw [map_mul, map_mul, map_mul, hp, MvPolynomial.map_X, MvPolynomial.aeval_X]
        congr 1
        simp [w358629]
    have w168498 : MvPolynomial.aeval (fun v => P.x (.inr (e v.1)) (Ψ v.2)) Q =
        ∑ k, P.x (.inr (e 0)) (w779527 k) * MvPolynomial.aeval
            (fun v => P.x (.inr (e v.1.succ)) (Ψ v.2)) (C k) := by
      rw [← hL, hsum, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, w274997]
      simp [w358629]
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (w168498 ▸ hQ)
    have hk₀' : MvPolynomial.aeval (fun v => P.x (.inr (e v.1.succ)) (Ψ v.2)) (C k₀) ≠ 0 :=
      right_ne_zero_of_mul hk₀
    have hR' : MvPolynomial.finSuccEquiv F n R ≠ 0 := by
      rw [Ne, EmbeddingLike.map_eq_zero_iff]
      exact hR
    obtain ⟨j, hj⟩ : ∃ j, (MvPolynomial.finSuccEquiv F n R).coeff j ≠ 0 := by
      by_contra h
      push Not at h
      exact hR' (Polynomial.ext h)
    have w080892 : ((MvPolynomial.finSuccEquiv F n R).coeff j).totalDegree ≤ N :=
      le_trans (Nat.le_add_right _ _)
          ((MvPolynomial.totalDegree_coeff_finSuccEquiv_add_le R j hj).trans w528665)
    obtain ⟨x', w445256, hxQ, hxR⟩ := ih (fun a => e a.succ) (C k₀) _ ((w742565 k₀).trans w944617) w080892 hk₀' hj
    let w479701 : Fin n × ψ → F := fun v => v080867 (x' v.1) (Ψ v.2)
    let w590361 : Fin (n + 1) × ψ → MvPolynomial ψ F := fun v =>
      Fin.cases (MvPolynomial.X v.2) (fun a => MvPolynomial.C (v080867 (x' a) (Ψ v.2))) v.1
    have w831474 : ∀ v, (w590361 v).totalDegree ≤ 1 := by
      rintro ⟨i, f⟩
      cases i using Fin.cases with
      | zero => simp [w590361, MvPolynomial.totalDegree_X]
      | succ a => simp [w590361]
    let w369815 : MvPolynomial (Fin n × ψ) K →+* K := MvPolynomial.eval fun v => algebraMap F K (w479701 v)
    have hK : ∀ Q' : MvPolynomial (Fin (n + 1) × ψ) F,
        MvPolynomial.aeval Ψ (MvPolynomial.aeval w590361 Q') = w369815 (MvPolynomial.aeval sub Q') := by
      intro Q'
      induction Q' using MvPolynomial.induction_on with
      | C c => simp [w369815]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v hp =>
        rw [map_mul, map_mul, map_mul, map_mul, hp]
        congr 1
        obtain ⟨i, f⟩ := v
        cases i using Fin.cases with
        | zero => simp [w369815, sub, w590361]
        | succ a => simp [w369815, sub, w590361, w479701]
    have hKC : ∀ C' : MvPolynomial (Fin n × ψ) F, w369815 (MvPolynomial.map (algebraMap F K) C') =
        algebraMap F K (MvPolynomial.eval w479701 C') := by
      intro C'
      induction C' using MvPolynomial.induction_on with
      | C c => simp [w369815]
      | add p q hp hq => simp only [map_add, hp, hq]
      | mul_X p v hp =>
        rw [map_mul, map_mul, map_mul, map_mul, hp, MvPolynomial.map_X]
        congr 1
        simp [w369815]
    set q : MvPolynomial ψ F := MvPolynomial.aeval w590361 Q with hq
    have w076740 : MvPolynomial.aeval Ψ q ≠ 0 := by
      rw [hq, hK, hsum, map_sum]
      intro h0
      have h1 : ∑ k, MvPolynomial.eval w479701 (C k) • w779527 k = 0 := by
        rw [← h0]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [map_mul, hKC, Algebra.smul_def, mul_comm]
        simp [w369815]
      exact hxQ (Fintype.linearIndependent_iff.mp w758808 _ h1 k₀)
    have w146431 : q.totalDegree ≤ w802580 := (w302445 w590361 w831474 Q).trans w308868
    set p : F[X] := Polynomial.map (MvPolynomial.eval fun i => v080867 (x' i) t)
        (MvPolynomial.finSuccEquiv F n R) with hp
    have hpne : p ≠ 0 := by
      intro h0
      apply hxR
      have := congrArg (fun p : F[X] => p.coeff j) h0
      simpa [hp, Polynomial.coeff_map] using this
    have hpd : p.natDegree ≤ N := by
      refine (Polynomial.natDegree_map_le).trans ?_
      rw [MvPolynomial.natDegree_finSuccEquiv]
      exact (MvPolynomial.degreeOf_le_totalDegree R 0).trans w528665
    obtain ⟨O, w903384, w385587, w140321⟩ := step q p w146431 w076740 hpne hpd
    refine ⟨Fin.cons O x', fun i => ?_, ?_, ?_⟩
    · cases i using Fin.cases with
      | zero => simpa using w903384
      | succ a => simpa using w445256 a
    · have w000881 : ∀ Q' : MvPolynomial (Fin (n + 1) × ψ) F,
          MvPolynomial.eval
              (fun v => v080867 ((Fin.cons O x' : Fin (n + 1) → v566686 F K) v.1) (Ψ v.2)) Q' =
          MvPolynomial.eval (fun f => v080867 O (Ψ f)) (MvPolynomial.aeval w590361 Q') := by
        intro Q'
        induction Q' using MvPolynomial.induction_on with
        | C c => simp
        | add p₁ p₂ h₁ h₂ => simp only [map_add, h₁, h₂]
        | mul_X p₁ v h₁ =>
          rw [map_mul, map_mul, map_mul, h₁]
          congr 1
          obtain ⟨i, f⟩ := v
          cases i using Fin.cases with
          | zero => simp [w590361]
          | succ a => simp [w590361]
      have := w000881 Q
      rw [this]
      exact w385587
    · have : (fun i => v080867 ((Fin.cons O x' : Fin (n + 1) → v566686 F K) i) t) =
          (Fin.cons (v080867 O t) (fun i => v080867 (x' i) t) : Fin (n + 1) → F) := by
        funext i
        cases i using Fin.cases with
        | zero => simp
        | succ a => simp
      rw [this, MvPolynomial.eval_eq_eval_mv_eval']
      exact w140321

end Choice

section Choice
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private theorem v237381 {α β : Type} (s : Finset β) (S : β → Set α) (m : ℕ∞)
    (h : ∀ c ∈ s, (S c).encard ≤ m) : (⋃ c ∈ s, S c).encard ≤ s.card * m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem ha]
    refine (Set.encard_union_le _ _).trans ?_
    push_cast
    rw [add_mul, one_mul, add_comm]
    exact add_le_add (ih fun c hc => h c (Finset.mem_insert_of_mem hc))
        (h a (Finset.mem_insert_self a s))

open IntermediateField in
private theorem v950857 (hV : w189488) {G : ℕ → ℕ} (hR : w592678 G) {P₀ : F[X][X]} {t y : K}
    {g : ℕ}
    (w245098 : w887255 P₀ t y) (w795580 : w027929 P₀ g) {ψ : Type} [Fintype ψ] (Ψ : ψ → K)
    (hΨ : ∀ f, ∃ H, v208099 F t y g H (Ψ f)) (T : Set (v566686 F K)) (hT : ∀ O ∈ T, ∀ f, Ψ f ∈ O.1)
        (w802580 N : ℕ)
    (w236722 : ((G ((Fintype.card ψ + 1) * (w802580 + 1) * (g + 1)) + N * (2 * g) : ℕ) : ℕ∞) < T.encard)
    (q : MvPolynomial ψ F) (p : F[X]) (hq : q.totalDegree ≤ w802580) (ha : MvPolynomial.aeval Ψ q ≠ 0)
    (hp : p ≠ 0) (w237598 : p.natDegree ≤ N) :
    ∃ O ∈ T, MvPolynomial.eval (fun f => v080867 O (Ψ f)) q ≠ 0 ∧ p.eval (v080867 O t) ≠ 0 := by
  classical
  set n := (Fintype.card ψ + 1) * (w802580 + 1) * (g + 1) with hn
  obtain ⟨D, hD⟩ := w001747 w245098
  obtain ⟨H', w837062, hrep⟩ := w529034 Ψ hΨ q hq (v319926 P₀)
  have hgn : g ≤ n := by
    rw [hn]
    calc g ≤ g + 1 := Nat.le_succ g
      _ = 1 * 1 * (g + 1) := by ring
      _ ≤ (Fintype.card ψ + 1) * (w802580 + 1) * (g + 1) := by gcongr <;> omega
  have w362331 : w027929 P₀ n := ⟨w795580.1.trans hgn, fun i => (w795580.2 i).trans hgn⟩
  have w579418 := ((hR F K P₀ t y D n H' w245098 hD w362331 w837062).2 _ _ hrep hrep).2.1 ha
  have hfin : FiniteDimensional F⟮t⟯ K :=
    Module.finite_of_finrank_pos (w245098.natDegree_eq ▸ w245098.natDegree_pos)
  have hrank : finrank F⟮t⟯ K ≤ g := w245098.natDegree_eq ▸ w795580.1
  have w432456 : {O : v566686 F K | p.eval (v080867 O t) = 0}.encard ≤ ((N * (2 * g) : ℕ) : ℕ∞) := by
    have hsub : {O : v566686 F K | p.eval (v080867 O t) = 0} ⊆
        ⋃ c ∈ p.roots.toFinset, {O : v566686 F K | v080867 O t = c} := by
      intro O hO
      simp only [Set.mem_iUnion, Multiset.mem_toFinset, exists_prop]
      exact ⟨_, (Polynomial.mem_roots hp).mpr hO, rfl⟩
    have w619423 := v237381 p.roots.toFinset (fun c => {O : v566686 F K | v080867 O t = c})
      ((2 * g : ℕ) : ℕ∞) fun c _ =>
        ((hV F K).2 t w245098.transcendental hfin c).trans
          (by exact_mod_cast Nat.mul_le_mul_left 2 hrank)
    have hcard : p.roots.toFinset.card ≤ N :=
      (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' p).trans w237598)
    calc _ ≤ _ := Set.encard_le_encard hsub
      _ ≤ _ := w619423
      _ ≤ _ := by exact_mod_cast Nat.mul_le_mul_right (2 * g) hcard
  have key : ∀ S₁ S₂ : Set (v566686 F K), S₁.encard ≤ (G n : ℕ∞) → S₂.encard ≤
      ((N * (2 * g) : ℕ) : ℕ∞) →
      (∀ O ∈ T, O ∈ S₁ ∨ O ∈ S₂) → False := by
    intro S₁ S₂ h₁ h₂ hcov
    have hle : T.encard ≤ ((G n + N * (2 * g) : ℕ) : ℕ∞) := by
      refine (Set.encard_le_encard fun O hO => hcov O hO).trans ((Set.encard_union_le _ _).trans ?_)
      push_cast
      exact add_le_add h₁ (by exact_mod_cast h₂)
    exact absurd (w236722.trans_le hle) (lt_irrefl _)
  by_contra hcon
  push Not at hcon
  refine key _ _ w579418 w432456 fun O hO => ?_
  by_cases h0 : MvPolynomial.eval (fun f => v080867 O (Ψ f)) q = 0
  · left
    left
    rw [w331018 hV Ψ O (hT O hO) q]
    exact h0
  · exact Or.inr (hcon O hO h0)

end Choice

theorem w449763 : w825995 := by
  intro hV hB G hG hR F K _ _ _ _ P₀ t y D g N H A M φ _ _ _ _ _ P Φ 𝒲 R T w245098 w795580 hcard hrep hT
      w222601 w221876
    w914978 w236722
  classical
  obtain ⟨hlt, -, -, hmono, w252694, -⟩ := hB G hG
  let Ψ : Option φ → K := fun o => o.elim t Φ
  have hΨ : ∀ o, ∃ H, v208099 F t y (g + 1) H (Ψ o) := by
    rintro (_ | f)
    · obtain ⟨H₁, h₁⟩ := w947328 (F := F) t y
      exact ⟨H₁, w645148 h₁ (by omega) le_rfl⟩
    · exact ⟨H, w645148 (hrep f) (by omega) le_rfl⟩
  have w762445 : ∀ O ∈ T, ∀ o, Ψ o ∈ O.1 := by
    rintro O hO (_ | f)
    · exact (hT O hO).1
    · exact (hT O hO).2 f
  have w717103 : w027929 P₀ (g + 1) :=
      ⟨w795580.1.trans (by omega), fun i => (w795580.2 i).trans (by omega)⟩
  let eqv := Fintype.equivFin M
  let Q : MvPolynomial (Fin (Fintype.card M) × Option φ) F :=
    MvPolynomial.rename (fun v : M × φ => (eqv v.1, some v.2)) (∏ h ∈ 𝒲, h)
  let R' : MvPolynomial (Fin (Fintype.card M)) F := MvPolynomial.rename eqv R
  have w308868 : Q.totalDegree ≤ g * g := by
    refine (MvPolynomial.totalDegree_rename_le _ _).trans
        ((MvPolynomial.totalDegree_finsetProd _ _).trans ?_)
    refine (Finset.sum_le_card_nsmul _ _ g fun h hh => (w222601 h hh).1).trans ?_
    rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  have w528665 : R'.totalDegree ≤ N := (MvPolynomial.totalDegree_rename_le _ _).trans w914978
  have hQ : MvPolynomial.aeval (fun v => P.x (.inr (eqv.symm v.1)) (Ψ v.2)) Q ≠ 0 := by
    rw [MvPolynomial.aeval_rename, map_prod]
    refine Finset.prod_ne_zero_iff.mpr fun h hh => ?_
    have hf : ((fun v : Fin (Fintype.card M) × Option φ => P.x (.inr (eqv.symm v.1)) (Ψ v.2)) ∘
        fun v : M × φ => (eqv v.1, some v.2)) = fun p : M × φ => P.x (.inr p.1) (Φ p.2) := by
      funext v
      simp [Ψ]
    rw [hf]
    exact (w222601 h hh).2
  have hR' : R' ≠ 0 := fun h0 =>
    w221876 (MvPolynomial.rename_injective _ eqv.injective (by rw [map_zero]; exact h0))
  have w713276 : T.Nonempty := Set.encard_pos.mp (zero_le.trans_lt w236722)
  set b := g + N with hb
  have lift : ∀ {x i j : ℕ}, x ≤ G^[i] b → i ≤ j → x ≤ G^[j] b := fun hx hij =>
    hx.trans (hmono _ _ b b hij le_rfl)
  have hg0 : g ≤ G^[1] b := lift (by simp [hb]) (Nat.zero_le 1)
  have w595136 : N ≤ G^[1] b := lift (by simp [hb]) (Nat.zero_le 1)
  have h1 : 1 ≤ G^[1] b := by
    change 1 ≤ G b
    exact Nat.lt_of_le_of_lt (Nat.zero_le b) (hlt b)
  have hg1 : g + 1 ≤ G^[2] b := (w252694 1 b g 1 hg0 h1).1
  have h2 : 1 + 1 ≤ G^[2] b := (w252694 1 b 1 1 h1 h1).1
  have hφg : Fintype.card φ ≤ g := by omega
  have hgg : g * g + 1 ≤ G^[3] b := (w252694 2 b (g * g) 1 (lift (w252694 1 b g g hg0 hg0).2.1 le_rfl)
    (lift h1 (by norm_num))).1
  have hg2 : g + 1 + 1 ≤ G^[3] b := (w252694 2 b (g + 1) 1 hg1 (lift h1 (by norm_num))).1
  have hc1 : Fintype.card (Option φ) + 1 ≤ G^[3] b := by
    rw [Fintype.card_option]
    exact le_trans (by omega) hg2
  have w748074 : (Fintype.card (Option φ) + 1) * (g * g + 1) * (g + 1 + 1) ≤ G^[5] b :=
    (w252694 4 b _ _ (w252694 3 b _ _ hc1 hgg).2.1 (lift hg2 (by norm_num))).2.1
  have w875819 : G ((Fintype.card (Option φ) + 1) * (g * g + 1) * (g + 1 + 1)) ≤ G^[6] b :=
    (w252694 5 b _ _ w748074 w748074).2.2.2.2.2
  have w762611 : N * (2 * (g + 1)) ≤ G^[6] b := by
    have h2g : 2 * (g + 1) ≤ G^[3] b := by
      have := (w252694 2 b (1 + 1) (g + 1) h2 hg1).2.1
      simpa [two_mul] using this
    exact lift (w252694 3 b N _ (lift w595136 (by norm_num)) h2g).2.1 (by norm_num)
  have hsum : G ((Fintype.card (Option φ) + 1) * (g * g + 1) * (g + 1 + 1)) + N * (2 * (g + 1)) ≤
      G^[40] b :=
    lift (w252694 6 b _ _ w875819 w762611).1 (by norm_num)
  have w461882 :
      ((G ((Fintype.card (Option φ) + 1) * (g * g + 1) * (g + 1 + 1)) + N * (2 * (g + 1)) : ℕ) :
      ℕ∞) <
      T.encard := lt_of_le_of_lt (by exact_mod_cast hsum) w236722
  obtain ⟨x', w254762, hxQ, hxR⟩ := w739677 P Ψ t T w713276 (g * g) N
    (fun q p hq ha hp w237598 => v950857 hV hR w245098 w717103 Ψ hΨ T w762445 (g * g) N w461882 q p hq ha hp
        w237598)
    (Fintype.card M) eqv.symm Q R' w308868 w528665 hQ hR'
  refine ⟨fun i => x' (eqv i), fun i => w254762 _, fun h hh => ?_, ?_⟩
  · rw [MvPolynomial.eval_rename, map_prod] at hxQ
    exact Finset.prod_ne_zero_iff.mp hxQ h hh
  · rw [MvPolynomial.eval_rename] at hxR
    exact hxR

end w387988.w897473
