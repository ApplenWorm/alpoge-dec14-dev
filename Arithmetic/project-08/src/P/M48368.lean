module
public import P.M12791
import P.M54328
import P.M35996

@[expose] public section

noncomputable section
namespace w439130.V.w214750.v131027
open w351061 Module MvPolynomial w439130.V.w618655 w439130.V.w564828 w439130.V.w564828.v786994
open w439130.V.w564828.v131027.System
open Fintype (card)

private theorem w379076 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    ∑ a ∈ (P + Q).support, ((P + Q).coeff a).natAbs ≤
      ∑ a ∈ P.support, (P.coeff a).natAbs + ∑ a ∈ Q.support, (Q.coeff a).natAbs := by
  classical
  have hP : ∑ a ∈ P.support, (P.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (P.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_left fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  have hQ : ∑ a ∈ Q.support, (Q.coeff a).natAbs = ∑ a ∈ P.support ∪ Q.support, (Q.coeff a).natAbs :=
    Finset.sum_subset Finset.subset_union_right fun a _ ha => by
      rw [MvPolynomial.notMem_support_iff.1 ha, Int.natAbs_zero]
  rw [hP, hQ, ← Finset.sum_add_distrib]
  calc _ ≤ ∑ a ∈ P.support ∪ Q.support, ((P + Q).coeff a).natAbs :=
        Finset.sum_le_sum_of_subset MvPolynomial.support_add
    _ ≤ _ := Finset.sum_le_sum fun a _ => by
      rw [show (P + Q).coeff a = P.coeff a + Q.coeff a from by simp]
      exact Int.natAbs_add_le _ _

private theorem w950386 {σ : Type} (i : σ) :
    ∑ a ∈ (X i : MvPolynomial σ ℤ).support, ((X i : MvPolynomial σ ℤ).coeff a).natAbs = 1 := by
  classical
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X]
  simp

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, w586498 h hb, he⟩

private theorem w843611 {ι : Type} [Fintype ι] : v992012 (card ι + 1) (∑ i,
    X i : MvPolynomial ι ℤ) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => ?_), ?_⟩
  · rw [MvPolynomial.totalDegree_X]
    omega
  · have key : ∀ s : Finset ι, ∑ a ∈ (∑ i ∈ s, X i : MvPolynomial ι ℤ).support,
        ((∑ i ∈ s, X i : MvPolynomial ι ℤ).coeff a).natAbs ≤ s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih =>
        rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
        refine (w379076 _ _).trans ?_
        rw [w950386]
        omega
    have h2 : card ι ≤ 2 ^ (card ι + 1) :=
      (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _))
    exact (key Finset.univ).trans (by rw [Finset.card_univ]; exact h2)

private theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by rw [MvPolynomial.totalDegree_one]; omega, ?_⟩
  rw [show (1 : MvPolynomial σ ℤ) = monomial 0 1 from rfl, MvPolynomial.support_monomial]
  simpa using Nat.one_le_two_pow

private theorem w568469 {τ K : Type} [CommRing K] (y : τ → K) : w854558 1 y (0 : K) := by
  refine ⟨X none, MvPolynomial.X_ne_zero _, ⟨by rw [MvPolynomial.totalDegree_X], ?_⟩, by simp⟩
  rw [w950386]
  norm_num

private abbrev w328027 (S : w289150) (h : AlgebraicIndependent ℚ S.y) : w198150 where
  K := S.K
  τ := Fin S.m ⊕ Fin S.s
  y := S.y
  indep := h

private theorem w634242 {G : ℕ →
    ℕ} (hR : v074912.v801307 G) {S : w289150} (h : AlgebraicIndependent ℚ S.y)
    {ℓ : ℕ} {ι : Type} [Fintype ι] (t : ι → S.K) (ht : ∀ i,
        w854558 ℓ S.y (t i)) (hc : card ι + 1 ≤ ℓ) :
    w854558 (G ℓ) S.y (∑ i, t i) :=
  (hR (w328027 S h) ℓ ι).1 t _ ht ⟨∑ i, X i, 1, w586498 hc w843611, w002415 ℓ,
      by simp, by simp [MvPolynomial.aeval_X]⟩

private theorem w268920 {K ι : Type} [Field K] [CharZero K] [Fintype ι] (c : ι → K)
    (d : ι → Derivation ℚ K K) (x : K) : (∑ i, c i • d i) x = ∑ i, c i * d i x := by
  classical
  generalize (Finset.univ : Finset ι) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sum_insert hi, ih]

private theorem w666759 {S : w289150} {g g' : ℕ} (h : g ≤ g') (hS : S.v074912 g) : S.v074912 g' :=
  ⟨hS.indep, hS.base, hS.top, hS.card_le.trans h, fun j => w968506 h (hS.size.1 j),
    fun l => w968506 h (hS.size.2.1 l), fun i => w968506 h (hS.size.2.2 i)⟩

private theorem w522612 {S : w289150} {g g' : ℕ} (h : g ≤ g') {κ : Type} {v : κ →
    Derivation ℚ S.K S.K}
    (w573381 : S.w026923 g v) : S.w026923 g' v :=
  ⟨w573381.1, w573381.2.1, fun a i => w968506 h (w573381.2.2 a i)⟩

private theorem w744220 (S : w289150) : LinearIndependent S.K S.D := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun d : Derivation ℚ S.K S.K => d (S.T j)) hc
  simp only [w268920, S.dual, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ,
    ite_true, Derivation.zero_apply] at h
  exact h

theorem w946122 : w496314 := by
  intro w601425 w816854 _ G G' hL w862524 hDL S g n r' v f γ hS w573381 hn w463882 hinv w591162 hsurj hinj
  classical
  have hG : w767388 G := hL.1
  obtain ⟨hA, hR, -⟩ := w862524
  set W := Submodule.span S.K (Set.range v) with w591657
  have hind : AlgebraicIndependent ℚ S.y := hS.indep
  have hsucc : ∀ k, G (G^[k] g) = G^[k + 1] g := fun k => (Function.iterate_succ_apply' G k g).symm
  have up : ∀ {i j : ℕ} {x : S.K}, i ≤ j → w854558 (G^[i] g) S.y x → w854558 (G^[j] g) S.y x :=
    fun h hx => w968506 (hG.w324033 h le_rfl) hx
  have hcard : ∀ {i k : ℕ}, 1 ≤ i → k ≤ g → k + 1 ≤ G^[i] g := by
    intro i k hi hk
    have := hG.w877084 i g
    omega
  have add' : ∀ {i : ℕ} {a b : S.K}, w854558 (G^[i] g) S.y a → w854558 (G^[i] g) S.y b →
      w854558 (G^[i + 1] g) S.y (a + b) := fun ha hb => by
    rw [← hsucc]; exact (hA (w328027 S hind) _ _ _ ha hb).1
  have mul' : ∀ {i : ℕ} {a b : S.K}, w854558 (G^[i] g) S.y a → w854558 (G^[i] g) S.y b →
      w854558 (G^[i + 1] g) S.y (a * b) := fun ha hb => by
    rw [← hsucc]; exact (hA (w328027 S hind) _ _ _ ha hb).2.1
  have neg' : ∀ {i : ℕ} {a : S.K}, w854558 (G^[i] g) S.y a → w854558 (G^[i + 1] g) S.y (-a) :=
    fun ha => by rw [← hsucc]; exact (hA (w328027 S hind) _ _ _ ha ha).2.2.1
  have inv' : ∀ {i : ℕ} {a : S.K}, w854558 (G^[i] g) S.y a → w854558 (G^[i + 1] g) S.y a⁻¹ :=
    fun ha => by rw [← hsucc]; exact (hA (w328027 S hind) _ _ _ ha ha).2.2.2.1
  have sub' : ∀ {i : ℕ} {a b : S.K}, w854558 (G^[i] g) S.y a → w854558 (G^[i] g) S.y b →
      w854558 (G^[i + 2] g) S.y (a - b) := fun ha hb => by
    rw [sub_eq_add_neg]; exact add' (up (Nat.le_succ _) ha) (neg' hb)
  have div' : ∀ {i : ℕ} {a b : S.K}, w854558 (G^[i] g) S.y a → w854558 (G^[i] g) S.y b →
      w854558 (G^[i + 2] g) S.y (a / b) := fun ha hb => by
    rw [div_eq_mul_inv]; exact mul' (up (Nat.le_succ _) ha) (inv' hb)
  have sum' : ∀ {i k : ℕ} (t : Fin k → S.K), 1 ≤ i → k ≤ g → (∀ j, w854558 (G^[i] g) S.y (t j)) →
      w854558 (G^[i + 1] g) S.y (∑ j, t j) := fun t hi hk ht => by
    rw [← hsucc]; exact w634242 hR hind t ht (by simpa using hcard hi hk)
  have w414088 : w854558 (G^[1] g) S.y 0 :=
    w968506 (by have := hG.w877084 1 g; omega) (w568469 S.y)
  have w705567 : w854558 (G^[2] g) S.y 1 := by
    have h := (hA (w328027 S hind) _ _ _ w414088 w414088).2.2.2.2.2 1 (by simpa using Nat.one_le_two_pow)
    rw [hsucc] at h
    simpa using h
  have w390885 : ∀ j i, w854558 (G^[2] g) S.y (S.D j (S.T i)) := fun j i => by
    rw [S.dual]
    split_ifs
    · exact w705567
    · exact up (by norm_num) w414088
  have w708459 : S.w026923 (G^[2] g) S.D :=
    ⟨fun a x hx => S.vertical a x hx, w744220 S, w390885⟩
  have w712974 : ∀ i, S.v074912 (G^[i] g) := fun i => w666759 (hG.w016201 i g) hS
  have w291978 : S.w026923 (G^[2] g) v := w522612 (hG.w016201 2 g) w573381
  have expand : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → d = ∑ j, d (S.T j) • S.D j :=
    fun d hd => w601425 S.K S.κ S.s S.T S.D S.basis ⟨fun i x hx => S.vertical i x hx, S.dual⟩ d hd
  obtain ⟨-, -, -, w148024⟩ := hDL S g (Fin r') v hS w573381
  obtain ⟨nu, u, w762130, w937810⟩ := w148024 Empty (fun e => e.elim) (fun m => m.elim) (fun m => m.elim)
  set V := Sum.elim v u with w885043
  have hV2 : S.w026923 (G^[2] g) V := w522612 (hG.w324033 (i :=
      1) (by norm_num) le_rfl) w762130
  obtain ⟨-, -, hc3, -⟩ := hDL S (G^[2] g) _ V (w712974 2) hV2
  have w971667 : ∀ j, S.D j ∈ Submodule.span S.K (Set.range V) := fun j =>
    (w937810 (S.D j)).2 ⟨fun x hx => S.vertical j x hx, fun m => m.elim⟩
  choose cf hcf using fun j => (Submodule.mem_span_range_iff_exists_fun S.K).1 (w971667 j)
  have w757992 : ∀ j a, w854558 (G^[3] g) S.y (cf j a) := fun j a => by
    rw [← hsucc]; exact hc3 (cf j) (fun i => by rw [hcf j]; exact w390885 j i) a
  obtain ⟨-, w810718, -, -⟩ := hDL S (G^[2] g) _ v (w712974 2) w291978
  obtain ⟨-, w332699, -, -⟩ := hDL S (G^[2] g) _ S.D (w712974 2) w708459
  have hf2 : ∀ i, w854558 (G^[2] g) S.y (f i) := fun i => up (Nat.zero_le 2) (w463882 i).1
  have w884442 : ∀ i, w854558 (G^[2] g) S.y (γ i) := fun i => up (Nat.zero_le 2) (w463882 i).2
  have hvf : ∀ a i, w854558 (G^[3] g) S.y (v a (f i)) := fun a i =>
      by rw [← hsucc]; exact w810718 a _ (hf2 i)
  have w962362 : ∀ a i, w854558 (G^[3] g) S.y (v a (γ i)) := fun a i =>
      by rw [← hsucc]; exact w810718 a _ (w884442 i)
  have hDf : ∀ j i, w854558 (G^[3] g) S.y (S.D j (f i)) := fun j i => by
    rw [← hsucc]; exact w332699 j _ (hf2 i)
  have w207494 : ∀ j i, w854558 (G^[3] g) S.y (S.D j (γ i)) := fun j i => by
    rw [← hsucc]; exact w332699 j _ (w884442 i)
  have hq : ∀ (d : Derivation ℚ S.K S.K) i, w854558 (G^[3] g) S.y (d (f i)) →
      w854558 (G^[5] g) S.y (d (f i) / f i) := fun d i h => div' h (up (by norm_num) (hf2 i))
  have w812948 : ∀ d : Derivation ℚ S.K S.K, (∀ i, w854558 (G^[3] g) S.y (d (f i))) →
      w854558 (G^[7] g) S.y (w563317 f γ d) := fun d h =>
    sum' (fun i => γ i * (d (f i) / f i)) (by norm_num) hn fun i =>
        mul' (up (by norm_num) (w884442 i)) (hq d i (h i))
  have w229532 : ∀ j a, w854558 (G^[9] g) S.y (w893584 f γ (S.D j) (v a)) := fun j a =>
    sum' (fun i => v a (γ i) * (S.D j (f i) / f i) - S.D j (γ i) *
        (v a (f i) / f i)) (by norm_num) hn fun i =>
      sub' (mul' (up (by norm_num) (w962362 a i)) (hq _ i (hDf j i))) (mul' (up (by norm_num) (w207494 j i))
          (hq _ i (hvf a i)))
  obtain ⟨w912355, hBD⟩ : ∃ w912355 : Fin S.s → Fin r' → S.K, ∀ j a,
      w912355 j a = w893584 f γ (S.D j) (v a) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨w667938, w604542⟩ : ∃ w667938 : Fin nu → Fin S.s → S.K, ∀ k j, w667938 k j = cf j (.inr k) := ⟨_,
      fun _ _ => rfl⟩
  obtain ⟨w235148, w991179⟩ : ∃ w235148 : Fin S.s → S.K, ∀ j, w235148 j = w563317 f γ (S.D j) := ⟨_, fun _ => rfl⟩
  obtain ⟨w964435, w968172⟩ : ∃ w964435 : Fin r' × Fin r' → Fin S.s → S.K, ∀ p j,
      w964435 p j = w912355 j p.1 * w563317 f γ (v p.2) - w912355 j p.2 * w563317 f γ (v p.1) := ⟨_, fun _ _ =>
          rfl⟩
  have w456188 : ∀ k j, w854558 (G^[12] g) S.y (w667938 k j) := fun k j => by
    rw [w604542]; exact up (by norm_num) (w757992 j _)
  have w441845 : ∀ j, w854558 (G^[12] g) S.y (w235148 j) := fun j => by
    rw [w991179]; exact up (by norm_num) (w812948 _ (hDf j))
  have w447083 : ∀ p j, w854558 (G^[12] g) S.y (w964435 p j) := fun p j => by
    rw [w968172, hBD, hBD]
    exact sub' (mul' (w229532 j p.1) (up (by norm_num) (w812948 _ (hvf p.2))))
      (mul' (w229532 j p.2) (up (by norm_num) (w812948 _ (hvf p.1))))

  have w350366 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      d = ∑ a, (∑ j, cf j a * d (S.T j)) • V a := fun d hd => by
    conv_lhs => rw [expand d hd]
    simp_rw [← hcf, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have w008016 : ∀ d ∈ W, ∀ x ∈ S.κ, d x = 0 := fun d hd =>
    ((w937810 d).1 (Submodule.span_mono
      (Set.range_subset_iff.2 fun a => ⟨Sum.inl a, rfl⟩ : Set.range v ⊆ Set.range V) hd)).1
  have w526719 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      (d ∈ W ↔ ∀ k, ∑ j, w667938 k j * d (S.T j) = 0) := by
    intro d hd
    simp only [w604542]
    constructor
    · intro hW k
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 hW
      have h0 : ∑ x, ((∑ j, cf j x * d (S.T j)) - Sum.elim c 0 x) • V x = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← w350366 d hd, Fintype.sum_sum_type]
        simp [w885043, hc]
      have := Fintype.linearIndependent_iff.1 w762130.2.1 _ h0 (.inr k)
      simpa [sub_eq_zero] using this
    · intro h
      rw [w350366 d hd, Fintype.sum_sum_type]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun a _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)) ?_
      simp [h]
  have w787767 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      w563317 f γ d = ∑ j, w235148 j * d (S.T j) := by
    intro d hd
    conv_lhs => rw [expand d hd]
    rw [← w468828, map_sum]
    simp only [map_smul, w468828, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [w991179, mul_comm]
  have w133359 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → ∀ a,
      w170090 f γ d (v a) = ∑ j, w912355 j a * d (S.T j) := by
    intro d hd a
    conv_lhs => rw [expand d hd]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, w228931, hBD, mul_comm]
  have w623454 : ∀ c : Fin r' → S.K, w563317 f γ (∑ a, c a • v a) = ∑ a, c a * w563317 f γ (v a) :=
      fun c => by
    rw [← w468828, map_sum]
    simp only [map_smul, w468828, smul_eq_mul]
  obtain ⟨i₀, hi₀⟩ := w591162
  obtain ⟨w₀, w018595, hw₀⟩ := hsurj (Pi.single i₀ 1)
  have w946140 : w563317 f γ w₀ = 1 := by
    simp only [w563317, hw₀]
    simp [Pi.single_apply, hi₀]
  obtain ⟨a₀, ha₀⟩ : ∃ a, w563317 f γ (v a) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 w018595
    rw [← hc, w623454] at w946140
    simp [hcon] at w946140
  have w180223 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → ∀ a b,
      ∑ j, w964435 (a, b) j * d (S.T j) =
        w170090 f γ d (v a) * w563317 f γ (v b) - w170090 f γ d (v b) * w563317 f γ (v a) :=
            by
    intro d hd a b
    rw [w133359 d hd a, w133359 d hd b, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [w968172]; ring
  have w062432 : ∀ d ∈ w231974 W f γ, ((∀ x ∈ w231974 W f γ, w170090 f γ d x = 0) ↔
      ∀ a b, w170090 f γ d (v a) * w563317 f γ (v b) - w170090 f γ d (v b) *
          w563317 f γ (v a) = 0) := by
    intro d _
    constructor
    · intro h a b
      have hx : w563317 f γ (v b) • v a - w563317 f γ (v a) • v b ∈ w231974 W f γ := by
        refine w984695.2 ⟨W.sub_mem (W.smul_mem _ (Submodule.subset_span ⟨a, rfl⟩))
          (W.smul_mem _ (Submodule.subset_span ⟨b, rfl⟩)), ?_⟩
        rw [← w468828, map_sub, map_smul, map_smul, w468828, w468828,
            smul_eq_mul,
          smul_eq_mul]
        ring
      have := h _ hx
      rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at this
      linear_combination this
    · intro h x hx
      obtain ⟨hxW, hx0⟩ := w984695.1 hx
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun S.K).1 hxW
      rw [w623454] at hx0
      have key : w563317 f γ (v a₀) * w170090 f γ d (∑ a, c a • v a) = 0 := by
        rw [map_sum, Finset.mul_sum]
        calc ∑ a, w563317 f γ (v a₀) * w170090 f γ d (c a • v a)
            = ∑ a, w170090 f γ d (v a₀) * (c a * w563317 f γ (v a)) :=
              Finset.sum_congr rfl fun a _ => by
                rw [map_smul, smul_eq_mul]
                linear_combination c a * h a a₀
          _ = 0 := by rw [← Finset.mul_sum, hx0, mul_zero]
      exact (mul_eq_zero.1 key).resolve_left ha₀
  have w728150 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) → (d ∈ w231974 W f γ ↔
      (∀ k, ∑ j, w667938 k j * d (S.T j) = 0) ∧ ∑ j, w235148 j * d (S.T j) = 0) := fun d hd => by
    rw [w984695, w526719 d hd, w787767 d hd]
  have w130204 : ∀ d : Derivation ℚ S.K S.K, (∀ x ∈ S.κ, d x = 0) →
      (d ∈ v115335 (w231974 W f γ) (w170090 f γ) ↔ ((∀ k, ∑ j, w667938 k j * d (S.T j) = 0) ∧
        ∑ j, w235148 j * d (S.T j) = 0) ∧ ∀ p, ∑ j, w964435 p j * d (S.T j) = 0) := fun d hd => by
    rw [w301045, ← w728150 d hd]
    constructor
    · rintro ⟨hH, h⟩
      exact ⟨hH, fun ⟨a, b⟩ => by rw [w180223 d hd]; exact (w062432 d hH).1 h a b⟩
    · rintro ⟨hH, h⟩
      exact ⟨hH, (w062432 d hH).2 fun a b => by rw [← w180223 d hd]; exact h (a, b)⟩

  obtain ⟨-, -, -, w611376⟩ := hDL S (G^[12] g) (Fin 0) (fun a => a.elim0) (w712974 12)
    ⟨fun a => a.elim0, linearIndependent_empty_type, fun a => a.elim0⟩
  obtain ⟨nR, w656764, w722581, w542348⟩ := w611376 ((Fin nu ⊕ Unit) ⊕ (Fin r' × Fin r'))
    (Sum.elim (Sum.elim w667938 fun _ => w235148) w964435)
    (by rintro ((k | _) | p) i; exacts [w456188 k i, w441845 i, w447083 p i]) (fun _ a => a.elim0)
  have w610352 : Submodule.span S.K (Set.range w656764) = v115335 (w231974 W f γ) (w170090 f γ) := by
    have hr : Set.range (Sum.elim (fun a : Fin 0 => a.elim0) w656764) = Set.range w656764 := by
      rw [Set.Sum.elim_range]
      simp
    ext d
    rw [← hr, w542348]
    constructor
    · rintro ⟨hd, h⟩
      exact (w130204 d hd).2 ⟨⟨fun k => h (.inl (.inl k)), h (.inl (.inr ()))⟩, fun p => h (.inr p)⟩
    · intro hd
      have w672845 : ∀ x ∈ S.κ, d x = 0 := w008016 d (w984695.1 (w301045.1 hd).1).1
      obtain ⟨⟨h1, h2⟩, h3⟩ := (w130204 d w672845).1 hd
      exact ⟨w672845, by rintro ((k | _) | p); exacts [h1 k, h2, h3 p]⟩
  have w020529 : S.w026923 (G^[13] g) w656764 := by
    have hli : LinearIndependent S.K w656764 := by
      have := (linearIndependent_sum.1 w722581.2.1).2.1
      rwa [Sum.elim_comp_inr] at this
    have : S.w026923 (G (G^[12] g)) w656764 := ⟨fun a => w722581.1 (.inr a), hli, fun a i =>
        w722581.2.2 (.inr a) i⟩
    rwa [hsucc] at this
  have w660993 : ∀ a, w656764 a ∈ v115335 (w231974 W f γ) (w170090 f γ) := fun a =>
    w610352 ▸ Submodule.subset_span ⟨a, rfl⟩
  obtain ⟨-, -, -, w348276⟩ := hDL S (G^[13] g) _ w656764 (w712974 13) w020529
  obtain ⟨w912468, h, w343178, w863813⟩ := w348276 (Fin nu ⊕ Unit) (Sum.elim w667938 fun _ => w235148)
    (by rintro (k | _) i; exacts [up (by norm_num) (w456188 k i), up (by norm_num) (w441845 i)])
    (by
      intro m a
      have := (w728150 (w656764 a) (w020529.1 a)).1 (w301045.1 (w660993 a)).1
      rcases m with k | _
      exacts [this.1 k, this.2])
  have w749986 : Submodule.span S.K (Set.range (Sum.elim w656764 h)) = w231974 W f γ := by
    ext d
    rw [w863813]
    constructor
    · rintro ⟨hd, hm⟩
      exact (w728150 d hd).2 ⟨fun k => hm (.inl k), hm (.inr ())⟩
    · intro hd
      have w672845 := w008016 d (w984695.1 hd).1
      obtain ⟨h1, h2⟩ := (w728150 d w672845).1 hd
      exact ⟨w672845, by rintro (k | _); exacts [h1 k, h2]⟩
  have hF0 : S.w026923 (G^[14] g) (Sum.elim w656764 h) := by
    rwa [hsucc] at w343178
  have w043646 : ∀ x, Sum.elim w656764 h x ∈ w231974 W f γ := fun x =>
      w749986 ▸ Submodule.subset_span ⟨x, rfl⟩
  obtain ⟨-, -, -, w930934⟩ := hDL S (G^[14] g) _ (Sum.elim w656764 h) (w712974 14) hF0
  obtain ⟨ne, e, w337453, w206160⟩ := w930934 (Fin nu) w667938 (fun k i => up (by norm_num) (w456188 k i))
    (fun k x => (w526719 _ (hF0.1 x)).1 (w984695.1 (w043646 x)).1 k)
  have w598214 : Submodule.span S.K (Set.range (Sum.elim (Sum.elim w656764 h) e)) = W := by
    ext d
    rw [w206160]
    exact ⟨fun ⟨hd, hm⟩ => (w526719 d hd).2 hm, fun hd => ⟨w008016 d hd, (w526719 d (w008016 d hd)).1 hd⟩⟩
  have w783538 : Disjoint (w231974 W f γ) (Submodule.span S.K (Set.range e)) := by
    have := (linearIndependent_sum.1 w337453.2.1).2.2
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inr, w749986] at this
  have w148330 : LinearIndependent S.K e := by
    have := (linearIndependent_sum.1 w337453.2.1).2.1
    rwa [Sum.elim_comp_inr] at this
  have w706962 : ∀ k, e k ∈ W := fun k => w598214 ▸ Submodule.subset_span ⟨.inr k, rfl⟩
  have hne1 : ne ≤ 1 := by
    let φ : (Fin ne → S.K) →ₗ[S.K] S.K := w037375 f γ ∘ₗ Fintype.linearCombination S.K e
    have hφ : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro t ht
      have hmem : ∑ k, t k • e k ∈ w231974 W f γ :=
        w984695.2 ⟨W.sum_mem fun k _ => W.smul_mem _ (w706962 k), by
          rw [← w468828]; exact ht⟩
      have w455385 : ∑ k, t k • e k ∈ Submodule.span S.K (Set.range e) :=
        Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
      exact funext (Fintype.linearIndependent_iff.1 w148330 t
          (Submodule.disjoint_def.1 w783538 _ hmem w455385))
    have := LinearMap.finrank_le_finrank_of_injective hφ
    simpa using this
  have w183632 : ne ≠ 0 := by
    rintro rfl
    have hr : Set.range (Sum.elim (Sum.elim w656764 h) e) = Set.range (Sum.elim w656764 h) := by
      rw [Set.Sum.elim_range (Sum.elim w656764 h) e]
      simp
    have w562283 : w₀ ∈ w231974 W f γ := by
      rw [← w749986, ← hr, w598214]
      exact w018595
    rw [(w984695.1 w562283).2] at w946140
    exact zero_ne_one w946140
  obtain rfl : ne = 1 := by omega
  let b : (Fin nR ⊕ Fin w912468) ⊕ Unit → Derivation ℚ S.K S.K := Sum.elim (Sum.elim w656764 h) fun _ => e 0
  have w311489 : b = Sum.elim (Sum.elim w656764 h) e ∘ Sum.map id (fun _ => (0 : Fin 1)) := by
    funext x
    rcases x with x | _ <;> rfl
  have w246726 : Function.Injective (Sum.map id (fun _ : Unit =>
      (0 : Fin 1)) : (Fin nR ⊕ Fin w912468) ⊕ Unit → _) :=
    Sum.map_injective.2 ⟨Function.injective_id, fun _ _ _ => rfl⟩
  have w803886 : S.w026923 (G^[15] g) b := by
    have : S.w026923 (G (G^[14] g)) b := by
      rw [w311489]
      exact ⟨fun x => w337453.1 _, w337453.2.1.comp _ w246726, fun x i => w337453.2.2 _ i⟩
    rwa [hsucc] at this
  have hrange : Set.range b = Set.range (Sum.elim (Sum.elim w656764 h) e) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rcases y with y | _
      exacts [⟨.inl y, rfl⟩, ⟨.inr 0, rfl⟩]
    · rintro ⟨y, rfl⟩
      rcases y with y | k
      · exact ⟨.inl y, rfl⟩
      · exact ⟨.inr (), by rw [Subsingleton.elim k 0]; rfl⟩
  obtain ⟨-, w758475⟩ := w744044 hi₀ hsurj hinj
  have w618489 : Submodule.span S.K (Set.range h) ≤ w231974 W f γ :=
    w749986 ▸ Submodule.span_mono (Set.range_subset_iff.2 fun a => ⟨.inr a, rfl⟩)
  obtain ⟨-, w046596⟩ := w019805 hi₀ hinj w618489
  have w901035 : LinearIndependent S.K h := by
    have := (linearIndependent_sum.1 w343178.2.1).2.1
    rwa [Sum.elim_comp_inr] at this
  rw [← w610352, finrank_span_eq_card w020529.2.1, Fintype.card_fin, Fintype.card_fin] at w758475
  rw [finrank_span_eq_card w901035, Fintype.card_fin, Fintype.card_fin] at w046596
  have w212490 : Disjoint (v115335 (w231974 W f γ) (w170090 f γ)) (Submodule.span S.K
      (Set.range h)) := by
    have := (linearIndependent_sum.1 w343178.2.1).2.2
    rwa [Sum.elim_comp_inl, Sum.elim_comp_inr, w610352] at this
  have w461719 : w231974 W f γ ≤
      v115335 (w231974 W f γ) (w170090 f γ) ⊔ Submodule.span S.K (Set.range h) := by
    intro x hx
    rw [← w749986, Set.Sum.elim_range, Submodule.span_union, w610352] at hx
    exact hx
  have he0 : w563317 f γ (e 0) ≠ 0 := fun h0 =>
    w148330.ne_zero 0 (Submodule.disjoint_def.1 w783538 _ (w984695.2 ⟨w706962 0, h0⟩)
      (Submodule.subset_span ⟨0, rfl⟩))
  refine ⟨nR, w912468, b, w758475, w046596, w522612 ?_ w803886, ?_, ?_, ?_, he0, ?_, ?_⟩
  · exact (hG.w324033 (by norm_num : 15 ≤ 99) le_rfl).trans (hL.2 g)
  · rw [hrange, w598214]
  · show v116952 (Submodule.span S.K (Set.range w656764))
    rw [w610352]
    exact w975122 w816854 hinv
  · intro x
    exact (w984695.1 (w043646 x)).2
  · intro a x
    exact (w970454 w816854 (w301045.1 (w660993 a)).1 (w043646 x)).trans
      ((w301045.1 (w660993 a)).2 _ (w043646 x))
  · exact v121621 w816854 w618489 w212490 w461719 w901035 rfl

end w439130.V.w214750.v131027
