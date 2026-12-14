module
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.ComputeDegree

@[expose] public section
local notation:max "cf% " m:max p:max => AddMonoidAlgebra.coeff (p : MvPolynomial _ _) m
namespace v921748
open Finset MvPolynomial
open scoped Polynomial
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
open Classical
noncomputable section
variable {R C D G K : Type} [CommRing R] [Fintype C] [Fintype D] [AddCommMonoid G] [Field K]
def v208596 (J : C → ℕ) : C →₀ ℕ := Finsupp.equivFunOnFinite.symm J
@[simp] lemma w395617 (J : C → ℕ) (c) : v208596 J c = J c := rfl
def v957874 (v : C → R) : MvPolynomial C R := ∑ c, monomial (Finsupp.single c 1) (v c)
def v071449 (M : C → C → R) (I J : C → ℕ) : R := cf% (v208596 J) (∏ c, v957874 (M c) ^ I c)

lemma v071449.rel {ρ : G → R → R → Prop} (h0 : ∀ d, ρ d 0 0) (h1 : ρ 0 1 1)
    (ha : ∀ d p p' q q', ρ d p p' → ρ d q q' → ρ d (p + q) (p' + q'))
    (hm : ∀ d e p p' q q', ρ d p p' → ρ e q q' → ρ (d + e) (p * q) (p' * q')) (u w : C → G)
        {M M' : C → C → R}
    (h : ∀ c c', ρ (u c + w c') (M c c') (M' c c')) (I J) :
    ρ (∑ c, I c • u c + ∑ c, J c • w c) (v071449 M I J) (v071449 M' I J) := by
  classical
  have hs : ∀ {ι : Type} (s : Finset ι) d (f f' : ι → R), (∀ i ∈ s, ρ d (f i) (f' i)) →
      ρ d (∑ i ∈ s, f i) (∑ i ∈ s, f' i) := fun s d f f' hf => by
    simpa [Prod.fst_sum, Prod.snd_sum] using Finset.sum_induction (fun i => (f i, f' i))
      (fun x => ρ d x.1 x.2) (fun _ _ => ha d _ _ _ _) (h0 d) hf
  let Q : G → MvPolynomial C R → MvPolynomial C R → Prop := fun d p p' =>
    ∀ K : C →₀ ℕ, ρ (d + ∑ c, K c • w c) (p.coeff K) (p'.coeff K)
  have one : Q 0 1 1 := fun K => by
    rw [coeff_one]; split_ifs with hK
    · subst hK; simpa using h1
    · exact h0 _
  have mul {d e p p' q q'} (hp : Q d p p') (hq : Q e q q') : Q (d + e) (p * q) (p' * q') := by
    intro K; rw [coeff_mul, coeff_mul]
    refine hs _ _ _ _ fun x hx => ?_
    convert hm _ _ _ _ _ _ (hp x.1) (hq x.2) using 1
    rw [← mem_antidiagonal.1 hx]
    simp only [Finsupp.coe_add, Pi.add_apply, add_smul, sum_add_distrib]; abel
  have w857491 {d p p'} (hp : Q d p p') (k : ℕ) : Q (k • d) (p ^ k) (p' ^ k) := by
    induction k with
    | zero => rw [zero_smul, pow_zero, pow_zero]; exact one
    | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact mul ih hp
  have hl c : Q (u c) (v957874 (M c)) (v957874 (M' c)) := fun K => by
    simp only [v957874, coeff_sum, coeff_monomial]
    refine hs _ _ _ _ fun c' _ => ?_
    split_ifs with hK
    · subst hK; simpa [Finsupp.single_apply] using h c c'
    · exact h0 _
  have hp (s : Finset C) : Q (∑ c ∈ s, I c • u c) (∏ c ∈ s, v957874 (M c) ^ I c)
      (∏ c ∈ s, v957874 (M' c) ^ I c) := by
    induction s using Finset.induction_on with
    | empty => rw [sum_empty, prod_empty, prod_empty]; exact one
    | @insert a s ha ih =>
      rw [sum_insert ha, prod_insert ha, prod_insert ha]; exact mul (w857491 (hl a) _) ih
  exact hp univ (v208596 J)
lemma w904096 {E : Type} (e : C → E) (v : C → R) :
    rename e (v957874 v) = ∑ c, monomial (Finsupp.single (e c) 1) (v c) := by
  simp [v957874, rename_monomial]
lemma v071449.v831783 (e : C ≃ C) (M : C → C → R) (I J) :
    v071449 (fun c c' => M (e c) (e c')) (I ∘ e) (J ∘ e) = v071449 M I J := by
  have hl (v : C → R) : v957874 (v ∘ e) = rename e.symm (v957874 v) := by
    rw [w904096, v957874, ← e.sum_comp (fun c => monomial (Finsupp.single (e.symm c) 1) (v c))]; simp
  have w513829 : v208596 (J ∘ e) = (v208596 J).mapDomain e.symm := by
    ext c; rw [← e.symm_apply_apply c, Finsupp.mapDomain_apply_of_injective e.symm.injective]; simp
  have hP : (∏ c, v957874 (fun c' => M (e c) (e c')) ^ (I ∘ e) c) =
      rename e.symm (∏ c, v957874 (M c) ^ I c) := by
    rw [map_prod]; exact Fintype.prod_equiv e _ _ fun c => by rw [map_pow, ← hl]; rfl
  show cf% _ (∏ c, v957874 (fun c' => M (e c) (e c')) ^ (I ∘ e) c) = cf% _ _
  rw [w513829, hP, coeff_rename_mapDomain _ e.symm.injective]
lemma v071449.v639631 [DecidableEq C] (e : C ≃ C) (I J) : v071449 (fun c c' => if c' = e c then
    (1:R) else 0) I J = if I = J ∘ e then 1 else 0 := by
  have hl c : v957874 (fun c' => if c' = e c then (1 : R) else 0) =
      monomial (Finsupp.single (e c) 1) 1 := by
    rw [v957874, sum_eq_single (e c)] <;> simp +contextual
  have key : (∑ c, I c • Finsupp.single (e c) 1 : C →₀ ℕ) = v208596 (I ∘ e.symm) := by
    ext d; simp [Finsupp.single_apply, Finsupp.finset_sum_apply, e.apply_eq_iff_eq_symm_apply]
  have hI : v208596 (I ∘ e.symm) = v208596 J ↔ I = J ∘ e :=
    Finsupp.equivFunOnFinite.symm.injective.eq_iff.trans (e.comp_symm_eq _ _)
  unfold v071449
  simp only [hl, monomial_pow, one_pow, ← monomial_sum_one, coeff_monomial, key, hI]
lemma w684421 (J : Bool × C → ℕ) (p q : MvPolynomial C R) :
    cf% (v208596 J) (rename (false, ·) p * rename (true, ·) q) =
      cf% (v208596 fun c => J (false, c)) p * cf% (v208596 fun c => J (true, c)) q := by
  classical
  have hf : Function.Injective (fun c : C => (false, c)) := fun _ _ h => (Prod.ext_iff.1 h).2
  have ht : Function.Injective (fun c : C => (true, c)) := fun _ _ h => (Prod.ext_iff.1 h).2
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    induction q using MvPolynomial.induction_on' with
    | monomial t b =>
      have e1 c : s.mapDomain (false, ·) (false, c) = s c :=
        Finsupp.mapDomain_apply_of_injective hf s c
      have e2 c : t.mapDomain (true, ·) (true, c) = t c :=
        Finsupp.mapDomain_apply_of_injective ht t c
      have w694113 c : s.mapDomain (false, ·) (true, c) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by simp)
      have w033666 c : t.mapDomain (true, ·) (false, c) = 0 :=
        Finsupp.mapDomain_of_notMem_range _ _ (by simp)
      have key : s.mapDomain (false, ·) + t.mapDomain (true, ·) = v208596 J ↔
          (s = v208596 fun c => J (false, c)) ∧ t = v208596 fun c => J (true, c) := by
        constructor
        · intro h
          constructor <;> ext c
          · simpa [e1, w033666] using DFunLike.congr_fun h (false, c)
          · simpa [e2, w694113] using DFunLike.congr_fun h (true, c)
        · rintro ⟨rfl, rfl⟩; ext ⟨_ | _, c⟩ <;> simp [e1, e2, w694113, w033666]
      rw [rename_monomial, rename_monomial, monomial_mul_monomial, coeff_monomial, coeff_monomial,
        coeff_monomial]
      simp only [key]
      by_cases h1 : s = v208596 fun c => J (false, c) <;> by_cases h2 : t = v208596 fun c => J (true, c) <;>
        simp [h1, h2]
    | add q q' hq hq' =>
      simp only [map_add, mul_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hq, hq']
  | add p p' hp hp' =>
    simp only [map_add, add_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hp']

def wt {n : ℕ} (S : Fin n → ℕ) : ℕ := ∑ r, S r * (2 * r + 1)
def w279451 {n : ℕ} (m : ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun _ => range (m + 1)
lemma w299174 {n m} {S : Fin n → ℕ} (h : wt S ≤ m) : S ∈ w279451 m := by
  simp only [w279451, Fintype.mem_piFinset, mem_range]
  intro r
  exact Nat.lt_succ_of_le ((Nat.le_mul_of_pos_right _ (by omega)).trans
    ((single_le_sum (f := fun r : Fin n => S r * (2 * (r : ℕ) + 1)) (fun _ _ => Nat.zero_le _)
      (mem_univ r)).trans h))
def w869194 (n j : ℕ) : Finset ((Fin n → ℕ) × (Fin n → ℕ)) := {p ∈ w279451 j ×ˢ w279451 j | wt p.1 + wt p.2 ≤ j}
lemma w899411 {n : ℕ} (N : C → C → K[X]) (A B : C → Fin n → K[X]) (j : ℕ) :
    ∃ α β : (C → ℕ) → (C → ℕ) → w869194 n j × Fin (j + 1) → K, ∀ I J : Bool × C → ℕ,
    (v071449 (fun c c' : Bool × C => if c.1 = c'.1 then N c.2 c'.2 else ∑ r, A c.2 r * .X ^
             (2 * r.1 + 1) * B c'.2 r)
      I J).coeff j = ∑ i, α (fun c => I (false, c)) (fun c => J (false, c)) i *
        β (fun c => I (true, c)) (fun c => J (true, c)) i := by
  classical
  let M : Bool × C → Bool × C → K[X] := fun c c' =>
    if c.1 = c'.1 then N c.2 c'.2 else ∑ r, A c.2 r * Polynomial.X ^ (2 * r.1 + 1) * B c'.2 r
  let F : (C → ℕ) → MvPolynomial (Fin n) (MvPolynomial C K[X]) := fun I => ∏ c,
    (MvPolynomial.C (v957874 (N c)) + ∑ r, MvPolynomial.C (MvPolynomial.C (A c r)) * X r) ^ I c
  let u : (Fin n → ℕ) → MvPolynomial C K[X] := fun S => ∏ r, v957874 (fun c' => B c' r) ^ S r
  let Φ : (C → ℕ) → (C → ℕ) → (Fin n → ℕ) → (Fin n → ℕ) → K[X] := fun I J S S' =>
    cf% (v208596 J) (cf% (v208596 S) (F I) * u S')
  let ψ (s : Bool) : MvPolynomial (Fin n) (MvPolynomial C K[X]) →+* MvPolynomial (Bool × C) K[X] :=
    eval₂Hom (rename (s, ·)).toRingHom fun r =>
      MvPolynomial.C (Polynomial.X ^ (2 * r.1 + 1)) * rename (!s, ·) (v957874 fun c' => B c' r)
  have w745081 (a : Fin n → K[X]) (v : Fin n → C → K[X]) :
      v957874 (fun c' => ∑ r, a r * v r c') = ∑ r, MvPolynomial.C (a r) * v957874 (v r) := by
    simp only [v957874, map_sum, mul_sum, C_mul_monomial]; exact sum_comm
  have side (s : Bool) (I' : C → ℕ) : ∏ c, v957874 (M (s, c)) ^ I' c = ψ s (F I') := by
    simp only [F, map_prod, map_pow]
    refine prod_congr rfl fun c _ => congrArg (· ^ I' c) ?_
    rw [show v957874 (M (s, c)) = rename (s, ·) (v957874 (N c)) +
        rename (!s, ·) (v957874 fun c' => ∑ r, A c r * Polynomial.X ^ (2 * r.1 + 1) * B c' r) by
      rw [w904096, w904096, v957874, Fintype.sum_prod_type, Fintype.sum_bool]
      cases s <;> simp [M, add_comm], w745081]
    simp [ψ, mul_assoc]
  have hψ (s : Bool) (I' : C → ℕ) : ψ s (F I') = ∑ d ∈ (F I').support,
      MvPolynomial.C (Polynomial.X ^ wt ⇑d) *
        (rename (s, ·) (cf% (v208596 ⇑d) (F I')) * rename (!s, ·) (u ⇑d)) := by
    simp only [ψ, coe_eval₂Hom]; rw [eval₂_eq']
    refine sum_congr rfl fun d _ => ?_
    simp only [v208596, Finsupp.equivFunOnFinite_symm_coe, u, wt, mul_pow, prod_mul_distrib, map_prod,
      map_pow, ← pow_mul', prod_pow_eq_pow_sum, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    ring
  refine ⟨fun I J i => (Polynomial.X ^ (wt i.1.1.1 + wt i.1.1.2) * Φ I J i.1.1.1 i.1.1.2).coeff i.2,
    fun I J i => (Φ I J i.1.1.2 i.1.1.1).coeff (j - i.2), fun I J => ?_⟩
  let G : (Fin n → ℕ) × (Fin n → ℕ) → K := fun p => (Polynomial.X ^ (wt p.1 + wt p.2) *
    Φ (fun c => I (false, c)) (fun c => J (false, c)) p.1 p.2 *
    Φ (fun c => I (true, c)) (fun c => J (true, c)) p.2 p.1).coeff j
  have split : (v071449 M I J).coeff j = ∑ d ∈ (F fun c => I (false, c)).support,
      ∑ d' ∈ (F fun c => I (true, c)).support, G (⇑d, ⇑d') := by
    show (cf% (v208596 J) (∏ x, v957874 (M x) ^ I x)).coeff j = _
    rw [Fintype.prod_prod_type, Fintype.prod_bool, side, side, mul_comm, hψ, hψ, sum_mul_sum,
      coeff_sum, Polynomial.finset_sum_coeff]
    refine sum_congr rfl fun d _ => ?_
    rw [coeff_sum, Polynomial.finset_sum_coeff]
    refine sum_congr rfl fun d' _ => ?_
    simp only [G, Φ, mul_assoc]
    rw [← w684421, ← coeff_C_mul]
    simp only [map_mul, map_pow, pow_add, Bool.not_false, Bool.not_true]
    ring_nf
  have inj {s : Finset (Fin n →₀ ℕ)} : Set.InjOn (⇑) (s : Set (Fin n →₀ ℕ)) :=
    DFunLike.coe_injective.injOn
  rw [split]
  calc _ = ∑ S ∈ (F fun c => I (false, c)).support.image (⇑),
        ∑ S' ∈ (F fun c => I (true, c)).support.image (⇑), G (S, S') := by
        rw [sum_image inj]
        exact sum_congr rfl fun d _ => (sum_image (f := fun S' => G (⇑d, S')) inj).symm
    _ = ∑ p ∈ w869194 n j, G p := by
        rw [← sum_product']
        refine sum_congr_of_eq_on_inter (fun p _ hp => ?_) (fun p _ hp => ?_) fun _ _ _ => rfl
        · have hw : ¬ wt p.1 + wt p.2 ≤ j := fun h =>
            hp (mem_filter.2 ⟨mem_product.2 ⟨w299174 (by omega), w299174 (by omega)⟩, h⟩)
          simp [G, mul_assoc, Polynomial.coeff_X_pow_mul', hw]
        · rw [mem_product, not_and_or] at hp
          rcases hp with h | h
          · have : cf% (v208596 p.1) (F fun c => I (false, c)) = 0 := by
              by_contra h'; exact h (mem_image.2 ⟨_, mem_support_iff.2 h', rfl⟩)
            simp [G, Φ, this]
          · have : cf% (v208596 p.2) (F fun c => I (true, c)) = 0 := by
              by_contra h'; exact h (mem_image.2 ⟨_, mem_support_iff.2 h', rfl⟩)
            simp [G, Φ, this]
    _ = _ := by
        rw [Fintype.sum_prod_type, ← sum_coe_sort (w869194 n j)]
        refine sum_congr rfl fun p _ => ?_
        simp only [G]
        conv_lhs => rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
          ← Fin.sum_univ_eq_sum_range]

def H : ℕ → ℕ → K[X]
  | _, 0 => 0
  | 0, b + 1 => (if b = 0 then 1 else 0) - .X ^ 2 * H 0 b
  | r + 1, b + 1 => H r (b + 1) + H r b - .X ^ 2 * H (r + 1) b
lemma w917542 (r b : ℕ) : (H (K := K) r (b + 1)).natDegree ≤ 2 * b := by
  have hX (p : K[X]) (d) (h : p.natDegree ≤ d) : (Polynomial.X ^ 2 * p).natDegree ≤ d + 2 :=
    Polynomial.natDegree_mul_le.trans (by have := Polynomial.natDegree_X_pow_le (R := K) 2; omega)
  induction r generalizing b with
  | zero => induction b with
    | zero => simp [H]
    | succ b ih =>
      rw [H.eq_2, if_neg (Nat.succ_ne_zero b), zero_sub, Polynomial.natDegree_neg]
      exact (hX _ _ ih).trans (by omega)
  | succ r ihr => induction b with
    | zero => simpa [H] using ihr 0
    | succ b ihb =>
      rw [H.eq_3]
      have h1 := ihr (b + 1); have h2 := ihr b; have h3 := hX _ _ ihb
      refine (Polynomial.natDegree_sub_le _ _).trans
        (max_le ((Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_) <;> omega
lemma w429079 (n a b : ℕ) : (.X : K[X]) ^ n ∣ (if a = b then .X ^ (2 * a + 1) else 0) -
    ∑ r ∈ range n, (1 - .X ^ 2) * H r (a + 1) * .X ^ (2 * r + 1) * H r (b + 1) := by
  let S (n a b : ℕ) : K[X] :=
    ∑ r ∈ range n, (1 - Polynomial.X ^ 2) * H r a * Polynomial.X ^ (2 * r + 1) * H r b
  let P (n a : ℕ) : K[X] := H n (a + 1) + Polynomial.X ^ 2 * H n a
  have T (n a b) : S n (a + 1) (b + 1) = Polynomial.X ^ 2 * S n a b +
      (if a = 0 ∧ b = 0 then Polynomial.X else 0) - Polynomial.X ^ (2 * n + 1) * P n a * P n b := by
    induction n with
    | zero => cases a <;> cases b <;> simp [S, P, H]
    | succ n ih => simp only [S, P, sum_range_succ] at ih ⊢; rw [ih, H.eq_3 n a, H.eq_3 n b]; ring
  have hd (p q : K[X]) : (Polynomial.X : K[X]) ^ n ∣ Polynomial.X ^ (2 * n + 1) * p * q :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _
  suffices h : ∀ a b, (Polynomial.X : K[X]) ^ n ∣
      (if a = b then Polynomial.X ^ (2 * a + 1) else 0) - S n (a + 1) (b + 1) from h a b
  intro a b
  induction a generalizing b with
  | zero => rw [T]; rcases b with _ | b <;> simp [S, H] <;> exact hd _ _
  | succ a ih =>
    rw [T]; rcases b with _ | b
    · simp [S, H]; exact hd _ _
    convert dvd_add ((ih b).mul_left (Polynomial.X ^ 2)) (hd (P n (a + 1)) (P n (b + 1))) using 1
    split_ifs <;> first | (exfalso; simp_all; done) | ring

def v500975 (n m l : ℕ) : Finset (Fin n → ℕ) := {S ∈ w279451 m | wt S = m ∧ ∑ r, S r = l}
def v031281 {X : Type} (j : ℕ) (T : X → X → K) : Prop :=
  ∃ (n : ℕ) (α β : X → w869194 n j × Fin (j + 1) → K), ∀ x y, T x y = ∑ i, α x i * β y i
theorem v629579 (K : Type) [Field K] (n m l n' m' l' : ℕ) : ∃ Ψ : ℕ →
    (v500975 n m l × v500975 n m l) × v500975 n' m' l' × v500975 n' m' l' →
    (v500975 n m l × v500975 n m l) × v500975 n' m' l' × v500975 n' m' l' → K,
    (∀ x y, ∑ j ∈ range (4 * (m + m') + 1), Ψ j x y = if x = y then 1 else 0) ∧ ∀ j ≤ 4 * (m + m'),
    v031281 j (Ψ j) ∧ v031281 (4 * (m + m') - j) fun x y : _ × _ => Ψ j (x.1, y.2) (y.1, x.2) := by
  let u : Fin n ⊕ Fin n' → ℕ := Sum.elim (fun a => 2 * a.1 + 1) fun b => 2 * b.1 + 2
  let w : Fin n ⊕ Fin n' → ℕ := Sum.elim (fun a => 2 * a.1 + 1) fun b => 2 * b.1
  let w278090 : Fin n ⊕ Fin n' → Fin n ⊕ Fin n' → K[X] :=
    Sum.elim (fun a => Sum.elim (fun a' => if a = a' then Polynomial.X ^ (2 * a.1 + 1) else 0)
        fun b => Polynomial.X ^ (2 * a.1 + 1) * H a (b + 1))
      fun b => Sum.elim
        (fun a => (1 - Polynomial.X ^ 2) * H a (b + 1) * Polynomial.X ^ (2 * a.1 + 1))
        fun b' => if b = b' then Polynomial.X ^ (2 * b.1 + 1) else 0
  have fd (p q) : (w278090 p q).natDegree ≤ u p + w q := by
    rcases p with a | b <;> rcases q with a' | b' <;>
      simp only [w278090, u, w, Sum.elim_inl, Sum.elim_inr]
    · split_ifs <;> simp
    · have := w917542 (K := K) a b'; compute_degree; omega
    · have := w917542 (K := K) a' b; compute_degree; omega
    · split_ifs <;> simp; omega
  let M : Bool × (Fin n ⊕ Fin n') → Bool × (Fin n ⊕ Fin n') → K[X] := fun c c' =>
    if c.1 = c'.1 then (if c.2.isRight = c'.2.isRight then 0
      else (w278090 c.2 c'.2).reflect (u c.2 + w c'.2)) else w278090 c.2 c'.2
  have ch (j : ℕ) : ∃ (k : ℕ) (α β : _ → _ → w869194 k j × Fin (j + 1) → K),
      ∀ I J, (v071449 M I J).coeff j = ∑ i, α (fun c => I (false, c)) (fun c => J (false, c)) i *
        β (fun c => I (true, c)) (fun c => J (true, c)) i := by
    obtain ⟨α, β, h⟩ := w899411 (n := n + (j + 1))
      (fun c c' => if c.isRight = c'.isRight then 0 else (w278090 c c').reflect (u c + w c'))
      (Sum.elim (fun a r => if r = Fin.castAdd _ a then 1 else 0)
        fun b r => (1 - Polynomial.X ^ 2) * H r (b + 1))
      (Sum.elim (fun a r => if r = Fin.castAdd _ a then 1 else 0) fun b r => H r (b + 1)) j
    refine ⟨_, α, β, fun I J => (Eq.trans ?_ (h I J))⟩
    rw [← sub_eq_zero, ← Polynomial.coeff_sub]
    refine Polynomial.X_pow_dvd_iff.1 (v071449.rel
      (ρ := fun (_ : ℕ) p q => (Polynomial.X : K[X]) ^ (n + (j + 1)) ∣ p - q)
      (by simp) (by simp) (fun _ p p' q q' hp hq => by convert dvd_add hp hq using 1; ring)
      (fun _ _ p p' q q' hp hq => by
        convert dvd_add (hp.mul_right q) (hq.mul_left p') using 1; ring)
      0 0 ?_ I J) _ (by omega)
    rintro ⟨s, p⟩ ⟨t, q⟩
    simp only [M]
    by_cases hst : s = t
    · simp [hst]
    simp only [hst, if_false]
    rcases p with a | b <;> rcases q with a' | b'
    · by_cases w824370 : a = a' <;> simp [w278090, w824370, eq_comm (a := a')]
    · simp [w278090]
    · simp [w278090]
    · simpa only [w278090, Sum.elim_inr, sum_range, Fin.ext_iff] using w429079 (n + (j + 1)) b b'
  let I (t : Bool) (x y : (v500975 n m l × v500975 n m l) × v500975 n' m' l' × v500975 n' m' l')
      (c : Bool × (Fin n ⊕ Fin n')) : ℕ :=
    let z := cond c.1 y x
    Sum.elim (cond (c.1 == t) z.1.1.1 z.1.2.1) (cond (c.1 == t) z.2.1.1 z.2.2.1) c.2
  have hc {n m l} (x : v500975 n m l) : ∑ r, x.1 r * (2 * r + 1) = m ∧ ∑ r, x.1 r = l :=
    (mem_filter.1 x.2).2
  let e : Bool × (Fin n ⊕ Fin n') ≃ Bool × (Fin n ⊕ Fin n') :=
    Function.Involutive.toPerm (fun c => (xor c.1 c.2.isRight, c.2)) fun c => by simp
  have he (c) : e c = (xor c.1 c.2.isRight, c.2) := rfl
  have w785338 (x y) : (v071449 M (I false x y) (I true x y)).natDegree ≤ 4 * (m + m') ∧
      v071449 M (I false x y ∘ e) (I true x y ∘ e) =
        (v071449 M (I false x y) (I true x y)).reflect (4 * (m + m')) := by
    have hr := fun p q => Polynomial.natDegree_reflect_le.trans (max_le le_rfl (fd p q))
    have hk (p q) (h : p.isRight = q.isRight) : (w278090 p q).reflect (u p + w q) = w278090 p q := by
      revert h
      rcases p with a | b <;> rcases q with a' | b' <;> simp [w278090, u, w] <;>
        split_ifs with h <;> simp [h]
      congr 1; omega
    have := v071449.rel (ρ := fun d (p q : K[X]) => p.natDegree ≤ d ∧ q = p.reflect d)
      (by simp) (by simp)
      (fun _ p p' q q' hp hq =>
        ⟨(p.natDegree_add_le q).trans (max_le hp.1 hq.1), by simp [hp.2, hq.2]⟩)
      (fun _ _ p p' q q' hp hq => ⟨Polynomial.natDegree_mul_le.trans (add_le_add hp.1 hq.1), by
        rw [hp.2, hq.2, Polynomial.reflect_mul _ _ hp.1 hq.1]⟩) (u ·.2) (w ·.2) (M := M)
      (M' := fun c c' => M (e c) (e c')) (by
        rintro ⟨_ | _, p | p⟩ ⟨_ | _, q | q⟩ <;>
          simp [M, he, fd, hr, Polynomial.reflect_reflect] <;> exact (hk _ _ (by rfl)).symm)
      (I false x y) (I true x y)
    rw [← v071449.v831783 e M (_ ∘ e)]
    convert this using 3
    any_goals ext; simp [he]
    all_goals
      have := hc x.2.1; have := hc x.2.2; have := hc y.2.1; have := hc y.2.2
      simp [Fintype.sum_prod_type, I, u, w, (hc _).1]
      simp only [mul_add, sum_add_distrib, ← sum_mul] at *; omega
  refine ⟨fun j x y => (v071449 M (I false x y) (I true x y)).coeff j, fun x y => ?_,
    fun j hj => ⟨?_, ?_⟩⟩
  ·
    let f : Bool × (Fin n ⊕ Fin n') ≃ Bool × (Fin n ⊕ Fin n') :=
      Function.Involutive.toPerm (fun c => (!c.1, c.2)) fun c => by simp
    have hf (c) : f c = (!c.1, c.2) := rfl
    have := (v071449.rel (ρ := fun (d : ℤ) (p q : K[X]) => (d < 0 → p.eval 1 = 0 ∧ q.eval 1 = 0) ∧
      (d = 0 → p.eval 1 = q.eval 1)) (by simp) (by simp) (by simp +contextual)
      (fun d d' p p' q q' hp hq => by
        simp only [Polynomial.eval_mul]; rcases lt_trichotomy d 0 with k | k | k <;> grind)
      (fun c => cond c.2.isRight (-1) 0) (fun c => cond c.2.isRight 1 0) (M := M)
      (M' := fun c c' => if c' = f c then 1 else 0) (by
        have := invertibleOne (α := K)
        have h1 := fun p q => (Polynomial.eval₂_reflect_eq_zero_iff (.id K) 1 _ _
          (fd (.inr p) (.inl q))).2 (by simp [w278090])
        simp only [invOf_one', Polynomial.eval₂_id] at h1
        rintro ⟨_ | _, p | p⟩ ⟨_ | _, q | q⟩ <;> simp [M, hf, h1] <;> simp [w278090] <;>
          by_cases h : p = q <;> simp [h, eq_comm (a := q)]) (I false x y) (I true x y)).2 (by
        simp [Fintype.sum_prod_type, I, ← Nat.cast_sum, (hc _).2])
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (w785338 x y).1), v071449.v639631,
      apply_ite (Polynomial.eval 1)] at this
    simp only [one_pow, mul_one, Polynomial.eval_one, Polynomial.eval_zero] at this
    rw [this]; congr 1
    refine propext ⟨fun h => ?_, by rintro rfl; ext ⟨_ | _, _⟩ <;> rfl⟩
    ext c
    exacts [congrFun h (false, .inl c), (congrFun h (true, .inl c)).symm,
      congrFun h (false, .inr c), (congrFun h (true, .inr c)).symm]
  · obtain ⟨k, α, β, h⟩ := ch j
    exact ⟨k, fun x => α (fun c => I false x x (false, c)) fun c => I true x x (false, c),
      fun x => β (fun c => I false x x (true, c)) fun c => I true x x (true, c), fun x y => h ..⟩
  · obtain ⟨k, α, β, h⟩ := ch (4 * (m + m') - j)
    refine ⟨k, fun x => α (fun c => I false x x (e (false, c))) fun c => I true x x (e (false, c)),
      fun x => β (fun c => I false x x (e (true, c))) fun c => I true x x (e (true, c)),
      fun x y => ?_⟩
    have := h (I false (x.1, y.2) (y.1, x.2) ∘ e) (I true (x.1, y.2) (y.1, x.2) ∘ e)
    rw [(w785338 ..).2, Polynomial.coeff_reflect, Polynomial.revAt_le (by omega), Nat.sub_sub_self hj]
      at this
    refine this.trans (sum_congr rfl fun i _ => ?_)
    congr 2 <;> ext (c | c) <;> rfl
end
end v921748
