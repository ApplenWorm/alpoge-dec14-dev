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
    (hm : ∀ d e p p' q q', ρ d p p' → ρ e q q' → ρ (d + e) (p * q) (p' * q')) (u w : C → G) {M M' : C → C → R}
    (h : ∀ c c', ρ (u c + w c') (M c c') (M' c c')) (I J) :
    ρ (∑ c, I c • u c + ∑ c, J c • w c) (v071449 M I J) (v071449 M' I J) := by
  have hs : ∀ {ι : Type} (s : Finset ι) d (f g : ι → R), (∀ i ∈ s, ρ d (f i) (g i)) →
      ρ d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun s d f g H => by
    induction s using Finset.induction_on with
    | empty => exact h0 d
    | insert a s q ih =>
      rw [sum_insert q, sum_insert q]; exact ha _ _ _ _ _ (H a (by simp)) (ih fun i hi => H i (by simp [hi]))
  let σ : G → MvPolynomial C R → MvPolynomial C R → Prop := fun d F F' =>
    ∀ J : C →₀ ℕ, ρ (d + ∑ c, J c • w c) (cf% J F) (cf% J F')
  have s1 : σ 0 1 1 := fun J => by
    rw [coeff_one]; split_ifs with q
    exacts [by subst q; simpa, h0 _]
  have w942729 : ∀ {d e F F' E E'}, σ d F F' → σ e E E' → σ (d + e) (F * E) (F' * E') := fun a b J => by
    rw [coeff_mul, coeff_mul]
    refine hs _ _ _ _ fun p hp => ?_
    convert hm _ _ _ _ _ _ (a p.1) (b p.2) using 1
    simp only [← mem_antidiagonal.1 hp, Finsupp.add_apply, add_smul, sum_add_distrib]; abel
  have sl : ∀ c n, σ (n • u c) (v957874 (M c) ^ n) (v957874 (M' c) ^ n) := fun c n => by
    induction n with
    | zero => simpa using s1
    | succ n ih =>
      rw [pow_succ, pow_succ, succ_nsmul]
      refine w942729 ih fun J => ?_
      simp only [v957874, coeff_sum, coeff_monomial]
      refine hs _ _ _ _ fun p _ => ?_
      split_ifs with q
      exacts [by subst q; simpa [Finsupp.single_apply] using h c p, h0 _]
  have : ∀ s : Finset C, σ (∑ c ∈ s, I c • u c) (∏ c ∈ s, v957874 (M c) ^ I c) (∏ c ∈ s, v957874 (M' c) ^ I c) :=
    fun s => by
      induction s using Finset.induction_on with
      | empty => exact s1
      | insert a s q ih => rw [sum_insert q, prod_insert q, prod_insert q]; exact w942729 (sl a _) ih
  exact this univ (v208596 J)
lemma w904096 {E : Type} (e : C → E) (v : C → R) :
    rename e (v957874 v) = ∑ c, monomial (Finsupp.single (e c) 1) (v c) := by simp [v957874, rename_monomial]
lemma v071449.v831783 (e : C ≃ C) (M : C → C → R) (I J) :
    v071449 (fun c c' => M (e c) (e c')) (I ∘ e) (J ∘ e) = v071449 M I J := by
  rw [v071449, ← coeff_rename_mapDomain e e.injective, v071449, map_prod, ← e.prod_comp fun c => v957874 (M c) ^ I c]
  refine congrArg₂ (fun (p : MvPolynomial C R) m => p.coeff m) ?_ ?_
  · exact prod_congr rfl fun c _ => by rw [map_pow, w904096, v957874, ← e.sum_comp fun c' => monomial _ (M _ c')]; rfl
  · ext c; simp
lemma v071449.v639631 [DecidableEq C] (e : C ≃ C) (I J) : v071449 (fun c c' => if c' = e c then (1:R) else 0) I J = if I = J ∘ e then 1 else 0 := by
  simp only [v071449, v957874, apply_ite (monomial _), map_zero, sum_ite_eq', mem_univ, if_true, monomial_pow, one_pow,
    ← monomial_sum_one, coeff_monomial]
  congr 1
  rw [Finsupp.ext_iff, e.surjective.forall]
  simp [Finsupp.single_apply, funext_iff]
lemma w684421 (J : Bool × C → ℕ) (p q : MvPolynomial C R) :
    cf% (v208596 J) (rename (false, ·) p * rename (true, ·) q) =
      cf% (v208596 fun c => J (false, c)) p * cf% (v208596 fun c => J (true, c)) q := by
  induction p using MvPolynomial.induction_on' with
  | add _ _ a b => simp [add_mul, a, b]
  | monomial s a =>
  induction q using MvPolynomial.induction_on' with
  | add _ _ a b => simp only [map_add, mul_add, MvPolynomial.coeff_add, a, b]
  | monomial t b =>
  simp only [rename_monomial, monomial_mul, coeff_monomial, ite_zero_mul_ite_zero]
  congr 1
  have i : ∀ (s : C →₀ ℕ) (x : Bool) c, s.mapDomain (x, ·) (x, c) = s c := fun s x c =>
    Finsupp.mapDomain_apply_of_injective (Prod.mk_right_injective x) ..
  have j : ∀ (s : C →₀ ℕ) (x y : Bool) c, x ≠ y → s.mapDomain (x, ·) (y, c) = 0 := fun s x y c h =>
    Finsupp.mapDomain_notin_range _ _ (by simp [h])
  simp [DFunLike.ext_iff, i, j]

def wt {n : ℕ} (S : Fin n → ℕ) : ℕ := ∑ r, S r * (2 * r + 1)
def w279451 {n : ℕ} (m : ℕ) : Finset (Fin n → ℕ) := Fintype.piFinset fun _ => range (m + 1)
lemma w299174 {n m} {S : Fin n → ℕ} (h : wt S ≤ m) : S ∈ w279451 m := Fintype.mem_piFinset.2 fun r =>
  mem_range.2 (by have := single_le_sum (f := fun r => S r * (2 * r + 1)) (by simp) (mem_univ r)
                  unfold wt at h; nlinarith)
def w869194 (n j : ℕ) : Finset ((Fin n → ℕ) × (Fin n → ℕ)) := {p ∈ w279451 j ×ˢ w279451 j | wt p.1 + wt p.2 ≤ j}
lemma w899411 {n : ℕ} (N : C → C → K[X]) (A B : C → Fin n → K[X]) (j : ℕ) :
    ∃ α β : (C → ℕ) → (C → ℕ) → w869194 n j × Fin (j + 1) → K, ∀ I J : Bool × C → ℕ,
    (v071449 (fun c c' : Bool × C => if c.1 = c'.1 then N c.2 c'.2 else ∑ r, A c.2 r * .X ^ (2 * r.1 + 1) * B c'.2 r)
      I J).coeff j = ∑ i, α (fun c => I (false, c)) (fun c => J (false, c)) i *
        β (fun c => I (true, c)) (fun c => J (true, c)) i := by
  let F : (C → ℕ) → MvPolynomial (Fin n) (MvPolynomial C K[X]) := fun I =>
    ∏ c, (.C (v957874 (N c)) + ∑ r, .C (.C (A c r)) * X r) ^ I c
  let u : (Fin n → ℕ) → MvPolynomial C K[X] := fun S => ∏ r, v957874 (B · r) ^ S r
  let Φ := fun I J S S' => cf% (v208596 J) (cf% (v208596 S) (F I) * u S')
  refine ⟨fun I J i => (.X ^ (wt i.1.1.1 + wt i.1.1.2) * Φ I J i.1.1.1 i.1.1.2).coeff i.2,
    fun I J i => (Φ I J i.1.1.2 i.1.1.1).coeff (j - i.2), fun I J => ?_⟩
  have e : ∀ s, ∏ c, v957874 (fun c' : Bool × C => if s = c'.1 then N c c'.2 else
      ∑ r, A c r * .X ^ (2 * r.1 + 1) * B c'.2 r) ^ I (s, c) = ∑ S ∈ (F fun c => I (s, c)).support.map
      Finsupp.equivFunOnFinite.toEmbedding,
      rename (s, ·) (cf% (v208596 S) (F fun c => I (s, c))) * (.C (.X ^ wt S) * rename (!s, ·) (u S)) := fun s => by
    have := eval₂_eq' (rename (s, ·) : _ →ₐ[K[X]] _).toRingHom
      (fun r : Fin n => .C (.X ^ (2 * r.1 + 1)) * rename (!s, ·) (v957874 (B · r))) (F fun c => I (s, c))
    refine Eq.trans ?_ (this.trans ?_)
    · simp only [F, eval₂_prod, eval₂_pow, eval₂_add, eval₂_sum, eval₂_mul, eval₂_C, eval₂_X]
      refine prod_congr rfl fun c _ => congrArg (· ^ _) ?_
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, w904096, rename_C, mul_sum, C_mul_monomial]
      rw [sum_comm, v957874, Fintype.sum_prod_type]
      cases s <;> simp [mul_assoc, add_comm]
    · rw [sum_map]
      refine sum_congr rfl fun S _ => ?_
      simp [v208596, u, wt, mul_pow, prod_mul_distrib, ← pow_mul, prod_pow_eq_pow_sum, mul_comm]
  rw [v071449, Fintype.prod_prod_type, Fintype.prod_bool, mul_comm, e, e, sum_mul_sum, ← sum_product', coeff_sum,
    Polynomial.finsetSum_coeff, Fintype.sum_prod_type]
  refine Eq.trans ?_ ((sum_coe_sort (w869194 n j) fun p => (.X ^ (wt p.1 + wt p.2) * Φ (fun c => I (false, c))
    (fun c => J (false, c)) p.1 p.2 * Φ (fun c => I (true, c)) (fun c => J (true, c)) p.2 p.1).coeff j).symm.trans (sum_congr rfl fun p _ => ?_))
  swap
  · rw [Polynomial.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, sum_range]
  refine (sum_congr rfl fun p _ => ?_).trans (sum_congr_of_eq_on_inter (fun p _ h => ?_) (fun p _ h => ?_)
    fun _ _ _ => rfl)
  · rw [mul_assoc (_ ^ _), ← w684421, ← coeff_C_mul]
    refine congrArg (fun t => Polynomial.coeff (cf% (v208596 J) t) j) ?_
    simp only [pow_add, map_mul, Bool.not_true, Bool.not_false]; ring
  · rw [mul_assoc, Polynomial.coeff_X_pow_mul', if_neg fun q => h (mem_filter.2 ⟨mem_product.2
      ⟨w299174 (by omega), w299174 (by omega)⟩, q⟩)]
  · simp only [mem_product, mem_map_equiv, mem_support_iff, not_and_or, not_not] at h
    rcases h with h | h <;> simp [Φ, v208596, h]

def H : ℕ → ℕ → K[X]
  | _, 0 => 0
  | 0, b + 1 => (if b = 0 then 1 else 0) - .X ^ 2 * H 0 b
  | r + 1, b + 1 => H r (b + 1) + H r b - .X ^ 2 * H (r + 1) b
lemma w917542 (r b : ℕ) : (H (K := K) r (b + 1)).natDegree ≤ 2 * b := by
  induction r generalizing b with
  | zero => induction b with
    | zero => simp [H]
    | succ b i => rw [H, if_neg b.succ_ne_zero]; compute_degree; omega
  | succ r j => induction b with
    | zero => simpa [H] using j 0
    | succ b i => rw [H]; have := j b; have := j (b + 1); compute_degree; omega
lemma w429079 (n a b : ℕ) : (.X : K[X]) ^ n ∣ (if a = b then .X ^ (2 * a + 1) else 0) -
    ∑ r ∈ range n, (1 - .X ^ 2) * H r (a + 1) * .X ^ (2 * r + 1) * H r (b + 1) := by
  have k : ∀ n a b, ∑ r ∈ range n, (1 - .X ^ 2) * H r (a + 1) * .X ^ (2 * r + 1) * H (K := K) r (b + 1) =
      .X ^ 2 * ∑ r ∈ range n, (1 - .X ^ 2) * H r a * .X ^ (2 * r + 1) * H r b +
      .X * (if a = 0 then 1 else 0) * (if b = 0 then 1 else 0) - .X ^ n * (.X ^ (n + 1) *
      (H n (a + 1) + .X ^ 2 * H n a) * (H n (b + 1) + .X ^ 2 * H n b)) := fun n a b => by
    induction n with
    | zero => simp only [H, sum_range_zero]; ring
    | succ n i => rw [sum_range_succ, sum_range_succ, i, H, H]; ring
  induction a generalizing b with
  | zero => rw [k]; cases b <;> simp [H]
  | succ a i =>
    rw [k]
    rcases b with _ | b
    · simp [H]
    obtain ⟨c, hc⟩ := i b
    rw [← sub_add]
    refine dvd_add ⟨.X ^ 2 * c, ?_⟩ (dvd_mul_right ..)
    rw [mul_left_comm, ← hc]; by_cases q : a = b <;> simp [q]; ring

def v500975 (n m l : ℕ) : Finset (Fin n → ℕ) := {S ∈ w279451 m | wt S = m ∧ ∑ r, S r = l}
def v031281 {X : Type} (j : ℕ) (T : X → X → K) : Prop :=
  ∃ (n : ℕ) (α β : X → w869194 n j × Fin (j + 1) → K), ∀ x y, T x y = ∑ i, α x i * β y i
theorem v629579 (K : Type) [Field K] (n m l n' m' l' : ℕ) : ∃ Ψ : ℕ → (v500975 n m l × v500975 n m l) × v500975 n' m' l' × v500975 n' m' l' →
    (v500975 n m l × v500975 n m l) × v500975 n' m' l' × v500975 n' m' l' → K,
    (∀ x y, ∑ j ∈ range (4 * (m + m') + 1), Ψ j x y = if x = y then 1 else 0) ∧ ∀ j ≤ 4 * (m + m'),
    v031281 j (Ψ j) ∧ v031281 (4 * (m + m') - j) fun x y : _ × _ => Ψ j (x.1, y.2) (y.1, x.2) := by
  let u : Fin n ⊕ Fin n' → ℕ := Sum.elim (2 * · + 1) (2 * · + 2)
  let w : Fin n ⊕ Fin n' → ℕ := Sum.elim (2 * · + 1) (2 * ·)
  let w278090 : Fin n ⊕ Fin n' → Fin n ⊕ Fin n' → K[X] := Sum.elim
    (fun a => Sum.elim (fun c => if a = c then .X ^ (2 * a.1 + 1) else 0) fun b => .X ^ (2 * a.1 + 1) * H a (b + 1))
    fun b => Sum.elim (fun a => (1 - .X ^ 2) * H a (b + 1) * .X ^ (2 * a.1 + 1))
      fun d => if b = d then .X ^ (2 * b.1 + 1) else 0
  have fd : ∀ p q, (w278090 p q).natDegree ≤ u p + w q := by
    rintro (p | p) (q | q) <;> simp only [w278090, u, w, Sum.elim_inl, Sum.elim_inr]
    · split_ifs <;> simp
    · have := w917542 (K := K) p q; compute_degree; omega
    · have := w917542 (K := K) q p; compute_degree; omega
    · split_ifs <;> simp; omega
  let M : Bool × (Fin n ⊕ Fin n') → Bool × (Fin n ⊕ Fin n') → K[X] := fun c c' => if c.1 = c'.1 then
    if c.2.isRight = c'.2.isRight then 0 else (w278090 c.2 c'.2).reflect (u c.2 + w c'.2) else w278090 c.2 c'.2
  have ch : ∀ j, ∃ (k : ℕ) (α β : _ → _ → w869194 k j × Fin (j + 1) → K), ∀ I J, (v071449 M I J).coeff j =
      ∑ i, α (fun c => I (false, c)) (fun c => J (false, c)) i *
        β (fun c => I (true, c)) (fun c => J (true, c)) i := fun j => by
    obtain ⟨α, β, h⟩ := w899411 (n := n + (j + 1)) (fun c c' => if c.isRight = c'.isRight then 0 else
      (w278090 c c').reflect (u c + w c')) (Sum.elim (fun a r => if r = a.castAdd _ then 1 else 0)
      fun b r => (1 - .X ^ 2) * H r (b + 1)) (Sum.elim (fun a r => if r = a.castAdd _ then 1 else 0)
      fun b r => H r (b + 1)) j
    refine ⟨_, α, β, fun I J => Eq.trans ?_ (h I J)⟩
    rw [← sub_eq_zero, ← Polynomial.coeff_sub]
    refine Polynomial.X_pow_dvd_iff.1 (v071449.rel (ρ := fun (_ : ℕ) p q => (.X : K[X]) ^ (n + (j + 1)) ∣ p - q) (by simp)
      (by simp) (fun _ p p' q q' a b => by convert dvd_add a b using 1; ring) (fun _ _ p p' q q' a b => by
        convert dvd_add (a.mul_right q) (b.mul_left p') using 1; ring) 0 0 ?_ I J) _ (by omega)
    rintro ⟨s, p⟩ ⟨t, q⟩
    simp only [M]; by_cases e : s = t
    · simp [e]
    simp only [e, if_false]
    rcases p with p | p <;> rcases q with q | q
    · by_cases e : p = q <;> simp [w278090, e, eq_comm (a := q)]
    · simp [w278090]
    · simp [w278090]
    · simpa only [w278090, Sum.elim_inr, sum_range, Fin.ext_iff] using w429079 (n + (j + 1)) p q
  let I := fun (t : Bool) (x y : (v500975 n m l × v500975 n m l) × v500975 n' m' l' × v500975 n' m' l') (c : Bool × (Fin n ⊕ Fin n')) =>
    let z := cond c.1 y x
    Sum.elim (cond (c.1 == t) z.1.1.1 z.1.2.1) (cond (c.1 == t) z.2.1.1 z.2.2.1) c.2
  have hc : ∀ {n m l} (x : v500975 n m l), ∑ r, x.1 r * (2 * r + 1) = m ∧ ∑ r, x.1 r = l := fun x => (mem_filter.1 x.2).2
  let e : Bool × (Fin n ⊕ Fin n') ≃ _ := Function.Involutive.toPerm (fun c => (xor c.1 c.2.isRight, c.2))
    fun c => by simp
  have he : ∀ c, e c = (xor c.1 c.2.isRight, c.2) := fun _ => rfl
  have w785338 : ∀ x y, (v071449 M (I false x y) (I true x y)).natDegree ≤ 4 * (m + m') ∧
      v071449 M (I false x y ∘ e) (I true x y ∘ e) = (v071449 M (I false x y) (I true x y)).reflect (4 * (m + m')) :=
    fun x y => by
      have := v071449.rel (ρ := fun d (p q : K[X]) => p.natDegree ≤ d ∧ q = p.reflect d) (by simp) (by simp)
        (fun _ p p' q q' a b => ⟨(p.natDegree_add_le q).trans (max_le a.1 b.1), by simp [a.2, b.2]⟩)
        (fun _ _ p p' q q' a b => ⟨Polynomial.natDegree_mul_le.trans (add_le_add a.1 b.1), by
          rw [a.2, b.2, Polynomial.reflect_mul _ _ a.1 b.1]⟩) (u ·.2) (w ·.2) (M := M)
        (M' := fun c c' => M (e c) (e c')) (by
          have := fun p q => Polynomial.natDegree_reflect_le.trans (max_le le_rfl (fd p q))
          have k : ∀ p q, p.isRight = q.isRight → (w278090 p q).reflect (u p + w q) = w278090 p q := by
            rintro (p | p) (q | q) <;> simp [w278090, u, w] <;> split_ifs with h <;> simp [h]
            congr 1; omega
          rintro ⟨_ | _, p | p⟩ ⟨_ | _, q | q⟩ <;> simp [M, he, fd, this, Polynomial.reflect_reflect] <;>
            exact (k _ _ (by rfl)).symm)
        (I false x y) (I true x y)
      rw [← v071449.v831783 e M (_ ∘ e)]
      convert this using 3
      any_goals ext; simp [he]
      all_goals
        have := hc x.2.1; have := hc x.2.2; have := hc y.2.1; have := hc y.2.2
        simp [Fintype.sum_prod_type, I, u, w, (hc _).1]
        simp only [mul_add, sum_add_distrib, ← sum_mul] at *; omega
  refine ⟨fun j x y => (v071449 M (I false x y) (I true x y)).coeff j, fun x y => ?_, fun j hj => ⟨?_, ?_⟩⟩
  · let f : Bool × (Fin n ⊕ Fin n') ≃ _ := Function.Involutive.toPerm (fun c => (!c.1, c.2)) fun c => by simp
    have hf : ∀ c, f c = (!c.1, c.2) := fun _ => rfl
    have := (v071449.rel (ρ := fun (d : ℤ) (p q : K[X]) => (d < 0 → p.eval 1 = 0 ∧ q.eval 1 = 0) ∧
      (d = 0 → p.eval 1 = q.eval 1)) (by simp) (by simp) (by simp +contextual) (fun d e p p' q q' a b => by
        simp only [Polynomial.eval_mul]; rcases lt_trichotomy d 0 with k | k | k <;> grind)
      (fun c => cond c.2.isRight (-1) 0) (fun c => cond c.2.isRight 1 0) (M := M)
      (M' := fun c c' => if c' = f c then 1 else 0) (by
        have := invertibleOne (α := K)
        have := fun p q => (Polynomial.eval₂_reflect_eq_zero_iff (.id K) 1 _ _ (fd (.inr p) (.inl q))).2
          (by simp [w278090])
        simp only [invOf_one', Polynomial.eval₂_id] at this
        rintro ⟨_ | _, p | p⟩ ⟨_ | _, q | q⟩ <;> simp [M, hf, this] <;> simp [w278090] <;> by_cases h : p = q <;>
          simp [h, eq_comm (a := q)]) (I false x y) (I true x y)).2 (by
        simp [Fintype.sum_prod_type, I, ← Nat.cast_sum, (hc _).2])
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (w785338 x y).1), v071449.v639631, apply_ite (Polynomial.eval 1)] at this
    simp only [one_pow, mul_one, Polynomial.eval_one, Polynomial.eval_zero] at this
    rw [this]; congr 1
    refine propext ⟨fun e => ?_, by rintro rfl; ext ⟨_ | _, _⟩ <;> rfl⟩
    ext c
    exacts [congrFun e (false, .inl c), (congrFun e (true, .inl c)).symm, congrFun e (false, .inr c),
      (congrFun e (true, .inr c)).symm]
  · obtain ⟨k, α, β, h⟩ := ch j
    exact ⟨k, fun x => α (fun c => I false x x (false, c)) fun c => I true x x (false, c),
      fun x => β (fun c => I false x x (true, c)) fun c => I true x x (true, c), fun x y => h ..⟩
  · obtain ⟨k, α, β, h⟩ := ch (4 * (m + m') - j)
    refine ⟨k, fun x => α (fun c => I false x x (e (false, c))) fun c => I true x x (e (false, c)),
      fun x => β (fun c => I false x x (e (true, c))) fun c => I true x x (e (true, c)), fun x y => ?_⟩
    have := h (I false (x.1, y.2) (y.1, x.2) ∘ e) (I true (x.1, y.2) (y.1, x.2) ∘ e)
    rw [(w785338 ..).2, Polynomial.coeff_reflect, Polynomial.revAt_le (by omega), Nat.sub_sub_self hj] at this
    refine this.trans (sum_congr rfl fun i _ => ?_)
    congr 2 <;> ext (c | c) <;> rfl
end
end v921748
