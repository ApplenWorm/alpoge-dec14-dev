import P.M81933
import P.M23272
import P.M72512

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492
open w439130.w966260.v542217 (w007973)

namespace w395001

section w248500
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def v942538 {R : Type} [CommRing R] (m : ℕ) (x y : WittVector p R) : Prop :=
  WittVector.truncate (m + 1) x = WittVector.truncate (m + 1) y

private theorem w947950 {R : Type} [CommRing R] {x y : WittVector p R} :
    v942538 m x y ↔ ∀ j ≤ m, x.coeff j = y.coeff j := by
  constructor
  · intro h j hj
    have := congrArg (fun t => t.coeff (⟨j, by omega⟩ : Fin (m + 1))) h
    simpa [WittVector.coeff_truncate] using this
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate, h i (by omega)]

private theorem v942538.trans {R : Type} [CommRing R] {x y z : WittVector p R} (h : v942538 m x y)
    (h' : v942538 m y z) : v942538 m x z := Eq.trans h h'

private theorem v942538.add {R : Type} [CommRing R] {x y x' y' : WittVector p R} (h : v942538 m x x')
    (h' : v942538 m y y') : v942538 m (x + y) (x' + y') := by
  unfold v942538 at *
  rw [map_add, map_add, h, h']

private theorem v942538.mul {R : Type} [CommRing R] {x y x' y' : WittVector p R} (h : v942538 m x x')
    (h' : v942538 m y y') : v942538 m (x * y) (x' * y') := by
  unfold v942538 at *
  rw [map_mul, map_mul, h, h']

private theorem v942538.v078602 {R α : Type} [CommRing R] (s : Finset α) {f g : α → WittVector p R}
    (h : ∀ a, v942538 m (f a) (g a)) : v942538 m (∑ a ∈ s, f a) (∑ a ∈ s, g a) := by
  unfold v942538 at *
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => h a

omit [Fact p.Prime] in
private theorem w987753 {α : Type} {j : ℕ} (h : j ≤ m) (f : j < m + 1 → α) (g : α) :
    (if h' : j < m + 1 then f h' else g) = f (by omega) := by
  simp [show j < m + 1 by omega]

omit [Fact p.Prime] in
private theorem w995281 {ι R : Type} [CommRing R] (l : ι) (j : ℕ) :
    (w317477 p (fun _ : ι => m + 1) R l).coeff j =
      if h : j < m + 1 then X (R := R) (σ := v973332 fun _ : ι => m + 1) ⟨(l, j), h⟩ else 0 := by
  simp only [w317477, WittVector.coeff_mk]

private theorem w267453 {ι R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    (η : w300491 p ι T) (l : ι) :
    v942538 m (WittVector.map (ev R (fun _ : ι => m + 1) η).toRingHom (w317477 p _ R l)) (η l) := by
  rw [w947950]
  intro j hj
  rw [WittVector.map_coeff, w995281, w987753 hj]
  exact aeval_X _ _

private theorem w955744 {ι A R : Type} [CommRing R] [CommRing A] [Algebra R A]
    {z z' : w300491 p ι A} (h : ∀ l, v942538 m (z l) (z' l)) (Q : v129527 R fun _ : ι => m + 1) :
    ev R _ z Q = ev R _ z' Q := by
  simp only [ev]
  congr 1
  congr 1
  funext v
  exact w947950.1 (h v.1.1) v.1.2 (Nat.lt_succ_iff.1 v.2)

private theorem w888505 {ι K A B : Type} [CommRing K] [CommRing A] [CommRing B] [Algebra K A]
    [Algebra K B] (f : A →ₐ[K] B) (z : w300491 p ι A) (Q : v129527 K fun _ : ι => m + 1) :
    f (ev K _ z Q) = ev K _ (fun l => WittVector.map (f : A →+* B) (z l)) Q := by
  simp only [ev, comp_aeval_apply, WittVector.map_coeff]
  rfl

omit [Fact p.Prime] in
private theorem w864645 {ι μ S : Type} [CommRing S]
    (η : w300491 p ι (v129527 S fun _ : μ => m + 1)) (P : v129527 S fun _ : ι => m + 1)
    (I : v174850 fun _ : μ => m + 1) :
    (ev S _ η P).coeff I =
      ∑ I' ∈ P.support, P.coeff I' * (ev S _ η (monomial I' 1)).coeff I := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun I' _ => ?_
  rw [show monomial I' (P.coeff I') = C (P.coeff I') * monomial I' 1 by
    rw [C_mul_monomial, mul_one], map_mul]
  simp only [ev, aeval_C, algebraMap_eq, coeff_C_mul]

end w248500

section w775258
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {κ μ : Type} [Fintype μ]

private def row {S : Type} [CommRing S] (a : Matrix κ μ (WittVector p S)) (i : κ) :
    WittVector p (v129527 S fun _ : μ => m + 1) :=
  ∑ k, WittVector.map C (a i k) * w317477 p (fun _ : μ => m + 1) S k

variable (K : Type) [Field K] (κ μ) in
private def change (I' : v174850 fun _ : κ => m + 1) (I : v174850 fun _ : μ => m + 1) :
    w007973 K (m + 1) (κ × μ) :=
  (ev K _ (row p m (Matrix.of fun i k => w317477 p (fun _ : κ × μ => m + 1) K (i, k)))
    (monomial I' 1)).coeff I

variable {p m}

private theorem w367519 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (a : Matrix κ μ (WittVector p S)) (I' : v174850 fun _ : κ => m + 1) (I : v174850 fun _ : μ => m + 1) :
    ev K _ (fun q : κ × μ => a q.1 q.2) (change p m κ μ K I' I) =
      (ev S _ (row p m a) (monomial I' 1)).coeff I := by
  set e := ev K _ (fun q : κ × μ => a q.1 q.2)
  set P := ev K (fun _ : κ => m + 1)
    (row p m (Matrix.of fun i k => w317477 p (fun _ : κ × μ => m + 1) K (i, k))) (monomial I' 1)
  have hc : ((mapAlgHom e) P).coeff I = e (P.coeff I) := by
    rw [mapAlgHom_apply, coeff_map]
    rfl
  have h := w888505 (m := m) (mapAlgHom e)
    (row p m (Matrix.of fun i k => w317477 p (fun _ : κ × μ => m + 1) K (i, k))) (monomial I' 1)
  rw [change, ← hc, h]
  have h2 : ev K (fun _ : κ => m + 1) (row p m a) (monomial I' 1) =
      ev S (fun _ : κ => m + 1) (row p m a) (monomial I' 1) := by
    simp only [ev, aeval_monomial, map_one, one_mul]
  rw [← h2]
  refine congrArg (fun P : v129527 S fun _ : μ => m + 1 => P.coeff I) (w955744 (fun i => ?_) _)
  simp only [row, map_sum, map_mul]
  refine v942538.v078602 _ fun k => v942538.mul ?_ ?_
  · rw [w947950]
    intro j hj
    simp only [WittVector.map_coeff, Matrix.of_apply]
    rw [w995281, w987753 hj]
    simp only [mapAlgHom_apply, map_C, RingHom.coe_coe]
    exact congrArg C (aeval_X _ _)
  · rw [w947950]
    intro j hj
    simp only [WittVector.map_coeff]
    rw [w995281, w995281, w987753 hj, w987753 hj]
    exact map_X (e : (v129527 K fun _ : κ × μ => m + 1) →+* S) _

private theorem w998758 {K S ι : Type} [Field K] [CommRing S] [Algebra K S] [Fintype κ]
    (x : w300491 p ι S) (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ μ (WittVector p S))
    (Q : w007973 K (m + 1) ι) :
    w578634 p m x (ν * a) Q = ev S _ (row p m a) (w578634 p m x ν Q) := by
  rw [w578634, w578634, ← AlgHom.restrictScalars_apply K (ev S _ (row p m a)), w888505]
  symm
  apply w955744
  intro l
  simp only [map_add, map_sum, map_mul]
  refine v942538.trans (y := WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * row p m a k)
    (v942538.add ?_ (v942538.v078602 _ fun k => v942538.mul ?_ ?_)) ?_
  · rw [w947950]; intro j _; simp [WittVector.map_coeff, ev]
  · rw [w947950]; intro j _; simp [WittVector.map_coeff, ev]
  · exact w267453 (row p m a) k
  · rw [show WittVector.map C (x l) + ∑ k, WittVector.map C (ν l k) * row p m a k =
        WittVector.map C (x l) + ∑ k', WittVector.map C ((ν * a) l k') *
          w317477 p (fun _ : μ => m + 1) S k' by
      simp only [row, Matrix.mul_apply, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]]
    rfl

private theorem w141741 {K S : Type} [Field K] [CommRing S] [Algebra K S]
    (x : w300491 p κ S) (a : Matrix κ μ (WittVector p S)) (Q : w007973 K (m + 1) κ) :
    w578634 p m x a Q = ev S _ (row p m a) (shift p m x Q) := by
  rw [w578634, shift, ← AlgHom.restrictScalars_apply K (ev S _ (row p m a)), w888505]
  symm
  apply w955744
  intro l
  simp only [Pi.add_apply, w300491.map, map_add]
  refine v942538.add ?_ ?_
  · rw [w947950]; intro j _; simp [WittVector.map_coeff, ev]
  · exact w267453 (row p m a) l

end w775258

section w721054
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private def w173384 {σ K : Type} [Field K] (w : σ → ℤ) (n : ℤ) : Submodule K (MvPolynomial σ K) :=
  restrictSupport K {b | Finsupp.weight w b ≤ n}

private theorem w721664 {σ K : Type} [Field K] (w : σ → ℤ) : Monotone (w173384 (K := K) w) :=
  fun _ _ h => by
    apply restrictSupport_mono
    exact fun _ hb => le_trans hb h

private theorem w813684 {σ K : Type} [Field K] (w : σ → ℤ) :
    (1 : MvPolynomial σ K) ∈ w173384 w 0 := by
  rw [w173384, mem_restrictSupport_iff]
  intro b hb
  rw [Finset.mem_coe, support_one, Finset.mem_singleton] at hb
  subst hb
  simp

private theorem w582777 {σ K : Type} [Field K] (w : σ → ℤ) (a c : ℤ) :
    w173384 (K := K) w a * w173384 w c ≤ w173384 w (a + c) := by
  classical
  refine Submodule.mul_le.2 fun x hx y hy => ?_
  rw [w173384, mem_restrictSupport_iff] at *
  intro b hb
  obtain ⟨u, hu, v, w573381, rfl⟩ := Finset.mem_add.1 (support_mul x y hb)
  simp only [Set.mem_ofPred_eq, map_add]
  exact add_le_add (hx hu) (hy w573381)

private theorem w940154 {σ K : Type} [Field K] (w : σ → ℤ) {n : ℤ} (s : σ) (h : w s ≤ n) :
    (X s : MvPolynomial σ K) ∈ w173384 w n := by
  rw [w173384, mem_restrictSupport_iff, support_X]
  intro b hb
  rw [Finset.coe_singleton, Set.mem_singleton_iff] at hb
  subst hb
  simpa [Finsupp.weight_single] using h

private def v897839 {K S μ : Type} [Field K] [CommRing S] [Algebra K S] (Φ : ℤ → Submodule K S)
    (ω : (v973332 fun _ : μ => m + 1) → ℤ) (γ : ℤ) (a : WittVector p (v129527 S fun _ : μ => m + 1)) : Prop :=
  ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j))

private theorem w965937 {K S μ α : Type} [Field K] [CommRing S] [Algebra K S]
    {Φ : ℤ → Submodule K S} {ω : (v973332 fun _ : μ => m + 1) → ℤ} {γ : ℤ}
    (w081924 : ∀ a b, v897839 (p := p) Φ ω γ a → v897839 Φ ω γ b → v897839 Φ ω γ (a + b))
    (s : Finset α) {f : α → WittVector p (v129527 S fun _ : μ => m + 1)} (h : ∀ k, v897839 Φ ω γ (f k)) :
    v897839 Φ ω γ (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j _ I; simp
  | insert k s hk ih => rw [Finset.sum_insert hk]; exact w081924 _ _ (h k) ih

omit [Fact p.Prime] in
private theorem w933194 {ι : Type} [Fintype ι] [DecidableEq ι] (g : ℕ → ℤ) (s : ι → ℤ)
    (b : v174850 fun _ : ι => m + 1) :
    Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * (g v.1.2 + s v.1.1)) b =
      Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * g v.1.2) b +
        ∑ l, s l * (w731930 p b l : ℤ) := by
  simp only [Finsupp.weight_eq_sum, w731930, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_ite, Nat.cast_pow, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := ι)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  ring

omit [Fact p.Prime] in
private theorem w907543 {κ : Type} [Finite κ] {Γ : ℕ} (hΓ : 2 * m ≤ Γ)
    (I : v174850 fun _ : κ => m + 1) :
    (index p m Γ I : ℤ) =
      Finsupp.weight
        (fun v : v973332 (fun _ : κ => m + 1) => (p : ℤ) ^ v.1.2 * ((Γ : ℤ) - 2 * v.1.2)) I := by
  have := Fintype.ofFinite κ
  simp only [index, Finsupp.weight_eq_sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow]
  refine Finset.sum_congr rfl fun v _ => ?_
  have w573381 : v.1.2 < m + 1 := v.2
  rw [Nat.cast_sub (by omega)]
  push_cast
  ring

omit [Fact p.Prime] in
private theorem w719792 {ι : Type} [Finite ι] (b : v174850 fun _ : ι => m + 1) :
    2 * (Finsupp.weight (fun v : v973332 (fun _ : ι => m + 1) => v.1.2 * p ^ v.1.2) b : ℤ) =
      Finsupp.weight
        (fun v : v973332 (fun _ : ι => m + 1) => (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ))) b := by
  have := Fintype.ofFinite ι
  simp only [Finsupp.weight_eq_sum, smul_eq_mul, nsmul_eq_mul, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  ring

end w721054

section Main
variable {p : ℕ} [Fact p.Prime] {m : ℕ}

private theorem v233583 (hS : v697191) {K κ μ : Type} [Field K] [CharP K p] [Fintype κ] [Fintype μ]
    [DecidableEq κ] [DecidableEq μ] {Γ : ℕ} (hΓ : 2 * m ≤ Γ) (r : κ → ℤ) (c : μ → ℤ)
    (I' : v174850 fun _ : κ => m + 1) (I : v174850 fun _ : μ => m + 1) {b : v174850 fun _ : κ × μ => m + 1}
    (hb : b ∈ (change p m κ μ K I' I).support) :
    2 * (Finsupp.weight (fun v : v973332 (fun _ : κ × μ => m + 1) => v.1.2 * p ^ v.1.2) b : ℤ) +
        ∑ i, r i * (((∑ k, w731930 p b (i, k) : ℕ) : ℤ) - w731930 p I' i) +
        ∑ k, c k * (((∑ i, w731930 p b (i, k) : ℕ) : ℤ) - w731930 p I k) ≤
      (index p m Γ I : ℤ) - index p m Γ I' := by
  have h := hS p m K (v129527 K fun _ : κ × μ => m + 1) μ
    (w173384 fun v : v973332 (fun _ : κ × μ => m + 1) =>
      (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ) + (r v.1.1.1 + c v.1.1.2)))
    (fun v : v973332 (fun _ : μ => m + 1) => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + c v.1.1))
    (w721664 _) (w813684 _) (w582777 _)
  dsimp only at h
  obtain ⟨w081924, hmul, w000881⟩ := h
  have hη : ∀ i, v897839 (p := p) (m := m)
      (w173384 (K := K) fun v : v973332 (fun _ : κ × μ => m + 1) =>
        (p : ℤ) ^ v.1.2 * (2 * (v.1.2 : ℤ) + (r v.1.1.1 + c v.1.1.2)))
      (fun v : v973332 (fun _ : μ => m + 1) => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + c v.1.1))
      ((Γ : ℤ) - r i)
      (row p m (Matrix.of fun i k => w317477 p (fun _ : κ × μ => m + 1) K (i, k)) i) := by
    intro i
    refine w965937 (fun a b ha hb => (w081924 _ a b ha hb).1) _ fun k => ?_
    have e : -(r i + c k) + ((Γ : ℤ) + c k) = Γ - r i := by ring
    rw [← e]
    refine hmul _ _ _ _ (fun j hj I => ?_) (fun j hj I => ?_)
    · rw [WittVector.map_coeff, Matrix.of_apply, w995281, w987753 hj]
      erw [coeff_C]
      split_ifs with h0
      · subst h0
        apply w940154
        simp only [map_zero, zero_sub]
        apply le_of_eq
        ring
      · exact Submodule.zero_mem _
    · rw [w995281, w987753 hj]
      erw [coeff_X]
      split_ifs with h1
      · subst h1
        erw [Finsupp.weight_single, one_smul]
        convert w813684 (K := K) _ using 2
        ring
      · exact Submodule.zero_mem _
  have hmem := w000881 κ (fun i => (Γ : ℤ) - r i) _ hη I' I
  have hbw := (mem_restrictSupport_iff _).1 hmem hb
  simp only [Set.mem_ofPred_eq] at hbw
  have e1 := w933194 (p := p) (m := m) (fun j => 2 * (j : ℤ))
    (fun q : κ × μ => r q.1 + c q.2) b
  have e2 := w933194 (p := p) (m := m) (fun j => (Γ : ℤ) - 2 * j) c I
  have w694113 := w933194 (p := p) (m := m) (fun j => (Γ : ℤ) - 2 * j) (fun i => -r i) I'
  have w033666 : (fun v : v973332 (fun _ : κ => m + 1) =>
        (p : ℤ) ^ v.1.2 * ((Γ - r v.1.1) - 2 * (v.1.2 : ℤ))) =
      fun v => (p : ℤ) ^ v.1.2 * (((Γ : ℤ) - 2 * v.1.2) + -r v.1.1) := funext fun v => by ring
  dsimp only at e1 e2 w694113
  rw [w033666] at hbw
  rw [e1, e2, w694113, ← w907543 hΓ, ← w907543 hΓ, ← w719792] at hbw
  rw [Fintype.sum_prod_type] at hbw
  simp only [add_mul, Finset.sum_add_distrib, neg_mul, Finset.sum_neg_distrib] at hbw
  simp only [mul_sub, Finset.sum_sub_distrib, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun k i => c k * (w731930 p b (i, k) : ℤ))]
  linarith

end Main

end w395001

open w395001 in
theorem w942596 : w395001 := by
  intro hS p _ m Γ K κ μ _ _ _ _ _ _ hΓ
  refine ⟨change p m κ μ K, fun I' I b hb => ?_,
    fun S _ _ a I => ⟨fun ι x ν Q => ?_, fun x Q => ?_⟩⟩
  · have h0 := v233583 hS hΓ 0 0 I' I hb
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at h0
    have hn : (0 : ℤ) ≤ index p m Γ I' := Nat.cast_nonneg _
    have hw : (0 : ℤ) ≤
        (Finsupp.weight (fun v : v973332 (fun _ : κ × μ => m + 1) => v.1.2 * p ^ v.1.2) b : ℕ) :=
      Nat.cast_nonneg _
    refine ⟨fun i0 => ?_, fun w450000 => ?_, by omega⟩
    · have hp := v233583 hS hΓ (fun i => if i = i0 then (index p m Γ I : ℤ) + 1 else 0) 0 I' I hb
      have hm := v233583 hS hΓ (fun i => if i = i0 then -((index p m Γ I : ℤ) + 1) else 0) 0 I' I hb
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hp hm
      have : ((∑ k, w731930 p b (i0, k) : ℕ) : ℤ) = w731930 p I' i0 := by
        by_contra w713276
        rcases lt_or_gt_of_ne w713276 with h | h <;> nlinarith
      exact_mod_cast this
    · have hp := v233583 hS hΓ 0 (fun k => if k = w450000 then (index p m Γ I : ℤ) + 1 else 0) I' I hb
      have hm := v233583 hS hΓ 0 (fun k => if k = w450000 then -((index p m Γ I : ℤ) + 1) else 0) I' I hb
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply,
        Finset.sum_const_zero, add_zero] at hp hm
      have : ((∑ i, w731930 p b (i, w450000) : ℕ) : ℤ) = w731930 p I w450000 := by
        by_contra w713276
        rcases lt_or_gt_of_ne w713276 with h | h <;> nlinarith
      exact_mod_cast this
  · rw [w998758, w864645]
    exact Finset.sum_congr rfl fun I' _ => by rw [w367519]
  · rw [w141741, w864645]
    exact Finset.sum_congr rfl fun I' _ => by rw [w367519]

end w439130.w078010

end

noncomputable section
namespace w439130.w078010
open MvPolynomial w357961.w560388.w846893 w439130.V w439130.V.v817492

theorem w182180 : w150575 → w112634 → w255762 → w501832 →
    w202577 → w608364 := by
  intro hG w140992 w096587 w589049 hSE w862524 w274997 w148780 p _ m Γ θ B T d c K S ι κ η _ _ _ _ _ _ _ Q x ν w 𝔅 I k
    hΓ w790301 hB hQ w124500 w477261 w285542 hidx w895881
  obtain ⟨G, h1, h2, h3, h4⟩ := hG w274997 p m Γ θ d K S ι κ Q x 𝔅 I k hΓ hQ w285542 hidx
  rw [h1 ν]
  refine hSE w862524 p m c d K S ι κ η ν w 𝔅 k G w477261 ?_ h4
  refine w589049 w096587 w148780 p m B d K _ ι (w388550 𝔅) G w790301 hB h3 ?_
  intro a ha e he
  rw [h2 a] at he
  refine w140992 p m B T K _ ι κ Q (w300491.map C x) (w664170 p m S ι κ) a k I ha w124500 w895881 e ?_
  rw [MvPolynomial.mem_support_iff]
  intro h0
  exact he (h0 ▸ (w388550 𝔅).zero_mem)

end w439130.w078010

end
