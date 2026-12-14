module
public import P.M75717
import P.M88644

@[expose] public section

noncomputable section
namespace w439130.w611278.w808686
open MvPolynomial w439130.V.w618655 w439130.w364882 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem w814784 {σ : Type} {b b' : ℕ} {p : MvPolynomial σ ℤ} (h : b ≤ b') (hp : v992012 b p) :
    v992012 b' p :=
  (w951798 σ σ b b' p p).1 h hp

private theorem w459124 {σ : Type} (w : σ → ℕ) (m : ℕ) (p : MvPolynomial σ ℤ) :
    (weightedHomogeneousComponent w m p).support ⊆ p.support := by
  classical
  intro d hd
  rw [mem_support_iff, coeff_weightedHomogeneousComponent] at hd
  rw [mem_support_iff]
  split_ifs at hd
  · exact hd
  · exact absurd rfl hd

private theorem w970770 {σ : Type} (w : σ → ℕ) (m : ℕ) {b : ℕ} {p : MvPolynomial σ ℤ}
    (hp : v992012 b p) : v992012 b (weightedHomogeneousComponent w m p) := by
  classical
  refine ⟨(totalDegree_le_of_support_subset (w459124 w m p)).trans hp.1, le_trans ?_ hp.2⟩
  refine (Finset.sum_le_sum fun d _ => ?_).trans
    (Finset.sum_le_sum_of_subset (f := fun d => (p.coeff d).natAbs) (w459124 w m p))
  rw [coeff_weightedHomogeneousComponent]
  split_ifs <;> simp

private theorem w112956 {σ : Type} {w : σ → ℕ} {c : ℕ} (hw : ∀ i, w i ≤ c) {p : MvPolynomial σ ℤ}
    {d : σ →₀ ℕ} (hd : d ∈ p.support) : Finsupp.weight w d ≤ c * p.totalDegree := by
  rw [Finsupp.weight_apply]
  calc (d.sum fun i e => e • w i) ≤ d.sum fun _ e => c * e := by
        simp only [Finsupp.sum]
        exact Finset.sum_le_sum fun i _ => by rw [smul_eq_mul, mul_comm]; exact Nat.mul_le_mul_right _ (hw i)
    _ = c * d.sum fun _ e => e := by simp only [Finsupp.sum, Finset.mul_sum]
    _ ≤ c * p.totalDegree := Nat.mul_le_mul_left _ (le_totalDegree hd)

private theorem w897755 {σ : Type} (w : σ → ℕ) {K : ℕ} {p : MvPolynomial σ ℤ}
    (hK : ∀ d ∈ p.support, Finsupp.weight w d ≤ K) {S : Set (MvPolynomial σ ℤ)}
    (hS : ∀ k ≤ K, weightedHomogeneousComponent w k p ∈ Ideal.span S) : p ∈ Ideal.span S := by
  classical
  have hsub : Function.support (fun k => weightedHomogeneousComponent w k p) ⊆
      ((Finset.range (K + 1) : Finset ℕ) : Set ℕ) := fun k hk => by
    by_contra w099518
    refine hk (weightedHomogeneousComponent_eq_zero' k p fun d hd hdk => w099518 ?_)
    exact Finset.mem_coe.mpr (Finset.mem_range.mpr (Nat.lt_succ_of_le (hdk ▸ hK d hd)))
  have hp := finsum_weightedHomogeneousComponent w p
  rw [finsum_eq_sum_of_support_subset _ hsub] at hp
  rw [← hp]
  exact Ideal.sum_mem _ fun k hk => hS k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

private theorem w940375 {P : w466598 g M} {s : ℕ} (y : P.η)
    {q : Polynomial (MvPolynomial (w935068 g M) ℤ)} (hq : w596923 s q) :
    v992012 (3 * s + 1) (q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.v185394 ℤ)) := by
  rw [Polynomial.eval₂_eq_sum_range]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  have w220495 : ∀ k ∈ Finset.range (q.natDegree + 1),
      v992012 (s + s) (rename Sum.inl (q.coeff k) * (X (Sum.inr y) : MvPolynomial P.v185394 ℤ) ^ k) := by
    intro k hk
    have hk' : k ≤ s := by have := Finset.mem_range.mp hk; have := hq.1; omega
    have hc : v992012 s (rename Sum.inl (q.coeff k) : MvPolynomial P.v185394 ℤ) :=
      (w951798 (w935068 g M) P.v185394 s s (q.coeff k) (q.coeff k)).2.2.2.2.2.2.2.2.2.1 (hq.2 k) Sum.inl
    have hX : v992012 1 (X (Sum.inr y) : MvPolynomial P.v185394 ℤ) :=
      (w951798 P.v185394 P.v185394 1 1 0 0).2.2.1 (Sum.inr y)
    have w123109 : v992012 s ((X (Sum.inr y) : MvPolynomial P.v185394 ℤ) ^ k) :=
      w814784 (by omega) ((w951798 P.v185394 P.v185394 1 1 (X (Sum.inr y)) 0).2.2.2.2.2.2.2.1 hX k)
    exact (w951798 P.v185394 P.v185394 s s _ _).2.2.2.2.2.2.1 hc w123109
  have hsum := ((w951798 P.v185394 ℕ (s + s) 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (Finset.range (q.natDegree + 1))
    (fun k => rename Sum.inl (q.coeff k) * (X (Sum.inr y) : MvPolynomial P.v185394 ℤ) ^ k) w220495).1
  refine w814784 ?_ hsum
  rw [Finset.card_range]
  have := hq.1
  omega

theorem w017833 {G : ℕ → ℕ} (hG : w767388 G) (hT : w247482 G) {P : w466598 g M}
    {s : ℕ} (hP : w340785 P s) :
    ∃ f : Fin (G^[2] s) → MvPolynomial P.v185394 ℤ,
      (∀ j, f j ∈ P.v714870 ∧ v992012 (G^[2] s) (f j) ∧ ∃ e, (f j).IsWeightedHomogeneous P.v668546 e) ∧
      (∀ F ∈ P.v714870, ∃ a : ℕ, (G^[2] s)! ^ a • F ∈ Ideal.span (Set.range f)) ∧
      ∀ y, ∃ q : Polynomial (MvPolynomial (w935068 g M) ℤ), q.Monic ∧ w596923 (G^[2] s) q ∧
        q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y) : MvPolynomial P.v185394 ℤ) ∈ Ideal.span (Set.range f) := by
  classical
  have hx : (s + 2) ^ (s + 2) ≤ G s := hG.2 s
  have w344415 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hsx : 3 * s + 2 ≤ G s := by nlinarith
  have w895189 : G s ≤ G^[2] s := by
    have h1 : G s + 2 ≤ (G s + 2) ^ (G s + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 (G s)
    show G s ≤ G (G s)
    omega
  obtain ⟨τ, _, yb, hyb, w887369⟩ := hP.sized
  let w : P.v185394 → w660187 g := fun l => w415910 g (P.w763552 l)
  have hcard : Fintype.card P.η ≤ s := by
    have h2 := w887369.2.1
    rw [Fintype.card_sum, Fintype.card_sum] at h2
    omega
  have w431085 : (w198150.mk (w660187 g) τ yb hyb).w889322 s w := by
    refine ⟨w887369.1, le_trans ?_ w887369.2.1, fun l => w887369.2.2 (Sum.inl l)⟩
    rw [Fintype.card_sum (α := P.v185394)]
    exact Nat.le_add_right _ _
  let w595889 : w951984 g →+* w660187 g := w415910 g
  have key : ∀ F : MvPolynomial P.v185394 ℤ, aeval w F = w595889 (aeval P.w763552 F) := fun F => by
    rw [aeval_def, aeval_def, eval₂_comp_left w595889]
    congr 1
    exact RingHom.ext_int _ _
  have hmem : ∀ F, F ∈ v064536 (K := (w198150.mk (w660187 g) τ yb hyb).K) w ↔ F ∈ P.v714870 := fun F => by
    rw [RingHom.mem_ker, w466598.v714870, RingHom.mem_ker]
    change aeval w F = 0 ↔ _
    rw [key]
    exact map_eq_zero_iff w595889 (w415910 g).injective
  obtain ⟨f₀, hf₀, w577065⟩ := hT.2.2.1 (w198150.mk (w660187 g) τ yb hyb) s P.v185394 w w431085
  choose q hqm hqb w669221 using hP.integral
  let base : Fin (G s) ⊕ P.η → MvPolynomial P.v185394 ℤ :=
    Sum.elim f₀ fun y => (q y).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y))
  have w932446 : ∀ b, base b ∈ P.v714870 := by
    rintro (j | y)
    · exact (hmem _).1 (hf₀ j).1
    · exact w669221 y
  have hbase : ∀ b, v992012 (G s) (base b) := by
    rintro (j | y)
    · exact (hf₀ j).2
    · exact w814784 (by omega) (w940375 y (hqb y))
  have hw : ∀ i, P.v668546 i ≤ s + 1 := by
    rintro (a | y)
    · show 1 ≤ s + 1
      omega
    · exact (hP.weight y).trans (Nat.le_succ s)
  let ι := (Fin (G s) ⊕ P.η) × Fin ((s + 1) * G s + 1)
  let comp : ι → MvPolynomial P.v185394 ℤ := fun i => weightedHomogeneousComponent P.v668546 (i.2 : ℕ) (base i.1)
  have w179842 : Fintype.card ι ≤ G^[2] s := by
    have hc : Fintype.card ι = (G s + Fintype.card P.η) * ((s + 1) * G s + 1) := by
      simp [ι, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    rw [hc]
    set x := G s
    have h1 : x + Fintype.card P.η ≤ (x + 2) ^ 2 := by nlinarith
    have h2 : (s + 1) * x + 1 ≤ (x + 2) ^ 2 := by nlinarith
    have h3 : (x + 2) ^ 2 * (x + 2) ^ 2 ≤ (x + 2) ^ (x + 2) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    have h4 := hG.2 x
    show _ ≤ G x
    exact (Nat.mul_le_mul h1 h2).trans (h3.trans h4)
  let e := Fintype.equivFin ι
  let f : Fin (G^[2] s) → MvPolynomial P.v185394 ℤ := fun j =>
    if h : (j : ℕ) < Fintype.card ι then comp (e.symm ⟨j, h⟩) else 0
  have hf_comp : ∀ i, comp i ∈ Set.range f := fun i => by
    refine ⟨⟨e i, (e i).2.trans_le w179842⟩, ?_⟩
    show (if h : ((e i : ℕ)) < Fintype.card ι then comp (e.symm ⟨e i, h⟩) else 0) = comp i
    rw [dite_eq_left (e i).2]
    simp
  have w305693 : ∀ b, base b ∈ Ideal.span (Set.range f) := fun b =>
    w897755 P.v668546 (K := (s + 1) * G s)
      (fun d hd => (w112956 hw hd).trans (Nat.mul_le_mul_left _ (hbase b).1))
      fun k hk => Ideal.subset_span (hf_comp (b, ⟨k, Nat.lt_succ_of_le hk⟩))
  refine ⟨f, fun j => ?_, fun F hF => ?_, fun y => ?_⟩
  · by_cases h : (j : ℕ) < Fintype.card ι
    · have w316654 : f j = comp (e.symm ⟨j, h⟩) := dite_eq_left h
      rw [w316654]
      exact ⟨P.w216790 (w932446 _) _,
        w970770 _ _ (w814784 w895189 (hbase _)),
        ⟨_, weightedHomogeneousComponent_isWeightedHomogeneous _ _⟩⟩
    · have w316654 : f j = 0 := dite_eq_right h
      rw [w316654]
      exact ⟨zero_mem _, (w951798 P.v185394 P.v185394 (G^[2] s) 0 0 0).2.1,
        ⟨0, isWeightedHomogeneous_zero _ _ _⟩⟩
  · obtain ⟨a, ha⟩ := w577065 F ((hmem F).2 hF)
    obtain ⟨c, hc⟩ : (G s)! ∣ (G^[2] s)! := Nat.factorial_dvd_factorial w895189
    have hle : Ideal.span (Set.range f₀) ≤ Ideal.span (Set.range f) :=
      Ideal.span_le.2 (Set.range_subset_iff.2 fun j => w305693 (Sum.inl j))
    refine ⟨a, ?_⟩
    rw [hc, mul_pow, mul_comm ((G s)! ^ a), mul_smul]
    exact nsmul_mem (hle ha) _
  · exact ⟨q y, hqm y, ⟨(hqb y).1.trans (by omega), fun k => w814784 (by omega) ((hqb y).2 k)⟩,
      w305693 (Sum.inr y)⟩

end w439130.w611278.w808686
