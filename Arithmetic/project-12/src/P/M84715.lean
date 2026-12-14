module
public import P.M34407

@[expose] public section

noncomputable section
namespace w439130.V.w618655
namespace v074912
open MvPolynomial

variable {G : ℕ → ℕ}

private lemma w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma w968506 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, w586498 h hb, he⟩

private lemma w701293 {τ K : Type} [CommRing K] (y : τ → K) {k : ℕ} (m : ℤ) (hk : 1 ≤ k)
    (hm : m.natAbs + 1 ≤ 2 ^ k) : w854558 k y (m : K) := by
  classical
  refine ⟨X none - C m, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (fun p : MvPolynomial (Option τ) ℤ => p.coeff (Finsupp.single none 1)) h
    simp only [coeff_sub, coeff_X, coeff_C] at this
    simp [(Finsupp.single_ne_zero.mpr one_ne_zero).symm] at this
  · exact (totalDegree_sub _ _).trans (max_le (by rw [totalDegree_X]; exact hk) (by rw [totalDegree_C]; omega))
  · have hs0 : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have hs : (X none - C m : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
      intro a ha
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_C] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      simp only [not_or] at hc
      exact ha (by simp [Ne.symm hc.1, Ne.symm hc.2])
    refine (Finset.sum_le_sum_of_subset hs).trans ?_
    rw [Finset.sum_pair hs0]
    simp only [coeff_sub, coeff_X, coeff_C]
    simpa [hs0, hs0.symm, add_comm] using hm

private lemma w188650 (hG : w767388 G) (b : ℕ) : b + 2 ≤ G b :=
  (Nat.le_self_pow (by omega) _).trans (hG.2 b)

private lemma v312080 (hG : w767388 G) {k k' : ℕ} (h : k ≤ k') (g : ℕ) : G^[k] g ≤ G^[k'] g :=
  hG.1.monotone_iterate_of_le_map ((Nat.le_add_right g 2).trans (w188650 hG g)) h

private lemma w208898 {E : w198150} (hG : w767388 G) {g k k' : ℕ} {x : E.K} (h : k ≤ k')
    (hx : w854558 (G^[k] g) E.y x) : w854558 (G^[k'] g) E.y x :=
  w968506 (v312080 hG h g) hx

private lemma w308609 (hA : w353828 G) {E : w198150} {g k : ℕ} {a b : E.K} (ha : w854558 (G^[k] g) E.y a)
    (hb : w854558 (G^[k] g) E.y b) : w854558 (G^[k + 1] g) E.y (a + b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).1

private lemma w488814 (hA : w353828 G) {E : w198150} {g k : ℕ} {a b : E.K} (ha : w854558 (G^[k] g) E.y a)
    (hb : w854558 (G^[k] g) E.y b) : w854558 (G^[k + 1] g) E.y (a * b) := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a b ha hb).2.1

private lemma w791442 (hA : w353828 G) {E : w198150} {g k : ℕ} {a : E.K} (ha : w854558 (G^[k] g) E.y a) :
    w854558 (G^[k + 1] g) E.y a⁻¹ := by
  rw [Function.iterate_succ_apply']
  exact (hA E _ a a ha ha).2.2.2.1

private lemma w044425 (hG : w767388 G) (E : w198150) {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    w854558 (G^[1] g) E.y (m : E.K) := by
  have h := w188650 hG g
  refine w701293 E.y m (by simp; omega) ?_
  have : 2 ^ (g + 2) ≤ 2 ^ G g := Nat.pow_le_pow_right (by norm_num) h
  simp only [Function.iterate_one]
  rw [pow_add] at this
  have := Nat.one_le_two_pow (n := g)
  omega

private lemma w457663 (hA : w353828 G) (hG : w767388 G) {E : w198150} {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, w854558 g E.y (w l)) (S : Multiset ι) :
    w854558 (G^[Multiset.card S + 1] g) E.y (S.map w).prod := by
  induction S using Multiset.induction_on with
  | empty => simpa using w044425 hG E (g := g) 1 Nat.one_le_two_pow
  | cons a S ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
    exact w488814 hA (w208898 hG (k := 0) (by omega) (hw a)) ih

private lemma w008680 (hA : w353828 G) (hG : w767388 G) {E : w198150} {g T : ℕ} (hT : 1 ≤ T) {α : Type}
    (s : Finset α) (f : α → E.K) (hf : ∀ a ∈ s, w854558 (G^[T] g) E.y (f a)) :
    w854558 (G^[T + s.card] g) E.y (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w208898 hG hT (w044425 hG E (g := g) 0 (by simp))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, ← add_assoc]
    exact w308609 hA (w208898 hG (by omega) (hf a (by simp)))
      (ih fun b hb => hf b (by simp [hb]))

private lemma w893820 (hA : w353828 G) (hG : w767388 G) {E : w198150} {g : ℕ} {ι : Type} (w : ι → E.K)
    (hw : ∀ l, w854558 g E.y (w l)) (P : MvPolynomial ι ℤ) (hP : v992012 g P) :
    w854558 (G^[g + 2 + 2 ^ g] g) E.y (aeval w P) := by
  classical
  have hcard : P.support.card ≤ 2 ^ g := by
    have := Finset.card_nsmul_le_sum P.support (fun a => (P.coeff a).natAbs) 1
      (fun a ha => Int.natAbs_pos.mpr (mem_support_iff.mp ha))
    simp only [smul_eq_mul, mul_one] at this
    exact this.trans hP.2
  rw [aeval_def, eval₂_eq]
  refine w208898 hG (by omega) (w008680 hA hG (T := g + 2) (by omega) _ _ fun d hd => ?_)
  have w728137 : ∏ i ∈ d.support, w i ^ d i = (d.toMultiset.map w).prod := by
    rw [Finset.prod_multiset_map_count, Finsupp.toFinset_toMultiset]
    simp [Finsupp.count_toMultiset]
  have w795580 : Multiset.card d.toMultiset ≤ g := by
    rw [Finsupp.card_toMultiset]
    exact (le_totalDegree hd).trans hP.1
  have hc : (P.coeff d).natAbs ≤ 2 ^ g :=
    (Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hP.2
  rw [w728137, eq_intCast]
  exact w488814 hA (k := g + 1) (w208898 hG (by omega) (w044425 hG E _ hc))
    (w208898 hG (by omega) (w457663 hA hG w hw _))

private lemma w936542 (hA : w353828 G) (hG : w767388 G) {E : w198150} {g : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι E.K) (hcard : Fintype.card ι ≤ g) (hM : ∀ i j, w854558 g E.y (M i j)) :
    w854558 (G^[g + 2 + g.factorial] g) E.y M.det := by
  rw [Matrix.det_apply']
  refine w208898 hG ?_ (w008680 hA hG (T := g + 2) (by omega) _ _ fun σ _ => ?_)
  · rw [Finset.card_univ, Fintype.card_perm]
    exact Nat.add_le_add_left (Nat.factorial_le hcard) _
  · have hs : ((Equiv.Perm.sign σ : ℤ)).natAbs ≤ 2 ^ g := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Nat.one_le_two_pow]
    rw [Finset.prod_eq_multiset_prod]
    refine w488814 hA (k := g + 1) (w208898 hG (by omega) (w044425 hG E _ hs))
      (w208898 hG ?_ (w457663 hA hG (fun i => M (σ i) i) (fun i => hM _ _) _))
    show Finset.univ.card + 1 ≤ g + 1
    rw [Finset.card_univ]
    omega

private lemma v708517 (hG : w767388 G) (g : ℕ) : g + 4 + 2 ^ g ≤ G^[99] g ∧ g + 2 + g.factorial ≤ G^[99] g := by
  have h2 : G (G g) ≤ G^[99] g := v312080 hG (k := 2) (by norm_num) g
  have h1 := w188650 hG (G g)
  have h0 := hG.2 g
  have hq : (g + 2) ^ (g + 2) = (g + 2) ^ g * (g + 2) ^ 2 := pow_add _ _ _
  have hp : 2 ^ g ≤ (g + 2) ^ g := Nat.pow_le_pow_left (by omega) _
  have hf : g.factorial ≤ (g + 2) ^ g := (Nat.factorial_le_pow g).trans (Nat.pow_le_pow_left (by omega) _)
  have hg := Nat.lt_two_pow_self (n := g)
  have hB : 1 ≤ (g + 2) ^ g := Nat.one_le_pow _ _ (by omega)
  have w578897 : (g + 2) ^ 2 ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.le_mul_of_pos_left _ hB
  have w053627 : (g + 2) ^ g * 4 ≤ (g + 2) ^ g * (g + 2) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
  generalize (g + 2) ^ g * (g + 2) ^ 2 = U at *
  generalize (g + 2) ^ g = B at *
  generalize 2 ^ g = T at *
  constructor <;> nlinarith

theorem w856862 : w935471 := by
  intro G G' w513829 hA
  have hG : w767388 G := w513829.1
  have hfin : ∀ {E : w198150} {g k : ℕ} {x : E.K}, k ≤ G^[99] g → w854558 (G^[k] g) E.y x →
      w854558 (G' g) E.y x :=
    fun hk hx => w968506 ((v312080 hG hk _).trans (w513829.2 _)) hx
  intro E g ι
  constructor
  · rintro w x hw ⟨a, b, ha, hb, w055743, hab⟩
    have hx : x = aeval w a * (aeval w b)⁻¹ := by
      rw [← hab, mul_comm, ← mul_assoc, inv_mul_cancel₀ w055743, one_mul]
    rw [hx]
    refine hfin (k := g + 2 + 2 ^ g + 2) (by have := (v708517 hG g).1; omega) ?_
    exact w488814 hA (w208898 hG (by omega) (w893820 hA hG w hw a ha))
      (w791442 hA (w893820 hA hG w hw b hb))
  · intro _ _ M hcard hM
    exact hfin (v708517 hG g).2 (w936542 hA hG M hcard hM)

end v074912
end w439130.V.w618655
