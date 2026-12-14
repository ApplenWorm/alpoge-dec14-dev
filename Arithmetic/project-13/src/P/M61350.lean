import P.M25788
import P.M87822
import P.M25069
import P.M32813
import P.M55976
import P.M28179
import P.M44801
import P.M15677
import P.M34942
import P.M10684
import P.M75903
import P.M10519
import P.M25012
import P.M62936
import P.M19514
import P.M80580
import P.M96972
import P.M25230

section

noncomputable section
namespace w439130.V.v817492
open MvPolynomial w357961.w560388.w846893

section Weighted
variable {σ R M : Type} [CommRing R] [AddCommMonoid M] [LinearOrder M] (ω : σ → M)

private def w098372 (w : M) (P : MvPolynomial σ R) : Prop :=
  ∀ e ∈ P.support, Finsupp.weight ω e < w

private def w969463 (γ : R) (e : σ →₀ ℕ) (P : MvPolynomial σ R) : Prop :=
  w098372 ω (Finsupp.weight ω e) (P - monomial e γ)

private lemma w242829 {ι : Type} {w : M} (s : Finset ι) (f : ι → MvPolynomial σ R)
    (h : ∀ i ∈ s, w098372 ω w (f i)) : w098372 ω w (∑ i ∈ s, f i) := by
  classical
  intro e he
  obtain ⟨i, hi, he⟩ := Finset.mem_biUnion.1 (support_sum he)
  exact h i hi e he

private lemma w970042 {γ : R} {e d : σ →₀ ℕ} (hd : d ∈ (monomial e γ).support) :
    Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  rw [Finset.mem_singleton.1 (support_monomial_subset hd)]

private lemma w064275 {c : R} {s : σ} {e : σ →₀ ℕ}
    (he : e ∈ (C c * X s).support) : e = Finsupp.single s 1 := by
  classical
  rw [C_mul_X_eq_monomial] at he
  exact Finset.mem_singleton.1 (support_monomial_subset he)

private lemma w969463.w112956 {γ : R} {e d : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : w969463 ω γ e P) (hd : d ∈ P.support) : Finsupp.weight ω d ≤ Finsupp.weight ω e := by
  classical
  have hsum : P = (P - monomial e γ) + monomial e γ := by ring
  rw [hsum] at hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact (hP d h).le
  · exact w970042 ω h

private lemma w466818 [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R} (hP : w098372 ω w P)
    (hQ : ∀ e ∈ Q.support, Finsupp.weight ω e ≤ w') : w098372 ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_lt_of_le (hP a ha) (hQ b hb)

private lemma w908260 [IsOrderedCancelAddMonoid M]
    {w w' : M} {P Q : MvPolynomial σ R}
    (hP : ∀ e ∈ P.support, Finsupp.weight ω e ≤ w) (hQ : w098372 ω w' Q) :
    w098372 ω (w + w') (P * Q) := by
  classical
  intro e he
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (support_mul P Q he)
  rw [map_add]
  exact add_lt_add_of_le_of_lt (hP a ha) (hQ b hb)

private lemma w969463.mul [IsOrderedCancelAddMonoid M]
    {γ δ : R} {e f : σ →₀ ℕ} {P Q : MvPolynomial σ R}
    (hP : w969463 ω γ e P) (hQ : w969463 ω δ f Q) : w969463 ω (γ * δ) (e + f) (P * Q) := by
  classical
  have key : P * Q - monomial (e + f) (γ * δ) =
      (P - monomial e γ) * Q + monomial e γ * (Q - monomial f δ) := by
    rw [← monomial_mul_monomial]; ring
  unfold w969463
  rw [key, map_add]
  intro d hd
  rcases Finset.mem_union.1 (support_add hd) with h | h
  · exact w466818 ω hP (fun _ h' => hQ.w112956 ω h') d h
  · exact w908260 ω (fun _ h' => w970042 ω h') hQ d h

private lemma w280123 : w969463 ω (1 : R) 0 (1 : MvPolynomial σ R) := by
  intro e he
  simp at he

private lemma w968601 [IsOrderedCancelAddMonoid M]
    {ι : Type} (s : Finset ι) (γ : ι → R) (e : ι → σ →₀ ℕ)
    (P : ι → MvPolynomial σ R) (h : ∀ i ∈ s, w969463 ω (γ i) (e i) (P i)) :
    w969463 ω (∏ i ∈ s, γ i) (∑ i ∈ s, e i) (∏ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using w280123 ω
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).mul ω
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

private lemma w969463.pow [IsOrderedCancelAddMonoid M]
    {γ : R} {e : σ →₀ ℕ} {P : MvPolynomial σ R} (hP : w969463 ω γ e P)
    (k : ℕ) : w969463 ω (γ ^ k) (k • e) (P ^ k) := by
  induction k with
  | zero => simpa using w280123 ω
  | succ k ih => rw [pow_succ, pow_succ, succ_nsmul]; exact ih.mul ω hP

private lemma w437043 [IsOrderedCancelAddMonoid M]
    (φ : MvPolynomial σ R →ₐ[R] MvPolynomial σ R) (c : σ → R)
    (h : ∀ v, w969463 ω (c v) (Finsupp.single v 1) (φ (X v))) (d : σ →₀ ℕ) :
    w969463 ω (d.prod fun v k => c v ^ k) d (φ (monomial d 1)) := by
  classical
  have hφ : φ (monomial d 1) = ∏ v ∈ d.support, φ (X v) ^ d v := by
    rw [monomial_eq, map_mul, Finsupp.prod, map_prod]
    simp
  have hd : ∑ v ∈ d.support, d v • Finsupp.single v 1 = d := by
    simp_rw [Finsupp.smul_single_one]
    exact Finsupp.sum_single d
  have := w968601 ω d.support (fun v => c v ^ d v) (fun v => d v • Finsupp.single v 1)
    (fun v => φ (X v) ^ d v) fun v _ => (h v).pow ω (d v)
  rw [hd] at this
  rw [hφ]
  exact this

private lemma w969463.v525716 [DecidableEq σ] {γ : R} {d e : σ →₀ ℕ} {P : MvPolynomial σ R}
    (hP : w969463 ω γ d P) (hde : Finsupp.weight ω d ≤ Finsupp.weight ω e) :
    P.coeff e = if d = e then γ else 0 := by
  have h0 : (P - monomial d γ).coeff e = 0 := by
    by_contra w713276
    exact absurd (hP e (mem_support_iff.2 w713276)) (not_lt.2 hde)
  rw [coeff_sub, sub_eq_zero, coeff_monomial] at h0
  exact h0

end Weighted

private def w629505 (p n m : ℕ) (v : v973332 fun _ : Fin n => m + 1) : Lex (Fin n → ℕ) :=
  toLex fun l => if v.1.1 = l then p ^ v.1.2 else 0

private lemma w181460 (p n m : ℕ) (I : v174850 fun _ : Fin n => m + 1) :
    Finsupp.weight (w629505 p n m) I = toLex (w731930 p I) := by
  rw [← toLex_ofLex (Finsupp.weight (w629505 p n m) I)]
  congr 1
  funext l
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum]
  change (∑ x ∈ I.support, I x • (ofLex (w629505 p n m x) : Fin n → ℕ)) l = _
  simp [Finset.sum_apply, w629505]

private lemma w755434 (p m : ℕ) {n : ℕ} {S : Type} [CommRing S]
    (I : v174850 fun _ : Fin n => m + 1) (a : Fin n → Fin n → S) :
    (I.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k) = ∏ i, a i i ^ w731930 p I i := by
  classical
  simp only [w731930, Finsupp.weight_apply, Finsupp.sum, smul_eq_mul, ← Finset.prod_pow_eq_pow_sum]
  rw [Finset.prod_comm, Finsupp.prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Finset.prod_eq_single v.1.1]
  · simp [← pow_mul, mul_comm]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

theorem w485955 : w971137 := by
  intro p _ m n S _ P I a hI ha
  classical
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hw : ∀ w, Finsupp.weight (w629505 p n m) (Finsupp.single w 1) = w629505 p n m w := by
    intro w; simp [Finsupp.weight_apply]
  have hX : ∀ v, w969463 (w629505 p n m) (a v.1.1 v.1.1 ^ p ^ v.1.2) (Finsupp.single v 1)
      (v957874 p m a (X v)) := by
    intro v
    have hsplit : v957874 p m a (X v) - monomial (Finsupp.single v 1) (a v.1.1 v.1.1 ^ p ^ v.1.2) =
        ∑ k ∈ Finset.univ.erase v.1.1, C (a v.1.1 k ^ p ^ v.1.2) * X ⟨(k, v.1.2), v.2⟩ := by
      have hm : ∀ b : S, C b * X v = monomial (Finsupp.single v 1) b := fun b => C_mul_X_eq_monomial
      rw [v957874, aeval_X, ← Finset.add_sum_erase _ _ (Finset.mem_univ v.1.1), ← hm]
      exact add_sub_cancel_left _ _
    unfold w969463
    rw [hsplit, hw]
    refine w242829 _ _ _ fun k hk => ?_
    rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with hlt | hgt
    · rw [ha _ _ hlt, zero_pow (pow_ne_zero _ hp.ne'), C_0, zero_mul]
      intro e he
      simp at he
    · intro e he
      rw [w064275 he]
      refine lt_of_eq_of_lt (hw _) ?_
      exact ⟨v.1.1, fun i hi => by simp [w629505, hi.ne', (hi.trans hgt).ne'],
        by simp [w629505, hgt.ne', hp]⟩
  have hle : ∀ d ∈ P.support,
      Finsupp.weight (w629505 p n m) d ≤ Finsupp.weight (w629505 p n m) I := by
    intro d hd
    rw [w181460, w181460]
    exact hI d hd
  have hC : ∀ b, v957874 p m a (C b) = C b := fun b => by simp [v957874]
  have w220495 : ∀ d ∈ P.support, (v957874 p m a (monomial d (P.coeff d))).coeff I =
      if d = I then P.coeff d * d.prod fun v k => (a v.1.1 v.1.1 ^ p ^ v.1.2) ^ k else 0 := by
    intro d hd
    rw [← mul_one (P.coeff d), ← C_mul_monomial, map_mul, hC, coeff_C_mul,
      (w437043 _ (v957874 p m a) _ hX d).v525716 _ (hle d hd), mul_one, mul_ite, mul_zero]
  conv_lhs => rw [as_sum P]
  rw [map_sum, coeff_sum, Finset.sum_congr rfl w220495, Finset.sum_ite_eq', w755434]
  split_ifs with h
  · ring
  · simp only [mem_support_iff, not_not] at h
    rw [h, mul_zero]

end w439130.V.v817492

end

end

section

namespace w439130.V.v817492

theorem w620917 : w575420 := w862930

theorem w566254 : w487246 := w008084

theorem w275513 : w234970 :=
  w896524
    (fun p _ => w439130.w966260.v052606.w622491 p (w439130.w966260.v052606.w242523 p)
      (w439130.w966260.v052606.w320995 p) (w439130.w966260.v052606.w622753 p))
    w566254

theorem w355443 : w266209 := w749589

theorem w091024 : w636801 :=
  w148350
    (fun p _ K _ _ => ⟨w439130.w966260.v052606.w193775 p K,
      w439130.w966260.w738162.w489867 p K w439130.w966260.w738162.w808530,
      w439130.w966260.w738162.w726493 p K (w439130.w966260.w738162.w370617 p) w439130.w966260.w738162.w808530,
      w439130.w966260.w738162.w338110 p K (w439130.w966260.w738162.w370617 p) w439130.w966260.w738162.w808530⟩)
    w275513 w355443

theorem w242631 : w684324 := w385495

theorem w484707 : w573378 := w534103

theorem w994086 : w126181 := w940599 w484707

theorem w892624 : w694892 := w646722 w994086

theorem w096544 : v922250 := w426085 w484707 w242631

theorem w067679 : w255163 := w522493 w484707 w242631 w994086

theorem w907641 : w971137 := w485955

theorem w040606 : w746244 := w960629 w484707 w242631

theorem w035001 : w579700 :=
  w040565 w096544 w067679 w907641 w040606

end w439130.V.v817492

end
