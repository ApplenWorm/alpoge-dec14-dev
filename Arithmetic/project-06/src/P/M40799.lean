module
public import P.M09459
public import P.M89556

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w534390
open Polynomial w439130.V w439130.V.w618655 w439130.V.v817492 w439130.v262029.w988133.v645707.w764083
open w439130.w290523.w451509.v686540 (w661807 w480501)

section Linear
variable {γ σ S : Type} [Fintype γ] [Field S] {s r : ℕ}
  (𝒮 : w156643 γ s (σ ⊕ Fin r)) (c : γ → S) (t : Fin s → S) (ϑ : S)

def w137992 (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : S :=
  ∑ k, z k * w930919 c t ϑ (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))

theorem w854328 (z : γ ⊕ Fin s → S) (f : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    𝒮.v739766 c t ϑ z f = w137992 c t ϑ z f -
      w930919 c t ϑ (derivative f) * w137992 c t ϑ z 𝒮.W / w930919 c t ϑ (derivative 𝒮.W) := rfl

theorem w068362 (z z' : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w137992 c t ϑ (z + z') h = w137992 c t ϑ z h + w137992 c t ϑ z' h := by
  simp only [w137992, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem w602715 (a : S) (z : γ ⊕ Fin s → S) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w137992 c t ϑ (a • z) h = a * w137992 c t ϑ z h := by
  simp only [w137992, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

theorem w562409 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : w137992 c t ϑ 0 h = 0 := by
  simp [w137992]

theorem w108041 (z z' : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.w481404 c t ϑ (z + z') l = 𝒮.w481404 c t ϑ z l + 𝒮.w481404 c t ϑ z' l := by
  simp only [w156643.w481404, w854328, w068362]
  ring

theorem w467526 (a : S) (z : γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.w481404 c t ϑ (a • z) l = a * 𝒮.w481404 c t ϑ z l := by
  simp only [w156643.w481404, w854328, w602715]
  ring

theorem w418204 (l : σ ⊕ Fin r) : 𝒮.w481404 c t ϑ 0 l = 0 := by
  simp [w156643.w481404, w854328, w562409]

theorem w240158 {β : Type} (u : Finset β) (a : β → S) (z : β → γ ⊕ Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.w481404 c t ϑ (∑ b ∈ u, a b • z b) l = ∑ b ∈ u, a b * 𝒮.w481404 c t ϑ (z b) l := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using w418204 𝒮 c t ϑ l
  | insert b u hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, w108041, w467526, ih]

theorem w875236 (z : γ → S) (y : Fin s → S) (l : σ ⊕ Fin r) :
    𝒮.w481404 c t ϑ (Sum.elim z y) l = 𝒮.w481404 c t ϑ (Sum.elim z 0) l +
      ∑ j, y j * 𝒮.w481404 c t ϑ (Sum.elim 0 (Pi.single j 1)) l := by
  have h : Sum.elim z y = Sum.elim z 0 + ∑ j ∈ Finset.univ, y j • Sum.elim (0 : γ → S) (Pi.single j 1) := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply, Pi.single_apply]
  rw [h, w108041, w240158]

theorem w686845 {β : Type} [Fintype β] (y' : β → S) (z : β → γ → S) (l : σ ⊕ Fin r) :
    𝒮.w481404 c t ϑ (Sum.elim (∑ b, y' b • z b) 0) l = ∑ b, y' b * 𝒮.w481404 c t ϑ (Sum.elim (z b) 0) l := by
  have h : Sum.elim (∑ b, y' b • z b) (0 : Fin s → S) = ∑ b ∈ Finset.univ, y' b • Sum.elim (z b) 0 := by
    funext k
    cases k with
    | inl k => simp [Finset.sum_apply]
    | inr k => simp [Finset.sum_apply]
  rw [h, w240158]

end Linear

section w597018
variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r)) (emb : γ → π)

def lift (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  h.map (MvPolynomial.rename (Sum.map emb id)).toRingHom

def w567824 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  ∑ k, C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))

def w852560 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  w567824 emb Z h * lift emb (derivative 𝒮.W) - lift emb (derivative h) * w567824 emb Z 𝒮.W

def w055177 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r) : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ) :=
  w852560 𝒮 emb Z (𝒮.A l) * lift emb 𝒮.B - w852560 𝒮 emb Z 𝒮.B * lift emb (𝒮.A l)

variable {K : Type} [Field K] (p : π → K) (t : Fin s → K) (θ : K)

omit [Fintype γ] in
theorem w812813 (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w930919 p t θ (lift emb h) = w930919 (p ∘ emb) t θ h := by
  unfold w930919 lift
  rw [eval₂_map]
  congr 1
  refine MvPolynomial.ringHom_ext (fun n => ?_) (fun i => ?_)
  · simp [w021680]
  · cases i <;> simp [w021680]

theorem w273308 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w930919 p t θ (w567824 emb Z h) = w137992 (p ∘ emb) t θ (fun k => w021680 p t (Z k)) h := by
  unfold w567824 w137992
  rw [show w930919 p t θ = fun a => a.eval₂ (w021680 p t) θ from rfl]
  simp only [eval₂_finsetSum, eval₂_mul, eval₂_C]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← w812813 emb p t θ]
  rfl

theorem w699421 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ))
    (hW : w930919 (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) :
    w930919 p t θ (w852560 𝒮 emb Z h) =
      𝒮.v739766 (p ∘ emb) t θ (fun k => w021680 p t (Z k)) h * w930919 (p ∘ emb) t θ (derivative 𝒮.W) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), w930919 p t θ (a * b) = w930919 p t θ a * w930919 p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), w930919 p t θ (a - b) = w930919 p t θ a - w930919 p t θ b :=
    fun a b => eval₂_sub _
  rw [w852560, e', e, e, w273308, w273308, w812813, w812813, w854328]
  field_simp

theorem w972586 (Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ) (l : σ ⊕ Fin r)
    (hW : w930919 (p ∘ emb) t θ (derivative 𝒮.W) ≠ 0) (hA : w930919 (p ∘ emb) t θ (𝒮.A l) ≠ 0)
    (hB : w930919 (p ∘ emb) t θ 𝒮.B ≠ 0) :
    w930919 p t θ (w055177 𝒮 emb Z l) = 𝒮.w481404 (p ∘ emb) t θ (fun k => w021680 p t (Z k)) l *
      (w930919 (p ∘ emb) t θ (derivative 𝒮.W) * w930919 (p ∘ emb) t θ (𝒮.A l) * w930919 (p ∘ emb) t θ 𝒮.B) := by
  have e : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), w930919 p t θ (a * b) = w930919 p t θ a * w930919 p t θ b :=
    fun a b => eval₂_mul _ _
  have e' : ∀ a b : Polynomial (MvPolynomial (π ⊕ Fin s) ℤ), w930919 p t θ (a - b) = w930919 p t θ a - w930919 p t θ b :=
    fun a b => eval₂_sub _
  rw [w055177, e', e, e, w699421 𝒮 emb p t θ Z _ hW, w699421 𝒮 emb p t θ Z _ hW,
    w812813, w812813, w156643.w481404]
  field_simp

end w597018

section w991617

theorem w900793 {α β : Type} {f : α → β} (hf : Function.Injective f) {b : ℕ}
    {P : MvPolynomial α ℤ} (hP : v992012 b P) : v992012 b (MvPolynomial.rename f P) := by
  classical
  refine ⟨(MvPolynomial.totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [MvPolynomial.support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simp_rw [MvPolynomial.coeff_rename_mapDomain f hf]
  exact hP.2

private theorem w396325 {α ι : Type} (u : Finset ι) (f : ι → MvPolynomial α ℤ) :
    w661807 (∑ i ∈ u, f i) ≤ ∑ i ∈ u, w661807 (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [w661807]
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (w480501 _ _).trans (Nat.add_le_add_left ih _)

private theorem w979642 {α : Type} (m : α →₀ ℕ) (x : ℤ) :
    w661807 (MvPolynomial.monomial m x) ≤ x.natAbs := by
  classical
  unfold w661807
  rw [MvPolynomial.support_monomial]
  split_ifs with hx
  · simp
  · simp

private theorem w414804 {α : Type} (m : α →₀ ℕ) (k : α) : m k ≤ m.sum fun _ e => e := by
  by_cases hk : k ∈ m.support
  · exact Finset.single_le_sum (f := fun i => m i) (fun i _ => Nat.zero_le _) hk
  · rw [Finsupp.notMem_support_iff.mp hk]
    exact Nat.zero_le _

theorem w954167 {α : Type} {b : ℕ} {P : MvPolynomial α ℤ} (hP : v992012 b P) (k : α) :
    v992012 (2 * b) (MvPolynomial.pderiv k P) := by
  classical
  have hsplit : MvPolynomial.pderiv k P = ∑ m ∈ P.support,
      MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)) := by
    conv_lhs => rw [← P.support_sum_monomial_coeff]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.pderiv_monomial]
  rw [hsplit]
  refine ⟨?_, ?_⟩
  · refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun m hm => ?_)
    refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
    have h1 : (m - Finsupp.single k 1).degree ≤ m.degree := Finsupp.degree_mono tsub_le_self
    have h2 := MvPolynomial.le_totalDegree hm
    have h3 : (m.sum fun _ e => e) = m.degree := rfl
    have h4 : ((m - Finsupp.single k 1).sum fun _ => id) = (m - Finsupp.single k 1).degree := rfl
    have := hP.1
    omega
  · show w661807 _ ≤ _
    have hP2 : w661807 P ≤ 2 ^ b := hP.2
    have hb : b ≤ 2 ^ b := (Nat.lt_two_pow_self).le
    calc w661807 (∑ m ∈ P.support, MvPolynomial.monomial (m - Finsupp.single k 1) (P.coeff m * (m k : ℤ)))
        ≤ ∑ m ∈ P.support, (P.coeff m).natAbs * b := by
          refine (w396325 _ _).trans (Finset.sum_le_sum fun m hm => ?_)
          refine (w979642 _ _).trans ?_
          rw [Int.natAbs_mul, Int.natAbs_natCast]
          refine Nat.mul_le_mul_left _ ?_
          exact (w414804 m k).trans ((MvPolynomial.le_totalDegree hm).trans hP.1)
      _ = w661807 P * b := by rw [w661807, Finset.sum_mul]
      _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul hP2 hb
      _ = 2 ^ (2 * b) := by rw [← pow_add, two_mul]

theorem w681413 {α : Type} (h : Polynomial (MvPolynomial α ℤ)) (k : α) (j : ℕ) :
    (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)).coeff j =
      MvPolynomial.pderiv k (h.coeff j) := by
  classical
  rw [Polynomial.sum_def, finsetSum_coeff]
  simp only [coeff_monomial, Finset.sum_ite_eq', Polynomial.mem_support_iff]
  split_ifs with hj <;> simp_all

theorem w938918 {α : Type} {d b : ℕ} {h : Polynomial (MvPolynomial α ℤ)} (hh : v686540 d b h) (k : α) :
    v686540 d (2 * b) (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b)) := by
  refine ⟨?_, fun j => by rw [w681413]; exact w954167 (hh.2 j) k⟩
  refine (natDegree_le_iff_coeff_eq_zero).2 fun j hj => ?_
  rw [w681413, coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hh.1 hj), map_zero]

variable {γ σ π : Type} [Fintype γ] {s r : ℕ} (𝒮 : w156643 γ s (σ ⊕ Fin r)) {emb : γ → π}

omit [Fintype γ] in
theorem w779593 (w246726 : Function.Injective emb) {d b : ℕ} {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)}
    (hh : v686540 d b h) : v686540 d b (lift (s := s) emb h) :=
  ⟨(natDegree_map_le).trans hh.1, fun j => by
    rw [lift, coeff_map]
    exact w900793 (w246726.sumMap Function.injective_id) (hh.2 j)⟩

theorem w261554 (w246726 : Function.Injective emb) {g d : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (w512847 : ∀ k, v992012 g (Z k)) {h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (hh : v686540 d g h) :
    v686540 d (3 * g + 1 + (Fintype.card γ + s)) (w567824 emb Z h) := by
  have w220495 : ∀ k ∈ (Finset.univ : Finset (γ ⊕ Fin s)), v686540 d (3 * g + 1)
      (C (Z k) * lift emb (h.sum fun n b => Polynomial.monomial n (MvPolynomial.pderiv k b))) := by
    intro k _
    exact w587752 (w779533 (w467643 (w512847 k)) (w779593 w246726 (w938918 hh k))) (by omega) (by omega)
  have := w067796 _ _ w220495
  rwa [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at this

theorem w205133 (w246726 : Function.Injective emb) {g : ℕ} {Z : γ ⊕ Fin s → MvPolynomial (π ⊕ Fin s) ℤ}
    (w512847 : ∀ k, v992012 g (Z k)) (hW : v686540 g g 𝒮.W) (hB : v686540 g g 𝒮.B) (l : σ ⊕ Fin r)
    (hA : v686540 g g (𝒮.A l)) : v686540 (3 * g) (9 * g + 5 + (Fintype.card γ + s)) (w055177 𝒮 emb Z l) := by
  have hS : ∀ h : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ), v686540 g g h →
      v686540 (2 * g) (6 * g + 3 + (Fintype.card γ + s)) (w852560 𝒮 emb Z h) := by
    intro h hh
    have h1 := w779533 (w261554 w246726 w512847 hh) (w779593 w246726 (w587112 hW))
    have h2 := w779533 (w779593 w246726 (w587112 hh)) (w261554 w246726 w512847 hW)
    have w860464 : v686540 (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := w587752 h1 (by omega) (by omega)
    have h2' : v686540 (2 * g) (6 * g + 2 + (Fintype.card γ + s)) _ := w587752 h2 (by omega) (by omega)
    exact w587752 (w118717 w860464 h2') le_rfl (by omega)
  have h1 := w779533 (hS _ hA) (w779593 w246726 hB)
  have h2 := w779533 (hS _ hB) (w779593 w246726 hA)
  have w860464 : v686540 (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := w587752 h1 (by omega) (by omega)
  have h2' : v686540 (3 * g) (9 * g + 4 + (Fintype.card γ + s)) _ := w587752 h2 (by omega) (by omega)
  exact w587752 (w118717 w860464 h2') le_rfl (by omega)

end w991617

end w439130.v262029.w988133.v645707.w534390
