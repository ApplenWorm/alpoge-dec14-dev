import P.M42929
import P.M28137
import Q.M31110

noncomputable section
namespace w403962.w560503.w338905
open w439130 w439130.v447140 w439130.v447140.v804606
open w357961 w357961.w560388.w846893 MvPolynomial w439130

section Grading
variable {σ τ K : Type} [CommRing K] {M : Type} [AddCommMonoid M]

private theorem w704981 {w : σ → M} {w' : τ → M} {g : σ → MvPolynomial τ K}
    (hg : ∀ v, (g v).IsWeightedHomogeneous w' (w v)) {R : MvPolynomial σ K} {n : M}
    (hR : R.IsWeightedHomogeneous w n) : (aeval g R).IsWeightedHomogeneous w' n := by
  classical
  rw [R.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun a ha => ?_
  rw [aeval_monomial, algebraMap_eq, ← hR (mem_support_iff.1 ha), Finsupp.weight_apply, Finsupp.sum]
  refine IsWeightedHomogeneous.C_mul ?_ _
  rw [Finsupp.prod]
  exact IsWeightedHomogeneous.prod _ _ _ fun v _ => (hg v).pow _

variable (K) in
private def w375139 (w : σ → ℤ) : w548559.w560912 (MvPolynomial σ K) where
  F z := (weightedHomogeneousSubmodule K w z).toAddSubgroup
  one := isWeightedHomogeneous_one K w
  mul ha hb := IsWeightedHomogeneous.mul ha hb

private theorem w644262 {w : σ → ℤ} {z : ℤ} {R : MvPolynomial σ K} :
    R ∈ (w375139 K w).F z ↔ R.IsWeightedHomogeneous w z := Iff.rfl
end Grading

section Frames
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private def w807021 (p : ℕ) {ι : Type} {dep : ι → ℕ} : v973332 dep → ℤ := fun v => (p : ℤ) ^ v.1.2

private theorem w420055 (m N : ℕ) (w201609 : Matrix (Fin N) (Fin N) (WittVector p K)) :
    w258180 p K m N w201609 = w548559.v089970 w201609 (w317477 p (fun _ : Fin N => m + 1) K) := by
  funext i
  simp only [w258180, w548559.v089970, Matrix.mulVec, dotProduct, Matrix.map_apply, w548559.w220534, algebraMap_eq]

private theorem w282739 (m N : ℕ) (l : Fin N) :
    w548559.w265716 (w375139 K (w807021 p (dep := fun _ : Fin N => m + 1))) 1 m
        (w317477 p (fun _ : Fin N => m + 1) K l) := by
  intro j hj
  simp only [w317477, WittVector.coeff_mk, dif_pos (Nat.lt_succ_of_le hj), w644262, one_mul]
  exact isWeightedHomogeneous_X K _ _

private theorem w583062 (m N : ℕ)
    (w201609 : Matrix (Fin N) (Fin N) (WittVector p K))
    (v : v973332 fun _ : Fin N => m + 1) :
    ((w258180 p K m N w201609 v.1.1).coeff v.1.2).IsWeightedHomogeneous (w807021 p) (w807021 p v) := by
  have h := w548559.w265716.v089970 (Φ := w375139 K (w807021 p)) (k := K)
      (fun c => isWeightedHomogeneous_C _ c) w201609
    (fun l => w282739 m N l) v.1.1 v.1.2 (Nat.le_of_lt_succ v.2)
  rw [w644262, one_mul] at h
  rw [w420055]
  exact h
end Frames

section Count
variable {N m : ℕ}

private def w246293 : Fin N × Fin (m + 1) ≃ v973332 (fun _ : Fin N => m + 1) where
  toFun x := ⟨(x.1, x.2.1), x.2.2⟩
  invFun v := (v.1.1, ⟨v.1.2, v.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem w390975 (x : Fin N × Fin (m + 1)) : w246293 x = ⟨(x.1, x.2.1), x.2.2⟩ := rfl

private def w165044 : v174850 (fun _ : Fin N => m + 1) ≃ (Fin N → Fin (m + 1) → ℕ) :=
  Finsupp.equivFunOnFinite.trans
    { toFun := fun f k j => f (w246293 (k, j))
      invFun := fun α v => α (w246293.symm v).1 (w246293.symm v).2
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

private theorem v551194 {R : Type} [AddCommMonoid R] (w : v973332 (fun _ : Fin N => m + 1) → R)
    (a : v174850 fun _ : Fin N => m + 1) :
    Finsupp.weight w a = ∑ k : Fin N, ∑ j : Fin (m + 1), w165044 a k j • w (w246293 (k, j)) := by
  calc Finsupp.weight w a = ∑ v, a v • w v := by
        rw [Finsupp.weight_apply]
        exact Finsupp.sum_fintype _ _ fun _ => zero_smul _ _
    _ = ∑ x : Fin N × Fin (m + 1), w165044 a x.1 x.2 • w (w246293 (x.1, x.2)) :=
        (Fintype.sum_equiv w246293 _ _ fun _ => rfl).symm
    _ = _ := Fintype.sum_prod_type' (fun k j => w165044 a k j • w (w246293 (k, j)))

variable {p : ℕ} [Fact p.Prime]

private theorem w905512 (a : v174850 fun _ : Fin N => m + 1) :
    Finsupp.weight (w807021 p) a = ((∑ k, w355209 p (w165044 a k) : ℕ) : ℤ) := by
  rw [v551194]
  simp only [w355209, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  simp [w807021, w390975, mul_comm]

private theorem w970813 (ω : Fin N → ℝ) (a : v174850 fun _ : Fin N => m + 1) :
    v957260 p ω a = (∑ k, ω k * (w355209 p (w165044 a k) : ℝ)) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [v957260, v551194, Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [w355209, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [w269440, w390975, nsmul_eq_mul, pow_succ]
  field_simp

private theorem w900166 (i : Fin N) (a : v174850 fun _ : Fin N => m + 1) :
    v957260 p (w502878 {i}) a = (w355209 p (w165044 a i) : ℝ) / (p : ℝ) ^ m := by
  rw [w970813]
  congr 1
  simp [w502878]
end Count

theorem w142011 : w898942 := by
  classical
  intro w807590 p _ K _ _ N q b X m θ w201609 hN hb hX hm hθ
  obtain ⟨S, hS, w725415⟩ := w807590 p N q b X m θ (Fact.out : p.Prime).two_le hN hb hX hm hθ
  have hq : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  have hfin : {a : Fin N → Fin (m + 1) → ℕ | ∑ k, w355209 p (a k) = S}.Finite :=
    Set.finite_of_ncard_pos (lt_of_le_of_lt (Nat.zero_le _) w725415)
  have w596599 : ∀ i : Fin N, {a : Fin N → Fin (m + 1) → ℕ | ∑ k, w355209 p (a k) = S ∧
      (w355209 p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m}.Finite := fun i =>
    hfin.subset fun a ha => by
      simp only [Set.mem_setOf_eq] at ha ⊢
      exact ha.1
  obtain ⟨w139207, w536209, w197103⟩ : ∃ w139207 : Finset (v174850 fun _ : Fin N => m + 1),
      (∀ a, a ∈ w139207 ↔ ∑ k, w355209 p (w165044 a k) = S) ∧
      w139207.card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, w355209 p (a k) = S} :=
    ⟨hfin.toFinset.map w165044.symm.toEmbedding, fun a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_setOf_eq],
      by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ hfin]⟩
  obtain ⟨w943200, w898539, w304397⟩ : ∃ w943200 : Fin N → Finset (v174850 fun _ : Fin N => m + 1),
      (∀ i a, a ∈ w943200 i ↔ ∑ k, w355209 p (w165044 a k) = S ∧
        (w355209 p (w165044 a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m) ∧
      ∀ i, (w943200 i).card = Set.ncard {a : Fin N → Fin (m + 1) → ℕ | ∑ k, w355209 p (a k) = S ∧
        (w355209 p (a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m} :=
    ⟨fun i => (w596599 i).toFinset.map w165044.symm.toEmbedding, fun i a => by
      simp only [Finset.mem_map_equiv, Equiv.symm_symm, Set.Finite.mem_toFinset, Set.mem_setOf_eq],
      fun i => by rw [Finset.card_map, Set.ncard_eq_toFinset_card _ (w596599 i)]⟩
  have hlt : q * ∑ i, (w943200 i).card < w139207.card := by
    rw [w197103]
    simp only [w304397]
    exact w725415
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ({a // a ∈ w139207} → K) →ₗ[K] v129527 K fun _ : Fin N => m + 1,
      ∀ c, Φ c = ∑ a, c a • monomial (a : v174850 fun _ : Fin N => m + 1) (1 : K) :=
    ⟨Fintype.linearCombination K fun a => monomial (a : v174850 fun _ : Fin N => m + 1) (1 : K),
        fun _ => rfl⟩
  obtain ⟨L, hL⟩ : ∃ L : ({a // a ∈ w139207} → K) →ₗ[K] ((Σ x : Fin q × Fin N, {a // a ∈ w943200 x.2}) → K),
      ∀ c j, L c j = (ev K (fun _ : Fin N => m + 1) (w258180 p K m N (w201609 j.1.1)) (Φ c)).coeff
        (j.2 : v174850 fun _ : Fin N => m + 1) :=
    ⟨LinearMap.pi fun j => (lcoeff K (j.2 : v174850 fun _ : Fin N => m + 1)).comp
      ((ev K (fun _ : Fin N => m + 1) (w258180 p K m N (w201609 j.1.1))).toLinearMap.comp Φ),
          fun _ _ => rfl⟩
  have w513829 : Fintype.card (Σ x : Fin q × Fin N, {a // a ∈ w943200 x.2}) = q * ∑ i, (w943200 i).card := by
    rw [Fintype.card_sigma, Fintype.sum_prod_type]
    simp only [Fintype.card_coe, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hrank : Module.finrank K ((Σ x : Fin q × Fin N, {a // a ∈ w943200 x.2}) → K) <
      Module.finrank K ({a // a ∈ w139207} → K) := by
    rw [Module.finrank_fintype_fun_eq_card, Module.finrank_fintype_fun_eq_card, w513829,
        Fintype.card_coe]
    exact hlt
  obtain ⟨c, hc, hc0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt (f := L) hrank)
  rw [LinearMap.mem_ker] at hc
  have hcoeff : ∀ a, (Φ c).coeff a = if h : a ∈ w139207 then c ⟨a, h⟩ else 0 := by
    intro a
    rw [hΦ, coeff_sum]
    simp only [coeff_smul, coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
    split_ifs with h
    · rw [Finset.sum_eq_single_of_mem ⟨a, h⟩ (Finset.mem_univ _) fun b _ hb =>
        if_neg fun e => hb (Subtype.ext e)]
      exact if_pos rfl
    · exact Finset.sum_eq_zero fun b _ => if_neg fun e => h (by rw [← e]; exact b.2)
  have hsupp : ∀ a ∈ (Φ c).support, a ∈ w139207 := fun a ha => by
    by_contra h
    rw [mem_support_iff, hcoeff, dif_neg h] at ha
    exact ha rfl
  have hP0 : Φ c ≠ 0 := by
    obtain ⟨a, ha⟩ := Function.ne_iff.1 hc0
    intro h
    have h' := hcoeff a.1
    rw [h, dif_pos a.2] at h'
    exact ha (by simpa using h'.symm)
  have hhom : (Φ c).IsWeightedHomogeneous (w807021 p) (S : ℤ) := fun a ha => by
    rw [w905512, (w536209 a).1 (hsupp a (mem_support_iff.2 ha))]
  refine ⟨Φ c, (S : ℝ) / (p : ℝ) ^ m, hP0, ?_, (div_le_iff₀ hq).2 hS, fun f i => ?_⟩
  · refine w423200.2 fun a ha => ?_
    rw [w970813]
    simp only [Pi.one_apply, one_mul]
    rw [← Nat.cast_sum, (w536209 a).1 (hsupp a ha)]
  · refine w910113.2 fun a ha => ?_
    have hQ := w704981 (w583062 m N (w201609 f)) hhom
    have hw : Finsupp.weight (w807021 p) a = (S : ℤ) := hQ (mem_support_iff.1 ha)
    rw [w905512, Nat.cast_inj] at hw
    by_contra w387345
    have hlt' : (w355209 p (w165044 a i) : ℝ) < (m + 1) * (1 - 1 / X) * θ * p ^ m := by
      rw [← div_lt_iff₀ hq, ← w900166 i a]
      exact not_le.1 w387345
    have h0 := congrFun hc ⟨(f, i), ⟨a, (w898539 i a).2 ⟨hw, hlt'⟩⟩⟩
    rw [hL, Pi.zero_apply] at h0
    exact (mem_support_iff.1 ha) h0

end w403962.w560503.w338905
