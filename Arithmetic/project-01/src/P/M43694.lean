module

public import P.M48802

@[expose] public section

noncomputable section
open w439130.w611278.Dual Polynomial NumberField
namespace w439130.w611278.v274497

namespace w365617

theorem w415627 {p : w687479[X]} (hp : ∀ k, IsIntegral ℤ (p.coeff k)) {x : w687479} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (p.eval x) := by
  rw [eval_eq_sum_range]
  exact Subalgebra.sum_mem (integralClosure ℤ w687479) fun k _ =>
    Subalgebra.mul_mem _ (hp k) (Subalgebra.pow_mem _ hx k)

theorem w932859 {G : ℕ} {L : w186652} {P : MvPolynomial (Fin G) w687479} (h : w299500 L P) (u₀ : Fin G → ℤ) :
    w021680 u₀ P ∈ L ∧ IsIntegral ℤ (w021680 u₀ P) := by
  rw [w021680, MvPolynomial.eval_eq]
  refine ⟨L.sum_mem fun d _ => L.mul_mem (h d).1 (L.prod_mem fun i _ => pow_mem (intCast_mem L (u₀ i)) (d i)),
    Subalgebra.sum_mem (integralClosure ℤ w687479) fun d _ => Subalgebra.mul_mem _ (h d).2
      (Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (Subalgebra.intCast_mem _ _) _)⟩

theorem w701245 {f : w687479[X]} (hf : ∀ k, IsIntegral ℤ (f.coeff k)) :
    f ∈ lifts (algebraMap (integralClosure ℤ w687479) w687479) :=
  (lifts_iff_coeff_lifts f).2 fun k => ⟨⟨_, hf k⟩, rfl⟩

theorem w802934 {f : w687479[X]} (hm : f.Monic) (hf : ∀ k, IsIntegral ℤ (f.coeff k)) {α : w687479}
    (hα : f.IsRoot α) : IsIntegral ℤ α := by
  obtain ⟨F, hF, -, w115941⟩ := lifts_and_natDegree_eq_and_monic (w701245 hf) hm
  have : IsIntegral (integralClosure ℤ w687479) α := ⟨F, w115941, by rw [← eval_map, hF]; exact hα⟩
  exact isIntegral_trans α this

theorem w875934 {f : w687479[X]} (hf : ∀ k, IsIntegral ℤ (f.coeff k)) {α : w687479}
    (hα : IsIntegral ℤ α) (k : ℕ) : IsIntegral ℤ ((f /ₘ (X - C α)).coeff k) := by
  obtain ⟨F, hF⟩ := w701245 hf
  rw [coe_mapRingHom] at hF
  have : f /ₘ (X - C α) = (F /ₘ (X - C ⟨α, hα⟩)).map (algebraMap (integralClosure ℤ w687479) w687479) := by
    rw [map_divByMonic _ (monic_X_sub_C _), hF]
    simp
  rw [this, coeff_map]
  exact ((F /ₘ (X - C ⟨α, hα⟩)).coeff k).2

open scoped Classical in
theorem w969759 {E : Type} [Field E] (φ ψ : w687479 →+* E) {f : w687479[X]} {α s : w687479} (hα : f.IsRoot α)
    (hs : f.derivative.eval α * s = 1) (hφψ : ∀ k, φ (f.coeff k) = ψ (f.coeff k)) :
    ∑ k : Fin f.natDegree, φ (α ^ (k : ℕ)) * ψ ((f /ₘ (X - C α)).coeff k * s) =
      if φ α = ψ α then 1 else 0 := by
  set q := f /ₘ (X - C α) with hq
  have hf : (X - C α) * q = f := mul_divByMonic_eq_iff_isRoot.2 hα
  have w029106 : f ≠ 0 := by rintro rfl; simp at hs
  have w795580 : q.natDegree < f.natDegree := by
    have := natDegree_pos_iff_degree_pos.2 (degree_pos_of_root w029106 hα)
    rw [hq, natDegree_divByMonic f (monic_X_sub_C α), natDegree_X_sub_C]
    omega
  have hsum : ∑ k : Fin f.natDegree, φ (α ^ (k : ℕ)) * ψ (q.coeff k * s) = (q.map ψ).eval (φ α) * ψ s := by
    rw [eval_eq_sum_range' (natDegree_map_le.trans_lt w795580), Finset.sum_mul,
      ← Fin.sum_univ_eq_sum_range (fun k => (q.map ψ).coeff k * φ α ^ k * ψ s)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coeff_map, map_pow, map_mul]
    ring
  rw [hsum]
  split_ifs with h
  · have w745568 : q.eval α = f.derivative.eval α := by
      rw [← hf, derivative_mul]
      simp
    rw [h, eval_map, eval₂_at_apply, w745568, ← map_mul, hs, map_one]
  · have w428092 : f.map ψ = f.map φ := by
      ext k
      rw [coeff_map, coeff_map, hφψ]
    have hz : (f.map ψ).eval (φ α) = 0 := by
      rw [w428092, eval_map, eval₂_at_apply, hα.eq_zero, map_zero]
    rw [← hf, Polynomial.map_mul, eval_mul] at hz
    simp only [Polynomial.map_sub, map_X, map_C, eval_sub, eval_X, eval_C] at hz
    rw [(mul_eq_zero.1 hz).resolve_left (sub_ne_zero.2 h), zero_mul]

theorem w845182 {E : Type} [CommRing E] (φ ψ : w687479 →+* E) {J R : Type} [Fintype J] [Fintype R] [DecidableEq R]
    {κ : R → Type} [∀ x, Fintype (κ x)] (θ θ' : J → w687479) (A B : ∀ x, κ x → w687479) :
    ∑ p : J × (∀ x, κ x), φ (θ p.1 * ∏ x, A x (p.2 x)) * ψ (θ' p.1 * ∏ x, B x (p.2 x)) =
      (∑ j, φ (θ j) * ψ (θ' j)) * ∏ x, ∑ k, φ (A x k) * ψ (B x k) := by
  rw [Fintype.prod_sum, Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [map_mul, map_prod, Finset.prod_mul_distrib]
  ring

variable [Algebra w687479 ℂ]

def v716946 (σ : ℂ ≃+* ℂ) : IntermediateField ℚ w687479 :=
  (RingHom.eqLocusField ((σ : ℂ →+* ℂ).comp (algebraMap w687479 ℂ)) (algebraMap w687479 ℂ)).toIntermediateField
    fun q => by simp [RingHom.eqLocusField]

theorem v122736 {σ : ℂ ≃+* ℂ} {y : w687479} : y ∈ v716946 σ ↔ σ (algebraMap w687479 ℂ y) = algebraMap w687479 ℂ y :=
  Iff.rfl

theorem w154361 {L : w186652} {m m' : ℕ} {J : Type} [Fintype J] {θ θ' : J → w687479}
    (h : w836735 L m θ θ') (hm : m ∣ m') : w836735 L m' θ θ' := by
  obtain ⟨c, rfl⟩ := hm
  refine ⟨fun j => ⟨(h.w012600 j).1, (h.w012600 j).2.1, ?_⟩, h.one, h.zero⟩
  have := ((h.w012600 j).2.2).mul (isIntegral_algebraMap (R := ℤ) (A := w687479) (x := (c : ℤ)))
  convert this using 1
  push_cast
  ring

theorem v760076 {L L' : w186652} {m n : ℕ} {J : Type} [Fintype J] {θ θ' : J → w687479} (hd : w836735 L m θ θ')
    {R : Type} [Fintype R] [DecidableEq R] (f : R → w687479[X]) (α s : R → w687479) (hm : ∀ x, (f x).Monic)
    (hf : ∀ x k, (f x).coeff k ∈ L ∧ IsIntegral ℤ ((f x).coeff k)) (hα : ∀ x, (f x).IsRoot (α x))
    (hs : ∀ x, (f x).derivative.eval (α x) * s x = 1) (hns : ∀ x, IsIntegral ℤ (n * s x)) (w734074 : L ≤ L')
    (w188528 : ∀ x, α x ∈ L')
    (hfix : ∀ σ, w847327 σ L → (∀ x, σ (algebraMap w687479 ℂ (α x)) = algebraMap w687479 ℂ (α x)) → w847327 σ L') :
    ∃ (J' : Type) (_ : Fintype J') (ϑ w769879 : J' → w687479), w836735 L' (m * n ^ Fintype.card R) ϑ w769879 := by
  have w372585 : ∀ x, IsIntegral ℤ (α x) := fun x => w802934 (hm x) (fun k => (hf x k).2) (hα x)
  set A : ∀ x, Fin (f x).natDegree → w687479 := fun x k => α x ^ (k : ℕ)
  set B : ∀ x, Fin (f x).natDegree → w687479 := fun x k => (f x /ₘ (X - C (α x))).coeff k * s x
  refine ⟨J × ((x : R) → Fin (f x).natDegree), inferInstance, fun p => θ p.1 * ∏ x, A x (p.2 x),
    fun p => θ' p.1 * ∏ x, B x (p.2 x), ⟨fun p => ⟨?_, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact L'.mul_mem (w734074 (hd.w012600 p.1).1) (prod_mem fun x _ => pow_mem (w188528 x) _)
  · exact (hd.w012600 p.1).2.1.mul (IsIntegral.prod _ fun x _ => (w372585 x).pow _)
  · have key : ((m * n ^ Fintype.card R : ℕ) : w687479) * (θ' p.1 * ∏ x, B x (p.2 x)) =
        (m * θ' p.1) * ∏ x, (f x /ₘ (X - C (α x))).coeff (p.2 x) * (n * s x) := by
      simp only [B, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      push_cast
      ring
    rw [key]
    exact (hd.w012600 p.1).2.2.mul (IsIntegral.prod _ fun x _ =>
      (w875934 (fun k => (hf x k).2) (w372585 x) _).mul (hns x))
  · have := w845182 (RingHom.id w687479) (RingHom.id w687479) θ θ' A B
    simp only [RingHom.id_apply] at this
    rw [this, hd.one, one_mul]
    refine Finset.prod_eq_one fun x _ => ?_
    simpa using w969759 (RingHom.id w687479) (RingHom.id w687479) (hα x) (hs x) fun k => rfl
  · intro σ hσ
    have := w845182 ((σ : ℂ →+* ℂ).comp (algebraMap w687479 ℂ)) (algebraMap w687479 ℂ) θ θ' A B
    simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom] at this
    rw [this]
    by_cases hL : w847327 σ L
    · obtain ⟨x, hx⟩ : ∃ x, σ (algebraMap w687479 ℂ (α x)) ≠ algebraMap w687479 ℂ (α x) := by
        by_contra! h
        exact hσ (hfix σ hL h)
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ x) ?_)
      simpa [A, B, hx] using w969759 ((σ : ℂ →+* ℂ).comp (algebraMap w687479 ℂ)) (algebraMap w687479 ℂ) (hα x) (hs x)
        fun k => hL ⟨_, (hf x k).1⟩
    · rw [hd.zero σ hL, zero_mul]

end w365617

open w365617

theorem w418298 : w640836 → w910411 := by
  intro hbase _ L _ ι _ G δ n u₀ l Φ hn hΦ
  classical
  obtain ⟨J, _, θ, θ', hd⟩ := hbase L
  choose a b r hab heq w157548 using fun i => (hΦ i).simple
  choose c hc w621878 using w157548
  set f : ι → w687479[X] := fun i => (Φ i).map (w021680 u₀) with w388461
  have hn' : (n : w687479) ≠ 0 := Nat.cast_ne_zero.2 hn
  have hm : ∀ i, (f i).Monic := fun i => (hΦ i).monic.map _
  have hf : ∀ i k, (f i).coeff k ∈ L ∧ IsIntegral ℤ ((f i).coeff k) := fun i k => by
    rw [w388461, coeff_map]
    exact w932859 ((hΦ i).w012600.2 k) u₀
  have w741401 : ∀ i k, IsIntegral ℤ (((b i).map (w021680 u₀)).coeff k) := fun i k => by
    rw [coeff_map]
    exact (w932859 (hab i k).2 u₀).2
  have hbf : ∀ i α, (f i).IsRoot α →
      ((b i).map (w021680 u₀)).eval α * (f i).derivative.eval α = w021680 u₀ (r i) := by
    intro i α hα
    have h := congrArg (fun P => (P.map (w021680 u₀)).eval α) (heq i)
    have h0 : ((Φ i).map (w021680 u₀)).eval α = 0 := hα
    simp only [Polynomial.map_add, Polynomial.map_mul, ← derivative_map, map_C, eval_add, eval_mul, eval_C, h0,
      mul_zero, zero_add] at h
    exact h
  have w432456 : ∀ i α, α ∈ (f i).roots.toFinset ↔ (f i).IsRoot α := fun i α => by
    rw [Multiset.mem_toFinset, mem_roots (hm i).ne_zero]
  set S : Finset w687479 := Finset.univ.biUnion fun i => (f i).roots.toFinset
  have : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (S : Set w687479)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  set L' : w186652 := L ⊔ IntermediateField.adjoin ℚ (S : Set w687479)
  have : NumberField L' := { }
  have w567361 : ∀ i α, (f i).IsRoot α → α ∈ L' := fun i α h => (le_sup_right : _ ≤ L')
    (IntermediateField.subset_adjoin ℚ _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, (w432456 i α).2 h⟩))
  let R := Σ i : ι, {α // α ∈ (f i).roots.toFinset}
  have hcard : Fintype.card R ≤ Fintype.card ι * δ := by
    rw [Fintype.card_sigma]
    calc ∑ i, Fintype.card {α // α ∈ (f i).roots.toFinset} ≤ ∑ _i : ι, δ := Finset.sum_le_sum fun i _ => by
          rw [Fintype.card_coe]
          exact (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (natDegree_map_le.trans (hΦ i).degree))
      _ = Fintype.card ι * δ := by simp
  have hs : ∀ x : R, (f x.1).derivative.eval (x.2 : w687479) *
      (((b x.1).map (w021680 u₀)).eval (x.2 : w687479) * c x.1 / n) = 1 := by
    rintro ⟨i, α, hα⟩
    have h1 := hbf i α ((w432456 i α).1 hα)
    calc (f i).derivative.eval α * (((b i).map (w021680 u₀)).eval α * c i / n)
        = ((b i).map (w021680 u₀)).eval α * (f i).derivative.eval α * c i / n := by ring
      _ = 1 := by rw [h1, w621878 i, div_self hn']
  have hns : ∀ x : R, IsIntegral ℤ ((n : w687479) * (((b x.1).map (w021680 u₀)).eval (x.2 : w687479) * c x.1 / n)) := by
    rintro ⟨i, α, hα⟩
    have h2 : (n : w687479) * (((b i).map (w021680 u₀)).eval α * c i / n) = ((b i).map (w021680 u₀)).eval α * c i := by
      field_simp
    rw [h2]
    exact (w415627 (w741401 i) (w802934 (hm i) (fun k => (hf i k).2) ((w432456 i α).1 hα))).mul (hc i)
  have hfix : ∀ σ, w847327 σ L → (∀ x : R, σ (algebraMap w687479 ℂ x.2) = algebraMap w687479 ℂ x.2) → w847327 σ L' := by
    intro σ hL hR
    have hle : L' ≤ v716946 σ := sup_le (fun y hy => hL ⟨y, hy⟩) (IntermediateField.adjoin_le_iff.2 fun y hy => by
      obtain ⟨i, -, hy⟩ := Finset.mem_biUnion.1 hy
      exact v122736.2 (hR ⟨i, y, hy⟩))
    exact fun y => hle y.2
  obtain ⟨J', _, ϑ, w769879, hd'⟩ := v760076 (L' := L') (n := n) hd (R := R) (fun x => f x.1) (fun x => (x.2 : w687479))
    (fun x => ((b x.1).map (w021680 u₀)).eval (x.2 : w687479) * c x.1 / n) (fun x => hm x.1) (fun x => hf x.1)
    (fun x => (w432456 _ _).1 x.2.2) hs hns le_sup_left (fun x => w567361 _ _ ((w432456 _ _).1 x.2.2)) hfix
  exact ⟨L', inferInstance, J', inferInstance, ϑ, w769879, le_sup_left, w567361,
    w154361 hd' (mul_dvd_mul_left _ (pow_dvd_pow _ hcard))⟩

end w439130.w611278.v274497
