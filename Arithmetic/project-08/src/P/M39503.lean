module
public import P.M38282

@[expose] public section

noncomputable section
namespace w387988.w897473
open MvPolynomial Finset

namespace w855826

section w597018

variable {k L σ : Type} [Field k] [Field L] [Algebra k L]

def w578122 (d : Derivation k L L) (p : MvPolynomial σ L) : MvPolynomial σ L :=
  ∑ β ∈ p.support, monomial β (d (p.coeff β))

theorem w930784 (d : Derivation k L L) (p : MvPolynomial σ L) (γ : σ →₀ ℕ) :
    (w578122 d p).coeff γ = d (p.coeff γ) := by
  classical
  rw [w578122, coeff_sum]
  simp only [coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.1 h, map_zero]

theorem w104589 (d : Derivation k L L) (p q : MvPolynomial σ L) :
    w578122 d (p + q) = w578122 d p + w578122 d q := by
  ext γ; simp [w930784]

theorem w431593 (d : Derivation k L L) (c : k) (p : MvPolynomial σ L) :
    w578122 d (c • p) = c • w578122 d p := by
  ext γ; simp [w930784]

theorem w578928 (d : Derivation k L L) (c : L) :
    w578122 d (C c : MvPolynomial σ L) = C (d c) := by
  classical
  ext γ; simp only [w930784, coeff_C]; split_ifs <;> simp

theorem w882813 (d : Derivation k L L) (c : L) (p : MvPolynomial σ L) :
    w578122 d (C c * p) = C (d c) * p + C c * w578122 d p := by
  ext γ; simp [w930784, coeff_C_mul, Derivation.leibniz]; ring

theorem w612131 (d : Derivation k L L) (i : σ) (p : MvPolynomial σ L) :
    w578122 d (X i * p) = X i * w578122 d p := by
  classical
  ext γ; simp only [w930784, coeff_X_mul']; split_ifs <;> simp

theorem w190904 (d : Derivation k L L) (p q : MvPolynomial σ L) :
    w578122 d (p * q) = p * w578122 d q + q * w578122 d p := by
  induction p using MvPolynomial.induction_on with
  | C c => rw [w882813, w578928]; ring
  | add p₁ p₂ h₁ h₂ => rw [add_mul, w104589, w104589, h₁, h₂]; ring
  | mul_X p i h =>
    rw [show p * X i * q = X i * (p * q) by ring, w612131, h, mul_comm p (X i), w612131]
    ring

theorem w660495 (d : Derivation k L L) : w578122 d (1 : MvPolynomial σ L) = 0 := by
  rw [← C_1, w578928, Derivation.map_one_eq_zero, C_0]

theorem w414711 (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) {A : Type} (s : Finset A)
    (g : A → MvPolynomial σ L) : δ^[n] (∑ a ∈ s, g a) = ∑ a ∈ s, δ^[n] (g a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, map_sum]

theorem v349721 (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) (p q : MvPolynomial σ L) :
    δ^[n] (p * q) = ∑ w842588 ∈ antidiagonal n, n.choose w842588.1 • (δ^[w842588.1] p * δ^[w842588.2] q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_antidiagonal_choose_succ_nsmul (M := MvPolynomial σ L) (fun i j => δ^[i] p * δ^[j] q) n]
    simp only [Function.iterate_succ_apply', ih, map_sum, map_nsmul, Derivation.leibniz, smul_add,
      sum_add_distrib, smul_eq_mul]
    congr 1
    refine sum_congr rfl fun w842588 hij => ?_
    rw [n.choose_symm_of_eq_add (mem_antidiagonal.1 hij).symm, mul_comm]

def w201107 (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) (p : MvPolynomial σ L) :
    MvPolynomial σ L :=
  ((n.factorial : L)⁻¹) • δ^[n] p

theorem w248735 [CharZero L] {n i j : ℕ} (h : i + j = n) :
    (n.factorial : L)⁻¹ * (n.choose i : L) = (i.factorial : L)⁻¹ * (j.factorial : L)⁻¹ := by
  subst h
  have e := congrArg (Nat.cast (R := L)) (Nat.add_choose_mul_factorial_mul_factorial j i)
  rw [add_comm j i] at e
  push_cast at e
  have hi : (i.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hj : (j.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hn : ((i + j).factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  field_simp
  rw [← e]; ring

theorem w225961 [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ)
    (p q : MvPolynomial σ L) :
    w201107 δ n (p * q) = ∑ w842588 ∈ antidiagonal n, w201107 δ w842588.1 p * w201107 δ w842588.2 q := by
  rw [w201107, v349721, Finset.smul_sum]
  refine sum_congr rfl fun w842588 hij => ?_
  rw [w201107, w201107, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul L, smul_smul,
    w248735 (mem_antidiagonal.1 hij)]

theorem w301557 (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (n : ℕ) :
    w201107 δ n 1 = if n = 0 then 1 else 0 := by
  cases n with
  | zero => simp [w201107]
  | succ n =>
    rw [w201107, Function.iterate_succ_apply, Derivation.map_one_eq_zero, iterate_map_zero, smul_zero]
    simp

def w731897 [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) :
    L →+* PowerSeries (MvPolynomial σ L) where
  toFun f := PowerSeries.mk fun m => w201107 δ m (C f)
  map_one' := by ext m; simp [w301557, PowerSeries.coeff_one]
  map_mul' f g := by ext m; simp [PowerSeries.coeff_mul, w225961]
  map_zero' := by ext m; simp [w201107]
  map_add' f g := by ext m; simp [w201107, iterate_map_add]

theorem w087815 [CharZero L] (δ : Derivation k (MvPolynomial σ L) (MvPolynomial σ L)) (f : L) (m : ℕ) :
    PowerSeries.coeff m (w731897 δ f) = w201107 δ m (C f) :=
  PowerSeries.coeff_mk m fun m => w201107 δ m (C f)

theorem w749134 (d : Derivation k L L) {p : MvPolynomial σ L} {n : ℕ} (hp : p.IsHomogeneous n) :
    (w578122 d p).IsHomogeneous n := by
  intro γ hγ
  rw [w930784] at hγ
  exact hp fun h => hγ (by rw [h, map_zero])

theorem w256602 (D : ℕ) (τ : Equiv.Perm (Fin D)) : ∑ i, ((τ i : ℕ) + i + 1) = D ^ 2 := by
  rw [sum_add_distrib, sum_add_distrib, Equiv.sum_comp τ (fun i : Fin D => (i : ℕ)),
    Fin.sum_univ_eq_sum_range (fun i => i) D]
  have := Finset.sum_range_id_mul_two D
  cases D with
  | zero => simp
  | succ D => simp at this ⊢; nlinarith

theorem w551871 {c : ℕ → MvPolynomial σ L} (hc : ∀ m, (c m).IsHomogeneous m) (D : ℕ) :
    (w167561 c D).IsHomogeneous (D ^ 2) := by
  rw [w167561, Matrix.det_apply, ← mem_homogeneousSubmodule]
  refine Submodule.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  refine Submodule.smul_of_tower_mem _ _ ?_
  rw [mem_homogeneousSubmodule, ← w256602 D τ]
  exact IsHomogeneous.prod _ _ _ fun i _ => hc _

variable (F : IntermediateField k L)

theorem v467320 (p : MvPolynomial σ L) :
    p ∈ (MvPolynomial.map (algebraMap F L)).range ↔ ∀ β, p.coeff β ∈ F := by
  constructor
  · rintro ⟨q, rfl⟩ β
    rw [coeff_map]
    exact (q.coeff β).2
  · intro h
    have := (mem_range_map_iff_coeffs_subset (f := algebraMap F L) (x := p)).2 fun c hc => by
      obtain ⟨β, -, rfl⟩ := mem_coeffs_iff.1 hc
      exact ⟨⟨_, h β⟩, rfl⟩
    exact this

theorem w248194 {c : ℕ → MvPolynomial σ L} (hc : ∀ m, c m ∈ (MvPolynomial.map (algebraMap F L)).range) (D : ℕ) :
    w167561 c D ∈ (MvPolynomial.map (algebraMap F L)).range := by
  rw [w167561, Matrix.det_apply]
  refine Subring.sum_mem _ fun τ _ => ?_
  rw [Units.smul_def]
  exact zsmul_mem (Subring.prod_mem _ fun i _ => hc _) _


variable [Fintype σ]

def w347238 (d : σ → Derivation k L L) : Derivation k (MvPolynomial σ L) (MvPolynomial σ L) where
  toFun p := ∑ a, X a * w578122 (d a) p
  map_add' p q := by simp only [w104589, mul_add, sum_add_distrib]
  map_smul' c p := by simp only [w431593, mul_smul_comm, RingHom.id_apply, Finset.smul_sum]
  map_one_eq_zero' := by simp [w660495]
  leibniz' p q := by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, w190904, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring

theorem w030091 (d : σ → Derivation k L L) (p : MvPolynomial σ L) :
    w347238 d p = ∑ a, X a * w578122 (d a) p := rfl

theorem w566881 (d : σ → Derivation k L L) (c : L) :
    w347238 d (C c) = ∑ a, X a * C (d a c) := by
  simp only [w030091, w578928]

theorem w594326 (d : σ → Derivation k L L) (i : σ) : w347238 d (X i) = 0 := by
  rw [w030091]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [show (X i : MvPolynomial σ L) = X i * 1 from (mul_one _).symm, w612131, w660495, mul_zero,
    mul_zero]

theorem w638697 (d : σ → Derivation k L L) (i : σ) (n : ℕ) (p : MvPolynomial σ L) :
    (w347238 d)^[n] (X i * p) = X i * (w347238 d)^[n] p := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, Derivation.leibniz,
      w594326, smul_zero, add_zero, smul_eq_mul]


theorem w545545 [CharZero L] (d : σ → Derivation k L L) (f : L) :
    PowerSeries.derivative (R := MvPolynomial σ L) (w731897 (w347238 d) f) =
      ∑ a, PowerSeries.C (X a) * w731897 (w347238 d) (d a f) := by
  refine PowerSeries.ext fun n => ?_
  rw [PowerSeries.coeff_derivative, map_sum]
  simp only [PowerSeries.coeff_C_mul, w731897, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk]
  rw [w201107, Function.iterate_succ_apply, w566881, w414711]
  simp only [w638697, w201107, Finset.smul_sum, Finset.sum_mul]
  refine sum_congr rfl fun a _ => ?_
  have hc : ((n : MvPolynomial σ L) + 1) = C ((n : L) + 1) := by simp
  have hn : (n.factorial : L) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have hs : ((n : L) + 1) * ((n + 1).factorial : L)⁻¹ = (n.factorial : L)⁻¹ := by
    rw [Nat.factorial_succ]; push_cast; field_simp
  rw [hc, mul_comm, ← smul_eq_C_mul, smul_smul, hs, mul_smul_comm]

theorem w929980 (d : σ → Derivation k L L) {p : MvPolynomial σ L} {n : ℕ}
    (hp : p.IsHomogeneous n) : (w347238 d p).IsHomogeneous (n + 1) := by
  rw [w030091]
  refine IsHomogeneous.sum _ _ _ fun a _ => ?_
  rw [add_comm]
  exact (isHomogeneous_X L a).mul (w749134 _ hp)

theorem w444624 (d : σ → Derivation k L L) (f : L) (n : ℕ) :
    (w201107 (w347238 d) n (C f)).IsHomogeneous n := by
  have h : ((w347238 d)^[n] (C f)).IsHomogeneous n := by
    induction n with
    | zero => exact isHomogeneous_C (σ := σ) f
    | succ n ih => rw [Function.iterate_succ_apply']; exact w929980 d ih
  have := (isHomogeneous_C (σ := σ) ((n.factorial : L)⁻¹)).mul h
  rwa [zero_add, ← smul_eq_C_mul] at this


theorem w915356 (d : σ → Derivation k L L) (hd : ∀ a, ∀ y ∈ F, d a y ∈ F) {f : L} (hf : f ∈ F) (n : ℕ) :
    w201107 (w347238 d) n (C f) ∈ (MvPolynomial.map (algebraMap F L)).range := by
  have hC : ∀ c ∈ F, (C c : MvPolynomial σ L) ∈ (MvPolynomial.map (algebraMap F L)).range :=
    fun c hc => ⟨C ⟨c, hc⟩, map_C _ _⟩
  have h : (w347238 d)^[n] (C f) ∈ (MvPolynomial.map (algebraMap F L)).range := by
    induction n with
    | zero => exact hC f hf
    | succ n ih =>
      rw [Function.iterate_succ_apply', w030091]
      refine Subring.sum_mem _ fun a _ => Subring.mul_mem _ ⟨X a, map_X _ _⟩ ?_
      rw [v467320]
      intro γ
      rw [w930784]
      exact hd a _ ((v467320 F _).1 ih γ)
  rw [w201107, smul_eq_C_mul]
  exact Subring.mul_mem _ (hC _ (inv_mem (natCast_mem F _))) h

end w597018


section Flow

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : v354052 k K} {ι : Type} [DecidableEq ι]
  (P : v499093 𝓑.D (𝓑.v185394 ⊕ ι))

theorem w438349 (j : 𝓑.v185394) (f : K) : P.x (.inl j) f ∈ P.v121055 (Set.range Sum.inl) :=
  IntermediateField.subset_adjoin _ _ (Set.mem_iUnion₂.2 ⟨.inl j, ⟨j, rfl⟩, f, rfl⟩)

theorem w522920 (d : Derivation k P.L P.L)
    (hd : ∀ j f, d (P.x (.inl j) f) ∈ P.v121055 (Set.range Sum.inl)) {y : P.L}
    (hy : y ∈ P.v121055 (Set.range Sum.inl)) : d y ∈ P.v121055 (Set.range Sum.inl) := by
  induction hy using IntermediateField.adjoin_induction with
  | mem y hy =>
    simp only [Set.mem_iUnion, Set.mem_range] at hy
    obtain ⟨_, ⟨j, rfl⟩, f, rfl⟩ := hy
    exact hd j f
  | algebraMap c => rw [Derivation.map_algebraMap]; exact zero_mem _
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | inv y hy h =>
    rw [Derivation.leibniz_inv, smul_eq_mul, neg_mul]
    exact neg_mem (mul_mem (pow_mem (inv_mem hy) 2) h)
  | mul y z hy hz h₁ h₂ =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hy h₂) (mul_mem hz h₁)

theorem w878377 (i : 𝓑.v185394 ⊕ ι) {y : P.L} (hy : y ∈ P.v121055 (Set.range Sum.inl)) :
    P.pd i y ∈ P.v121055 (Set.range Sum.inl) := by
  refine w522920 P _ (fun j f => ?_) hy
  rw [P.w981607]
  split_ifs with h
  · subst h; exact w438349 P j _
  · exact zero_mem _

theorem w171855 (a j : 𝓑.v185394) :
    (Matrix.of fun j b => v821038 P (.inl j) b)⁻¹ a j ∈ P.v121055 (Set.range Sum.inl) := by
  let M : Matrix 𝓑.v185394 𝓑.v185394 (P.v121055 (Set.range Sum.inl)) :=
    Matrix.of fun j b => ⟨v821038 P (.inl j) b, w438349 P j _⟩
  have hM : (Matrix.of fun j b => v821038 P (.inl j) b) = (algebraMap _ P.L).mapMatrix M := by ext; rfl
  rw [hM, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.smul_apply, RingHom.mapMatrix_apply,
    Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv', ← map_inv₀, ← map_mul]
  exact (M.det⁻¹ * M.adjugate a j).2

theorem w995638 (a : 𝓑.v185394) {y : P.L} (hy : y ∈ P.v121055 (Set.range Sum.inl)) :
    v239065 P a y ∈ P.v121055 (Set.range Sum.inl) := by
  simp only [v239065, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
  refine sum_mem fun j _ => ?_
  simp only [Derivation.coeFnAddMonoidHom_apply, Derivation.coe_smul, Pi.smul_apply, smul_eq_mul]
  exact mul_mem (w171855 P a j) (w878377 P _ hy)

theorem w751532 (e : ℕ) : v597120 P e ∈ P.v121055 (Set.range Sum.inl) :=
  prod_mem fun j _ => sub_mem (natCast_mem _ e) (w438349 P j _)

end Flow

end w855826

open w855826 in
theorem w721191 : w855826 := by
  intro k K _ _ _ 𝓑 ι _ P
  refine ⟨⟨w731897 (w347238 (v239065 P)), fun f m => w087815 _ f m,
    fun f => w545545 (v239065 P) f⟩, fun e D => ⟨?_, fun β => ?_⟩⟩
  · exact w551871 (fun m => w444624 (v239065 P) _ m) D
  · have hf : v597120 P e / v597120 P 0 ∈ P.v121055 (Set.range Sum.inl) := div_mem (w751532 P e) (w751532 P 0)
    exact (v467320 _ _).1
      (w248194 _ (fun m => w915356 _ (v239065 P) (fun a _ hy => w995638 P a hy) hf m) D) β

end w387988.w897473
