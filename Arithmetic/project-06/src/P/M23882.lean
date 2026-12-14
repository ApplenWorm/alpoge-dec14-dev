module
public import P.M95476
public import P.M03099
public import P.M52387

@[expose] public section

open w387988 UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace w461327.w926895
noncomputable section

variable {p : ℕ} [Fact p.Prime]

def v821038 (S : w892617 p → Prop) (m : ℕ) : ℕ × w892617 p →₀ ℚ :=
  ∑ X, if S X ∧ (m : ZMod p) = X.det then Finsupp.single (m, X) 1 else 0

theorem w607135 (S : w892617 p → Prop) (k m : ℕ) (X : w892617 p) :
    v821038 S k (m, X) = if k = m ∧ S X ∧ (m : ZMod p) = X.det then 1 else 0 := by
  rw [v821038, Finsupp.finsetSum_apply, Finset.sum_eq_single X]
  · by_cases h : k = m
    · subst h
      split_ifs <;> simp_all
    · split_ifs <;> simp_all
  · intro Y _ hY
    split_ifs <;> simp [hY]
  · simp

theorem w828289 {lam : (ℕ × w892617 p →₀ ℚ) →ₗ[ℚ] ℚ}
    (w605702 : ∀ P ∈ w431246 p ⊔ w367238 p, lam P = 0) (S : w892617 p → Prop) (m : ℕ) :
    (∑ X, if S X then w006719 lam m X else 0) = ((lam (v821038 S m) : ℝ) : ℂ) := by
  rw [v821038, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases h : (m : ZMod p) = X.det
  · by_cases h' : S X <;> simp [h, h', w006719]
  · have := w605702 _ (Submodule.mem_sup_right (Submodule.subset_span (Or.inl ⟨m, X, h, rfl⟩)))
    simp [h, w006719, this]

def v500975 (U : Sub p) (j : ℕ) : ℕ × w892617 p →₀ ℚ :=
  if j % 2 = 0 then v821038 (· ∈ U) (j / 2 + 1) else v821038 (w280460 U) (j / 2 + 1)
def w554853 (p i y j : ℕ) : ℝ := if j % 2 = 0 then w354588 y (j / 2 + 1) else w821038 p i y (j / 2 + 1)

theorem w544409 (U : Sub p) (k : ℕ) : v500975 U (2 * k) = v821038 (· ∈ U) (k + 1) := by simp [v500975]
theorem w473977 (U : Sub p) (k : ℕ) : v500975 U (2 * k + 1) = v821038 (w280460 U) (k + 1) := by
  rw [v500975, ite_eq_right (by omega)]; congr 1; omega
theorem w002080 (p i y k : ℕ) : w554853 p i y (2 * k) = w354588 y (k + 1) := by simp [w554853]
theorem w095197 (p i y k : ℕ) : w554853 p i y (2 * k + 1) = w821038 p i y (k + 1) := by
  rw [w554853, ite_eq_right (by omega)]; congr 1; omega

theorem w847149 {lam : (ℕ × w892617 p →₀ ℚ) →ₗ[ℚ] ℚ}
    (w605702 : ∀ P ∈ w431246 p ⊔ w367238 p, lam P = 0) {G : w892617 p → ℍ → ℂ}
    (hG : w427299 G (w006719 lam)) {i y : ℕ}
    (hi : i ≤ 4) (hy : 1 ≤ y) {U : Sub p} (hU : finrank (ZMod p) U = i) :
    HasSum (fun j => w554853 p i y j * (lam (v500975 U j) : ℝ))
      (-(lam (v821038 (· ∈ U) 0 + (y / p ^ (4 - i) : ℚ) • v821038 (w280460 U) 0) : ℝ)) := by
  obtain ⟨s, h1, h2⟩ := v748800 hG hi hy hU
  simp only [w828289 w605702] at h1 h2
  rw [← hasSum_nat_add_iff' 1] at h1 h2
  rw [← Complex.hasSum_ofReal]
  have h := HasSum.even_add_odd (f := fun j => ((w554853 p i y j * (lam (v500975 U j) : ℝ) : ℝ) : ℂ))
    (by simpa only [w544409, w002080, Complex.ofReal_mul] using h1)
    (by simpa only [w473977, w095197, Complex.ofReal_mul] using h2)
  convert h using 1
  simp [w354588, w821038]
  ring

theorem w100767 {A : Type*} [AddCommMonoid A] (f : ℕ → A) (M : ℕ) :
    ∑ j ∈ Finset.range (2 * M), f j = ∑ k ∈ Finset.range M, (f (2 * k) + f (2 * k + 1)) := by
  induction M with
  | zero => simp
  | succ M ih => rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

theorem w970788 (hL : w286646) (hT : w839573) [FiniteDimensional ℚ (w613433 p)]
    (w637352 : ∀ lam : (ℕ × w892617 p →₀ ℚ) →ₗ[ℚ] ℚ, (∀ P ∈ w431246 p ⊔ w367238 p, lam P = 0) →
      ∃ G, w427299 G (w006719 lam)) {i y : ℕ} (hi : i ≤ 4) (hy : 1 ≤ y) :
    ∃ (M : ℕ) (a b : ℕ → ℚ), p ^ 2 ≤ M ∧ a 0 = 1 ∧ b 0 = y / p ^ (4 - i) ∧ (∀ m, M < m → a m = 0 ∧ b m = 0) ∧
      (∀ m, 0 < m → m ≤ M → (w354588 y m / 2 ≤ a m ∧ a m ≤ 2 * w354588 y m) ∧
        w821038 p i y m / 2 ≤ b m ∧ b m ≤ 2 * w821038 p i y m) ∧
      ∀ U : Sub p, finrank (ZMod p) U = i → ∃ F P, w935269 F ∧ w288755 F P ∧
        ∀ (m : ℕ) X, (m : ZMod p) = X.det →
          P (m, X) = (if X ∈ U then a m else 0) + if w280460 U X then b m else 0 := by
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hy0 : (0 : ℝ) < y := by exact_mod_cast hy
  have : Finite (Sub p) := Finite.of_injective _ SetLike.coe_injective
  let I := {U : Sub p // finrank (ZMod p) U = i}
  have : Fintype I := Fintype.ofFinite _
  let mk := (w431246 p ⊔ w367238 p).mkQ
  have hpos : ∀ j, 0 < w554853 p i y j := fun j => by
    unfold w554853 w354588 w821038
    split_ifs <;> positivity
  obtain ⟨m₀, hm₀, ⟨M, hM⟩, w, hw, hrel⟩ := hT (I → w613433 p)
    (fun U => mk (v821038 (· ∈ U.1) 0 + (y / p ^ (4 - i) : ℚ) • v821038 (w280460 U.1) 0)) (fun j U => mk (v500975 U.1 j))
    (w554853 p i y) hpos (fun f => by
      have e : ∀ v : I → w613433 p, (f v : ℝ) = ∑ U, (f (Pi.single U (v U)) : ℝ) := fun v => by
        conv_lhs => rw [← Finset.univ_sum_single v, map_sum]
        push_cast; rfl
      rw [e, ← Finset.sum_neg_distrib]
      conv => enter [1, j]; rw [e, Finset.mul_sum]
      refine hasSum_sum fun U _ => ?_
      have w605702 : ∀ P ∈ w431246 p ⊔ w367238 p,
          (f ∘ₗ LinearMap.single ℚ (fun _ : I => w613433 p) U ∘ₗ mk) P = 0 := fun P hP => by
        have : mk P = 0 := (Submodule.Quotient.mk_eq_zero _).2 hP
        simp [this]
      obtain ⟨G, hG⟩ := w637352 _ w605702
      exact w847149 w605702 hG hi hy U.2) (2 * p ^ 2) 2 (by norm_num)
  refine ⟨M, fun m => if m = 0 then 1 else if m ≤ M then w (2 * (m - 1)) else 0,
    fun m => if m = 0 then y / p ^ (4 - i) else if m ≤ M then w (2 * (m - 1) + 1) else 0, ?_, by simp, by simp,
    fun m hm => ?_, fun m hm hmM => ?_, fun U hU => ?_⟩
  · generalize p ^ 2 = x at hm₀ ⊢
    omega
  · have h1 : m ≠ 0 := by omega
    have h2 : ¬ m ≤ M := by omega
    simp [h1, h2]
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h1 := hw (2 * k) (by omega)
    have h2 := hw (2 * k + 1) (by omega)
    have h3 := hpos (2 * k)
    have h4 := hpos (2 * k + 1)
    rw [w002080] at h1 h3
    rw [w095197] at h2 h4
    simp only [Nat.succ_ne_zero, hmM, ite_true, ite_false, Nat.add_sub_cancel]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [h1.1, h1.2, h2.1, h2.2]
  · set P : ℕ × w892617 p →₀ ℚ := v821038 (· ∈ U) 0 + (y / p ^ (4 - i) : ℚ) • v821038 (w280460 U) 0 +
      ∑ k ∈ Finset.range M, (w (2 * k) • v821038 (· ∈ U) (k + 1) + w (2 * k + 1) • v821038 (w280460 U) (k + 1)) with hP
    have hmem : P ∈ w431246 p ⊔ w367238 p := by
      have h := congrFun hrel ⟨U, hU⟩
      rw [hM, w100767] at h
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, w544409, w473977, Pi.zero_apply] at h
      rw [← Submodule.Quotient.mk_eq_zero]
      change mk P = 0
      rw [← h, hP, map_add mk _ (Finset.sum _ _), map_sum]
      simp only [map_add, map_smul]
    have w557112 : ∀ X : w892617 p, (-X).det = X.det := fun X => by simp [Matrix.det_neg]
    obtain ⟨F, hF, w190408⟩ := w635276 hL (P := P) (fun m X => by
        simp only [hP, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, w607135, w557112,
          w478273, neg_mem_iff])
      (fun m X w713276 => by
        by_contra hc
        apply w713276
        simp [hP, w607135, hc]) hmem
    refine ⟨F, P, hF, w190408, fun m X hX => ?_⟩
    simp only [hP, Finsupp.add_apply, Finsupp.finsetSum_apply, Finsupp.smul_apply, w607135, hX, and_true,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    rcases m with _ | k
    · simp
    · by_cases h1 : X ∈ U <;> by_cases h2 : w280460 U X <;> by_cases h3 : k < M <;>
        simp [h1, h2, h3, Finset.sum_add_distrib]

end
end w461327.w926895
