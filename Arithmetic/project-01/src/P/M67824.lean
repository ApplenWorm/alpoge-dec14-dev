import P.M20832

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w455204 w927159 w093005 w885182 w029735 w232697 w451514 w024830 w529005)

namespace w744744

section Hom
variable {ι : Type} {s : ℕ}

theorem w559202 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (x : ι → A) (T : A)
    (w : ι → ℕ) (a : ι →₀ ℕ) (c : R) :
    aeval (fun i => x i * T ^ w i) (monomial a c) = aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem w132156 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    w195741 (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X (w568198 : w056039 ι Unit s) ^ (E - Finsupp.weight w a) := by
  unfold w195741
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem w010793 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (x : w056039 ι Unit s → A) (y : ι → A) (hx : ∀ i, x (Sum.inl i) = y i * x w568198 ^ w i)
    (hE : ∀ a ∈ U.support, Finsupp.weight w a ≤ E) :
    aeval x (w195741 (s := s) w E U) = x w568198 ^ E * aeval y U := by
  have hxl : x ∘ Sum.inl = fun i => y i * x w568198 ^ w i := funext hx
  conv_rhs => rw [U.as_sum]
  rw [w132156, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [map_mul, map_pow, aeval_X, aeval_rename, hxl, w559202, mul_assoc, ← pow_add,
    Nat.add_sub_cancel' (hE a ha), mul_comm]

end Hom

section Field
variable {F : Type} [Field F] [NumberField F] {ι κ : Type} {s : ℕ}

omit [NumberField F] in
theorem v607540 (z : ι → 𝓞 F) (U : MvPolynomial ι (𝓞 F)) :
    aeval (fun i => (z i : F)) U = ((eval z U : 𝓞 F) : F) := by
  have h := aeval_algebraMap_apply F z U
  rw [← coe_aeval_eq_eval]
  exact h

def v779970 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) : w056039 ι Unit s → F :=
  fun l => (w696057 n k q J z u c l : F) / (q : F) ^ w859413 n k q J τ z u l

theorem w025883 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    v779970 (s := s) n k q J τ z u c w568198 = 1 / (q : F) ^ w529005 n k q J := by
  simp [v779970, w696057, w859413, w568198]

theorem w355116 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) (l : ι) :
    v779970 (s := s) n k q J τ z u c (Sum.inl l) =
      (z l : F) * v779970 (s := s) n k q J τ z u c w568198 ^ w927159 n k τ l := by
  rw [w025883, div_pow, one_pow, mul_one_div, ← pow_mul]
  rfl

theorem w257900 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    {ρ : κ → MvPolynomial ι (𝓞 F)} (hρ : ∀ i, eval z (ρ i) = 0) (i : κ) :
    aeval (v779970 (s := s) n k q J τ z u c) (w195741 (s := s) (w927159 n k τ) (w479713 n k τ ρ i) (ρ i)) = 0 := by
  have hE : ∀ a ∈ (ρ i).support, Finsupp.weight (w927159 n k τ) a ≤ w479713 n k τ ρ i := fun a ha =>
    Finset.le_sup (f := fun a => Finsupp.weight (w927159 n k τ) a) ha
  rw [w010793 (w927159 n k τ) (w479713 n k τ ρ i) (ρ i) _ (fun l => (z l : F)) (w355116 n k q J τ z u c) hE,
    v607540, hρ i]
  simp

theorem w612503 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (v779970 (s := s) n k q J τ z u c)
      (X (Sum.inl (u j)) - X (w147868 j () 0) * X (w147868 j () 1) : MvPolynomial (w056039 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_mul, aeval_X, aeval_X, aeval_X]
  simp [v779970, w696057, w859413, w147868]
  field_simp
  ring

theorem w843228 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (v779970 (s := s) n k q J τ z u c)
      (X (w147868 j () 2) * X w568198 + X (w147868 j () 3) * X (w147868 j () 0) - 1 : MvPolynomial (w056039 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_add, map_mul, map_mul, aeval_X, aeval_X, aeval_X, aeval_X, map_one, w025883]
  simp [v779970, w696057, w859413, w147868]
  field_simp
  ring

end Field

end w744744

open w744744 in
theorem w507718 : w084592 := by
  intro F _ _ ι κ n s k J z ρ u τ q c hq hρ
  have w190203 : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun i => ?_, fun j hj => ?_⟩
  · change aeval (v779970 n k q J τ z u c) (w126728 n k τ (w479713 n k τ ρ) ρ u i) = 0
    rcases i with i | ⟨⟨j, f⟩, a⟩
    · exact w257900 hρ i
    · cases f
      fin_cases a
      · exact w612503 w190203 j
      · exact w843228 w190203 j
  · simp only [w829441, w024830, hj, ↓reduceDIte]
    rfl

end w439130.w906888.w735106
