import P.M85750
import P.M90441

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.v896959 (w168457)
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w927159 w093005 w885182)

namespace w382143

section w474616
variable {F : Type} [Field F] [NumberField F]

theorem w110823 {x : 𝓞 F} (hx : house (x : F) ≤ 1) : w168457 x = 0 := by
  simp [w168457, max_eq_left hx]

theorem w047296 {x : 𝓞 F} (hx : x = 0 ∨ x = 1 ∨ x = -1) : w168457 x = 0 := by
  apply w110823
  rcases hx with rfl | rfl | rfl
  · have h := house_intCast (K := F) 0
    simp at h
    simp [h]
  · have h := house_intCast (K := F) 1
    simp at h
    simp [h]
  · have h := house_intCast (K := F) (-1)
    simp at h
    simp [h]

theorem w699116 (x : 𝓞 F) : 0 ≤ w168457 x := Real.log_nonneg (le_max_left _ _)

end w474616

section Weights
variable {ι : Type}

theorem w002612 (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) : w927159 n k τ l ≤
    (n + 1) * k ^ 2 := by
  unfold w927159 w582906
  apply Nat.ceil_le.mpr
  push_cast
  have h1 := (hτ l).2
  have h2 : (0 : ℝ) ≤ (n + 1) * k ^ 2 := by positivity
  nlinarith

theorem w803614 (w : ι → ℕ) (K : ℕ) (hw : ∀ l, w l ≤ K) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ K * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm K]
  exact Nat.mul_le_mul_left _ (hw l)

end Weights

section w504285
variable {ι : Type} {s : ℕ}

def w751275 (a : ι →₀ ℕ) (e : ℕ) : w056039 ι Unit s →₀ ℕ :=
  Finsupp.mapDomain Sum.inl a + Finsupp.single (w568198 : w056039 ι Unit s) e

theorem w303425 (a : ι →₀ ℕ) (e : ℕ) (l : ι) : w751275 (s := s) a e (Sum.inl l) = a l := by
  simp [w751275, Finsupp.mapDomain_apply_of_injective Sum.inl_injective, w568198]

theorem w950459 (a : ι →₀ ℕ) (e : ℕ) :
    ((w751275 (s := s) a e).sum fun _ e => e) = (a.sum fun _ e => e) + e := by
  unfold w751275
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]

theorem w189298 (w : ι → ℕ) (E : ℕ) {a b : ι →₀ ℕ}
    (h : w751275 (s := s) a (E - Finsupp.weight w a) = w751275 (s := s) b (E - Finsupp.weight w b)) :
        a = b := by
  ext l
  rw [← w303425 (s := s) a (E - Finsupp.weight w a) l, h, w303425]

theorem w109426 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R)
    (b : w056039 ι Unit s →₀ ℕ) :
    (w195741 (s := s) w E U).coeff b = 0 ∨ ∃ a, (w195741 (s := s) w E U).coeff b = U.coeff a := by
  classical
  have hsum : (w195741 (s := s) w E U).coeff b =
      ∑ a ∈ U.support, if w751275 (s := s) a (E - Finsupp.weight w a) = b then U.coeff a else 0 := by
    unfold w195741
    rw [coeff_sum]
    simp only [coeff_monomial, w751275]
    exact Finset.sum_congr rfl fun a _ => by congr
  rw [hsum]
  by_cases h : ∃ a ∈ U.support, w751275 (s := s) a (E - Finsupp.weight w a) = b
  · obtain ⟨a, ha, hab⟩ := h
    right
    refine ⟨a, ?_⟩
    rw [Finset.sum_eq_single_of_mem a ha (fun a' _ w713276 => by
      rw [ite_eq_right_iff]
      intro h'
      exact (w713276 (w189298 w E (h'.trans hab.symm))).elim),
      ite_eq_left_iff.mpr fun h' => (h' hab).elim]
  · left
    refine Finset.sum_eq_zero fun a ha => by
      rw [ite_eq_right_iff]
      intro h'
      exact (h ⟨a, ha, h'⟩).elim

theorem w218360 {R : Type} [CommSemiring R] (w : ι → ℕ) (E D : ℕ) (U : MvPolynomial ι R)
    (hU : U.totalDegree ≤ D) : (w195741 (s := s) w E U).totalDegree ≤ D + E := by
  unfold w195741
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  refine (totalDegree_monomial_le _ _).trans ?_
  change ((w751275 (s := s) a (E - Finsupp.weight w a)).sum fun _ e => e) ≤ D + E
  rw [w950459]
  exact Nat.add_le_add ((le_totalDegree ha).trans hU) (Nat.sub_le _ _)

end w504285

section Small
variable {σ R : Type} [CommRing R]

theorem w208885 (v : σ) : (X v : MvPolynomial σ R).totalDegree ≤ 1 := by
  refine (totalDegree_monomial_le _ _).trans ?_
  simp [Finsupp.sum_single_index]

theorem w230066 (a b : σ) : (X a * X b : MvPolynomial σ R).totalDegree ≤ 2 :=
  (totalDegree_mul _ _).trans (Nat.add_le_add (w208885 a) (w208885 b))

theorem w363998 (a b : σ) :
    (X a * X b : MvPolynomial σ R) = monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

theorem w968311 (v a b : σ) (hva : v ≠ a) (hvb : v ≠ b) (m : σ →₀ ℕ) :
    (X v - X a * X b : MvPolynomial σ R).coeff m = 0 ∨
        (X v - X a * X b : MvPolynomial σ R).coeff m = 1 ∨
      (X v - X a * X b : MvPolynomial σ R).coeff m = -1 := by
  classical
  have w713276 : Finsupp.single v 1 ≠ Finsupp.single a 1 + Finsupp.single b 1 := by
    intro h
    have := congrArg (fun f => f v) h
    simp [Ne.symm hva, Ne.symm hvb] at this
  rw [w363998, MvPolynomial.coeff_sub, coeff_X, coeff_monomial]
  split_ifs with h1 h2 h2
  · exact absurd (h1.trans h2.symm) w713276
  · simp
  · simp
  · simp

theorem w302502 (c t d a : σ) (hcd : c ≠ d) (hca : c ≠ a) (m : σ →₀ ℕ) :
    (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 0 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = 1 ∨
      (X c * X t + X d * X a - 1 : MvPolynomial σ R).coeff m = -1 := by
  classical
  have h12 : Finsupp.single c 1 + Finsupp.single t 1 ≠ Finsupp.single d 1 + Finsupp.single a 1 := by
    intro h
    have := congrArg (fun f => f c) h
    simp [Finsupp.single_apply, Ne.symm hcd, Ne.symm hca] at this
  have h1 : Finsupp.single c 1 + Finsupp.single t 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f c) h
    simp at this
  have h2 : Finsupp.single d 1 + Finsupp.single a 1 ≠ 0 := by
    intro h
    have := congrArg (fun f => f d) h
    simp at this
  rw [w363998, w363998, MvPolynomial.coeff_sub, MvPolynomial.coeff_add, coeff_monomial,
      coeff_monomial,
    MvPolynomial.coeff_one]
  split_ifs with e1 e2 w694113 w694113 e2 w694113 w694113
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans e2.symm) h12
  · exact absurd (e1.trans w694113.symm) h1
  · simp
  · exact absurd (e2.trans w694113.symm) h2
  · simp
  · simp
  · simp

end Small

section Slow
variable {F : Type} [Field F] [NumberField F] {σ : Type}

theorem w939514 (K Q : ℕ) (J : ℝ) (P : MvPolynomial σ (𝓞 F)) (hK : 2 ≤ K) (w513829 : 0 ≤ J)
    (hP : P.totalDegree ≤ 2) (hc : ∀ m, P.coeff m = 0 ∨ P.coeff m = 1 ∨ P.coeff m = -1) :
        w837088 K Q J P := by
  refine ⟨hP.trans hK, fun m => ?_⟩
  rw [w047296 (hc m), mul_zero]
  exact w513829

end Slow

theorem w301238 (n k : ℕ) (hk : 1 ≤ k) (hnk : n ≤ k) : k + (n + 1) * k ^ 2 * k ≤ w093005 k := by
  unfold w093005
  have h1 : k ≤ k ^ 8 := Nat.le_self_pow (by norm_num) k
  have h2 : (n + 1) * k ^ 2 * k ≤ 2 * k ^ 8 :=
    calc (n + 1) * k ^ 2 * k ≤ (2 * k) * k ^ 2 * k := by gcongr; omega
      _ = 2 * k ^ 4 := by ring
      _ ≤ 2 * k ^ 8 := by gcongr; omega
  omega

end w382143

open w382143 in
theorem w761780 : w879171 := by
  intro F _ _ ι κ n s k hn hnk w993658 Q' J ρ u τ w513829 hQ hτ hρ i
  have hk : 1 ≤ k := le_trans hn hnk
  have w890153 : (1 : ℝ) ≤ (w885182 k : ℝ) := by
    unfold w885182
    exact_mod_cast (by omega : 1 ≤ 4 * k)
  have hJ' : 0 ≤ (w885182 k : ℝ) * J := mul_nonneg (Nat.cast_nonneg _) w513829.le
  have hK : 2 ≤ w093005 k := by
    unfold w093005
    have : 1 ≤ k ^ 8 := Nat.one_le_pow _ _ hk
    omega
  rcases i with i | ⟨⟨j, f⟩, a⟩
  · show w837088 (w093005 k) Q' (w885182 k * J) (w195741 (s := s) (w927159 n k τ) (w479713 n k τ ρ i) (ρ i))
    have hE : w479713 n k τ ρ i ≤ (n + 1) * k ^ 2 * k := by
      unfold w479713
      refine Finset.sup_le fun b hb => ?_
      exact (w803614 _ _ (w002612 n k τ hτ) b).trans
        (Nat.mul_le_mul_left _ ((le_totalDegree hb).trans (hρ i).1))
    refine ⟨(w218360 _ _ k _ (hρ i).1).trans ?_, fun b => ?_⟩
    · exact (Nat.add_le_add_left hE k).trans (w301238 n k hk hnk)
    · rcases w109426 (s := s) (w927159 n k τ) (w479713 n k τ ρ i) (ρ i) b with h | ⟨c, h⟩
      · rw [h, w047296 (Or.inl rfl), mul_zero]
        exact hJ'
      · rw [h]
        have w894379 : (Q' : ℝ) ≤ w993658 := by exact_mod_cast (by omega : Q' ≤ w993658)
        calc (Q' : ℝ) * w168457 ((ρ i).coeff c) ≤ w993658 * w168457 ((ρ i).coeff c) :=
              mul_le_mul_of_nonneg_right w894379 (w699116 _)
          _ ≤ J := (hρ i).2 c
          _ ≤ w885182 k * J := le_mul_of_one_le_left w513829.le w890153
  · fin_cases a
    · show w837088 (w093005 k) Q' (w885182 k * J) (X (Sum.inl (u j)) - X (w147868 j f 0) * X (w147868 j f 1))
      refine w939514 _ _ _ _ hK hJ' ?_
          (w968311 _ _ _ (by simp [w147868]) (by simp [w147868]))
      exact (totalDegree_sub _ _).trans (max_le ((w208885 _).trans (by norm_num))
        (w230066 _ _))
    · show w837088 (w093005 k) Q' (w885182 k * J) (X (w147868 j f 2) * X w568198 + X (w147868 j f 3) * X (w147868 j f 0) - 1)
      refine w939514 _ _ _ _ hK hJ' ?_
        (w302502 _ _ _ _ (by simp [w147868]) (by simp [w147868]))
      refine (totalDegree_sub _ _).trans (max_le ((totalDegree_add _ _).trans
        (max_le (w230066 _ _) (w230066 _ _))) ?_)
      rw [totalDegree_one]
      norm_num

end w439130.w906888.w735106

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.E.w735106 (w056039 w844196 w568198 w147868 w582906 w455204 w927159 w093005 w885182 w029735 w232697 w451514 w024830 w529005)

namespace w744744

section Hom
variable {ι : Type} {s : ℕ}

theorem w559202 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A]
    (x : ι → A) (T : A)
    (w : ι → ℕ) (a : ι →₀ ℕ) (c : R) :
    aeval (fun i => x i * T ^ w i) (monomial a c) =
        aeval x (monomial a c) * T ^ Finsupp.weight w a := by
  rw [aeval_monomial, aeval_monomial, Finsupp.prod, Finsupp.prod, Finsupp.weight_apply, Finsupp.sum]
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, smul_eq_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hs : ∑ i ∈ a.support, w i * a i = ∑ i ∈ a.support, a i * w i :=
    Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [hs]
  ring

theorem w132156 {R : Type} [CommSemiring R] (w : ι → ℕ) (E : ℕ) (U : MvPolynomial ι R) :
    w195741 (s := s) w E U = ∑ a ∈ U.support,
      rename Sum.inl (monomial a (U.coeff a)) * X
          (w568198 : w056039 ι Unit s) ^ (E - Finsupp.weight w a) := by
  unfold w195741
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [rename_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]

theorem w010793 {R A : Type} [CommSemiring R] [CommSemiring A] [Algebra R A] (w : ι → ℕ) (E : ℕ)
    (U : MvPolynomial ι R) (x : w056039 ι Unit s → A) (y : ι → A)
    (hx : ∀ i, x (Sum.inl i) = y i * x w568198 ^ w i)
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

def v779970 (n k q : ℕ) (J : ℝ) (τ : ι → ℝ) (z : ι → 𝓞 F) (u : ℕ → ι) (c : ℕ → 𝓞 F) :
    w056039 ι Unit s → F :=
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
    aeval (v779970 (s := s) n k q J τ z u c)
        (w195741 (s := s) (w927159 n k τ) (w479713 n k τ ρ i) (ρ i)) = 0 := by
  have hE : ∀ a ∈ (ρ i).support, Finsupp.weight (w927159 n k τ) a ≤ w479713 n k τ ρ i := fun a ha =>
    Finset.le_sup (f := fun a => Finsupp.weight (w927159 n k τ) a) ha
  rw [w010793 (w927159 n k τ) (w479713 n k τ ρ i) (ρ i) _ (fun l => (z l : F))
      (w355116 n k q J τ z u c) hE,
    v607540, hρ i]
  simp

theorem w612503 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (v779970 (s := s) n k q J τ z u c)
      (X (Sum.inl (u j)) - X (w147868 j () 0) * X (w147868 j () 1) :
          MvPolynomial (w056039 ι Unit s) (𝓞 F)) = 0 := by
  rw [map_sub, map_mul, aeval_X, aeval_X, aeval_X]
  simp [v779970, w696057, w859413, w147868]
  field_simp
  ring

theorem w843228 {n k q : ℕ} {J : ℝ} {τ : ι → ℝ} {z : ι → 𝓞 F} {u : ℕ → ι} {c : ℕ → 𝓞 F}
    (hq : (q : F) ≠ 0) (j : Fin s) :
    aeval (v779970 (s := s) n k q J τ z u c)
      (X (w147868 j () 2) * X w568198 + X (w147868 j () 3) * X (w147868 j () 0) - 1 :
          MvPolynomial (w056039 ι Unit s) (𝓞 F)) = 0 := by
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

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial NumberField
open w439130.E.w735106 (w582906 w927159)

namespace w050178

theorem w002612 {ι : Type} (n k : ℕ) (τ : ι → ℝ) (hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4) (l : ι) :
    w927159 n k τ l ≤ (n + 1) * k ^ 2 := by
  unfold w927159 w582906
  rw [Nat.ceil_le]
  have h := (hτ l).2
  push_cast
  nlinarith [(hτ l).1, show (0 : ℝ) ≤ ((n : ℝ) + 1) * (k : ℝ) ^ 2 by positivity]

theorem w035558 {ι : Type} (w : ι → ℕ) (C : ℕ) (hw : ∀ l, w l ≤ C) (a : ι →₀ ℕ) :
    Finsupp.weight w a ≤ C * a.sum fun _ e => e := by
  rw [Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [smul_eq_mul, mul_comm C]
  exact Nat.mul_le_mul_left _ (hw l)

end w050178

open w050178 in
theorem w744756 : w744728 := by
  intro F _ _ ι κ n k τ ρ R _ σ hτ w795580 i
  have hsub := support_map_subset σ (ρ i)
  refine ⟨?_, fun a ha => ?_, ?_⟩
  · exact Finset.sup_le fun a ha => (le_totalDegree (hsub ha)).trans (w795580 i)
  · exact Finset.le_sup (f := fun a => Finsupp.weight (w927159 n k τ) a) (hsub ha)
  · refine Finset.sup_le fun a ha => ?_
    calc Finsupp.weight (w927159 n k τ) a ≤ (n + 1) * k ^ 2 * a.sum fun _ e => e :=
          w035558 _ _ (w002612 n k τ hτ) a
      _ ≤ (n + 1) * k ^ 2 * k := Nat.mul_le_mul_left _ ((le_totalDegree ha).trans (w795580 i))
      _ = (n + 1) * k ^ 3 := by ring

end w439130.w906888.w735106

end

end

namespace w439130.w906888.w735106

theorem w664007 : w118186 := w917853 w692435 w067748 w233035

theorem w831082 : w316820 := w137577 w761780 w507718

theorem w101172 : w380016 := w192533 v878620 w744756

end w439130.w906888.w735106
