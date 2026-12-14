import P.M36082
import P.M63986
import P.M29982
import P.M62079
import P.M27501
import P.M34972

noncomputable section

open MvPolynomial w439130.V NumberField Module Height

namespace w439130.w733592.w973880

open w439130.w733592 w439130.w733592.w753478

section w262670

variable {F E : Type} [Field F] [Field E]

theorem w390056 (z : v294081 F E) : z.val 0 = 0 := by
  rw [w557432 z z.A.zero_mem]
  exact map_zero z.φ

theorem w222077 {π : v294081 F E} (hπ : w399005 π) {a : F} (ha : a ∈ π.A) (h0 : π.val a ≠ 0) :
    a⁻¹ ∈ π.A ∧ π.val a⁻¹ = (π.val a)⁻¹ := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (w390056 π)
  rcases hπ a⁻¹ with h | ⟨h1, h2⟩
  · refine ⟨h, ?_⟩
    have hm := v939105 π ha h
    rw [mul_inv_cancel₀ ha0, v511997] at hm
    exact (eq_inv_of_mul_eq_one_right hm.symm)
  · rw [inv_inv] at h2
    exact absurd h2 h0

theorem v082918 {α : Type} (z : v294081 F E) (s : Finset α) (c : α → F) (hc : ∀ x ∈ s, c x ∈ z.A) :
    (∑ x ∈ s, c x) ∈ z.A ∧ z.val (∑ x ∈ s, c x) = ∑ x ∈ s, z.val (c x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [z.A.zero_mem, w390056]
  | insert x s hx ih =>
    have hcx : c x ∈ z.A := hc x (Finset.mem_insert_self x s)
    have ih' := ih fun y hy => hc y (Finset.mem_insert_of_mem hy)
    rw [Finset.sum_insert hx, Finset.sum_insert hx]
    exact ⟨z.A.add_mem hcx ih'.1, by rw [v854966 z hcx ih'.1, ih'.2]⟩

variable [CharZero E]

theorem w667118 [CharZero F] {π : v294081 F E} (hπ : w399005 π) (q : ℚ) : (q : F) ∈ π.A ∧ π.val q = q := by
  have hint : ∀ m : ℤ, (m : F) ∈ π.A ∧ π.val m = m := fun m => by
    have hm : (m : F) ∈ π.A := intCast_mem π.A m
    refine ⟨hm, ?_⟩
    rw [w557432 π hm]
    have : (⟨(m : F), hm⟩ : π.A) = (m : π.A) := Subtype.ext (by simp)
    rw [this, map_intCast]
  obtain ⟨hd, w672845⟩ := hint q.den
  have w579870 : π.val ((q.den : ℤ) : F) ≠ 0 := by
    rw [w672845]
    exact_mod_cast q.den_nz
  obtain ⟨hdi, w157548⟩ := w222077 hπ hd w579870
  obtain ⟨hn, w867565⟩ := hint q.num
  have hq : (q : F) = (q.num : F) * ((q.den : ℤ) : F)⁻¹ := by
    rw [← div_eq_mul_inv, Rat.cast_def]
    push_cast
    rfl
  rw [hq]
  refine ⟨π.A.mul_mem hn hdi, ?_⟩
  rw [v939105 π hn hdi, w867565, w157548, w672845, ← div_eq_mul_inv]
  push_cast
  exact_mod_cast (Rat.num_div_den q)

end w262670

section w260402

theorem w720167 {E : Type} [Field E] [NumberField E] (q : ℚ) : (q.den : ℝ) ≤ mulHeight₁ (q : E) := by
  obtain ⟨m, hm, hle, hint⟩ := NumberField.exists_nat_le_mulHeight₁ (q : E)
  have h1 : IsIntegral ℤ ((m : ℚ) * q) := by
    have : IsIntegral ℤ (algebraMap ℚ E ((m : ℚ) * q)) := by simpa using hint
    exact isIntegral_algebraMap_iff.mp this
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp h1
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hq : q = Rat.divInt z m := by
    rw [Rat.divInt_eq_div]
    push_cast
    rw [eq_intCast] at hz
    rw [hz]
    field_simp
  have hd : (q.den : ℤ) ∣ m := hq ▸ Rat.den_dvd z m
  have : q.den ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (by exact_mod_cast hd)
  calc (q.den : ℝ) ≤ m := by exact_mod_cast this
    _ ≤ _ := hle

theorem w664093 {E : Type} [Field E] [NumberField E] (q : ℚ) :
    logHeight₁ q ≤ logHeight₁ (algebraMap ℚ E q) := by
  have h1 := w720167 (E := E) q
  have h2 : (q.num.natAbs : ℝ) ≤ mulHeight₁ (q : E) := by
    rcases eq_or_ne q 0 with rfl | w190203
    · simp
    · have := w720167 (E := E) q⁻¹
      rwa [Rat.cast_inv, mulHeight₁_inv, Rat.den_inv_of_ne_zero w190203] at this
  rw [logHeight₁, logHeight₁, Rat.mulHeight₁_eq_max, eq_ratCast]
  apply Real.log_le_log
  · have : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
    exact lt_of_lt_of_le this (by push_cast; exact le_max_right _ _)
  · push_cast
    exact max_le (by exact_mod_cast h2) (by exact_mod_cast h1)

end w260402

section Values

variable {F E : Type} [Field F] [Field E]

theorem w300251 (z : v294081 F E) {a : F} (ha : a ∈ z.A) (j : ℕ) : a ^ j ∈ z.A ∧ z.val (a ^ j) = z.val a ^ j := by
  induction j with
  | zero => exact ⟨by rw [pow_zero]; exact z.A.one_mem, by simp [v511997]⟩
  | succ j ih =>
    rw [pow_succ, pow_succ]
    exact ⟨z.A.mul_mem ih.1 ha, by rw [v939105 z ih.1 ha, ih.2]⟩

variable [CharZero F] [CharZero E]

theorem w547705 {π : v294081 F E} (hπ : w399005 π) {r : ℕ} {t : Fin r → F} {t₀ : Fin r → ℚ}
    (ht : ∀ j, t j ∈ π.A ∧ π.val (t j) = t₀ j) (R : MvPolynomial (Fin r) ℚ) :
    MvPolynomial.aeval t R ∈ π.A ∧ π.val (MvPolynomial.aeval t R) = (MvPolynomial.eval t₀ R : E) := by
  obtain ⟨h1, h2⟩ := w958761 π (w667118 hπ) t (fun j => (ht j).1) R
  refine ⟨h1, ?_⟩
  rw [h2]
  simp only [fun j => (ht j).2]
  clear h1 h2
  induction R using MvPolynomial.induction_on with
  | C q => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp]

theorem w653521 {π : v294081 F E} (hπ : w399005 π) {r n : ℕ} {t : Fin r → F} {t₀ : Fin r → ℚ}
    (ht : ∀ j, t j ∈ π.A ∧ π.val (t j) = t₀ j) {θ : F} (hθ : θ ∈ π.A) (a : Fin n → MvPolynomial (Fin r) ℚ)
    (b : MvPolynomial (Fin r) ℚ) (hb : MvPolynomial.eval t₀ b ≠ 0) :
    (∑ j, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) ∈ π.A ∧
      π.val (∑ j, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) =
        ∑ j, ((MvPolynomial.eval t₀ (a j) / MvPolynomial.eval t₀ b : ℚ) : E) * π.val θ ^ (j : ℕ) := by
  obtain ⟨hb1, hb2⟩ := w547705 (E := E) hπ ht b
  have w055743 : π.val (MvPolynomial.aeval t b) ≠ 0 := by
    rw [hb2]
    exact_mod_cast hb
  obtain ⟨hi1, w264240⟩ := w222077 hπ hb1 w055743
  have w220495 : ∀ j : Fin n, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ) ∈ π.A ∧
      π.val (MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ)) =
        ((MvPolynomial.eval t₀ (a j) / MvPolynomial.eval t₀ b : ℚ) : E) * π.val θ ^ (j : ℕ) := fun j => by
    obtain ⟨w350689, w158765⟩ := w547705 (E := E) hπ ht (a j)
    obtain ⟨hp1, hp2⟩ := w300251 π hθ j
    rw [div_eq_mul_inv]
    have hq : MvPolynomial.aeval t (a j) * (MvPolynomial.aeval t b)⁻¹ ∈ π.A := π.A.mul_mem w350689 hi1
    refine ⟨π.A.mul_mem hq hp1, ?_⟩
    rw [v939105 π hq hp1, v939105 π w350689 hi1, w158765, w264240, hb2, hp2]
    push_cast
    rw [div_eq_mul_inv]
  obtain ⟨hs1, w344415⟩ := v082918 π Finset.univ _ fun j _ => (w220495 j).1
  exact ⟨hs1, by rw [w344415]; exact Finset.sum_congr rfl fun j _ => (w220495 j).2⟩

end Values

end w439130.w733592.w973880

namespace w439130.w733592

open w973880 w753478 Polynomial

theorem w283784 : w288496 := by
  intro w445687 w266954 F ι _ _ _ r t C hFG hT
  classical
  obtain ⟨θ, P, u, v, ρ, w295639, hirr, w795580, w432456, hadj, hρ, huv, hrep⟩ := w212412 hFG hT
  obtain ⟨A1, w971503, hB1, w534171⟩ := w815920 P.natDegree
  obtain ⟨A2, w643057, w347809, w098450⟩ := w995688 P w295639 w795580
  obtain ⟨D, K, hD, w121828⟩ := w706114 P w295639
  choose a b hb hx using hrep
  have w835976 : ∀ c : MvPolynomial (Fin r) ℚ, c ≠ 0 → MvPolynomial.aeval t c ≠ 0 := fun c hc h0 =>
    hc (hT.1 (by rw [h0, map_zero]))
  have w543707 : ∀ c : MvPolynomial (Fin r) ℚ, c ≠ 0 →
      algebraMap (MvPolynomial (Fin r) ℚ) (FractionRing (MvPolynomial (Fin r) ℚ)) c ≠ 0 := fun c hc =>
    (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hc
  let coord : (ι → F) → (ι × Fin P.natDegree → FractionRing (MvPolynomial (Fin r) ℚ)) := fun σ p =>
    algebraMap _ _ (a (σ p.1) p.2) / algebraMap _ _ (b (σ p.1))
  have w789555 : ∀ (x : F) (a' : Fin P.natDegree → MvPolynomial (Fin r) ℚ) (b' : MvPolynomial (Fin r) ℚ), b' ≠ 0 →
      (∀ j, algebraMap _ (FractionRing (MvPolynomial (Fin r) ℚ)) (a x j) / algebraMap _ _ (b x) *
        algebraMap _ _ b' = algebraMap _ _ (a' j)) →
      x = ∑ j, MvPolynomial.aeval t (a' j) / MvPolynomial.aeval t b' * θ ^ (j : ℕ) := by
    intro x a' b' hb' h
    rw [hx x]
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have h1 := h j
    rw [div_mul_eq_mul_div, div_eq_iff (w543707 _ (hb x)), ← map_mul, ← map_mul] at h1
    have h2 := congrArg (MvPolynomial.aeval t) (IsFractionRing.injective _ _ h1)
    simp only [map_mul] at h2
    rw [div_eq_div_iff (w835976 _ (hb x)) (w835976 _ hb')]
    exact h2
  have hinj : Function.Injective coord := by
    intro σ σ' h
    funext i
    refine (w789555 (σ i) (a (σ' i)) (b (σ' i)) (hb _) fun j => ?_).trans (hx (σ' i)).symm
    have hij := congrFun h (i, j)
    simp only [coord] at hij
    rw [hij, div_mul_cancel₀ _ (w543707 _ (hb _))]
  let n := P.natDegree
  let N : ℕ := n ^ n
  let w145145 : ℝ := ∑ e ∈ Finset.range (N + 1), |C e|
  let w859874 : ℝ := 2 * N * Real.log N + 2 * N * (n * n) * Real.log (1 + n) + 2 * N * (n * n) * |K|
  let w016332 : ℝ := N * |A1| + w971503 * n * (N * |A2| + w643057 * N + w145145 * (1 + w859874 + N))
  refine ((w266954 r (ι × Fin P.natDegree) ρ w016332 hρ).preimage hinj.injOn).subset ?_
  intro σ hσ
  rw [Set.mem_ofPred_eq] at hσ
  rw [Set.mem_preimage, Set.mem_ofPred_eq]
  intro a' b' t0 hab w713276 p
  obtain ⟨i0, w271445⟩ := p
  let w881323 : Fin r → ℚ := fun j => (t0 j : ℚ)
  have w401770 : MvPolynomial.eval w881323 ρ ≠ 0 := fun h0 => w713276 (by rw [map_mul]; exact mul_eq_zero_of_left h0 _)
  have w055743 : MvPolynomial.eval w881323 b' ≠ 0 := fun h0 => w713276 (by rw [map_mul]; exact mul_eq_zero_of_right _ h0)
  have w878976 : b' ≠ 0 := fun h0 => w055743 (by rw [h0, map_zero])
  have w628644 : ∀ i, σ i = ∑ j, MvPolynomial.aeval t (a' (i, j)) / MvPolynomial.aeval t b' * θ ^ (j : ℕ) :=
    fun i => w789555 (σ i) (fun j => a' (i, j)) b' w878976 fun j => hab (i, j)

  let f : Polynomial ℚ := P.map (MvPolynomial.eval w881323)
  have w864983 : f.Monic := w295639.map _
  have w547617 : f.natDegree = n := w295639.natDegree_map _
  have w457979 : f.Separable := by
    have h := congrArg (Polynomial.map (MvPolynomial.eval w881323)) huv
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map] at h
    refine ⟨Polynomial.C (MvPolynomial.eval w881323 ρ)⁻¹ * u.map (MvPolynomial.eval w881323),
      Polynomial.C (MvPolynomial.eval w881323 ρ)⁻¹ * v.map (MvPolynomial.eval w881323), ?_⟩
    rw [mul_assoc, mul_assoc, ← mul_add, h, ← Polynomial.C_mul, inv_mul_cancel₀ w401770, Polynomial.C_1]
  let E := f.SplittingField
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have : NumberField E := ⟨⟩
  have hcard : Fintype.card (f.rootSet E) = n := by
    rw [Polynomial.card_rootSet_eq_natDegree w457979 (Polynomial.SplittingField.splits f), w547617]
  let e : Fin n ≃ f.rootSet E := (Fintype.equivFinOfCardEq hcard).symm
  let rk : Fin n → E := fun k => (e k : E)
  have w165958 : Function.Injective rk := Subtype.val_injective.comp e.injective
  have w947049 : ∀ k, Polynomial.aeval (rk k) f = 0 := fun k => (Polynomial.mem_rootSet.mp (e k).2).2
  have w225198 : ∀ k, ∃ π : v294081 F E, w399005 π ∧ θ ∈ π.A ∧ π.val θ = rk k ∧
      ∀ i, t i ∈ π.A ∧ π.val (t i) = w881323 i := fun k =>
    w445687 F E r t θ P w881323 (rk k) hT.1 hadj w295639 hirr w432456 (w947049 k)
      (w457979.aeval_derivative_ne_zero (w947049 k))
  choose π hπ w211035 w212091 ht using w225198
  have w107972 : ∀ k i, σ i ∈ (π k).A ∧ (π k).val (σ i) =
      ∑ j, ((MvPolynomial.eval w881323 (a' (i, j)) / MvPolynomial.eval w881323 b' : ℚ) : E) * rk k ^ (j : ℕ) := by
    intro k i
    rw [w628644 i, ← w212091 k]
    exact w653521 (hπ k) (ht k) (w211035 k) (fun j => a' (i, j)) b' w055743

  obtain ⟨g, w020727, w192123, w007734, w616250⟩ := w121828 t0
  let w681938 : ℝ := ∑ j, logHeight₁ ((t0 j : ℚ))
  let w248530 : ℝ := 1 + w681938
  have w232639 : 0 ≤ w681938 := Finset.sum_nonneg fun j _ => zero_le_logHeight₁ _
  have hX1 : 1 ≤ w248530 := by simp only [w248530]; linarith
  have w966046 : 0 ≤ w248530 := by linarith
  have hgen : Algebra.adjoin ℚ (Set.range fun k => (D : E) * rk k) = ⊤ := by
    rw [eq_top_iff, ← Polynomial.SplittingField.adjoin_rootSet f]
    refine Algebra.adjoin_le fun x hx => ?_
    have hD0 : (D : E) ≠ 0 := by exact_mod_cast hD.ne'
    have hx' : x = algebraMap ℚ E (D : ℚ)⁻¹ * ((D : E) * rk (e.symm ⟨x, hx⟩)) := by
      simp only [rk, Equiv.apply_symm_apply, map_inv₀, map_natCast]
      field_simp
    rw [hx']
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨_, rfl⟩)
  have hdisc := w096616 (E := E) (n := n) (m := n) (g := g) (x := fun k => (D : E) * rk k)
    (B := Real.exp (K * w248530)) w020727 w192123 (fun k => w007734 E (rk k) (w947049 k)) hgen (Real.exp_pos _).le
    (fun i _ => w616250 i)
  let d := finrank ℚ E
  have w110546 : 1 ≤ d := Module.finrank_pos
  have w490760 : d ≤ N := hdisc.1
  have w161618 : (d : ℝ) ≤ N := by exact_mod_cast w490760
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast w110546.trans w490760
  have w895881 : (totalWeight E : ℝ) = d := by exact_mod_cast NumberField.totalWeight_eq_finrank E
  let L : ℝ := Real.log |(discr E : ℝ)|
  have w262360 : 0 ≤ L := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero E))
  have w502370 : Real.log (1 + n * Real.exp (K * w248530)) ≤ Real.log (1 + n) + |K| * w248530 := by
    have he1 : 1 ≤ Real.exp (|K| * w248530) := Real.one_le_exp (by positivity)
    have w441559 : Real.exp (K * w248530) ≤ Real.exp (|K| * w248530) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_abs_self K) w966046)
    have w143865 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    calc Real.log (1 + n * Real.exp (K * w248530)) ≤ Real.log ((1 + n) * Real.exp (|K| * w248530)) := by
          apply Real.log_le_log (by positivity)
          nlinarith
      _ = Real.log (1 + n) + |K| * w248530 := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have w642148 : L ≤ w859874 * w248530 := by
    have h := hdisc.2
    have w587115 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have w555781 : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    have w815254 : (0 : ℝ) ≤ 2 * N * (n * n) := by positivity
    have hcast : ((n ^ n : ℕ) : ℝ) = (n : ℝ) ^ n := by push_cast; rfl
    calc L ≤ 2 * (n : ℝ) ^ n * (Real.log ((n : ℝ) ^ n) + n * n * Real.log (1 + n * Real.exp (K * w248530))) := h
      _ = 2 * N * (Real.log N + n * n * Real.log (1 + n * Real.exp (K * w248530))) := by
          simp only [N]; push_cast; ring
      _ ≤ 2 * N * (Real.log N + n * n * (Real.log (1 + n) + |K| * w248530)) := by gcongr
      _ = 2 * N * Real.log N + 2 * N * (n * n) * Real.log (1 + n) + 2 * N * (n * n) * |K| * w248530 := by ring
      _ ≤ 2 * N * Real.log N * w248530 + 2 * N * (n * n) * Real.log (1 + n) * w248530 + 2 * N * (n * n) * |K| * w248530 := by
          have h1 : 0 ≤ 2 * N * Real.log N := by positivity
          have h2 : 0 ≤ 2 * N * (n * n) * Real.log (1 + n) := by positivity
          nlinarith
      _ = w859874 * w248530 := by simp only [w859874]; ring
  have w288464 : ∀ j, logHeight₁ ((w881323 j : ℚ) : E) ≤ d * logHeight₁ ((t0 j : ℚ)) := by
    intro j
    have h1 := w160270 (F := E) (t0 j)
    rw [w895881] at h1
    have h2 : Real.log (t0 j).natAbs ≤ logHeight₁ ((t0 j : ℚ)) := by
      rw [Rat.logHeight₁_eq_log_max]
      rcases Nat.eq_zero_or_pos (t0 j).natAbs with h0 | h0
      · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
        exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by positivity))
      · apply Real.log_le_log (by exact_mod_cast h0)
        simp
    calc logHeight₁ ((w881323 j : ℚ) : E) = logHeight₁ ((t0 j : ℤ) : E) := by simp [w881323]
      _ ≤ d * Real.log (t0 j).natAbs := h1
      _ ≤ d * logHeight₁ ((t0 j : ℚ)) := by gcongr
  have hSE : ∑ j, logHeight₁ ((w881323 j : ℚ) : E) ≤ N * w681938 := by
    calc ∑ j, logHeight₁ ((w881323 j : ℚ) : E) ≤ ∑ j, (d : ℝ) * logHeight₁ ((t0 j : ℚ)) :=
          Finset.sum_le_sum fun j _ => w288464 j
      _ = d * w681938 := by rw [← Finset.mul_sum]
      _ ≤ N * w681938 := by gcongr

  have hr : ∀ k, logHeight₁ (rk k) ≤ N * |A2| + w643057 * (N * w681938) := by
    intro k
    have h := w098450 E w881323 (rk k) (w947049 k)
    rw [w895881] at h
    have h1 : (d : ℝ) * A2 ≤ N * |A2| :=
      (mul_le_mul_of_nonneg_left (le_abs_self A2) (Nat.cast_nonneg d)).trans
        (mul_le_mul_of_nonneg_right w161618 (abs_nonneg A2))
    have h2 : w643057 * ∑ j, logHeight₁ ((w881323 j : ℚ) : E) ≤ w643057 * (N * w681938) := mul_le_mul_of_nonneg_left hSE w347809
    linarith
  let w688233 := C d
  have w742565 : |w688233| ≤ w145145 :=
    Finset.single_le_sum (f := fun e => |C e|) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le w490760))
  have w557209 : 0 ≤ w145145 := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs : ∀ k, logHeight₁ ((π k).val (σ i0)) ≤ w145145 * (1 + w859874 * w248530 + N * w681938) := by
    intro k
    have h := hσ E (π k) (hπ k) (fun j => (ht k j).1) (fun i => (w107972 k i).1) i0
    simp only [fun j => (ht k j).2] at h
    have hY : 0 ≤ 1 + L + ∑ j, logHeight₁ ((w881323 j : ℚ) : E) :=
      add_nonneg (by linarith) (Finset.sum_nonneg fun _ _ => zero_le_logHeight₁ _)
    calc logHeight₁ ((π k).val (σ i0)) ≤ w688233 * (1 + L + ∑ j, logHeight₁ ((w881323 j : ℚ) : E)) := h
      _ ≤ |w688233| * (1 + L + ∑ j, logHeight₁ ((w881323 j : ℚ) : E)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) hY
      _ ≤ w145145 * (1 + L + ∑ j, logHeight₁ ((w881323 j : ℚ) : E)) := mul_le_mul_of_nonneg_right w742565 hY
      _ ≤ w145145 * (1 + w859874 * w248530 + N * w681938) := by gcongr
  let γ : Fin n → ℚ := fun j => MvPolynomial.eval w881323 (a' (i0, j)) / MvPolynomial.eval w881323 b'
  have w465145 := w534171 E rk (fun k => (π k).val (σ i0)) (fun j => (γ j : E)) w165958 (fun k => (w107972 k i0).2) w271445
  rw [w895881] at w465145
  have hsum : ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) ≤
      n * (N * |A2| + w643057 * (N * w681938) + w145145 * (1 + w859874 * w248530 + N * w681938)) := by
    calc ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) ≤
          ∑ _k : Fin n, (N * |A2| + w643057 * (N * w681938) + w145145 * (1 + w859874 * w248530 + N * w681938)) :=
          Finset.sum_le_sum fun k _ => add_le_add (hr k) (hs k)
      _ = n * (N * |A2| + w643057 * (N * w681938) + w145145 * (1 + w859874 * w248530 + N * w681938)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hA1 : (d : ℝ) * A1 ≤ N * |A1| * w248530 := by
    have h1 : (d : ℝ) * A1 ≤ N * |A1| :=
      (mul_le_mul_of_nonneg_left (le_abs_self A1) (Nat.cast_nonneg d)).trans
        (mul_le_mul_of_nonneg_right w161618 (abs_nonneg A1))
    have h2 : (N : ℝ) * |A1| ≤ N * |A1| * w248530 := le_mul_of_one_le_right (by positivity) hX1
    linarith
  have w593899 : 0 ≤ w859874 := by
    have w587115 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hN1
    have w555781 : 0 ≤ Real.log (1 + (n : ℝ)) := Real.log_nonneg (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    simp only [w859874]
    positivity
  have hinner : N * |A2| + w643057 * (N * w681938) + w145145 * (1 + w859874 * w248530 + N * w681938) ≤
      (N * |A2| + w643057 * N + w145145 * (1 + w859874 + N)) * w248530 := by
    have w779981 : w681938 ≤ w248530 := by simp only [w248530]; linarith
    have e1 : (N : ℝ) * |A2| ≤ N * |A2| * w248530 := le_mul_of_one_le_right (by positivity) hX1
    have e2 : w643057 * (N * w681938) ≤ w643057 * N * w248530 := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w779981 (Nat.cast_nonneg N)) w347809
    have w694113 : 1 + w859874 * w248530 + N * w681938 ≤ (1 + w859874 + N) * w248530 := by
      have : (N : ℝ) * w681938 ≤ N * w248530 := mul_le_mul_of_nonneg_left w779981 (Nat.cast_nonneg N)
      have h' : (1 + w859874 + N) * w248530 = w248530 + w859874 * w248530 + N * w248530 := by ring
      rw [h']
      linarith
    have w033666 : w145145 * (1 + w859874 * w248530 + N * w681938) ≤ w145145 * ((1 + w859874 + N) * w248530) := mul_le_mul_of_nonneg_left w694113 w557209
    calc N * |A2| + w643057 * (N * w681938) + w145145 * (1 + w859874 * w248530 + N * w681938) ≤
          N * |A2| * w248530 + w643057 * N * w248530 + w145145 * ((1 + w859874 + N) * w248530) := add_le_add (add_le_add e1 e2) w033666
      _ = (N * |A2| + w643057 * N + w145145 * (1 + w859874 + N)) * w248530 := by ring
  calc logHeight₁ (MvPolynomial.eval (fun j => (t0 j : ℚ)) (a' (i0, w271445)) /
        MvPolynomial.eval (fun j => (t0 j : ℚ)) b') = logHeight₁ (γ w271445) := rfl
    _ ≤ logHeight₁ (algebraMap ℚ E (γ w271445)) := w664093 _
    _ = logHeight₁ ((γ w271445 : ℚ) : E) := by rw [eq_ratCast]
    _ ≤ d * A1 + w971503 * ∑ k, (logHeight₁ (rk k) + logHeight₁ ((π k).val (σ i0))) := w465145
    _ ≤ N * |A1| * w248530 + w971503 * (n * ((N * |A2| + w643057 * N + w145145 * (1 + w859874 + N)) * w248530)) := by
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_left hinner (Nat.cast_nonneg n))
    _ = w016332 * (1 + ∑ j, logHeight₁ ((t0 j : ℚ))) := by simp only [w016332, w248530, w681938]; ring

end w439130.w733592
