module
public import P.M59692

@[expose] public section

noncomputable section
namespace w387988.w430892.w752520
open Polynomial

variable {κ : Type} [Field κ] {r n : ℕ} {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ}
  {V : Type} [AddCommGroup V] (c : w725540 law V) {q : ℕ} {π : Module.End ℤ V}

theorem w853192 (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (i : ℕ) {v : V}
    {x : Fin (r + 1) → κ} (h : c.Has v x) : c.Has ((π ^ i) v) fun l => x l ^ q ^ i := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    convert hπ _ _ ih using 1
    funext l
    rw [← pow_mul, pow_succ]

theorem w564138 (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (hq : 2 ≤ q) {j : ℕ} (hj : j ≠ 0) :
    {v : V | (π ^ j) v = v}.Finite := by
  classical
  have hQ : 1 < q ^ j := Nat.one_lt_pow hj (by omega)
  have w713276 : (X ^ (q ^ j) - X : κ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun P => coeff P (q ^ j)) h
    simp only [coeff_sub, coeff_X_pow, if_pos rfl, coeff_X, coeff_zero] at this
    rw [if_neg (ne_of_lt hQ)] at this
    norm_num at this
  let T := (X ^ (q ^ j) - X : κ[X]).roots.toFinset
  refine (Set.finite_iUnion (fun y : Fin (r + 1) → T =>
    Set.Subsingleton.finite (s := {v : V | c.Has v fun l => (y l : κ)}) fun v w573381 w hw => c.ext w573381 hw)).subset ?_
  intro v w573381
  obtain ⟨x, hx⟩ := c.w345183 v
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (c.ne_zero hx)
  have ho' : x o ≠ 0 := by simpa using ho
  have hx' : c.Has v ((x o)⁻¹ • x) := (c.w539326 hx).2 ⟨(x o)⁻¹, inv_ne_zero ho', rfl⟩
  have hxo : ((x o)⁻¹ • x) o = 1 := by simp [ho']
  have h2 := w853192 c hπ j hx'
  rw [show (π ^ j) v = v from w573381] at h2
  obtain ⟨c₀, -, hc₀⟩ := (c.w539326 hx').1 h2
  have h1 : c₀ = 1 := by simpa [hxo] using (congrFun hc₀ o).symm
  have hmem : ∀ l, ((x o)⁻¹ • x) l ∈ T := by
    intro l
    rw [Multiset.mem_toFinset, mem_roots w713276]
    have := congrFun hc₀ l
    simp only [h1, one_smul] at this
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, this, sub_self]
  exact Set.mem_iUnion.2 ⟨fun l => ⟨_, hmem l⟩, hx'⟩

theorem w384467 {W : Type} [AddCommGroup W] (φ : W →+ V) (w157548 : v140306 (⊤ : AddSubgroup W))
    (hfin : (Set.range φ).Finite) (w : W) : φ w = 0 := by
  haveI : Finite φ.range := Set.Finite.to_subtype (by rw [AddMonoidHom.coe_range]; exact hfin)
  obtain ⟨w', -, hw'⟩ := w157548 (Nat.card φ.range) Nat.card_pos.ne' w (AddSubgroup.mem_top w)
  have := card_nsmul_eq_zero' (G := φ.range) (x := ⟨φ w', w', rfl⟩)
  rw [← hw', map_nsmul]
  simpa using congrArg Subtype.val this

theorem w153739 (p : ℚ[X]) :
    ∃ (P : ℤ[X]) (k : ℤ), k ≠ 0 ∧ P.map (algebraMap ℤ ℚ) = C (algebraMap ℤ ℚ k) * p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [h, ← smul_eq_C_mul, algebraMap_smul]

end w387988.w430892.w752520

namespace w387988.w430892
open Polynomial w752520

theorem w482435 : w752520 := by
  intro w239323 κ _ _ r n law V _ c q π hq hπ W _ s f hf w157548 w537724 hfin
  classical
  have hex : ∃ k, ∃ F : ℤ[X], F ≠ 0 ∧ F.natDegree = k ∧ ∀ w, aeval π F (f w) = 0 := by
    obtain ⟨F, hF, w168374⟩ := w239323 κ r n law V c q π hq hπ W s f hf w157548 w537724 hfin
    exact ⟨_, F, hF, rfl, w168374⟩
  obtain ⟨F, hF0, w995398, w168374⟩ := Nat.find_spec hex
  have w159613 : ∀ G : ℤ[X], G ≠ 0 → (∀ w, aeval π G (f w) = 0) → F.natDegree ≤ G.natDegree := by
    intro G hG w089497
    rw [w995398]
    exact Nat.find_min' hex ⟨G, hG, rfl, w089497⟩
  refine ⟨F, fun j hj => ?_, w168374⟩
  have w376249 : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hinj : Function.Injective (Polynomial.map (algebraMap ℤ ℚ)) := map_injective _ w376249
  by_cases hcop : IsCoprime (F.map (algebraMap ℤ ℚ)) ((X ^ j - 1 : ℤ[X]).map (algebraMap ℤ ℚ))
  · obtain ⟨a', b', hab⟩ := hcop
    obtain ⟨a, w488808, hka, ha⟩ := w153739 a'
    obtain ⟨b, w091031, w777486, hb⟩ := w153739 b'
    refine ⟨C w091031 * a, C w488808 * b, w488808 * w091031, mul_ne_zero hka w777486, hinj ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, map_mul, C_mul]
    linear_combination (C (algebraMap ℤ ℚ w488808) * C (algebraMap ℤ ℚ w091031)) * hab
  · exfalso
    have hF' : F.map (algebraMap ℤ ℚ) ≠ 0 := fun h => hF0 (hinj (by rw [h, Polynomial.map_zero]))
    obtain ⟨z, hzu, w333658, ⟨F₁', w237869⟩, ⟨h', hh'⟩⟩ : ∃ z : ℚ[X], z ∈ nonunits ℚ[X] ∧ z ≠ 0 ∧
        z ∣ F.map (algebraMap ℤ ℚ) ∧ z ∣ (X ^ j - 1 : ℤ[X]).map (algebraMap ℤ ℚ) := by
      by_contra! H
      exact hcop (EuclideanDomain.isCoprime_of_dvd (fun h => hF' h.1) fun z hz w333658 w191572 => H z hz w333658 w191572)
    have w407265 : F₁' ≠ 0 := by rintro rfl; exact hF' (by rw [w237869, mul_zero])
    have w653301 : 0 < z.natDegree := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      obtain ⟨x, rfl⟩ := natDegree_eq_zero.1 h0
      exact hzu (isUnit_C.2 (isUnit_iff_ne_zero.2 fun hx => w333658 (by rw [hx, C_0])))
    obtain ⟨F₁, k₁, hk₁, hF₁⟩ := w153739 F₁'
    obtain ⟨H, w202795, w407437, hH⟩ := w153739 h'
    have hrel : C w202795 * ((X ^ j - 1) * F₁) = C k₁ * (H * F) := by
      apply hinj
      simp only [Polynomial.map_mul, Polynomial.map_C, hF₁, hH]
      rw [w237869, hh']
      ring
    have w107816 : algebraMap ℤ ℚ k₁ ≠ 0 := fun h => hk₁ (w376249 (by rw [h, map_zero]))
    have w371524 : F₁ ≠ 0 := by
      rintro rfl
      rw [Polynomial.map_zero] at hF₁
      exact mul_ne_zero (C_ne_zero.2 w107816) w407265 hF₁.symm
    set G := C w202795 * F₁
    have w736210 : G ≠ 0 := mul_ne_zero (C_ne_zero.2 w407437) w371524
    have w944467 : G.natDegree < F.natDegree := by
      have e1 : F₁.natDegree = F₁'.natDegree := by
        rw [← natDegree_map_eq_of_injective w376249 F₁, hF₁, natDegree_C_mul w107816]
      have e2 : F.natDegree = z.natDegree + F₁'.natDegree := by
        rw [← natDegree_map_eq_of_injective w376249 F, w237869, natDegree_mul w333658 w407265]
      have w694113 : G.natDegree ≤ F₁.natDegree := natDegree_C_mul_le _ _
      omega
    have hfix : ∀ w, (π ^ j) (aeval π G (f w)) = aeval π G (f w) := by
      intro w
      have h1 : aeval π ((X ^ j - 1) * G) (f w) = 0 := by
        have e : (X ^ j - 1) * G = C k₁ * H * F := by
          simp only [G]
          linear_combination hrel
        rw [e, map_mul, Module.End.mul_apply, w168374, map_zero]
      rw [map_mul, Module.End.mul_apply] at h1
      simpa [sub_eq_zero] using h1
    have w539228 : (Set.range ((aeval π G).toAddMonoidHom.comp f)).Finite := by
      refine (w564138 c hπ hq hj).subset ?_
      rintro _ ⟨w, rfl⟩
      exact hfix w
    have w089497 : ∀ w, aeval π G (f w) = 0 := fun w =>
      w384467 _ w157548 w539228 w
    exact absurd (w159613 G w736210 w089497) (not_le.2 w944467)

end w387988.w430892
