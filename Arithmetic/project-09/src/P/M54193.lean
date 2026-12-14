module
public import P.M51105
public import P.M31305

@[expose] public section

namespace w439130.V.w618655.v477383.w067918
open MvPolynomial w439130.V.v801307 w439130.V.v801307.w739217

section w843992

variable {G : ℕ → ℕ}

theorem w833966 (hG : w767388 G) (b : ℕ) : b < G b :=
  calc b < (b + 2) ^ 1 := by rw [pow_one]; omega
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G b := hG.2 b

theorem w496146 (hG : w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (w833966 hG b).le) h b

theorem w016201 (hG : w767388 G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (w833966 hG _))

theorem v119957 (hG : w767388 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (w496146 hG h b)

theorem w003428 (hG : w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
    x + y ≤ G^[i + 1] b ∧ x * y ≤ G^[i + 1] b ∧ x ^ y ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  set z := G^[i] b
  have hz : (z + 2) ^ (z + 2) ≤ G z := hG.2 z
  have h2 : (z + 2) ^ 2 ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hxy : x * y ≤ z * z := Nat.mul_le_mul hx hy
  refine ⟨by nlinarith, by nlinarith, ?_⟩
  calc x ^ y ≤ (z + 2) ^ y := Nat.pow_le_pow_left (by omega) y
    _ ≤ (z + 2) ^ (z + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G z := hz

theorem v707039 (hG : w767388 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  (w003428 hG (v119957 hG hx (le_max_left i j))
    (v119957 hG hy (le_max_right i j))).1

theorem v904578 (hG : w767388 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  (w003428 hG (v119957 hG hx (le_max_left i j))
    (v119957 hG hy (le_max_right i j))).2.1

theorem v049081 (hG : w767388 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  (w003428 hG (v119957 hG hx (le_max_left i j))
    (v119957 hG hy (le_max_right i j))).2.2

theorem v435866 (hG : w767388 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  (Nat.factorial_le_pow x).trans (w003428 hG hx hx).2.2

theorem v073861 (hG : w767388 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem w519721 (hG : w767388 G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ w126701 G b :=
  w496146 hG (hi.trans (w016201 hG 99 b)) b

end w843992

section Norms

variable {σ τ : Type*}

def w661807 (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

theorem w069857 {P : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (h : P.support ⊆ s) : w661807 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by rw [mem_support_iff, not_not] at ha; simp [ha]

theorem w983077 (P Q : MvPolynomial σ ℤ) :
    w661807 (P + Q) ≤ w661807 P + w661807 Q := by
  classical
  rw [w069857 support_add,
    w069857 (Finset.subset_union_left (s₂ := Q.support)),
    w069857 (Finset.subset_union_right (s₁ := P.support)),
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  have h : (P + Q).coeff a = P.coeff a + Q.coeff a := by simp
  rw [h]
  exact Int.natAbs_add_le _ _

theorem w342055 (P : MvPolynomial σ ℤ) : w661807 (-P) = w661807 P := by
  simp [w661807, support_neg]

theorem w784284 (P Q : MvPolynomial σ ℤ) :
    w661807 (P - Q) ≤ w661807 P + w661807 Q := by
  rw [sub_eq_add_neg, ← w342055 Q]
  exact w983077 P (-Q)

theorem w396325 {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    w661807 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, w661807 (f i) :=
  Finset.le_sum_of_subadditive w661807 (by simp [w661807]) w983077 s f

theorem w979642 (a : σ →₀ ℕ) (c : ℤ) : w661807 (monomial a c) ≤ c.natAbs := by
  classical
  rw [w069857 support_monomial_subset]
  simp [coeff_monomial]

theorem w102589 (a : σ →₀ ℕ) (c : ℤ) (Q : MvPolynomial σ ℤ) :
    w661807 (monomial a c * Q) ≤ c.natAbs * w661807 Q := by
  conv_lhs => rw [Q.as_sum]
  rw [Finset.mul_sum]
  refine (w396325 _ _).trans ((Finset.sum_le_sum fun b _ => ?_).trans_eq
    (Finset.mul_sum _ _ _).symm)
  rw [monomial_mul_monomial, ← Int.natAbs_mul]
  exact w979642 _ _

theorem w366653 (P Q : MvPolynomial σ ℤ) :
    w661807 (P * Q) ≤ w661807 P * w661807 Q := by
  conv_lhs => rw [P.as_sum]
  rw [Finset.sum_mul]
  exact (w396325 _ _).trans ((Finset.sum_le_sum fun a _ =>
    w102589 _ _ _).trans_eq (Finset.sum_mul _ _ _).symm)

theorem w402108 (f : σ → τ) (P : MvPolynomial σ ℤ) :
    w661807 (rename f P) ≤ w661807 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (w396325 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial]
  exact w979642 _ _

theorem w736194 (i : σ) (m : ℕ) : w661807 (X i ^ m : MvPolynomial σ ℤ) ≤ 1 := by
  rw [X_pow_eq_monomial]
  exact w979642 _ _

theorem w233804 (i : σ) : w661807 (X i : MvPolynomial σ ℤ) ≤ 1 := by
  simpa using w736194 i 1

end Norms

section Relations

variable {γ α β σ μ : Type}

theorem w595856 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {a E κ g : ℕ} (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (w931121 : a + E ≤ g)
    (hκ : κ ≤ g) (w295639 : ∀ i, (mon i).degree = κ) (hden : v992012 g den)
    (hnum : ∀ l, v992012 g (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    v992012 (g + 1) (w824710 den num e u a E mon q) := by
  have w462571 : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have hpos : 2 ≤ 2 ^ g := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg
  have w660390 : ∀ v, (X v : MvPolynomial (γ ⊕ v409706 α β μ) ℤ).totalDegree = 1 := totalDegree_X
  have w876650 : ∀ v, w661807 (X v : MvPolynomial (γ ⊕ v409706 α β μ) ℤ) ≤ 1 := w233804
  have hrd : ∀ P : MvPolynomial (γ ⊕ α) ℤ, v992012 g P →
      (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ v409706 α β μ) P).totalDegree ≤ g ∧
      w661807 (rename (Sum.map id (Sum.inl ∘ Sum.inl) : γ ⊕ α → γ ⊕ v409706 α β μ) P) ≤ 2 ^ g :=
    fun P hP => ⟨(totalDegree_rename_le _ _).trans hP.1, (w402108 _ _).trans hP.2⟩
  obtain ⟨d1, n1⟩ := hrd den hden
  have hX : ∀ v : γ ⊕ v409706 α β μ, (X v : MvPolynomial (γ ⊕ v409706 α β μ) ℤ).totalDegree = 1 ∧
      w661807 (X v : MvPolynomial (γ ⊕ v409706 α β μ) ℤ) ≤ 1 := fun v => ⟨w660390 v, w876650 v⟩
  rcases q with l | b | ⟨b, i⟩
  · simp only [w824710]
    obtain ⟨d2, w570428⟩ := hrd (num l) (hnum l)
    obtain ⟨w287158, w733626⟩ := hX (.inr (.inl (.inr l)))
    refine ⟨(totalDegree_sub _ _).trans ?_, (w784284 _ _).trans ?_⟩
    · have := totalDegree_mul (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ v409706 α β μ) ℤ)
      omega
    · have h1 := (w366653 (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        (X (.inr (.inl (.inr l))) : MvPolynomial (γ ⊕ v409706 α β μ) ℤ)).trans
        (Nat.mul_le_mul n1 w733626)
      omega
  · obtain ⟨d0, n0⟩ := hX (.inr (.inr (.inl 0)))
    obtain ⟨w282388, w353704⟩ := hX (.inr (.inr (.inl 1)))
    obtain ⟨d2, w570428⟩ := hX (.inr (.inr (.inl 2)))
    cases b
    · simp only [w824710]
      refine ⟨(totalDegree_sub _ _).trans ?_, (w784284 _ _).trans ?_⟩
      · have := totalDegree_mul (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ v409706 α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)
        omega
      · have h1 := (w366653
          (X (.inr (.inr (.inl 0))) : MvPolynomial (γ ⊕ v409706 α β μ) ℤ)
          (rename (Sum.map id (Sum.inl ∘ Sum.inl)) den)).trans (Nat.mul_le_mul n0 n1)
        omega
    · simp only [w824710]
      refine ⟨(totalDegree_sub _ _).trans ?_, (w784284 _ _).trans ?_⟩
      · have := totalDegree_mul
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ v409706 α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inl (Sum.inl u)) :
          γ ⊕ v409706 α β μ) a
        have := totalDegree_X_pow (R := ℤ) (Sum.inr (Sum.inr (Sum.inl 1)) :
          γ ⊕ v409706 α β μ) E
        omega
      · have h1 := (w366653
          (X (.inr (.inl (.inl u))) ^ a : MvPolynomial (γ ⊕ v409706 α β μ) ℤ)
          (X (.inr (.inr (.inl 1))) ^ E)).trans
          (Nat.mul_le_mul (w736194 _ a) (w736194 _ E))
        omega
  · simp only [w824710]
    set w097175 : MvPolynomial (γ ⊕ v409706 α β μ) ℤ :=
      rename (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (monomial (mon i) 1)
    have w293545 : w097175.totalDegree ≤ κ := by
      refine (totalDegree_rename_le _ _).trans ?_
      rw [totalDegree_monomial _ one_ne_zero]
      exact (w295639 i).le
    have nm : w661807 w097175 ≤ 1 := (w402108 _ _).trans (w979642 _ _)
    set x₁ : MvPolynomial (γ ⊕ v409706 α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, true)))))
    set x₂ : MvPolynomial (γ ⊕ v409706 α β μ) ℤ := X (.inr (.inr (.inr (.inl b))))
    set x₃ : MvPolynomial (γ ⊕ v409706 α β μ) ℤ := X (.inr (.inr (.inl 3)))
    set x₄ : MvPolynomial (γ ⊕ v409706 α β μ) ℤ := X (.inr (.inr (.inr (.inr (b, i, false)))))
    have e1 : x₁.totalDegree = 1 := w660390 _
    have e2 : x₂.totalDegree = 1 := w660390 _
    have w694113 : x₃.totalDegree = 1 := w660390 _
    have w033666 : x₄.totalDegree = 1 := w660390 _
    have f1 : w661807 x₁ ≤ 1 := w876650 _
    have f2 : w661807 x₂ ≤ 1 := w876650 _
    have w207706 : w661807 x₃ ≤ 1 := w876650 _
    have w816711 : w661807 x₄ ≤ 1 := w876650 _
    refine ⟨(totalDegree_sub x₁ (x₂ * w097175 + x₃ * x₄)).trans ?_,
      (w784284 x₁ (x₂ * w097175 + x₃ * x₄)).trans ?_⟩
    · have := totalDegree_add (x₂ * w097175) (x₃ * x₄)
      have := totalDegree_mul x₂ w097175
      have := totalDegree_mul x₃ x₄
      omega
    · have := w983077 (x₂ * w097175) (x₃ * x₄)
      have h1 := (w366653 x₂ w097175).trans (Nat.mul_le_mul f2 nm)
      have h2 := (w366653 x₃ x₄).trans (Nat.mul_le_mul w207706 w816711)
      omega

end Relations

abbrev w209972 (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

theorem w657742 (σ : Type*) [Fintype σ] (κ : ℕ) [Fintype {b : σ →₀ ℕ // b.degree = κ}] :
    Fintype.card {b : σ →₀ ℕ // b.degree = κ} ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  let f : {b : σ →₀ ℕ // b.degree = κ} → σ → Fin (κ + 1) :=
    fun b s => ⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩
  have hf : Function.Injective f := fun b b' h =>
    Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s))
  simpa using Fintype.card_le_of_injective f hf

theorem w820749 (A W d g : ℕ) {r : ℝ} (hr : 1 ≤ g * r) (j : ℕ) :
    (A : ℝ) + W * d * ∑ i ∈ Finset.range j, ((4 * A * g * (4 * W * d * g + 1) ^ i : ℕ) : ℝ) ≤
      r / 4 * ((4 * A * g * (4 * W * d * g + 1) ^ j : ℕ) : ℝ) := by
  push_cast
  set Q : ℝ := 4 * W * d * g + 1 with hQ
  have hA : (A : ℝ) ≤ r / 4 * (4 * A * g) := by
    have := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α := ℝ) A)
    nlinarith
  have w040182 : (W : ℝ) * d ≤ r / 4 * (Q - 1) := by
    have := mul_le_mul_of_nonneg_left hr (by positivity : (0 : ℝ) ≤ W * d)
    rw [hQ]
    nlinarith
  have w969259 : (∑ i ∈ Finset.range j, Q ^ i) * (Q - 1) = Q ^ j - 1 := geom_sum_mul _ _
  have hS : 0 ≤ ∑ i ∈ Finset.range j, Q ^ i := Finset.sum_nonneg fun i _ => by positivity
  have hB : (0 : ℝ) ≤ 4 * A * g := by positivity
  rw [← Finset.mul_sum]
  calc (A : ℝ) + W * d * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i)
      ≤ r / 4 * (4 * A * g) + r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) := by
        gcongr
    _ = r / 4 * (4 * A * g * Q ^ j) := by
        rw [show r / 4 * (Q - 1) * (4 * A * g * ∑ i ∈ Finset.range j, Q ^ i) =
          r / 4 * (4 * A * g) * ((∑ i ∈ Finset.range j, Q ^ i) * (Q - 1)) by ring, w969259]
        ring

end w439130.V.w618655.v477383.w067918
