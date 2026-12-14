import P.M31305
import P.M95934
import P.M51105
import P.M93981

namespace w403962.w003258.w067918

open w439130 w439130.V
open MvPolynomial w439130.V.v801307 w439130.V.v801307.w739217

section w843992

variable {G : ℕ → ℕ}

theorem w833966 (hG : w618655.w767388 G) (b : ℕ) : b < G b :=
  (Nat.lt_add_of_pos_right two_pos).trans_le ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

theorem w496146 (hG : w618655.w767388 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b :=
  Function.monotone_iterate_of_id_le (fun b => (w833966 hG b).le) h b

theorem w016201 (hG : w618655.w767388 G) (i b : ℕ) : i ≤ G^[i] b := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact Nat.succ_le_of_lt (ih.trans_lt (w833966 hG _))

theorem v119957 (hG : w618655.w767388 G) {i j b x : ℕ} (hx : x ≤ G^[i] b) (h : i ≤ j) :
    x ≤ G^[j] b :=
  hx.trans (w496146 hG h b)

theorem w003428 (hG : w618655.w767388 G) {i b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[i] b) :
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

theorem v707039 (hG : w618655.w767388 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x + y ≤ G^[max i j + 1] b :=
  (w003428 hG (v119957 hG hx (le_max_left i j))
    (v119957 hG hy (le_max_right i j))).1

theorem v904578 (hG : w618655.w767388 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x * y ≤ G^[max i j + 1] b :=
  (w003428 hG (v119957 hG hx (le_max_left i j))
    (v119957 hG hy (le_max_right i j))).2.1

theorem v049081 (hG : w618655.w767388 G) {i j b x y : ℕ} (hx : x ≤ G^[i] b) (hy : y ≤ G^[j] b) :
    x ^ y ≤ G^[max i j + 1] b :=
  (w003428 hG (v119957 hG hx (le_max_left i j))
    (v119957 hG hy (le_max_right i j))).2.2

theorem v435866 (hG : w618655.w767388 G) {i b x : ℕ} (hx : x ≤ G^[i] b) :
    x.factorial ≤ G^[i + 1] b :=
  (Nat.factorial_le_pow x).trans (w003428 hG hx hx).2.2

theorem v073861 (hG : w618655.w767388 G) {i b x : ℕ} (hx : x ≤ G^[i] b) : G x ≤ G^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact hG.1 hx

theorem w519721 (hG : w618655.w767388 G) {i : ℕ} (hi : i ≤ 99) (b : ℕ) :
    G^[i] b ≤ w618655.w126701 G b :=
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

section w991617

variable {ν : Type*}

private theorem w927972 {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ w661807 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ w661807 Q ≤ n) :
    (P * Q).totalDegree ≤ d + e ∧ w661807 (P * Q) ≤ m * n :=
  ⟨(totalDegree_mul P Q).trans (add_le_add hP.1 hQ.1),
    (w366653 P Q).trans (Nat.mul_le_mul hP.2 hQ.2)⟩

private theorem w092018 {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ w661807 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ w661807 Q ≤ n) :
    (P + Q).totalDegree ≤ max d e ∧ w661807 (P + Q) ≤ m + n :=
  ⟨(totalDegree_add P Q).trans (max_le_max hP.1 hQ.1),
    (w983077 P Q).trans (add_le_add hP.2 hQ.2)⟩

private theorem w739815 {P Q : MvPolynomial ν ℤ} {d e m n : ℕ}
    (hP : P.totalDegree ≤ d ∧ w661807 P ≤ m) (hQ : Q.totalDegree ≤ e ∧ w661807 Q ≤ n) :
    (P - Q).totalDegree ≤ max d e ∧ w661807 (P - Q) ≤ m + n :=
  ⟨(totalDegree_sub P Q).trans (max_le_max hP.1 hQ.1),
    (w784284 P Q).trans (add_le_add hP.2 hQ.2)⟩

private theorem w354115 (i : ν) (m : ℕ) :
    (X i ^ m : MvPolynomial ν ℤ).totalDegree ≤ m ∧ w661807 (X i ^ m : MvPolynomial ν ℤ) ≤ 1 :=
  ⟨(totalDegree_X_pow i m).le, w736194 i m⟩

private theorem w035157 (i : ν) :
    (X i : MvPolynomial ν ℤ).totalDegree ≤ 1 ∧ w661807 (X i : MvPolynomial ν ℤ) ≤ 1 := by
  simpa using w354115 i 1

private theorem w647119 {P : MvPolynomial σ ℤ} {d m : ℕ} (f : σ → ν)
    (hP : P.totalDegree ≤ d ∧ w661807 P ≤ m) :
    (rename f P).totalDegree ≤ d ∧ w661807 (rename f P) ≤ m :=
  ⟨(totalDegree_rename_le f P).trans hP.1, (w402108 f P).trans hP.2⟩

end w991617

end Norms

section Relations

variable {γ α β σ μ : Type}

private theorem w988613 {ν : Type} {P : MvPolynomial ν ℤ} {d m g : ℕ}
    (hP : P.totalDegree ≤ d ∧ w661807 P ≤ m) (hd : d ≤ g) (hm : m ≤ 2 ^ g) : w618655.v992012 g P :=
  ⟨hP.1.trans hd, hP.2.trans hm⟩

theorem w595856 (den : MvPolynomial (γ ⊕ α) ℤ) (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) {a E κ g : ℕ} (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (w931121 : a + E ≤ g)
    (hκ : κ ≤ g) (w295639 : ∀ i, (mon i).degree = κ) (hden : w618655.v992012 g den)
    (hnum : ∀ l, w618655.v992012 g (num l)) (q : β ⊕ Bool ⊕ μ × μ) :
    w618655.v992012 (g + 1) (w824710 den num e u a E mon q) := by
  have h2 : 2 ≤ 2 ^ g := Nat.le_self_pow (by omega) 2
  have w462571 : 2 ^ (g + 1) = 2 * 2 ^ g := by ring
  have hmo (i : μ) : (monomial (mon i) (1 : ℤ)).totalDegree ≤ κ ∧
      w661807 (monomial (mon i) (1 : ℤ)) ≤ 1 :=
    ⟨by rw [totalDegree_monomial _ one_ne_zero]; exact (w295639 i).le, w979642 _ _⟩
  rcases q with l | b | ⟨b, i⟩
  · exact w988613 (w739815 (w927972 (w647119 _ hden) (w035157 _))
      (w647119 _ (hnum l))) (by omega) (by omega)
  · cases b
    · exact w988613 (w739815 (w035157 _) (w927972 (w035157 _)
        (w647119 _ hden))) (by omega) (by omega)
    · exact w988613 (w739815 (w035157 _) (w927972 (w354115 _ a)
        (w354115 _ E))) (by omega) (by omega)
  · exact w988613 (w739815 (w035157 _) (w092018
      (w927972 (w035157 _) (w647119 _ (hmo i))) (w927972 (w035157 _) (w035157 _))))
      (by omega) (by omega)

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

section Balancing

open _root_.NumberField Module

theorem w853522 (w392772 : w487073.v801307.w911012) {F : Type} [Field F]
    [NumberField F] (D : 𝓞 F) (hD : D ≠ 0) :
    ∃ ζ : 𝓞 F, ζ ≠ 0 ∧
      v896959.w168457 (ζ * D) ≤ v896959.w168457 D + 2 * finrank ℚ F * v896959.w627752 F ∧
      finrank ℚ F * (v896959.w168457 D - 2 * finrank ℚ F * v896959.w627752 F) ≤
        w439130.v023688 (Algebra.norm ℤ (ζ * D)) := by
  classical
  set d : ℝ := (finrank ℚ F : ℝ) with w760176
  have w098827 : ∑ w : InfinitePlace F, (w.mult : ℝ) = d := by
    rw [w760176, ← InfinitePlace.sum_mult_eq]; push_cast; rfl
  let t : InfinitePlace F → ℝ := fun w => v896959.w168457 D - Real.log (w (D : F))
  have hsum : Real.log (Ideal.absNorm (⊤ : Ideal (𝓞 F))) ≤
      ∑ w : InfinitePlace F, w.mult * t w := by
    rw [Ideal.absNorm_top]
    simp only [Nat.cast_one, Real.log_one, t, mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, w098827,
      ← w487073.v801307.w561220 D hD]
    have := w487073.v801307.w047811 D
    linarith
  obtain ⟨ζ, -, w396909, hζ⟩ := w392772 F ⊤ top_ne_bot t hsum
  have w970660 : 1 ≤ v896959.w627752 F := w604207 F
  have hd : 0 ≤ d := by positivity
  have hD' : (D : F) ≠ 0 := by exact_mod_cast hD
  have hζ' : (ζ : F) ≠ 0 := by exact_mod_cast w396909
  have w463900 : ∀ w : InfinitePlace F, Real.log (w ((ζ * D : 𝓞 F) : F)) =
      Real.log (w (ζ : F)) + Real.log (w (D : F)) := by
    intro w
    rw [show ((ζ * D : 𝓞 F) : F) = (ζ : F) * (D : F) by push_cast; rfl, map_mul,
      Real.log_mul (InfinitePlace.pos_iff.mpr hζ').ne' (InfinitePlace.pos_iff.mpr hD').ne']
  have hbounds : ∀ w : InfinitePlace F,
      v896959.w168457 D - 2 * d * v896959.w627752 F ≤ Real.log (w ((ζ * D : 𝓞 F) : F)) ∧
      Real.log (w ((ζ * D : 𝓞 F) : F)) ≤ v896959.w168457 D + 2 * d * v896959.w627752 F := by
    intro w
    have h := abs_le.mp (hζ w)
    rw [w463900]
    simp only [t] at h
    constructor <;> linarith [h.1, h.2]
  have w742597 : ζ * D ≠ 0 := mul_ne_zero w396909 hD
  refine ⟨ζ, w396909, ?_, ?_⟩
  · have hL : 0 ≤ v896959.w168457 D + 2 * d * v896959.w627752 F := by
      have := w661367 D
      positivity
    refine (w487073.v801307.w763320 _ hL).mpr fun w => ?_
    have w192137 : ((ζ * D : 𝓞 F) : F) ≠ 0 := by exact_mod_cast w742597
    rw [← Real.exp_log (InfinitePlace.pos_iff.mpr w192137)]
    exact Real.exp_le_exp.mpr (hbounds w).2
  · rw [w487073.v801307.w561220 _ w742597]
    calc d * (v896959.w168457 D - 2 * d * v896959.w627752 F) =
          ∑ w : InfinitePlace F,
            (w.mult : ℝ) * (v896959.w168457 D - 2 * d * v896959.w627752 F) := by
          rw [← Finset.sum_mul, w098827]
      _ ≤ _ := Finset.sum_le_sum fun w _ =>
          mul_le_mul_of_nonneg_left (hbounds w).1 (by positivity)

theorem w512350 (X : ℝ) (hX : 0 ≤ X) :
    ∃ w : ℕ, 1 ≤ w ∧ X ≤ Real.log w ∧ Real.log w ≤ X + 1 := by
  refine ⟨⌈Real.exp X⌉₊, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ Real.exp X := Real.one_le_exp hX
    exact_mod_cast (this.trans (Nat.le_ceil _))
  · rw [Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _))]
    exact Nat.le_ceil _
  · have hpos : (0 : ℝ) < ⌈Real.exp X⌉₊ := lt_of_lt_of_le (Real.exp_pos X) (Nat.le_ceil _)
    rw [Real.log_le_iff_le_exp hpos, Real.exp_add]
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos X).le
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h3 : 1 ≤ Real.exp X := Real.one_le_exp hX
    nlinarith

end Balancing

end w403962.w003258.w067918
