module

public import P.M00329
public import P.M46488

@[expose] public section

open Finset Filter Topology

namespace w357961.w417094

theorem w348003 {Ω : Type} [Fintype Ω] {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1)
    (f : Ω → ℝ) :
    ∃ ω, f ω ≤ ∑ ω, w ω * f ω := by
  obtain ⟨ω, hω⟩ := @Finite.exists_min _ _ _ (by by_contra!; simp at hw1) _ f
  refine ⟨ω, ?_⟩
  simpa [← sum_mul, hw1] using
    sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (hω i) (hw i)

theorem w873855 {k n : ℕ} (hn : 0 < n) {x : ℝ} (hx : 0 ≤ x) (h : (k : ℝ) ≤ x ^ n) :
    k ≤ ⌊2 * x⌋₊ ^ n := by
  rcases lt_or_ge x 1 with hx1 | hx1
  · simp [Nat.cast_lt_one.1 (h.trans_lt (pow_lt_one₀ hx hx1 hn.ne'))]
  · exact_mod_cast h.trans
      (pow_le_pow_left₀ hx (by linarith [Nat.lt_floor_add_one (2 * x)] : x ≤ ⌊2 * x⌋₊) n)

theorem w265118 {x y a d : ℝ} (h : ∀ L : ℕ, L * x ≤ L * y + a + d * Real.log (L + 1)) :
    x ≤ y := by
  have hlim : Tendsto (fun L : ℕ => y + a / L + d * (Real.log (L + 1) / L)) atTop (𝓝 y) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat a).const_add y).add
      (((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul d)
  refine ge_of_tendsto hlim (eventually_atTop.2 ⟨1, fun L hL => ?_⟩)
  have : (0 : ℝ) < L := by exact_mod_cast hL
  field_simp
  linarith [h L]

variable {P Z Ω : Type} [Fintype P] [DecidableEq P] [Nonempty P] [Fintype Z] [DecidableEq Z]
  [Fintype Ω]
  {F : v412880 P} {O : w724855} {w : Ω → ℝ} {σ : Ω → Z → P} {X : P → Type} [∀ p, Fintype (X p)]
  {ι : Type} [Fintype ι] [DecidableEq ι] {Y : P ⊕ Z → Type} [∀ v, Fintype (Y v)]

omit [Nonempty P] in
theorem w364099 (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {S : ι → (∀ v, Y v) → ℚ}
    (hS : ∀ j, S j ≠ 0)
    {L : ℕ} (b : ι → Fin (L + 1)) : ∃ ω, F.val (w156992 (push (Sum.elim id (σ ω)) (v108763 S b)) id) ≤
      ∑ j, ((b j : ℕ) + 1) * ∑ ω, w ω * F.val (w156992 (S j) (Sum.elim id (σ ω))) := by
  obtain ⟨ω, hω⟩ := w348003 hw hw1
    fun ω => ∑ j, ((b j : ℕ) + 1) * F.val (w156992 (S j) (Sum.elim id (σ ω)))
  refine ⟨ω, le_of_eq_of_le ?_ (hω.trans_eq ?_)⟩
  · rw [F.push', Function.id_comp, v108763, v333374,
      F.w127807 (fun k : (Σ j, Fin (b j + 1)) => S k.1) fun k => hS k.1, Fintype.sum_sigma]
    simp
  simp only [mul_sum, mul_left_comm (w _)]
  exact sum_comm

omit [DecidableEq ι] in
theorem w072528 {D : P → Type} [∀ p, Fintype (D p)] {U : (∀ p, D p) → ℚ} {m : ι → ℝ}
    (hm : ∀ j, 0 ≤ m j)
    {G Λ : ℝ} (hG : F.g (id : P → P) ≤ G) (h0 : 0 < G) (hΛ : 1 ≤ Λ) {L : ℕ} {b : ι → ℕ}
    (hU : F.val (w156992 U id) ≤ ∑ j, (b j + 1) * m j) :
    F.val (w156992 (w595371 (w472680 (A := Fin ⌊2 * (Λ ^ L / ∏ j, Real.exp (m j / G) ^ b j)⌋₊) univ) U) id) ≤
      L * (G * Real.log Λ) + (G * Real.log 2 + ∑ j, m j) := by
  have hq : 0 < Λ ^ L / ∏ j, Real.exp (m j / G) ^ b j := by
    have := zero_lt_one.trans_le hΛ
    positivity
  have hle := Nat.floor_le (mul_pos two_pos hq).le
  generalize ⌊2 * (Λ ^ L / ∏ j, Real.exp (m j / G) ^ b j)⌋₊ = N at hle ⊢
  have := mul_nonneg h0.le (Real.log_nonneg one_le_two)
  have := Real.log_nonneg hΛ
  rcases N with _ | N
  · rw [show w595371 (w472680 (A := Fin 0) (univ : Finset P)) U = 0 from
      funext fun z => isEmptyElim (z (Classical.arbitrary P)).1, F.zero]
    linarith [sum_nonneg fun j (_ : j ∈ univ) => hm j,
      mul_nonneg L.cast_nonneg (mul_nonneg h0.le this)]
  have w463900 : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log 2 + L * Real.log Λ - ∑ j, b j * (m j / G) := by
    refine (Real.log_le_log (by positivity) hle).trans_eq ?_
    rw [Real.log_mul two_ne_zero hq.ne', Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_prod fun j _ => by positivity]
    simp [Real.log_exp, add_sub_assoc]
  have w370123 := F.v904578 (w472680 (A := Fin (N + 1)) (univ : Finset P)) U id
  rw [F.v791575, Fintype.card_fin] at w370123
  have := mul_le_mul_of_nonneg_right hG (Real.log_nonneg (by simp : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ)))
  have := mul_le_mul_of_nonneg_left w463900 h0.le
  simp only [mul_sub, mul_add, mul_sum, mul_div_cancel₀ _ h0.ne', mul_left_comm G] at this
  simp only [add_mul, sum_add_distrib, one_mul] at hU
  linarith

theorem w257366 (hF : F.v974137 O) (hw : ∀ ω, 0 ≤ w ω) (hw1 : ∑ ω, w ω = 1) {B : (∀ p, X p) → ℚ}
    (hB : B ≠ 0) {S : ι → (∀ v, Y v) → ℚ} (hS : ∀ j, Integral (S j) ∧ S j ≠ 0)
    (h : w451035 O (push Sum.inl B) (∑ j, S j)) {G : ℝ}
    (hG : F.g (id : P → P) ≤ G) (h0 : 0 < G) : Real.exp (F.val (w156992 B id) / G) ≤
      ∑ j, Real.exp ((∑ ω, w ω * F.val (w156992 (S j) (Sum.elim id (σ ω)))) / G) := by
  set m : ι → ℝ := fun j => ∑ ω, w ω * F.val (w156992 (S j) (Sum.elim id (σ ω)))
  have hm j : 0 ≤ m j := sum_nonneg fun ω _ => mul_nonneg (hw ω) (F.v479103 _)
  have hι : Nonempty ι := by
    by_contra!
    rw [univ_eq_empty, sum_empty] at h
    exact hB (funext fun x => by simpa [push] using congrFun (w904600 h) fun _ => x)
  set Λ := ∑ j, Real.exp (m j / G)
  have hc j : 1 ≤ Real.exp (m j / G) := Real.one_le_exp (div_nonneg (hm j) h0.le)
  have hΛ : 1 ≤ Λ :=
    (hc (Classical.arbitrary ι)).trans
      (single_le_sum (fun j _ => zero_le_one.trans (hc j)) (mem_univ _))
  refine (Real.exp_le_exp.2 ((div_le_iff₀ h0).2 ?_)).trans_eq
    (Real.exp_log (zero_lt_one.trans_le hΛ))
  refine w265118 (a := G * Real.log 2 + ∑ j, m j) (d := F.g id * Fintype.card ι)
    fun L => ?_
  choose ω hω using w364099 (F := F) (σ := σ) (L := L) hw hw1 fun j => (hS j).2
  let N (b : ι → Fin (L + 1)) := ⌊2 * (Λ ^ L / ∏ j, Real.exp (m j / G) ^ (b j : ℕ))⌋₊
  have w595136 : 0 < N 0 := Nat.floor_pos.2 (by simp; nlinarith [one_le_pow₀ (n := L) hΛ])
  have : Nonempty (Fin (N 0)) := ⟨⟨0, w595136⟩⟩
  have w573381 b := w072528 (L := L) hm hG h0 hΛ (hω b)
  have := (hF.le' (w293210 (fun j => (hS j).1) N fun b => σ (ω b))
    ((w356815.w189308 _ 0).v163401.v915263 (w085598 (w842208 _) (w081962 (w388647
      fun k : (Σ j, Fin ((0 : ι → Fin (L + 1)) j + 1)) => (hS k.1).2) _)))
    (w525196 hB hS h L (fun n hn b => w873855 hn (by positivity) (w369386 hc n L b))
      fun b => σ (ω b)) id).trans
    (F.w044907 _ id ((F.v479103 _).trans (w573381 0)) w573381)
  rw [F.pow, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at this
  push_cast at this
  linarith

end w357961.w417094
