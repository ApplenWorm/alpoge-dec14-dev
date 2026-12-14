import P.M41287

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888 w439130.w906888.w565755
open w357961.w080701 (w702044)

namespace w452642

section Witt
variable {p : ℕ} [Fact p.Prime]

theorem w781027 {x y : v608917 p} {n : ℕ} (hn : 0 < n) (h : (p : v608917 p) ^ n ∣ x - y) :
    x.coeff 0 = y.coeff 0 := by
  obtain ⟨z, hz⟩ := h
  have e := congrArg WittVector.constantCoeff hz
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hn.ne', zero_mul,
      sub_eq_zero,
    WittVector.constantCoeff_apply, WittVector.constantCoeff_apply] at e
  exact e

theorem w320884 {A σ : Type} {w w' : Matrix σ A (v608917 p)} (hw : w012146 w) {n : ℕ}
    (hn : 0 < n)
    (h : ∀ α l, (p : v608917 p) ^ n ∣ w α l - w' α l) : w012146 w' := by
  have e : (fun α l => (w α l).coeff 0) = fun α l => (w' α l).coeff 0 := by
    funext α l
    exact w781027 hn (h α l)
  unfold w012146
  rw [← e]
  exact hw

theorem w730693 {A : Type} {r : A → v608917 p} (a : A) (ha : r a = 1) :
    w012146 (w304585 r) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h a
  simp [w304585, ha] at this

theorem w969823 (w430034 : w327954) {A : Type} [Fintype A] [DecidableEq A] (n : ℕ)
    (r : A → v608917 p) :
    ∃ (L : ℕ) (k : Fin L → A) (c : Fin L → ℕ) (t : Fin L → w702044 p),
      (∀ a, (p : v608917 p) ^ n ∣ r a - w109639 k c t a) ∧ ∀ f : A → ℝ, ∑ q, f (k q) = n * ∑ a,
          f a := by
  choose T hT using fun a => w430034 p n (r a)
  let e := Fintype.equivFin (A × Fin n)
  refine ⟨Fintype.card (A × Fin n), fun q => (e.symm q).1, fun q => (e.symm q).2,
    fun q => T (e.symm q).1 (e.symm q).2, fun a => ?_, fun f => ?_⟩
  · have hs : w109639 (fun q => (e.symm q).1) (fun q => ((e.symm q).2 : ℕ))
        (fun q => T (e.symm q).1 (e.symm q).2) a =
        ∑ c ∈ Finset.range n, (p : v608917 p) ^ c * WittVector.teichmuller p (T a c) := by
      simp only [w109639, Finset.sum_apply]
      rw [Equiv.sum_comp e.symm (fun q : A × Fin n =>
        (Pi.single q.1 ((p : v608917 p) ^ (q.2 : ℕ) * WittVector.teichmuller p (T q.1 q.2)) : A →
            v608917 p) a),
        Fintype.sum_prod_type, Finset.sum_eq_single a, ← Fin.sum_univ_eq_sum_range]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    rw [hs]
    exact hT a
  · rw [Equiv.sum_comp e.symm (fun q : A × Fin n => f q.1), Fintype.sum_prod_type]
    simp [Finset.mul_sum]

end Witt

section Cone
variable {X : Type} [MetricSpace X] [w903466 X] [v767560 X]

theorem w377017 {σ : Type} (s : Finset σ) (u v : σ → X) :
    dist (w080701.w381257 s u) (w080701.w381257 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold w080701.w381257
  rw [← Finset.sum_map_toList s fun i => dist (u i) (v i)]
  generalize s.toList = m
  induction m with
  | nil => simp
  | cons a m ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (w933315 _ _ _ _).trans (add_le_add le_rfl ih)

theorem w860586 {N : ℕ} (x y : Fin (N + 1) → X) {D : ℝ} (h : ∀ i, dist (x i) (y i) ≤ D) :
    dist (w080701.w381257 Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • x i)
      (w080701.w381257 Finset.univ fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • y i) ≤ D := by
  refine (w377017 _ _ _).trans ?_
  simp only [w903466.v039638]
  calc ∑ i, (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * dist (x i) (y i)
      ≤ ∑ _i : Fin (N + 1), (((N + 1 : ℕ) : ℝ≥0)⁻¹ : ℝ≥0) * D :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (by positivity)
    _ = D := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        push_cast
        field_simp

end Cone

theorem w869777 {d D B : ℝ}
    (h : ∀ N : ℕ, ∃ a b : ℝ, d ≤ a + D + b ∧ a ^ 2 * ((N : ℝ) + 1) ≤ B ∧ b ^ 2 * ((N : ℝ) + 1) ≤
        B) : d ≤ D := by
  by_contra hlt
  rw [not_le] at hlt
  have he : 0 < d - D := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * B / (d - D) ^ 2)
  obtain ⟨a, b, hd, ha, hb⟩ := h N
  have h0 : (d - D) ^ 2 ≤ (a + b) ^ 2 := pow_le_pow_left₀ he.le (by linarith) 2
  have h1 : (d - D) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have hs : (0 : ℝ) < N + 1 := by positivity
  have h2 := mul_le_mul_of_nonneg_right h1 hs.le
  rw [div_lt_iff₀ (by positivity)] at hN
  nlinarith

section Rule
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n}
  {ξ : w672285 W n}

theorem w863133 (hT : w606012 ζ ξ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    (Z : A → w131897 → ZMod (p ^ n)) (V : B → w131897 → ZMod (p ^ n)) (w259312 : w369767 fun ω α => Sum.elim Z V α ω)
    (g : B → v608917 p) (hg : w012146 (w304585 g)) (a : Unit × Fin n → ℝ≥0) :
    ξ (Sum.elim Z V) (w304585 (Sum.elim 0 g)) a = ξ V (w304585 g) a := by
  have hV : w369767 fun ω b => V b ω := w259312.v182645 (i := Sum.inr) Sum.inr_injective
  let M : Matrix B (A ⊕ B) ℤ := Matrix.of fun b γ => if γ = Sum.inr b then 1 else 0
  have w951878 : ∀ b ω, ∑ γ, (M b γ : ZMod (p ^ n)) * Sum.elim Z V γ ω = V b ω := by
    intro b ω
    simp [M]
  have w784294 : w304585 g * M.map (Int.cast : ℤ → v608917 p) = w304585 (Sum.elim 0 g) := by
    refine Matrix.ext fun u γ => ?_
    rcases γ with γ | γ <;> simp [M, w304585, Matrix.mul_apply, Matrix.map_apply, Matrix.of_apply]
  have h := hT.pull (Sum.elim Z V) M (w304585 g) a w259312 (by simp only [w951878]; exact hV) hg
  simp only [w951878, w784294] at h
  exact h.symm

omit [NeZero p] in
theorem w227267 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : w702044 p) :
    w304585 (Sum.elim (Pi.single k ((p : v608917 p) ^ c * WittVector.teichmuller p t))
        (Pi.single b 1)) =
      w846462 b k c t := by
  refine Matrix.ext fun u x => ?_
  rcases x with x | x <;> simp [w304585, w846462, Pi.single_apply]

theorem w695578 (hT : w606012 ζ ξ) {A : Type} [Fintype A] [DecidableEq A]
    (Z Z' : A → w131897 → ZMod (p ^ n))
    {N L : ℕ} (V : Fin (N + 1) × Fin L → w131897 → ZMod (p ^ n)) (w259312 : w369767 fun ω α => Sum.elim Z V α ω)
    (w538796 : w369767 fun ω α => Sum.elim Z' V α ω) (hL : 0 < L) (k : Fin L → A) (c : Fin L → ℕ)
    (t : Fin L → w702044 p)
    (j : Fin n) (i : Fin (N + 1)) {D : Fin L → ℝ}
    (hD : ∀ q, dist (ξ (Sum.elim Z V) (w846462 (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1))
      (ξ (Sum.elim Z' V) (w846462 (i, q) (k q) (c q) (t q)) (Pi.single ((), j) 1)) ≤ D q) :
    dist (w950122 ξ Z V k c t j i) (w950122 ξ Z' V k c t j i) ≤ ∑ q, D q := by
  have hg := w730693
    (r := fun q : Fin (N + 1) × Fin L => if q.1 = i then (1 : v608917 p) else 0) (i, ⟨0, hL⟩) (by simp)
  unfold w950122
  beta_reduce
  rw [w863133 hT Z V w259312 _ hg, w863133 hT Z' V w538796 _ hg]
  refine (w933315 _ _ _ _).trans ?_
  rw [dist_self, zero_add]
  refine (w377017 _ _ _).trans (Finset.sum_le_sum fun q _ => ?_)
  rw [w227267]
  exact hD q

end Rule

end w452642

theorem w809327 : w452642 := by
  intro hlim w430034 w850081 w681908 p _ _ W n ζ ξ κ hn hp hex hT hfr κ₁ l hz A _ _ Z Z' v j w512847 hZ' w573381
  beta_reduce at hfr hz ⊢
  obtain ⟨L, k, c, t, w666504, hsum⟩ := w452642.w969823 w430034 n (v ())
  have hcong : ∀ α q, (p : v608917 p) ^ n ∣ v α q - w304585 (w109639 k c t) α q := fun _ q => w666504 q
  have hv' : w012146 (w304585 (w109639 k c t)) := w452642.w320884 w573381 hn hcong
  have hL : 0 < L := by
    rcases Nat.eq_zero_or_pos L with h | h
    · subst h
      exact absurd (funext fun q => by simp [w304585, w109639]) (hv'.ne_zero ())
    · exact h
  rw [hT.congr Z v _ _ w512847 w573381 hcong, hT.congr Z' v _ _ hZ' w573381 hcong]
  have e : 4 * ((l : ℝ) * n) * ∑ α, √(w080701.H fun ω => Z α ω - Z' α ω) =
      ∑ q, 4 * (l : ℝ) * √(w080701.H fun ω => Z (k q) ω - Z' (k q) ω) := by
    rw [hsum fun α => 4 * (l : ℝ) * √(w080701.H fun ω => Z α ω - Z' α ω), ← Finset.mul_sum]
    ring
  rw [e]
  refine w452642.w869777 (B := L * ((j : ℝ) + 1) * κ) fun N => ?_
  obtain ⟨V, w259312, w538796, w796801⟩ := hT.w215328 (B := Fin (N + 1) × Fin L) Z Z' w512847 hZ'
  have h1 := w850081 p W n ζ ξ κ hfr Z N L V k c t j w259312 hv'
  have h2 := w850081 p W n ζ ξ κ hfr Z' N L V k c t j w538796 hv'
  have hN : (0 : ℝ) < N + 1 := by positivity
  rw [le_div_iff₀ hN] at h1 h2
  have hmid := w452642.w860586 (w950122 ξ Z V k c t j)
      (w950122 ξ Z' V k c t j) fun i =>
    w452642.w695578 hT Z Z' V w259312 w538796 hL k c t j i
      (D := fun q => 4 * (l : ℝ) * √(w080701.H fun ω => Z (k q) ω - Z' (k q) ω)) fun q =>
        w681908 hlim p W n ζ ξ κ hn hp hex hT hfr κ₁ l hz Z Z' V w259312 w538796 w796801 (i, q) (k q)
            (c q) (t q) j
  refine ⟨_, _, ?_, h1, h2⟩
  refine (dist_triangle4 _ _ _ _).trans (add_le_add (add_le_add le_rfl hmid)
      (le_of_eq (dist_comm _ _)))

end w439130.w906888.w565755.v249888
