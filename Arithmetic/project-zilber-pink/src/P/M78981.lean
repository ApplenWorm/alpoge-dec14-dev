import P.M32178

set_option autoImplicit false

noncomputable section
namespace w228282.w240050
open Matrix Filter Topology w810138.v028199 MvPolynomial

variable {g r K : ℕ}

def w916375 (M : ℕ) (w219224 : Fin g → ℤ) (m : Fin r → ℤ) (n : Fin g → ℤ) : Fin (g + r) → ℂ :=
  Fin.addCases (fun i => (n i : ℂ) - w219224 i / M) fun j => (m j : ℂ)

def w438055 (M : ℕ) (φ : w599178 (g + r) → ℂ) : Prop :=
  ∃ (w219224 : Fin g → ℤ) (m : Fin r → ℤ) (co : (Fin g → ℤ) → ℂ), (∀ j, m j = 0 ∨ m j = 1) ∧ (∀ n, ‖co n‖ ≤ 1) ∧
    ∀ T, φ T = ∑' n, co n * Complex.exp (2 * Real.pi * Complex.I * ((w916375 M w219224 m n ⬝ᵥ T *ᵥ w916375 M w219224 m n) / 2))

theorem w099335 (ha : w787185) (M : ℕ) (hM : 0 < M) (w : Fin K → Fin (g + r) → ℤ)
    (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a) (w219224 : Fin g → ℤ) (m : Fin r → ℤ) (co : (Fin g → ℤ) → ℂ)
    (w734129 : ∀ n, ‖co n‖ ≤ 1) (c : ℝ) (hc : 0 < c) :
    ∃ F : (Fin K → ℂ) → ℂ, (∀ ζ, F (w745872 ζ) = ∑' n, co n * Complex.exp
      (2 * Real.pi * Complex.I * ((w916375 M w219224 m n ⬝ᵥ v918804 w ζ *ᵥ w916375 M w219224 m n) / 2))) ∧
      ∀ q ∈ closure (w745872 '' {ζ | w135607 c (v918804 w ζ)}), AnalyticAt ℂ F q := by
  classical
  obtain ⟨F, h1, h2⟩ := w413139.w290733 ha M hM w hw (Fin.addCases w219224 fun _ => 0)
    (fun n => if (fun j => n (Fin.natAdd g j)) = m then co fun i => n (Fin.castAdd r i) else 0)
    (fun n => by split_ifs; exacts [w734129 _, by simp]) c hc
  refine ⟨F, fun ζ => (h1 ζ).trans ?_, h2⟩
  have inj : Function.Injective fun n : Fin g → ℤ => (Fin.addCases n m : Fin (g + r) → ℤ) := fun n n' e =>
    funext fun i => by simpa using congrFun e (Fin.castAdd r i)
  rw [← inj.tsum_eq]
  · refine tsum_congr fun n => ?_
    have : (fun a => (((Fin.addCases n m : Fin (g + r) → ℤ) a : ℤ) : ℂ) -
        ((Fin.addCases w219224 fun _ => 0 : Fin (g + r) → ℤ) a : ℤ) / M) = w916375 M w219224 m n := by
      funext a
      induction a using Fin.addCases <;> simp [w916375]
    rw [this]
    simp
  · intro n hn
    have : (fun j => n (Fin.natAdd g j)) = m := by
      by_contra k
      exact hn (by simp [k])
    refine ⟨fun i => n (Fin.castAdd r i), funext fun a => ?_⟩
    induction a using Fin.addCases <;> simp [← this]

def w899098 (K : ℕ) (p : Fin r × Fin r) : Fin (K + r * r) := Fin.natAdd K (finProdFinEquiv p)
def v458770 (b : Bool) : ℤ := cond b 1 (-1)
def w131897 (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : w599178 r :=
  Matrix.of fun a b => (v458770 (s (a, b)) : ℂ) * ζ (w899098 K (a, b))
def v208596 (ζ : Fin (K + r * r) → ℂ) : Fin K → ℂ := fun j => ζ (Fin.castAdd _ j)
def w829584 (w : Fin K → Fin (g + r) → ℤ) (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : w599178 (g + r) :=
  v918804 w (v208596 ζ) + v990159 g (w131897 s ζ + (w131897 s ζ)ᵀ)
def v542655 (k : ℕ) (w : Fin K → Fin (g + r) → ℤ) (s : Fin r × Fin r → Bool) (ζ : Fin (K + r * r) → ℂ) : Prop :=
  (∀ i j, v918804 w (v208596 ζ) (Fin.natAdd g i) (Fin.natAdd g j) = if i = j then v081207 k (v918804 w (v208596 ζ)) else 0) ∧
    (w131897 s ζ).IsSymm

theorem w559290 (b : Bool) : (v458770 b : ℂ) * v458770 b = 1 := by cases b <;> simp [v458770]

theorem w356008 (w : Fin K → Fin (g + r) → ℤ) (a b : Fin (g + r)) :
    w280104 fun ζ : Fin (K + r * r) → ℂ => v918804 w (v208596 ζ) a b := by
  have := w499911 Finset.univ _ fun j => (w454949 (K := K + r * r) (Fin.castAdd _ j)).mul (w j a * w j b)
  simpa [v918804, v208596, mul_comm] using this

theorem w438658 (s : Fin r × Fin r → Bool) (a b : Fin r) : w280104 fun ζ : Fin (K + r * r) → ℂ => w131897 s ζ a b :=
  (w454949 _).mul _

theorem w603333 (h0 : w239087) (ha : w787185) (M : ℕ) (hM : 0 < M) (δ : ℕ) (ι L κ β : Type) [Fintype ι] [Fintype L]
    [Fintype κ] [Fintype β] {α : Type} [Fintype α] (θ : w599178 (g + r) → α → ℂ) (hθ : ∀ k, w438055 M fun T => θ T k)
    {ε : ℝ} (hε : 0 < ε) (w : Fin K → Fin (g + r) → ℤ) (hw : ∀ j a, ((2 * M : ℕ) : ℤ) ∣ w j a)
    (hi : Function.Injective (v918804 w)) (s : Fin r × Fin r → Bool) (k : ℕ) {c : ℝ} (hc : 0 < c) (B : ℝ) :
    w830823 δ ι L κ β θ ε (w829584 w s '' {ζ | v542655 k w s ζ ∧ w135607 c (v918804 w (v208596 ζ)) ∧
      ∀ j, 0 ≤ (ζ j).im ∧ |(ζ j).re| ≤ B}) := by
  have l1 : ∀ p : Fin (g + r) × Fin (g + r), w280104 fun ζ => v676901 (w829584 w s ζ) p := by
    rintro ⟨a, b⟩
    refine (w356008 w a b).add (ψ := fun ζ => v990159 g (w131897 s ζ + (w131897 s ζ)ᵀ) a b) ?_
    induction a using Fin.addCases with
    | left a => simpa only [w147076] using w028247
    | right i =>
      induction b using Fin.addCases with
      | left b => simpa only [w638499] using w028247
      | right j =>
        simp only [w967581]
        exact (w438658 s i j).add (w438658 s j i)
  choose w654880 hB using l1
  choose C1 w821773 using fun p : Fin r × Fin r => (w356008 w (Fin.natAdd g p.1) (Fin.natAdd g p.2)).v121055
    ((w499911 Finset.univ _ fun a : Fin g => w356008 w (Fin.castAdd r a) (Fin.castAdd r a)).mul
      (if p.1 = p.2 then k else 0))
  choose w171972 w221389 using fun p : Fin r × Fin r => (w438658 (K := K) s p.2 p.1).v121055 (w438658 s p.1 p.2)
  have con : ∀ ζ, v957874 (Sum.elim C1 w171972) ζ =
      Sum.elim (fun p : Fin r × Fin r => if p.1 = p.2 then k * Complex.I else 0) 0 ↔ v542655 k w s ζ := by
    intro ζ
    rw [funext_iff, Sum.forall, v542655, Matrix.IsSymm.ext_iff, Prod.forall, Prod.forall]
    refine and_congr (forall₂_congr fun i j => ?_) (forall₂_congr fun i j => ?_)
    · simp only [v957874, Sum.elim_inl, ← w821773, v081207]
      split_ifs
      · push_cast
        constructor <;> intro h <;> linear_combination h
      · simp
    · simp only [v957874, Sum.elim_inr, ← w221389, Pi.zero_apply, sub_eq_zero]
  have w419095 : ∀ ζ, (w829584 w s ζ).IsSymm := fun ζ => by
    refine (w079800 _ _).add (Matrix.IsSymm.ext fun a b => ?_)
    induction a using Fin.addCases with
    | left a => rw [w147076, w638499]
    | right i =>
      induction b using Fin.addCases with
      | left b => rw [w147076, w638499]
      | right j => simp [w967581, add_comm]
  refine v716923 h0 δ L κ β θ hε (w829584 w s) w654880 (Sum.elim C1 w171972) _ (fun ζ => funext fun p => hB p ζ) w419095
    (fun ζ a ζ' b e => ?_) _ B (fun ζ h => ⟨(con ζ).2 h.1, h.2.2⟩) (fun x => ∏ p, x (w899098 K p))
    (fun q => Finset.analyticAt_fun_prod _ fun p _ =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (w899098 K p)).analyticAt q)
    (fun ζ => Finset.prod_ne_zero_iff.2 fun _ _ => Complex.exp_ne_zero _) fun j => ?_
  · obtain ⟨a1, a2⟩ := (con ζ).1 a
    obtain ⟨w747348, w583709⟩ := (con ζ').1 b
    have e1 : ∀ a b, v918804 w (v208596 ζ) (Fin.castAdd r a) b = v918804 w (v208596 ζ') (Fin.castAdd r a) b := fun a b => by
      simpa [w829584, w147076] using congrFun (congrFun e (Fin.castAdd r a)) b
    have e2 : v918804 w (v208596 ζ) = v918804 w (v208596 ζ') := by
      ext a b
      induction a using Fin.addCases with
      | left a => exact e1 a b
      | right i =>
        induction b using Fin.addCases with
        | left b => simpa [w829584, w638499] using congrFun (congrFun e (Fin.natAdd g i)) (Fin.castAdd r b)
        | right j => simp only [a1, w747348, v081207, e1]
    funext j
    induction j using Fin.addCases with
    | left j => exact congrFun (hi e2) j
    | right j =>
      obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective j
      have w694113 := congrFun (congrFun e (Fin.natAdd g i)) (Fin.natAdd g j)
      simp only [w829584, e2, a2.eq, w583709.eq, Matrix.add_apply, w967581] at w694113
      simp only [w131897, Matrix.of_apply] at w694113
      show ζ (w899098 K (i, j)) = ζ' (w899098 K (i, j))
      linear_combination (v458770 (s (i, j)) : ℂ) / 2 * w694113 - (ζ (w899098 K (i, j)) - ζ' (w899098 K (i, j))) * w559290 (s (i, j))
  · obtain ⟨w219224, m, co, m1, c1, hT⟩ := hθ j
    obtain ⟨F, f1, f2⟩ := w099335 ha M hM w hw w219224 m co c1 c hc
    have : ∀ p : Fin r × Fin r, ∃ n : ℕ, (n : ℂ) = 1 + m p.1 * m p.2 * v458770 (s p) := fun p => by
      rcases m1 p.1 with a | a <;> rcases m1 p.2 with b | b <;> rw [a, b]
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
      · exact ⟨1, by simp⟩
      · cases s p
        · exact ⟨0, by simp [v458770]⟩
        · exact ⟨2, by simp [v458770]; norm_num⟩
    choose n hn using this
    have pf : ∀ q, AnalyticAt ℂ (v208596 : (Fin (K + r * r) → ℂ) → _) q := fun q => AnalyticAt.pi fun j =>
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (Fin.castAdd _ j)).analyticAt q
    refine ⟨fun x => F (v208596 x) * ∏ p, x (w899098 K p) ^ n p, fun ζ => ?_, fun q hq => AnalyticAt.fun_mul
      ((f2 _ (map_mem_closure (continuous_iff_continuousAt.2 fun q => (pf q).continuousAt) hq ?_)).comp (pf q))
      (Finset.analyticAt_fun_prod _ fun p _ =>
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) (w899098 K p)).analyticAt q).fun_pow _)⟩
    · show F (w745872 (v208596 ζ)) * _ = _
      rw [f1, show θ (w829584 w s ζ) j = _ from hT _, ← tsum_mul_right, ← tsum_mul_right]
      refine tsum_congr fun a => ?_
      simp only [w745872, ← Complex.exp_nat_mul, ← Complex.exp_sum, mul_assoc (co a), ← Complex.exp_add, hn, w829584,
        add_mulVec, dotProduct_add, w651828]
      congr 2
      have e : ∑ i, ∑ j, w916375 M w219224 m a (Fin.natAdd g i) * (w131897 s ζ + (w131897 s ζ)ᵀ) i j * w916375 M w219224 m a (Fin.natAdd g j) =
          2 * ∑ p : Fin r × Fin r, m p.1 * m p.2 * v458770 (s p) * ζ (w899098 K p) := by
        simp only [w916375, Fin.addCases_right, Matrix.add_apply, transpose_apply, mul_add, add_mul,
          Finset.sum_add_distrib, w131897, Matrix.of_apply, Fintype.sum_prod_type, two_mul]
        congr 1
        · exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [e, add_div, mul_add, add_assoc, mul_div_cancel_left₀ _ two_ne_zero, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun p _ => by ring
    · rintro _ ⟨ζ, h, rfl⟩
      exact ⟨v208596 ζ, h.2.1, rfl⟩

theorem w803029 (h0 : w239087) (hch : w831040) (ha : w787185) (M : ℕ) (hM : 0 < M) (δ : ℕ) (ι L κ β : Type)
    [Fintype ι] [Fintype L] [Fintype κ] [Fintype β] {α : Type} [Fintype α] (θ : w599178 (g + r) → α → ℂ)
    (hθ : ∀ k, w438055 M fun T => θ T k) {ε : ℝ} (hε : 0 < ε) {c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B) :
    w830823 δ ι L κ β θ ε {T | w347849 c B T} := by
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * (g * r) / c + 1 : ℝ)
  have c1 : 0 < min (c / 2) 1 := by positivity
  have c2 : 0 < min c 1 := by positivity
  obtain ⟨n, K, w, B₁, h1, h2, h3⟩ := hch (g + r) (2 * M) _ ((g + 1) / c + k) (by omega) c1
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = B + k * (g * B) + 1 := ⟨_, rfl⟩
  have p1 : 0 ≤ k * (g * B) := by positivity
  have w109557 : 0 < D := by linarith
  refine w660881 _ (fun x : Fin n × (Fin r × Fin r → Bool) => w603333 h0 ha M hM δ ι L κ β θ hθ hε (w x.1)
    (h1 x.1) (h2 x.1) x.2 k (mul_pos c1 c2) (max (D * B₁) D)) _ fun T hT => ?_
  have hT : w347849 c B T := hT
  let Ω : w599178 r := Matrix.of fun i j =>
    (T (Fin.natAdd g i) (Fin.natAdd g j) - if i = j then v081207 k T else 0) / 2
  have w214037 : Ω.IsSymm := Matrix.IsSymm.ext fun i j => by simp [Ω, hT.w419095.apply, eq_comm]
  let T' := T - v990159 g (Ω + Ωᵀ)
  have t1 : ∀ a b, T' (Fin.castAdd r a) b = T (Fin.castAdd r a) b := fun a b => by simp [T', w147076]
  have t2 : ∀ a b, T' a (Fin.castAdd r b) = T a (Fin.castAdd r b) := fun a b => by simp [T', w638499]
  have w823203 : v081207 k T' = v081207 k T := by simp only [v081207, t1]
  have w748634 : ∀ i j, T' (Fin.natAdd g i) (Fin.natAdd g j) = if i = j then v081207 k T' else 0 := fun i j => by
    rw [w823203]
    simp only [T', w214037.eq, Matrix.sub_apply, w967581, Matrix.add_apply]
    simp [Ω]
  have w874698 : w580876 T' = w580876 T := by simp only [w580876, t1]
  have w673434 : ∀ i j : Fin r, |(if i = j then v081207 k T else 0).re| ≤ k * (g * B) := fun i j => by
    split_ifs
    · have : (v081207 k T).re = k * ∑ a, (T (Fin.castAdd r a) (Fin.castAdd r a)).re := by simp [v081207]
      rw [this, abs_mul, Nat.abs_cast]
      refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Nat.cast_nonneg k)
      simpa using Finset.sum_le_sum (s := Finset.univ) fun (a : Fin g) _ => hT.re (Fin.castAdd r a) (Fin.castAdd r a)
    · simpa using p1
  have w894435 : w347849 c D T' := by
    refine ⟨Matrix.IsSymm.ext fun a b => ?_, fun a b => ?_, w874698 ▸ hT.lo, w874698 ▸ hT.off, w874698 ▸ hT.q, by
      simpa only [w874698, t1] using hT.v⟩
    · induction a using Fin.addCases with
      | left a => rw [t1, t2, hT.w419095.apply]
      | right i =>
        induction b using Fin.addCases with
        | left b => rw [t1, t2, hT.w419095.apply]
        | right j => simp only [w748634, eq_comm]
    · induction a using Fin.addCases with
      | left a => rw [t1]; linarith [hT.re (Fin.castAdd r a) b]
      | right i =>
        induction b using Fin.addCases with
        | left b => rw [t2]; linarith [hT.re (Fin.natAdd g i) (Fin.castAdd r b)]
        | right j => rw [w748634, w823203]; linarith [w673434 i j]
  obtain ⟨y, w223984, y2, w501625⟩ := w200837 hc k hk T' w894435 w748634
  have i0 := inv_pos.2 w109557
  obtain ⟨i, ζ, w617143, w020316⟩ := h3 (((D⁻¹ : ℝ) : ℂ) • T') (fun a => D⁻¹ * y a) (w894435.w419095.smul _)
    (fun a => mul_pos i0 (c2.trans_le (w223984 a)))
    (fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, abs_mul, abs_of_pos i0, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (y2 a b) i0.le)
    (fun a b => by
      rw [Matrix.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos i0, inv_mul_le_iff₀ w109557, mul_one]
      exact w894435.re a b)
    (fun m => by
      have := mul_le_mul_of_nonneg_left (w501625 m) i0.le
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.im_ofReal_mul, Finset.mul_sum] at this ⊢
      convert this using 2 with a _ a _
      · ring
      · exact Finset.sum_congr rfl fun b _ => by ring)
  let s : Fin r × Fin r → Bool := fun p => decide (0 ≤ (Ω p.1 p.2).im)
  let ξ : Fin (K i + r * r) → ℂ := Fin.addCases (fun j => D * ζ j) fun j =>
    v458770 (s (finProdFinEquiv.symm j)) * Ω (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  have x1 : v918804 (w i) (v208596 ξ) = T' := by
    ext a b
    have := congrFun (congrFun w617143 a) b
    have D1 : (D : ℂ) ≠ 0 := by exact_mod_cast w109557.ne'
    simp only [v918804, v208596, ξ, Fin.addCases_left, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc,
      ← Finset.mul_sum, Complex.ofReal_inv] at this ⊢
    rw [this, mul_inv_cancel_left₀ D1]
  have w838305 : w131897 s ξ = Ω := by
    ext a b
    simp only [w131897, ξ, w899098, Fin.addCases_right, Matrix.of_apply, Equiv.symm_apply_apply, ← mul_assoc, w559290, one_mul]
  refine ⟨(i, s), ξ, ⟨⟨x1 ▸ w748634, w838305 ▸ w214037⟩, fun m => ?_, fun j => ?_⟩, by simp only [w829584, x1, w838305, T', sub_add_cancel]⟩
  · rw [x1, mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ c1.le) ((w501625 m).trans_eq ?_)
    · rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (w223984 a) (sq_nonneg _)
    · simp only [dotProduct, mulVec, Matrix.map_apply, Finset.mul_sum, mul_assoc]
  · induction j using Fin.addCases with
    | left j =>
      simp only [ξ, Fin.addCases_left, Complex.im_ofReal_mul, Complex.re_ofReal_mul, abs_mul, abs_of_pos w109557]
      exact ⟨mul_nonneg w109557.le (w020316 j).1, le_max_of_le_left (mul_le_mul_of_nonneg_left (w020316 j).2 w109557.le)⟩
    | right j =>
      simp only [ξ, Fin.addCases_right]
      generalize finProdFinEquiv.symm j = p
      have b : |(Ω p.1 p.2).re| ≤ max (D * B₁) D := by
        refine le_max_of_le_right ?_
        have w747348 := abs_le.1 (hT.re (Fin.natAdd g p.1) (Fin.natAdd g p.2))
        have w583709 := abs_le.1 (w673434 p.1 p.2)
        simp only [Ω, Matrix.of_apply, Complex.div_ofNat_re, Complex.sub_re]
        rw [abs_le]
        constructor <;> linarith [w747348.1, w747348.2, w583709.1, w583709.2]
      by_cases h : 0 ≤ (Ω p.1 p.2).im
      · have : v458770 (s p) = 1 := by simp [s, v458770, h]
        rw [this, Int.cast_one, one_mul]
        exact ⟨h, b⟩
      · have : v458770 (s p) = -1 := by simp [s, v458770, h]
        rw [this, Int.cast_neg, Int.cast_one, neg_one_mul, Complex.neg_im, Complex.neg_re, abs_neg]
        exact ⟨by linarith, b⟩

end w228282.w240050
