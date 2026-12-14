import P.M06141
import P.M31552
import P.M11191

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w609834

variable {ι : Type} [DecidableEq ι] {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K]

theorem w579525 {T T' : Finset ι} (h : T ⊆ T') (l : ι) : w502878 T l ≤ w502878 T' l := by
  unfold w502878
  split_ifs with h1 h2
  exacts [le_rfl, (h2 (h h1)).elim, zero_le_one, le_rfl]

omit [DecidableEq ι] in
theorem w215266 {dep : ι → ℕ} {y : w300491 p ι K} {ω ω' : ι → ℝ} (h : ∀ l, ω l ≤ ω' l)
    {θ : ℝ} :
    w084218 dep K y ω θ ≤ w084218 dep K y ω' θ :=
  fun _ hQ => w230301.2 fun a ha => lt_of_lt_of_le (w230301.1 hQ a ha) (w946431 h a)

theorem w037433 [Fintype ι] {dep : ι → ℕ} {y y' : w300491 p ι K} {T : Finset ι} {θ : ℝ}
    (h : ∀ l ∈ T, ∀ i < dep l, (y l).coeff i = (y' l).coeff i) :
    w084218 dep K y (w502878 T) θ = w084218 dep K y' (w502878 T) θ := by
  refine w958461 fun l hl => w711854.w763967.2 fun i hi => h l ?_ i hi
  by_contra h'
  exact hl (by simp [w502878, h'])

end w609834

open w609834 in
theorem w738276 : w609834 := by
  intro ι _ _ p _ dep y y' T T' θ h hT
  rw [w037433 h]
  exact w215266 (w579525 hT)

end w439130.w906888.v285448

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial w949381

namespace w599863
variable {ι : Type} [Fintype ι] {n : ℕ} {p : ℕ} [Fact p.Prime]

omit [Fintype ι] in
theorem w904668 [DecidableEq ι] {T : Finset ι} {m : ℕ} {σ : Type}
    {u : σ → WittVector p (v129527 (w080701.w702044 p) (fun _ : ι => n))}
    {γ : ℤ} (hγ : 0 ≤ γ) (hu : ∀ i, w548559.w265716
        (w100584 p (fun _ : ι => n) (w080701.w702044 p) n T) γ m (u i))
    {P : MvPolynomial σ (v608917 p)} {e : ℕ} (hP : P.totalDegree ≤ e) :
    w548559.w265716 (w100584 p (fun _ : ι => n) (w080701.w702044 p) n T) (e * γ) m
        (eval₂ (WittVector.map C) u P) := by
  classical
  rw [eval₂_eq]
  refine w548559.w265716.v078602 fun a ha => ?_
  have w728137 : ∀ s : Finset σ, w548559.w265716 (w100584 p (fun _ : ι => n) (w080701.w702044 p) n T)
      (((∑ i ∈ s, a i : ℕ) : ℤ) * γ) m (∏ i ∈ s, u i ^ a i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using w548559.w265716.v122109
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi]
      exact (((hu i).pow (a i)).mul ih).v712382 (by push_cast; ring)
  have hc : w548559.w265716 (w100584 p (fun _ : ι => n) (w080701.w702044 p) n T) 0 m
      (WittVector.map C (P.coeff a)) :=
    fun j _ => by
      rw [WittVector.map_coeff, zero_mul]
      exact w548559.w789809 _ _
  refine (hc.mul (w728137 a.support)).mono (w270500.w994173 (p := p)) ?_
  rw [zero_add]
  have h : ∑ i ∈ a.support, a i ≤ e := (le_totalDegree ha).trans hP
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hγ

theorem w662509 {κ : Type} [Fintype κ] (ρ : κ → MvPolynomial ι (v608917 p)) {k : ℕ}
    (hρ : ∀ c, (ρ c).totalDegree ≤ k)
    (hn : 0 < n) (B : v174850 (fun _ : κ => n)) :
    ev (w080701.w702044 p) (fun _ : κ => n) (w345619 p n ρ) (monomial B 1) ∈
      w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 (k * v957260 p 1 B) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hu : ∀ l : ι, w548559.w265716 (w100584 p (fun _ : ι => m + 1) (w080701.w702044 p)
      (m + 1) Finset.univ) 1 m
      (w317477 p (fun _ : ι => m + 1) (w080701.w702044 p) l) := fun l => by
    have h := w278581 (p := p) (dep := fun _ : ι => m + 1) (K := w080701.w702044 p) (n := m + 1)
      Finset.univ l m
    simp only [Finset.mem_univ, ite_true, Nat.sub_self, pow_zero] at h
    exact h
  have hz : ∀ c, w548559.w265716 (w100584 p (fun _ : ι => m + 1) (w080701.w702044 p) (m + 1) Finset.univ)
      ((k : ℕ) : ℤ) m
      (w345619 p (m + 1) ρ c) := fun c => by
    have h := w904668 zero_le_one hu (hρ c)
    rw [mul_one] at h
    exact h
  have hA : (monomial B (1 : w080701.w702044 p)) ∈ w271546 p (fun _ : κ => m + 1) (w080701.w702044 p) 1
      (v957260 p 1 B) := by
    refine w606670.2 fun a ha => ?_
    rw [Finset.mem_singleton.1 (support_monomial_subset ha)]
  exact w270500.w435199 (fun _ => le_rfl) hz hA

end w599863

theorem w188994 : w599863 := by
  intro ι κ _ _ n s k p _ ρ pl hn hk hρ
  constructor
  · intro j _
    have h1 : (X (pl j) : MvPolynomial ι (w080701.w702044 p)).totalDegree ≤ k := by
      rw [totalDegree_X]
      exact hk
    exact w414860 (w234772 hn _ h1)
  · intro B
    exact w414860 (w599863.w662509 ρ hρ hn B)

end w439130.w906888.v285448

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial w949381
open w357961.w560388 (w689164 w850890)

namespace w635607

theorem w010873 {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime]
    {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → v608917 p} {q : w722469 p dep (w080701.w702044 p) N} (x₀ : w689164 (w667447 ι V))
    (l : List (w689164 (w667447 ι V)))
    (h0 : q ∈ w938566 p dep N y x₀) (hl : ∀ w ∈ l, q ∈ w938566 p dep N y w) :
        q ∈ w938566 p dep N y (w689164.v350108 x₀ l) := by
  induction l with
  | nil => exact h0
  | cons a l ih =>
    show q ∈ w938566 p dep N y a ⊓ w938566 p dep N y (w689164.v350108 x₀ l)
    exact Submodule.mem_inf.2 ⟨hl a (List.mem_cons_self ..), ih fun w hw =>
        hl w (List.mem_cons_of_mem _ hw)⟩

variable {ι κ : Type} {m s k : ℕ} {p : ℕ} [Fact p.Prime]

theorem w538545 : ∀ t : w534253 ι κ Unit s, w198376 ι κ Unit (m + 1) s t ≤ m + 1 := by
  intro t
  unfold w198376
  split <;> omega

theorem w265298 [Fintype ι] [Fintype κ] (i : Fin s) (y : w300491 p (w534253 ι κ Unit s) (w080701.w702044 p))
    (hy : ∀ l, y (.inr (.inr (.inr (.inl (i, l))))) = y (.inl l)) (l : ι) :
    w548559.w265716 (w039200 (w198376 ι κ Unit (m + 1) s) (w080701.w702044 p) (m + 1) (w591434 κ i) y) (-1) m
      (w835798 (κ := κ) (φ := Unit) (n := m + 1) p i l) := by
  have hm := w651624 (dep := w198376 ι κ Unit (m + 1) s) (K := w080701.w702044 p) (n := m + 1)
      (w591434 κ i)
    y (.inl l : w534253 ι κ Unit s) (show m < w198376 ι κ Unit (m + 1) s (.inl l) from Nat.lt_succ_self m)
  have hc := w651624 (dep := w198376 ι κ Unit (m + 1) s) (K := w080701.w702044 p) (n := m + 1)
      (w591434 κ i)
    y (.inr (.inr (.inr (.inl (i, l)))) : w534253 ι κ Unit s)
    (show m < w198376 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l))))) from Nat.lt_succ_self m)
  simp only [w647922.w306918, w647922.w216464, ↓reduceIte] at hm hc
  have e1 : -(p : ℤ) ^ (m + 1 - w198376 ι κ Unit (m + 1) s (.inl l)) = -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  have e2 : -(p : ℤ) ^ (m + 1 - w198376 ι κ Unit (m + 1) s (.inr (.inr (.inr (.inl (i, l)))))) =
      -1 := by
    show -(p : ℤ) ^ (m + 1 - (m + 1)) = -1
    rw [Nat.sub_self, pow_zero]
  rw [e1] at hm
  rw [e2] at hc
  have key : w835798 (κ := κ) (φ := Unit) (n := m + 1) p i l =
      (w317477 p (w198376 ι κ Unit (m + 1) s) (w080701.w702044 p) (.inl l) -
          w300491.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) (w198376 ι κ Unit (m + 1) s)) y (.inl l)) -
        (w317477 p (w198376 ι κ Unit (m + 1) s) (w080701.w702044 p) (.inr (.inr (.inr (.inl (i, l))))) -
          w300491.map (C : w080701.w702044 p →+* v129527 (w080701.w702044 p) (w198376 ι κ Unit (m + 1) s)) y
            (.inr (.inr (.inr (.inl (i, l)))))) := by
    simp only [w835798, w660607, w300491.map, hy]
    abel
  rw [key]
  exact w647922.w772477 hm hc

theorem w637541 [Fintype ι] [Fintype κ] (n : ℕ) (z : ι → v608917 p)
    (ρ : κ → MvPolynomial ι (v608917 p)) (pl : ℕ → ι) (i : Fin s)
    (g : ι → Fin (w067630 ι n s k + 1)) (l : ι) :
    w197712 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inr (.inr (.inr (.inl (i, l))))) =
      w197712 (s := s) (k := k) n z ρ pl (.inr (.inr (i, g))) (.inl l) := by
  simp [w197712, w300491.v254319, w704587, w198376]

end w635607

end w439130.w906888.v285448

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v285448
open MvPolynomial NumberField v896959

namespace w631810

variable {F : Type} [Field F] [NumberField F]

theorem w803720 {Q : ℕ} {J : ℝ} {c : 𝓞 F} (hQ : 0 < Q) (h : (Q : ℝ) * w168457 c ≤ J) :
    house (c : F) ≤ Real.exp (J / Q) := by
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have h1 : w168457 c ≤ J / Q := by
    rw [le_div_iff₀ hQ']
    linarith [mul_comm (Q : ℝ) (w168457 c)]
  have h2 : (0 : ℝ) < max 1 (house (c : F)) := lt_of_lt_of_le one_pos (le_max_left _ _)
  calc house (c : F) ≤ max 1 (house (c : F)) := le_max_right _ _
    _ = Real.exp (w168457 c) := (Real.exp_log h2).symm
    _ ≤ Real.exp (J / Q) := Real.exp_le_exp.mpr h1

theorem w544920 (n : ℕ) : house (n : F) = n := by
  have h := house_intCast (K := F) (n : ℤ)
  rw [Int.cast_natCast] at h
  rw [h]
  simp

theorem w797177 {R ι : Type} [CommSemiring R] [Fintype ι] {k : ℕ} (ρ : MvPolynomial ι R)
    (hι : Fintype.card ι ≤ k) (hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k) : ρ.support.card ≤
        (k + 1) ^ k := by
  classical
  calc ρ.support.card ≤ (Fintype.piFinset fun _ : ι => Finset.range (k + 1)).card := by
        apply Finset.card_le_card_of_injOn (fun d : ι →₀ ℕ => (⇑d : ι → ℕ))
        · intro d hd
          simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range] at hd ⊢
          intro i
          have h1 : d i ≤ ∑ j, d j := Finset.single_le_sum (fun j _ => Nat.zero_le (d j))
              (Finset.mem_univ i)
          have h2 := hsum d hd
          omega
        · intro a _ b _ h
          exact DFunLike.coe_injective h
    _ = (k + 1) ^ Fintype.card ι := by simp [Fintype.card_piFinset]
    _ ≤ (k + 1) ^ k := Nat.pow_le_pow_right (by omega) hι

end w631810

open w631810 in
theorem w373196 : w631810 := by
  intro F _ _ ι _ k Q B J ρ x hι hQ hx hS
  obtain ⟨w795580, hc⟩ := hS
  have w513829 : 0 ≤ J := le_trans (mul_nonneg (Nat.cast_nonneg _) (v896959.w779849 _)) (hc 0)
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  have hsum : ∀ d ∈ ρ.support, ∑ i, d i ≤ k := fun d hd => by
    have h := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at h
    omega
  have hmono : ∀ d ∈ ρ.support, ((∏ i, x i ^ d i : ℕ) : ℝ) ≤ ((B : ℝ) + 1) ^ k := by
    intro d hd
    push_cast
    calc ∏ i, ((x i : ℝ)) ^ (d i) ≤ ∏ i, ((B : ℝ) + 1) ^ (d i) := by
          gcongr with i
          have h' : ((x i : ℕ) : ℝ) ≤ (B : ℝ) := by exact_mod_cast hx i
          linarith
      _ = ((B : ℝ) + 1) ^ (∑ i, d i) := Finset.prod_pow_eq_pow_sum _ _ _
      _ ≤ ((B : ℝ) + 1) ^ k := pow_le_pow_right₀ (by linarith) (hsum d hd)
  have hcard := w797177 ρ hι hsum
  have w573381 : house ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) ≤
      ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by
    have he : ((eval (fun m => (x m : 𝓞 F)) ρ : 𝓞 F) : F) =
        ∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)) := by
      rw [eval_eq']
      push_cast
      rfl
    rw [he]
    calc house (∑ d ∈ ρ.support, ((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F)))
        ≤ ∑ d ∈ ρ.support, house (((ρ.coeff d : 𝓞 F) : F) * (((∏ i, x i ^ d i : ℕ) : F))) :=
          house_sum_le_sum_house _ _
      _ ≤ ∑ d ∈ ρ.support, Real.exp (J / Q) * ((B : ℝ) + 1) ^ k := by
          apply Finset.sum_le_sum
          intro d hd
          refine (house_mul_le _ _).trans ?_
          rw [w544920]
          exact mul_le_mul (w803720 hQ (hc d)) (hmono d hd) (Nat.cast_nonneg _)
              (Real.exp_pos _).le
      _ = (ρ.support.card : ℝ) * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((k : ℝ) + 1) ^ k * (Real.exp (J / Q) * ((B : ℝ) + 1) ^ k) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast hcard
      _ = ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) := by ring
  have h1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h2 : (1 : ℝ) ≤ ((B : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have h3 : (1 : ℝ) ≤ Real.exp (J / Q) := Real.one_le_exp (div_nonneg w513829 (Nat.cast_nonneg Q))
  have hM1 : 1 ≤ ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have w463900 : w168457 (eval (fun m => (x m : 𝓞 F)) ρ) ≤
      Real.log (((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k * Real.exp (J / Q)) := by
    unfold w168457
    exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hM1 w573381)
  have n1 : ((k : ℝ) + 1) ^ k ≠ 0 := by positivity
  have w570428 : ((B : ℝ) + 1) ^ k ≠ 0 := by positivity
  have w829801 : ((k : ℝ) + 1) ^ k * ((B : ℝ) + 1) ^ k ≠ 0 := mul_ne_zero n1 w570428
  have w074350 : Real.exp (J / Q) ≠ 0 := (Real.exp_pos _).ne'
  rw [Real.log_mul w829801 w074350, Real.log_mul n1 w570428, Real.log_pow, Real.log_pow, Real.log_exp] at w463900
  have w809400 : ((B : ℝ) + 2) ≠ 0 := by positivity
  have w888237 : ((k : ℝ) + 1) ≠ 0 := by positivity
  rw [Real.log_mul w809400 w888237]
  have la : 0 ≤ Real.log ((k : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lb : 0 ≤ Real.log ((B : ℝ) + 1) := Real.log_nonneg (by linarith)
  have lc : Real.log ((B : ℝ) + 1) ≤ Real.log ((B : ℝ) + 2) :=
      Real.log_le_log (by linarith) (by linarith)
  nlinarith [mul_nonneg w532320 (sub_nonneg.2 lc), la, lb, lc]

end w439130.w906888.v285448

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v285448
open w357961 w357961.w560388.w846893 MvPolynomial NumberField w949381

namespace w473054

theorem w625052 {ι R : Type} [Fintype ι] [CommMonoid R] (q : R) (e d : ι → ℕ)
    (x : ι → R)
    (D : ℕ) (hD : ∑ i, e i * d i ≤ D) :
    q ^ D * ∏ i, x i ^ d i = q ^ (D - ∑ i, e i * d i) * ∏ i, (q ^ e i * x i) ^ d i := by
  simp only [mul_pow, Finset.prod_mul_distrib, ← pow_mul, Finset.prod_pow_eq_pow_sum]
  rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hD]

theorem w246194 {p : ℕ} [Fact p.Prime] {q : ℕ} (hq : q.Prime) (hpq : p ≠ q) :
    IsUnit (q : v608917 p) := by
  have : CharP (w080701.w702044 p) p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) (w080701.w702044 p)).injective p
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  have h0 : (q : v608917 p).coeff 0 = (q : w080701.w702044 p) :=
    map_natCast (WittVector.constantCoeff (p := p) (R := w080701.w702044 p)) q
  rw [h0, Ne, CharP.cast_eq_zero_iff (w080701.w702044 p) p]
  exact fun h => hpq ((Nat.prime_dvd_prime_iff_eq (Fact.out) hq).mp h)

theorem w357725 {p : ℕ} [Fact p.Prime] (q a m : ℕ) (x : v608917 p) :
    (q : v608917 p) ^ a * (⇑(WittVector.frobenius (p := p) (R := w080701.w702044 p)))^[m] x =
      (⇑(WittVector.frobenius (p := p) (R := w080701.w702044 p)))^[m] ((q : v608917 p) ^ a * x) := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, map_mul,
                   map_pow, map_natCast]

theorem w024466 {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι] {p : ℕ}
    [Fact p.Prime]
    (σ : 𝓞 F →+* v608917 p) (q : ℕ) (hq : IsUnit (q : v608917 p)) (w190203 : (q : F) ≠ 0) (y : ι → 𝓞 F)
    (e : ι → ℕ)
    (z : ι → v608917 p) (P : MvPolynomial ι (𝓞 F))
    (hP : aeval (fun l => (y l : F) / (q : F) ^ e l) P = 0)
    (hz : ∀ l, (q : v608917 p) ^ e l * z l = σ (y l)) : eval z (MvPolynomial.map σ P) = 0 := by
  have hW : ∀ d ∈ P.support, ∑ i, e i * d i ≤ P.support.sup fun d => ∑ i, e i * d i :=
    fun d hd => Finset.le_sup (f := fun d : ι →₀ ℕ => ∑ i, e i * d i) hd
  set D : ℕ := P.support.sup fun d => ∑ i, e i * d i with w134855
  set N : 𝓞 F := ∑ d ∈ P.support, P.coeff d *
      ((q : 𝓞 F) ^ (D - ∑ i, e i * d i) * ∏ i, y i ^ d i) with w902749
  have hN : N = 0 := by
    have h1 : algebraMap (𝓞 F) F N = (q : F) ^ D * aeval
        (fun l => (y l : F) / (q : F) ^ e l) P := by
      rw [aeval_def, eval₂_eq', Finset.mul_sum, w902749, map_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      rw [mul_left_comm ((q : F) ^ D), w625052 (q : F) e d _ D (hW d hd)]
      have hy : ∀ i, (q : F) ^ e i * ((y i : F) / (q : F) ^ e i) = y i :=
        fun i => mul_div_cancel₀ _ (pow_ne_zero _ w190203)
      simp only [hy, map_mul, map_pow, map_natCast, map_prod, RingOfIntegers.coe_eq_algebraMap]
    have h2 : algebraMap (𝓞 F) F N = 0 := by rw [h1, hP, mul_zero]
    exact RingOfIntegers.coe_eq_zero_iff.mp h2
  have hσ : (q : v608917 p) ^ D * eval z (MvPolynomial.map σ P) = σ N := by
    rw [eval_map, eval₂_eq', Finset.mul_sum, w902749, map_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [mul_left_comm ((q : v608917 p) ^ D), w625052 (q : v608917 p) e d z D (hW d hd)]
    simp only [hz, map_mul, map_pow, map_natCast, map_prod]
  rw [hN, map_zero] at hσ
  exact ((hq.pow D).mul_right_eq_zero).mp hσ

theorem w550847 {R S ι : Type} [CommRing R] [CommRing S] (σ : R →+* S) (g : ι → ℕ)
    (P : MvPolynomial ι R) :
    eval (fun m => (g m : S)) (MvPolynomial.map σ P) = σ (eval (fun m => (g m : R)) P) := by
  rw [eval_map]
  have h := eval₂_comp_left σ (RingHom.id R) (fun m => (g m : R)) P
  simp only [RingHom.comp_id, Function.comp_def, map_natCast] at h
  exact h.symm

end w473054

open w473054 in
theorem w828961 : w473054 := by
  intro F _ _ ι κ _ _ n s k p _ σ q pl y e ρ z hq hpq hρ hz
  have w190203 : (q : F) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  refine ⟨fun v l => ?_, fun c => w024466 σ q (w246194 hq hpq) w190203 y e z (ρ c)
      (hρ c) hz⟩
  rw [w197712, w300491.v254319, w357725]
  congr 1
  rcases v with _ | i | ⟨i, g⟩
  · simp [w704587, w825281, w180196]
  · rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _
    · exact hz m
    · simp [w704587, w825281, w180196]
    · exact hz _
    · simp only [w704587, w825281, w180196]
      split_ifs
      · exact hz m
      · simp
    · simp [w704587, w825281, w180196]
  · simp only [w180196, pow_zero, one_mul]
    rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | _ <;>
      simp [w704587, w825281, apply_ite σ, -eval_map, w550847]

end w439130.w906888.v285448

end

end
