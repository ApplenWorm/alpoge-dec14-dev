import P.M46574
import P.M67371
import P.M35618
import P.M42359

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w089526
open w357961 w357961.w560388.w846893 MvPolynomial

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem w378283 {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : v129527 K dep} (h₁ : P ∈ w271546 p dep K ω₁ a)
    (h₂ : P ∈ w271546 p dep K ω₂ b) : P ∈ w271546 p dep K ω (x * a + y * b) := w606670.2 fun m hm => by
  have e : ∀ m : v174850 dep,
      v957260 p (fun l => x * ω₁ l + y * ω₂ l) m = x * v957260 p ω₁ m + y * v957260 p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [v957260]
    | add a b ha hb => rw [w763942, w763942, w763942, ha, hb]; ring
    | single v c => simp only [v957260, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (w946431 h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (w606670.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (w606670.1 h₂ m hm) hy

private theorem w802198 {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) :
    (1 : v129527 K dep) ∈ w271546 p dep K ω x := by
  refine v823908.w804917 hx ?_
  simpa using w539713 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0

end Degrees

private theorem w264668 {ι κ φ : Type} {p : ℕ} {K : Type} [Field K] {n k : ℕ}
    {r : w300491 p κ (v129527 K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → v129527 K fun _ : ι => n} :
    Monotone (w439130.null p K n k r τ γ U) :=
  monotone_nat_of_le_succ fun _ => le_sup_left

private theorem w653144 {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ}
    (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    w076313 n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ w108639 n k := by
  have h1 : ⌈(w283026 n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 <| by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [w283026]
    push_cast
    ring
  have w857491 : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := w857491 4 (by norm_num)
  have h3 := w857491 3 (by norm_num)
  have h4 := w857491 1 (by norm_num)
  have e : w108639 n k = 12 * ((n + 1) * k ^ 5) := by rw [w108639, w283026]; ring
  have w694113 : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [w076313, e, w694113]
  omega

variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem w310326 (hn : 0 < n) (hι : Fintype.card ι ≤ k)
    (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hnk : n ≤ k) (hs : s ≤ k)
    {w993658 : ℕ} {J : ℝ} {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ}
    {u : ℕ → φ → MvPolynomial ι ℤ} {g : ℕ → φ → ℕ} {τ : ι → ℝ} {γ : ℕ → ℝ} (w513829 : 0 < J)
    (hC : w439130.w949381.w776062 s k w993658 J z ρ u g τ γ) (p : ℕ) [Fact p.Prime] {i : ℕ} (hi : i <
        s)
    {P : v129527 (w080701.w702044 p) fun _ : ι => n}
    (hP : P ∈ v823908.w658734 p n k (w630725 p n ρ) τ γ (w848890 p n u g) i) :
    w824519 (s := s) (φ := φ) p (w080701.w702044 p) n k τ P ∈
        w271546 p _ (w080701.w702044 p) (w629505 (s := s) n k τ) (w076313 n k γ i) ∧
      w460771 (s := s) p (w080701.w702044 p) n k hn τ (w076313 n k γ i)
          (w824519 (s := s) p (w080701.w702044 p) n k τ P) ∈
        w439130.null p (w080701.w702044 p) n (w871630 k) (w362266 (s := s) p n k τ ρ u)
          (w468229 (s := s) n k τ u) (w172225 k γ) (w305621 (s := s) p n g) (i + 1) := by
  have hk : 1 ≤ k := hn.trans_le hnk
  have hp : (p : ℝ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨w581514, w430765, w652317⟩ := w820023 hφ hn hnk w513829 hC
  have hτ : ∀ l, 0 ≤ τ l ∧ τ l ≤ 1 / 4 := fun l => ⟨(w581514 l).1, (hC.1 l).2⟩
  have hρ : ∀ i, (ρ i).totalDegree ≤ k := fun i => (hC.2.1 i).1.1
  have w671070 : 4 * (w108639 n k : ℝ) + 2 * k ≤ w871630 k := by exact_mod_cast w652317
  have w450000 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have w465394 : (0 : ℝ) ≤ w108639 n k := Nat.cast_nonneg _
  have mul : ∀ {a b : ℕ} {F G : v129527 (w080701.w702044 p) fun _ : w443265 ι φ s => n},
      F ∈ w271546 p _ _ (w629505 n k τ) a → G ∈ w271546 p _ _ (w629505 n k τ) b →
      w460771 p _ n k hn τ (a + b) (F * G) =
        w460771 p _ n k hn τ a F * w460771 p _ n k hn τ b G := fun hF hG => by
    rw [w460771, mul_add]
    exact w009251 ((w638860 _ _).1 hF) ((w638860 _ _).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : v129527 (w080701.w702044 p) fun _ : w443265 ι φ s => n},
      F ∈ w271546 p _ _ 1 d → w460771 p _ n k hn τ a F ∈ w271546 p _ _ 1 (d + a) :=
    fun a d F hF => by
    have := w663775 (hn := hn) (k := k) (τ := τ) (N := p ^ (n - 1) * a) hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  set Φ := w824519 (s := s) (φ := φ) p (w080701.w702044 p) n k τ
  have cof : ∀ A ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k,
      Φ A ∈ w271546 p _ _ (w629505 n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧
        Φ A ∈ w271546 p _ _ 1 (n * k) := fun A hA => by
    have h2 := w401167 (s := s) (φ := φ) k τ hn hA (w378283
      (x := ((n + 1) * k ^ 2 : ℕ)) (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2 (w581514 l).2.2)
      hA hA)
    refine ⟨v823908.w804917 ?_ h2.1, h2.2⟩
    push_cast
    linarith
  induction i using Nat.strong_induction_on generalizing P with
  | _ i ih =>
  obtain ⟨-, -, d1, d2, d3⟩ := w430765 i hi
  have w376859 : (n : ℝ) * k + w076313 n k γ i ≤ w108639 n k := by exact_mod_cast d2
  have wt : Φ P ∈ w271546 p _ _ (w629505 n k τ) (w076313 n k γ i) := by
    refine v823908.w804917 ?_ (w401167 k τ hn hP.1.1 (w378283
      (Nat.cast_nonneg (w283026 n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (w581514 l).2.1) hP.1.2 hP.1.1)).1
    linarith
  have w237790 := v823908.w804917 w376859 (dg (w076313 n k γ i) (cof P hP.1.1).2)
  refine ⟨wt, ?_⟩
  rw [v823908.w170331]
  refine Submodule.mem_sup_right ⟨⟨v823908.w804917 (by linarith) w237790, ?_⟩,
    (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : w460771 p _ n k hn τ (w076313 n k γ i) (Φ P) ∈
        w271546 p _ _ (w629505 n k τ) (w076313 n k γ i) :=
      (w638860 _ _).2 fun a ha =>
        le_of_eq (w963012 ((w638860 _ _).1 wt) ha)
    have h3 := w401781 (hn := hn) (k := k) (τ := τ)
      (N := p ^ (n - 1) * w076313 n k γ i)
      (w202460 (p := p) (s := s) (φ := φ) k τ P)
    have t0 : 0 ≤ w534108 n k := by
      unfold w534108 w776732 w330807; positivity
    refine v823908.w804917 (by linarith) (w378283
      (y := ∑ l, |w468229 (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum
      (f := fun l => |w468229 (s := s) n k τ u l|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [w468229, w629505, w404526]; ring)
    · exact le_of_eq (by simp only [w468229, w629505, w404526]; ring)
    · simpa only [w629505, w404526, mul_zero, mul_one, zero_add] using h4
  set S := Submodule.span _ {w305621 (s := s) p n g i f} ⊔
    w439130.w783971 p (w080701.w702044 p) n (w871630 k) (w362266 (s := s) p n k τ ρ u) ⊔
    w439130.null p (w080701.w702044 p) n (w871630 k) (w362266 (s := s) p n k τ ρ u)
      (w468229 (s := s) n k τ u) (w172225 k γ) (w305621 (s := s) p n g) i
  have s1 : Submodule.span _ {w305621 (s := s) p n g i f} ⊔
      w439130.w783971 p (w080701.w702044 p) n (w871630 k) (w362266 (s := s) p n k τ ρ u) ≤
          S :=
    le_sup_left
  have s2 : w439130.null p (w080701.w702044 p) n (w871630 k) (w362266 (s := s) p n k τ ρ u)
      (w468229 (s := s) n k τ u) (w172225 k γ) (w305621 (s := s) p n g) i ≤ S :=
    le_sup_right
  obtain ⟨Z, w512847⟩ : ∃ Z : Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : ι => n), ∀ X,
      X ∈ Z ↔ w460771 p _ n k hn τ (w108639 n k) (Φ X) ∈
        S * w271546 p _ _ 1 (2 * (w108639 n k : ℝ)) :=
    ⟨(S * w271546 p _ _ 1 (2 * (w108639 n k : ℝ))).comap
      (({ toFun := w460771 p _ n k hn τ (w108639 n k)
          map_add' := w505019 _
          map_smul' := w860489 _ } : _ →ₗ[w080701.w702044 p] _) ∘ₗ Φ.toLinearMap),
      fun _ => Iff.rfl⟩
  obtain ⟨⟨du, -⟩, w320304, -⟩ := (hC.2.2 i hi).1 f
  have w570199 : ∀ j ≤ i, w439130.null p _ n k (w630725 p n ρ) τ γ (w848890 p n u g) j *
      w271546 p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j w658672 =>
      rw [v823908.w170331, Submodule.sup_mul]
      refine sup_le (w658672 (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) hQ
      have w654594 := w653144 (n := n) hk (w430765 j (by omega)).2.1
      obtain ⟨b, hb⟩ : ∃ b, w108639 n k = w076313 n k γ j + b :=
        Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * w108639 n k := by
        exact_mod_cast (show n * k + b ≤ 2 * w108639 n k by omega)
      have e := mul w (v823908.w804917 (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [w512847, map_mul, e]
      exact Submodule.mul_mem_mul (s2 (w264668 hj hw))
        (v823908.w804917 hb' (dg b (cof A hA).2))
  have w641148 : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 hP.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (w570199 i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((w512847 _).2
        (mul_le_mul' s1 le_rfl (w505362 hn hnk ρ p hτ hi f du w320304 hA).2))
    · exact (w512847 _).2
        (mul_le_mul' (le_sup_right.trans s1) le_rfl (w533432 hn hnk ρ u p hτ hρ hc hA).2)
  obtain ⟨a, ha⟩ : ∃ a, w108639 n k = w076313 n k γ i + a :=
    Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ w108639 n k := Nat.cast_le.2 (by omega)
  have w209661 : (g i f : ℝ) ≤ k := Nat.cast_le.2 w320304
  have e := mul wt (w802198 (Nat.cast_nonneg a))
  have e1 : w460771 (ι := ι) (φ := φ) (s := s) p (w080701.w702044 p) n k hn τ a 1 =
      w860427 p _ n hn ^ a := by
    rw [w860427, ← pow_mul]
    exact w783712 _
  rw [← ha, mul_one, e1] at e
  rw [w512847, e] at w641148
  obtain ⟨α, β, γ', hα, hβ, hγ, w313712⟩ := w481887 (k := k) hn τ ρ u p ⟨i, hi⟩ f a (g i f)
  have w094317 : w305621 (ι := ι) (s := s) p n g i f =
      w199037 p _ _ (X (w829441 ⟨i, hi⟩ f 0)) ^ g i f := by
    simp only [w305621, w495231, hi, ↓reduceDIte, map_X]
  rw [← w094317] at w313712
  have hb := w962051 hn hk τ ρ u p (Sum.inr ((⟨i, hi⟩, f), 1))
  generalize w460771 p (w080701.w702044 p) n k hn τ (w076313 n k γ i) (Φ P) = T at w641148 w237790 ⊢
  rw [← mul_one T, w313712, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul w641148 hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (v823908.w734407.trans (v823908.w804917
        (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (v823908.w804917 (by linarith) (w294710 w237790 hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb))
      (v823908.w804917 (by linarith) (w294710 w237790 hγ))

end w403962.w089526
