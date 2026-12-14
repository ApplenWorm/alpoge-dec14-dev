import P.M08444
import P.M06461
import P.M31250

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106
open w357961 w357961.w560388.w846893 MvPolynomial w949381 w949381.w576900
open w439130.E.w735106 (w056039 w568198 w147868 w582906 w927159 w093005 w232697 w451514 w183838 v931748 w049056 w737806 w811319 w665140 w438915 w858058 w826001)

section Degrees
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {L : Type} {dep : L → ℕ}

private theorem w378283 {ω ω₁ ω₂ : L → ℝ} {x y a b : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ l, ω l ≤ x * ω₁ l + y * ω₂ l) {P : v129527 K dep} (h₁ : P ∈ w271546 p dep K ω₁ a) (h₂ : P ∈ w271546 p dep K ω₂ b) :
    P ∈ w271546 p dep K ω (x * a + y * b) := w606670.2 fun m hm => by
  have e : ∀ m : v174850 dep, v957260 p (fun l => x * ω₁ l + y * ω₂ l) m = x * v957260 p ω₁ m + y * v957260 p ω₂ m := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp [v957260]
    | add a b ha hb => rw [w763942, w763942, w763942, ha, hb]; ring
    | single v c => simp only [v957260, Finsupp.weight_single, nsmul_eq_mul]; ring
  refine (w946431 h m).trans ((e m).le.trans (add_le_add ?_ ?_))
  · exact mul_le_mul_of_nonneg_left (w606670.1 h₁ m hm) hx
  · exact mul_le_mul_of_nonneg_left (w606670.1 h₂ m hm) hy

private theorem w802198 {ω : L → ℝ} {x : ℝ} (hx : 0 ≤ x) : (1 : v129527 K dep) ∈ w271546 p dep K ω x := by
  refine w288042 hx ?_
  simpa using w539713 (Q := 0) (γ := x) (p := p) (ω := ω) (Submodule.zero_mem _) 0
end Degrees

private theorem w180462 {n k : ℕ} (hk : 1 ≤ k) {γ : ℕ → ℝ} {j : ℕ} (h : γ j ≤ (k : ℝ) ^ 2 / 4) :
    w665140 n k γ j + ((n + 1) * k ^ 2 * k + n * k) ≤ w438915 n k := by
  have h1 : ⌈(w582906 n k : ℝ) * γ j⌉₊ ≤ (n + 1) * k ^ 4 := Nat.ceil_le.2 (by
    refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    rw [w582906]
    push_cast
    ring)
  have w857491 : ∀ a ≤ 5, (n + 1) * k ^ a ≤ (n + 1) * k ^ 5 := fun a ha =>
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hk ha)
  have h2 := w857491 4 (by norm_num)
  have h3 := w857491 3 (by norm_num)
  have h4 := w857491 1 (by norm_num)
  have e : w438915 n k = 12 * ((n + 1) * k ^ 5) := by rw [w438915, w582906]; ring
  have w694113 : (n + 1) * k ^ 2 * k = (n + 1) * k ^ 3 := by ring
  have e1 : (n + 1) * k ^ 1 = n * k + k := by ring
  rw [w665140, e, w694113]
  omega

theorem w362904 : w201212 := by
  intro hH hΦ hR hP hB hN ι κ _ _ n s k hn w905775 _ τ γ u g p _ ρ E hτ hγ hρ
  have hk : 1 ≤ k := by omega
  have hp : ((p : ℝ) ^ (n - 1)) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  obtain ⟨w581514, w430765, w652317⟩ := hN ι n s k τ γ g hn w905775 hτ hγ
  have law := hH ι Unit n s k hn τ p (w080701.w702044 p)
  have phi := hΦ ι Unit n s k hn τ p (w080701.w702044 p)
  have rel := hR ι κ n s k hn w905775 τ u p ρ E hτ hρ
  have w031609 := hP ι κ n s k hn w905775 τ u g p ρ E hτ
  have w496734 := fun j : Fin s => hB ι κ n s k hn hk τ u p ρ E j
  have w671070 : 4 * (w438915 n k : ℝ) + 2 * k ≤ w093005 k := by exact_mod_cast w652317
  have w450000 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have w465394 : (0 : ℝ) ≤ w438915 n k := Nat.cast_nonneg _
  generalize w049056 (s := s) (φ := Unit) p (w080701.w702044 p) n k τ = Φ at phi rel w031609 ⊢
  have mul : ∀ {a b : ℕ} {F G : v129527 (w080701.w702044 p) fun _ : w056039 ι Unit s => n}, F ∈ w271546 p _ _ (w183838 n k τ) a →
      G ∈ w271546 p _ _ (w183838 n k τ) b → v931748 p _ n k hn τ (a + b) (F * G) = v931748 p _ n k hn τ a F * v931748 p _ n k hn τ b G := by
    intro a b F G hF hG
    rw [v931748, mul_add]
    exact (law _ _ F G).1 (((law 0 0 F F).2.2.2.2.2.2.2.1 a).1 hF) (((law 0 0 G G).2.2.2.2.2.2.2.1 b).1 hG)
  have dg : ∀ (a : ℕ) {d : ℝ} {F : v129527 (w080701.w702044 p) fun _ : w056039 ι Unit s => n}, F ∈ w271546 p _ _ 1 d →
      v931748 p _ n k hn τ a F ∈ w271546 p _ _ 1 (d + a) := by
    intro a d F hF
    have := (law (p ^ (n - 1) * a) 0 F F).2.2.2.2.2.1 d hF
    rwa [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_left₀ _ hp] at this
  have cof : ∀ A ∈ w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k,
      Φ A ∈ w271546 p _ _ (w183838 n k τ) ((n + 1) * k ^ 2 * k + n * k : ℕ) ∧ Φ A ∈ w271546 p _ _ 1 (n * k) := fun A hA => by
    have h2 := (phi A).2.2.1 _ _ hA (w378283 (x := ((n + 1) * k ^ 2 : ℕ)) (Nat.cast_nonneg _) le_rfl
      (fun l => by rw [Pi.one_apply, mul_one, zero_mul, add_zero]; exact Nat.cast_le.2 (w581514 l).2) hA hA)
    refine ⟨w288042 ?_ h2.1, h2.2⟩
    push_cast
    linarith
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi P w773064
  obtain ⟨d1, d2, d3⟩ := w430765 i hi
  have w376859 : (n : ℝ) * k + w665140 n k γ i ≤ w438915 n k := by exact_mod_cast d2
  have wt : Φ P ∈ w271546 p _ _ (w183838 n k τ) (w665140 n k γ i) := by
    refine w288042 ?_ ((phi P).2.2.1 _ _ w773064.1.1 (w378283 (Nat.cast_nonneg (w582906 n k)) zero_le_one
      (fun l => by rw [Pi.one_apply, mul_one]; exact (w581514 l).1) w773064.1.2 w773064.1.1)).1
    linarith
  have w237790 := w288042 w376859 (dg (w665140 n k γ i) (cof P w773064.1.1).2)
  refine ⟨wt, ?_⟩
  rw [w170331]
  refine Submodule.mem_sup_right ⟨⟨w288042 (by linarith) w237790, ?_⟩, (Submodule.mem_iInf _).2 fun f => ?_⟩
  · have h2 : v931748 p _ n k hn τ (w665140 n k γ i) (Φ P) ∈ w271546 p _ _ (w183838 n k τ) (w665140 n k γ i) :=
      ((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).2 fun a ha => le_of_eq
        ((law _ 0 (Φ P) 0).2.2.2.2.1 (((law 0 0 _ 0).2.2.2.2.2.2.2.1 _).1 wt) ha)
    have h3 := (law (p ^ (n - 1) * w665140 n k γ i) 0 (Φ P) 0).2.2.2.2.2.2.1 0 (phi P).2.1
    have t0 : 0 ≤ w439130.E.w735106.w029735 n k := by unfold w439130.E.w735106.w029735 w439130.E.w735106.w455204; positivity
    refine w288042 (by linarith) (w378283 (y := ∑ l, |w716883 (s := s) n k τ u l|) t0
      (Finset.sum_nonneg fun _ _ => abs_nonneg _) (fun l => ?_) h2 h3)
    have h4 := (le_abs_self _).trans (Finset.single_le_sum (f := fun l => |w716883 (s := s) n k τ u l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
    rcases l with l | l | l
    · exact le_of_eq (by simp only [w716883, w232697, w183838, w439130.E.w735106.w077719]; ring)
    · exact le_of_eq (by simp only [w716883, w232697, w183838, w439130.E.w735106.w077719]; ring)
    · simpa only [w183838, w439130.E.w735106.w077719, mul_zero, mul_one, zero_add] using h4
  obtain ⟨S, hS⟩ : ∃ S, S = Submodule.span _ {w171754 p n (w829441 (ι := ι) s) g i f} ⊔
    w783971 p (w080701.w702044 p) n (w093005 k) (w754248 p n (w126728 n k τ E ρ u)) ⊔ null p (w080701.w702044 p) n (w093005 k)
      (w754248 p n (w126728 n k τ E ρ u)) (w716883 n k τ u) (w451514 k γ) (w171754 p n (w829441 s) g) i := ⟨_, rfl⟩
  have s1 : Submodule.span _ {w171754 p n (w829441 (ι := ι) s) g i f} ⊔
    w783971 p (w080701.w702044 p) n (w093005 k) (w754248 p n (w126728 n k τ E ρ u)) ≤ S := hS ▸ le_sup_left
  have s2 : null p (w080701.w702044 p) n (w093005 k) (w754248 p n (w126728 n k τ E ρ u)) (w716883 n k τ u) (w451514 k γ)
    (w171754 p n (w829441 s) g) i ≤ S := hS ▸ le_sup_right
  rw [← hS]
  obtain ⟨Z, w512847⟩ : ∃ Z : Submodule (w080701.w702044 p) (v129527 (w080701.w702044 p) fun _ : ι => n),
      ∀ X, X ∈ Z ↔ v931748 p _ n k hn τ (w438915 n k) (Φ X) ∈ S * w271546 p _ _ 1 (2 * (w438915 n k : ℝ)) :=
    ⟨(S * w271546 p _ _ 1 (2 * (w438915 n k : ℝ))).comap (({
      toFun := v931748 p _ n k hn τ (w438915 n k)
      map_add' := fun F G => (law _ 0 F G).2.2.1
      map_smul' := fun c F => (law _ 0 F F).2.2.2.1 c } : _ →ₗ[w080701.w702044 p] _) ∘ₗ Φ.toLinearMap), fun _ => Iff.rfl⟩
  have w320304 : g i ≤ k := (hγ i hi).1
  have w570199 : ∀ j ≤ i, null p _ n k (w754248 p n ρ) τ γ (w171754 p n u g) j * w271546 p _ _ 1 k ≤ Z := by
    intro j hj
    induction j with
    | zero => exact (Submodule.bot_mul _).le.trans bot_le
    | succ j w658672 =>
      rw [w170331, Submodule.sup_mul]
      refine sup_le (w658672 (by omega)) (Submodule.mul_le.2 fun Q hQ A hA => (w512847 _).2 ?_)
      obtain ⟨w, hw⟩ := ih j hj (by omega) Q hQ
      have w654594 := w180462 (n := n) hk (hγ j (by omega)).2.2
      obtain ⟨b, hb⟩ : ∃ b, w438915 n k = w665140 n k γ j + b := Nat.exists_eq_add_of_le (by omega)
      have hb' : (n : ℝ) * k + b ≤ 2 * w438915 n k := by exact_mod_cast (show n * k + b ≤ 2 * w438915 n k by omega)
      have e := mul w (w288042 (Nat.cast_le.2 (show _ ≤ b by omega)) (cof A hA).1)
      rw [← hb] at e
      rw [map_mul, e]
      exact Submodule.mul_mem_mul (s2 (w826001 p _ n _ _ _ _ _ hj hw)) (w288042 hb' (dg b (cof A hA).2))
  have w641148 : P ∈ Z := by
    refine (?_ : _ ≤ Z) ((Submodule.mem_iInf _).1 w773064.2 f)
    rw [Submodule.sup_mul, Submodule.sup_mul]
    refine sup_le (sup_le ?_ ?_) (w570199 i le_rfl) <;> refine Submodule.mul_le.2 fun c hc A hA => ?_
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hc
      rw [smul_mul_assoc]
      exact Z.smul_mem t ((w512847 _).2 (mul_le_mul' s1 le_rfl (w031609 i hi w320304 A hA).2))
    · exact (w512847 _).2 (mul_le_mul' (le_sup_right.trans s1) le_rfl (rel c hc A hA).2)
  obtain ⟨a, ha⟩ : ∃ a, w438915 n k = w665140 n k γ i + a := Nat.exists_eq_add_of_le (by omega)
  have ha' : (a : ℝ) ≤ w438915 n k := Nat.cast_le.2 (by omega)
  have w209661 : (g i : ℝ) ≤ k := Nat.cast_le.2 w320304
  have e := mul wt (w802198 (Nat.cast_nonneg a))
  have e1 : v931748 (ι := ι) (φ := Unit) (s := s) p (w080701.w702044 p) n k hn τ a 1 = w858058 p _ n hn ^ a := by
    rw [w858058, ← pow_mul]
    exact (law 0 _ 0 0).2.1
  rw [← ha, mul_one, e1] at e
  rw [w512847, e] at w641148
  obtain ⟨α, β, γ', hα, hβ, hγ', w313712⟩ := (w496734 ⟨i, hi⟩).2 a (g i)
  have w094317 : w171754 p n (w829441 (ι := ι) s) g i f = w199037 p _ _ (X (w147868 ⟨i, hi⟩ () 0)) ^ g i := by
    simp only [w171754, w829441, w439130.E.w735106.w024830, hi, dite_true]
  rw [← w094317] at w313712
  have hb := (w496734 ⟨i, hi⟩).1
  generalize v931748 p (w080701.w702044 p) n k hn τ (w665140 n k γ i) (Φ P) = T at w641148 w237790 ⊢
  rw [← mul_one T, w313712, mul_add, mul_add, ← mul_assoc, mul_left_comm T, mul_left_comm T]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · have := Submodule.mul_mem_mul w641148 hα
    rw [mul_assoc S] at this
    exact mul_le_mul' le_rfl (w157166.trans (w288042 (by linarith))) this
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)))
      (w288042 (by linarith) (w294710 w237790 hβ))
  · exact Submodule.mul_mem_mul (s1 (Submodule.mem_sup_right hb)) (w288042 (by linarith) (w294710 w237790 hγ'))

end w439130.w906888.w735106
