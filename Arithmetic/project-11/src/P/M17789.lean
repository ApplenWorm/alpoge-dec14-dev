import P.M74046
import P.M54083
import P.M60024

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w816080
open w357961 w357961.w075803 w903466 w439130
open w439130.G (w036615)

variable {A : v746865} {d : v622112 A} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {K : w444176 d n} {dep : ι → ℕ} {τ : ι → ℝ≥0}

private theorem w469701 {β : Type} [Fintype β] {V : β → w226370} {w : β → ℝ}
    {I : Finset v642603} (h : w839858 V w I) : w265253 V w 0 :=
  ⟨fun b => ⟨I, h.1 b⟩, le_of_eq (by rw [h.2, w883264])⟩

private theorem w444176.w919035.w520487 (hK : K.w919035) :
    K.w544112 + K.level.w768481 ≤ K.w861225 := by
  have h1 := hK.w169921.2.2.1
  have h2 := hK.w402796 hK.w705503.le (show 13 < 60 by norm_num)
  have h3 : 0 ≤ K.J / (K.Q : ℝ) ^ 60 := div_nonneg hK.w705503.le (hK.w108856 60).le
  unfold w444176.w861225
  linarith

theorem w444176.w141924.w801601 (h : K.w141924)
    (hs : w554842 K dep τ) : Nonempty (w348423 K dep τ) := by
  have hN := h.w322204
  obtain ⟨w496742, I₁, -, w106164⟩ := w792135 (∅ : Finset v642603) (w719274 K dep ∘ Sum.inl)
  obtain ⟨w694143, I₂, hdisj, w805796⟩ := w792135 I₁ (w719274 K dep ∘ Sum.inr)
  have w146002 := w637118 w496742 (w719274 K dep ∘ Sum.inl) 0 0 w694143
      (fun _ _ => 0)
    (w719274 K dep ∘ Sum.inr) (fun _ => 0) I₁ I₂ w805796 hdisj (by intro b x y h; rfl) w106164.1
    (w469701 w106164) (fun _ => le_rfl) (by simp [v780494])
  have w651147 : w265253 (Sum.elim w496742 w694143) (w719274 K dep) 0 := by
    convert w146002 using 1
    all_goals first
      | (funext x ω; cases x <;> simp)
      | (funext x; cases x <;> rfl)
      | simp
  have w040040 := w386967 _ _ _ w651147 ⟨_, w779453 hs⟩
  obtain ⟨y₀, -, hy₀, -⟩ := h.w566949 (Sum.elim w496742 w694143 ∘ Sum.inl)
    (w719274 K dep ∘ Sum.inl) (w575901 K dep τ)
    (fun x => ⟨(w006251 hN _).1,
      w636257 _ _ _ (w386967 _ _ _ w651147 ⟨Sum.inl,
          Sum.inl_injective⟩) x⟩)
    (w525460 hN hs).2.1 (w409730 hN hs).1
  obtain ⟨yp, w181829, hyp, -⟩ := h.w566949 (Sum.elim w496742 w694143) (w719274 K dep)
    (w717301 K dep τ)
        (fun x => ⟨(w006251 hN x).1, w636257 _ _ _ w651147 x⟩)
    (w525460 hN hs).1 (w409730 hN hs).2.1
  choose Θ hΘ using fun ω => h.w566949 (Sum.elim w496742 w694143 ∘ w766202 K dep τ)
    (w719274 K dep ∘ w766202 K dep τ) (w520435 K dep τ ω)
    (fun x => ⟨(w006251 hN _).1, w636257 _ _ _ w040040 x⟩)
    (w525460 hN hs).2.2 ((w409730 hN hs).2.2 ω)
  have hw : ∀ x : w028244 K dep × Fin n, x.1 ∉ Set.range Sum.inl →
      w507064 K dep τ x = 0 := by
    rintro ⟨x | x, j⟩ hx
    · exact absurd ⟨x, rfl⟩ hx
    · rfl
  exact ⟨{
    I := I₁
    I' := I₂
    Z := Sum.elim w496742 w694143
    y₀ := y₀
    yp := yp
    Θ := Θ
    w821279 := hdisj
    w279447 := fun x => w106164.1 x
    w993046 := fun x => w805796.1 x
    w024166 := w651147
    w495615 := w040040
    w370594 := hy₀
    w595336 := hy₀.v290810 hN Sum.inl_injective (fun _ _ => rfl) hw
    w377796 := ⟨w181829, hyp⟩
    w000284 := fun ω => (hΘ ω).2.1
    w801304 := fun ω => (hΘ ω).2.1.v290810 hN (w779453 hs)
      (w361908 ω).1 (w361908 ω).2 }⟩

private theorem w348423.w293258 (hK : K.w919035) (hs : w554842 K dep τ)
    (R : w348423 K dep τ) (β : w036615 dep) (i : ℕ) (hi : i + 1 ≤ w183528 K τ (G.w036615.v153197 β)) :
    K.w325583 R.Z (w719274 K dep) (w473205 K dep β (i + 1)) (w473205 K dep β i)
      (w717301 K dep τ) R.yp := by
  have hi1 : i + 1 ≤ K.Q ^ 13 + 1 := hi.trans (w614258 hs _).2.1
  have w802658 : i ≤ K.Q ^ 13 + 1 := i.le_succ.trans hi1
  refine ⟨R.w024166, fun δ => (w006251 hK δ).2, (w525460 hK hs).1, ?_, ?_,
    R.w377796.1, R.w377796.2, ?_, (w409730 hK hs).2.1⟩
  · intro he
    have := (w917227 hi1 w802658 he).2
    omega
  · rw [w197139 β w802658, w197139 β hi1]
    have h1 := hK.w520487
    have h2 := hK.w169921.2.1
    push_cast
    linarith
  · have e1 : (fun j => w717301 K dep τ (w473205 K dep β (i + 1), j)) =
        w646265 (G.w036615.v879376 β) (i + 1) := funext (w908292 hs β hi)
    have e0 : (fun j => w717301 K dep τ (w473205 K dep β i, j)) =
        w646265 (G.w036615.v879376 β) i := funext (w908292 hs β (i.le_succ.trans hi))
    rw [e1, e0]
    exact w031312 hs β i

theorem w444176.w141924.w156698 (h : K.w141924) (hs : w554842 K dep τ)
    (R : w348423 K dep τ) (w867326 : List (ι → ℝ≥0)) (M : ℤ) (w965095 : w867326.length ≤ K.Q)
    (hM : M ≠ 0) (w625586 : |(M : ℝ)| ≤ Real.exp (K.Q * K.J)) :
    ∃ (q : Nat.Primes) (m : ℕ), w319818 R q m ∧ ¬ ((q : ℕ) : ℤ) ∣ M ∧
      ∀ ω ∈ w867326, R.w489553 q ω := by
  obtain ⟨-, -, -, transfer, -⟩ := w982958.w485728
  have hN := h.w322204
  have hμ := hN.w837146
  have w878374 := w028742 K.level (Finset.univ : Finset (w480783 K dep)) K.μ
    (fun x P => (x.2 : ℕ) + 1 ≤ w183528 K τ (G.w036615.v153197 x.1) → ∀ m : ℕ,
      m * Real.log (P : ℕ) + w719274 K dep (w473205 K dep x.1 x.2) + K.w544112 ≤
        w719274 K dep (w473205 K dep x.1 ((x.2 : ℕ) + 1)) →
      m * Real.log (P : ℕ) ≤ K.J → w110946 (A := A) (q := P) R.Z
        ((A.pl P).v885041 ((m : ℝ≥0) • R.yp))
        (fun v => Function.update v (w473205 K dep x.1 ((x.2 : ℕ) + 1))
          (v (w473205 K dep x.1 ((x.2 : ℕ) + 1)) + ((P : ℕ) : ℤ) ^ m * v (w473205 K dep x.1 x.2)))
        (K.π / (K.Q : ℝ) ^ 20) (m * K.w717789 59))
    fun x _ => by
      by_cases hx : (x.2 : ℕ) + 1 ≤ w183528 K τ (G.w036615.v153197 x.1)
      · exact w845546 K.level _ _ _ _
          (h.w752695 (R.w293258 hN hs x.1 x.2 hx)) le_rfl
          fun P _ hP _ => hP
      · exact w845546 K.level 0 _ _ _
          (w068332 K.level _ fun P _ hP => absurd hP hx) hμ fun P _ hP => hP
  have hy₀ : K.level.w623600 (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) :=
    (R.w595336.1.v246168 hN (K.Q ^ 24)).low hN
      (by rw [mul_one]; exact Nat.pow_le_pow_right (by have := hN.w118401; omega) (by norm_num))
  have w094007 := w028742 K.level w867326.toFinset K.level.w068945
    (fun ω P => A.v345744 P (((K.Q ^ 24 : ℕ) : ℝ≥0) • R.y₀) (R.Θ ω) ≤ K.level.η)
    fun ω _ => w845546 K.level _ _ _ _
      (transfer K.level _ _ hy₀ ((R.w000284 ω).1.low hN (hN.w037240 60))) le_rfl
      fun P _ hP => hP.1
  have w837422 := w155634 K.level M (K.Q * K.J) hM (by simpa [Int.cast_abs] using w625586)
  have w590955 := w159718 K.level _ _ _ _ (w159718 K.level _ _ _ _ w878374 w094007) w837422
  have hU : ((Finset.univ : Finset (w480783 K dep)).card : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    rw [Finset.card_univ]; exact_mod_cast (w525460 hN hs).2.1
  have w075174 : (K.Q : ℝ) ≤ (K.Q : ℝ) ^ 15 := by
    simpa using hN.w360916 (show 1 ≤ 15 by norm_num)
  have hC : (w867326.toFinset.card : ℝ) ≤ (K.Q : ℝ) ^ 15 :=
    le_trans (by exact_mod_cast (List.toFinset_card_le w867326).trans w965095) w075174
  have w686241 : (K.Q : ℝ) * K.J ≤ K.μ :=
    (mul_le_mul_of_nonneg_right (by simpa using hN.w360916 (show 1 ≤ 20 by norm_num))
      hN.w705503.le).trans hN.w259884
  have h2 : (2 : ℝ) * K.μ ≤ (K.Q : ℝ) ^ 15 * K.μ :=
    mul_le_mul_of_nonneg_right (by linarith [hN.w768790]) hμ
  have w568057 := mul_le_mul_of_nonneg_right hU hμ
  have w144644 := mul_le_mul hC hN.w456622.2.1 hN.w456622.1 (hN.w108856 15).le
  have w715732 := mul_le_mul_of_nonneg_right (hN.w473987 (show 15 < 60 by norm_num)) hμ
  have w214103 : 0 ≤ (K.Q : ℝ) ^ 15 * K.μ := mul_nonneg (hN.w108856 15).le hμ
  obtain ⟨q, hq, ⟨w569101, w075690⟩, w780477, -⟩ :=
    w612237 K.level _ _ w590955 (hN.w580372 (by linarith))
  have hlq : Real.log (q : ℕ) ≤ K.level.w768481 := (K.level.w535101 q hq).2
  have w881253 : 0 < Real.log (q : ℕ) := Real.log_pos (by exact_mod_cast q.2.one_lt)
  have w811480 := hN.w520487
  have w372620 := hN.w169921.2.1
  have hzJ := hN.w169921.2.2.1
  have w065034 : K.w861225 ≤ K.J := div_le_self hN.w705503.le (hN.w429866 13)
  set m := ⌊(K.w861225 - K.w544112) / Real.log (q : ℕ)⌋₊
  have hpos : 0 ≤ (K.w861225 - K.w544112) / Real.log (q : ℕ) :=
    div_nonneg (by linarith) w881253.le
  have hhi : (m : ℝ) * Real.log (q : ℕ) ≤ K.w861225 - K.w544112 :=
    (le_div_iff₀ w881253).1 (Nat.floor_le hpos)
  have hlo : K.w861225 - K.w544112 < ((m : ℝ) + 1) * Real.log (q : ℕ) :=
    (div_lt_iff₀ w881253).1 (Nat.lt_floor_add_one _)
  have w155656 : 0 < m := Nat.floor_pos.2 ((one_le_div w881253).2 (by linarith))
  refine ⟨q, m, ⟨hq, w155656, by linarith, hhi, fun β i hi => ?_⟩, w780477,
    fun ω hω => w075690 ω (List.mem_toFinset.2 hω)⟩
  have hi1 : i < K.Q ^ 13 + 1 := Nat.lt_of_succ_le (hi.trans (w614258 hs _).2.1)
  have w328243 : (m : ℝ) * Real.log (q : ℕ) + w719274 K dep (w473205 K dep β i) + K.w544112 ≤
      w719274 K dep (w473205 K dep β (i + 1)) := by
    rw [w197139 β hi1.le, w197139 β hi1]
    push_cast
    linarith
  exact w569101 ⟨β, ⟨i, hi1⟩⟩ (Finset.mem_univ _) hi _ w328243 (by linarith [hN.w169921.1])

end w403962.w816080
