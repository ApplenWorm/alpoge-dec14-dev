import P.M74154

open scoped NNReal
namespace w439130.w906888
open w357961 w357961.w075803 w357961.w560388 w357961.w560388.w480668
open w439130.E.w790156 (v066965 w682037 w556548)
open w357961.w075803.w700974 (w757148)

theorem w748493 {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ}
    {η : ℝ} {Λ : Finset ℝ} {𝒥 : w080701.w090445 W n η Λ} (h : w588280 𝒥) (hη : 0 ≤ η)
    (ne : Λ.Nonempty) (sub : ∀ l ∈ Λ, w080701.w247121 η l ⊆ w560388.v383305 p)
    (card : Λ.card * w080701.v489123 η ≤ 2) {lam : ℝ≥0} (hl : ∀ l ∈ Λ, w080701.v579514 η l ≤ lam) :
    ∃ (ζ' : w745122 W n) (ξ : w672285 W n),
      w703644 η Λ lam ζ' (w158275 𝒥) ∧ w565755 ζ' ξ (w262536 η Λ) lam := by
  obtain ⟨ζ', ξ, w870895, cont, w305471⟩ := h ne sub lam hl
  refine ⟨ζ', ξ, ⟨w870895, cont.exact, fun E a hE =>
    le_of_sq_le_sq ((w305471 E a hE).trans ?_) (by positivity)⟩, cont⟩
  calc _ ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * 2) := by gcongr
    _ = _ := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      ring

private theorem w565755.congr {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ}
    {κ : ℝ} {lam : ℝ≥0} {ζ ζ' : w745122 W n} {ξ w005195 : w672285 W n} (h : w565755 ζ ξ κ lam)
    (hζ : @ζ' = @ζ) (hξ : @w005195 = @ξ) : w565755 ζ' w005195 κ lam := by
  subst hζ hξ
  exact h

theorem w120661 {A : v746865} {d : v622112 A} {n : ℕ} {J t : ℝ} {b C : ℕ} {θ : ℝ}
    (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t) (small : 3 * v066965 t < 1 - θ)
    (range : t ^ b ≤ J) (w513829 : 2 ≤ J)
    (w515110 : w439130.w181769.w370106 d (fun p _ _ _ 𝒥 => w588280 (p := p) 𝒥) n 10 2 b C J t) :
    ∃ (ζ ζ' : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n)
      (ξ : ∀ P : Nat.Primes, w672285 (p := P) (A.res P) n),
      w556548 d b C J t (w757148 θ (v066965 t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        w703644 (v066965 t) (w757148 θ (v066965 t) (t ^ b)) (w682037 b t) (ζ' P) (ζ P) ∧
        w565755 (ζ' P) (ξ P) (w262536 (v066965 t) (w757148 θ (v066965 t) (t ^ b))) (w682037 b t) := by
  set Λ := w757148 θ (v066965 t) (t ^ b)
  obtain ⟨hη, w018422⟩ := w439130.E.w790156.w684300 ht
  have hL : 0 < t ^ b := by positivity
  have hmem := w700974.w193655 h0 h1 hη w018422 hL
  have hpos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hL).trans_le (hmem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := w515110 Λ
    (fun l hl => ⟨(hmem l hl).1,
      le_trans (le_mul_of_one_le_right (hpos l hl).le (by linarith)) (hmem l hl).2⟩)
    (w700974.w238431 h0 hη w018422 hL)
  have w800715 : 27 ≤ t ^ b :=
    le_trans (by norm_num)
      ((pow_le_pow_left₀ (by norm_num) ht 3).trans (pow_le_pow_right₀ (by linarith) hb))
  have w539582 : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  let w032032 (P : Nat.Primes) : Prop := J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10
  choose ζ' ξ w891988 hcont using fun (P : Nat.Primes) (h : w032032 P) =>
    w748493 (hKN P h.1 h.2).2 hη.le (w633269 h0 h1 hη w018422 hL small)
      (w960362 h0 h1 hη w018422 w800715 (w539582.trans h.1)) (w245209 h0 h1 hη w018422)
      (lam := w682037 b t) fun l hl => (hmem l hl).2.trans w439130.E.w790156.w894491
  refine ⟨fun P => if h : w032032 P then w158275 (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : w032032 P then ζ' P h else fun _ _ => 0,
    fun P => if h : w032032 P then ξ P h else fun _ _ _ => 0,
    ⟨ht, fun l hl => ⟨hpos l hl, (hmem l hl).2⟩,
      (w700974.w637915 h0 h1 hη w018422).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ⟨?_, ?_⟩⟩
  · rw [v066965, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (w891988 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩
  · refine (hcont P ⟨h, h'⟩).congr ?_ ?_
    · funext σ _
      exact dite_eq_left ⟨h, h'⟩
    · funext A σ _ _
      exact dite_eq_left ⟨h, h'⟩

end w439130.w906888
