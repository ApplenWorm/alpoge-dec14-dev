import P.M69332

noncomputable section
namespace w403962
open w357961 w357961.w075803 w357961.w075803.w700974 w903466 w357961.w560388.w480668

open Classical in
def w970032 {A : v746865} (d : v622112 A)
    (Q : ∀ (p : Nat.Primes) (n : ℕ) (η : ℝ) (Λ : Finset ℝ),
      w080701.w090445 (p := p) (A.res p) n η Λ → Prop)
    (n C₀ : ℕ) (C₁ : ℝ) (b C : ℕ) (J : ℝ) : Prop :=
  ∀ Λ : Finset ℝ, (∀ l ∈ Λ, Real.log J ^ b / 2 ≤ l ∧ l ≤ Real.log J ^ b) →
    (∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' →
      w080701.v579514 ((Real.log J)⁻¹ ^ 2) l ≤ w080701.lo ((Real.log J)⁻¹ ^ 2) l') →
    ∃ 𝒥 : ∀ p : Nat.Primes, J ^ C₀ ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ C₀ →
        w080701.w090445 (p := p) (A.res p) n ((Real.log J)⁻¹ ^ 2) Λ,
      (∀ p h h', (𝒥 p h h').w576916 ∧ Q p _ _ _ (𝒥 p h h')) ∧
      ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : w131897 → ℤ), C * Real.log J ≤ z → z ≤ C₁ * J →
        w080701.v322820 J z L →
        ∃ (y : A.M.F) (w757149 : Finset ℕ), A.w152852 y ∧ y.v463997 = 0 ∧
          y.step (Real.log J + 2) = ⊥ ∧ y.step (-(Real.log J + 2)) = ⊤ ∧
          d.D y ≤ (1 + 3 / √(Real.log J)) * (j + 1) * w080701.lo ((Real.log J)⁻¹ ^ 2) l *
            w080701.v489123 ((Real.log J)⁻¹ ^ 2) * z + Real.log J ^ C ∧
          (w757149.card : ℝ) ≤ (Real.log J)⁻¹ ^ 5 *
            ((Finset.Icc ⌈J ^ C₀⌉₊ ⌊2 * J ^ C₀⌋₊).filter Nat.Prime).card ∧
          ∀ (p : Nat.Primes) h h', p.1 ∉ w757149 → ∀ (E : w131897 → ZMod ((p : ℕ) ^ n)) (I : Finset v642603),
            w369767 E → v973332.w662836 (Setoid.ker E) I → v973332.w662836 (Setoid.ker L) I →
            w080701.w631387 I (fun ω => E ω ≠ L ω) ≤ J⁻¹ ^ 4 →
            dist (A.w420401 p y)
                ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 = (l, j) then 1 else 0) ≤
              2 * (Real.log J)⁻¹ ^ 5

theorem w453574.w512865 {A : v746865} (d : v622112 A) (c₀ : ℝ) (n b C : ℕ) (J : ℝ)
    (hd : d.w339979 c₀) (w513829 : w799988 n b C c₀ J (Real.log J))
    (hL : w970032 d (fun p _ _ _ 𝒥 => w560388.w071719 (p := p) 𝒥) n 10 2 b C J) :
    ∃ W : w453574 d n, W.scale = J ∧ W.w156421 = b ∧ W.w108272 = C ∧
      W.w888671 = c₀ := by
  classical
  have ht : (20 : ℝ) ≤ Real.log J :=
    (le_add_of_nonneg_left (by positivity)).trans w513829.w959163.2.1
  have hb : 2 ≤ b := le_trans (by norm_num) w513829.w376248
  obtain ⟨hη, w018422⟩ := w684300 (by linarith : (3 : ℝ) ≤ Real.log J)
  have hθ : (1 : ℝ) / 2 < 1 := by norm_num
  have w032487 : 3 * v066965 J < 1 - 1 / 2 := by
    have : v066965 J ≤ 1 / 400 := by
      rw [v066965, inv_pow, inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hpos : 0 < Real.log J ^ b := by positivity
  set Λ : Finset ℝ := w757148 (1 / 2) (v066965 J) (Real.log J ^ b)
  have mem := w193655 le_rfl hθ hη w018422 hpos
  have pos : ∀ l ∈ Λ, 0 < l := fun l hl => (half_pos hpos).trans_le (mem l hl).1
  obtain ⟨𝒥, w117811, lifts⟩ := hL Λ (fun l hl => ⟨(mem l hl).1,
    (le_mul_of_one_le_right (pos l hl).le (by linarith)).trans (mem l hl).2⟩)
    (w238431 le_rfl hη w018422 hpos)
  have low : 27 ≤ Real.log J ^ b := by
    have : Real.log J ^ 2 ≤ Real.log J ^ b := pow_le_pow_right₀ (by linarith) hb
    nlinarith
  have high : 2 * Real.log J ^ b ≤ J ^ 10 := by
    have : Real.log J ^ b ≤ Real.log J ^ (10 * (b + 30)) :=
      pow_le_pow_right₀ (by linarith) (by omega)
    have : J ^ 2 ≤ J ^ 10 := pow_le_pow_right₀ (by linarith [w513829.w310904]) (by norm_num)
    nlinarith [w513829.w845750, w513829.w310904]
  choose ζ' w453731 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    w472863 (w117811 P h.1 h.2).2 hη.le (w633269 le_rfl hθ hη w018422 hpos w032487)
      (w960362 le_rfl hθ hη w018422 low (high.trans h.1)) (w245209 le_rfl hθ hη w018422)
      (lam := w682037 b J) fun l hl => (mem l hl).2.trans w894491
  let ζ : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then w158275 (𝒥 P h.1 h.2) else fun _ _ => 0
  let ξ : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n := fun P =>
    if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0
  have w647818 : w556548 d b C J Λ ζ := by
    refine ⟨by linarith, fun l hl => ⟨pos l hl, (mem l hl).2⟩,
      (w637915 le_rfl hθ hη w018422).trans_eq ?_, 𝒥, fun P h h' => ⟨(w117811 P h h').1, ?_⟩, lifts⟩
    · rw [v066965, inv_pow, div_inv_eq_mul]
    · funext σ _
      exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩
  refine ⟨⟨b, C, c₀, J, hd, w513829, ζ, ξ, w647818, fun P h h' => ?_⟩, rfl, rfl, rfl, rfl⟩
  exact (w453731 P ⟨h, h'⟩).congr (by funext σ _; exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩)
    (by funext σ _; exact dite_eq_left (c := _ ∧ _) ⟨h, h'⟩)

end w403962
