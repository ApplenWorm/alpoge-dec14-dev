import P.M23956
import P.M79145
import P.M87647

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w403962
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

def w530430 : Prop := ∀ {n : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}, α ≠ γ →
  ∀ (a : σ × Fin n → ℝ≥0), w004246 (fun j => a (α, j)) (fun j => a (γ, j)) →
  ∀ (k p : ℕ) [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) (η : ℝ) (Λ : Finset ℝ)
    (𝒥 : w080701.w090445 W n η Λ) (l : ℝ),
  𝒥.w576916 → 0 < η → η < 1 / 4 → (∀ x ∈ Λ, 0 < x ∧ w080701.v579514 η x ≤ l) → 2 * k + 8 ≤ p →
  w151421 (w158275 𝒥) (∑ x ∈ Λ, w080701.lo η x ^ 2 * w080701.v489123 η) α γ a k
    (η * (n * ∑ x ∈ Λ, w080701.lo η x ^ 2 * w080701.v489123 η) +
      2 * n * k * (2 + 2 * n + n * ∑ q, (a q : ℝ)) * (Λ.card + 1) ^ 2 * l ^ 2 / p)

def w583269 : Prop := ∀ {A : v746865} {d : v622112 A} {n : ℕ} (W : w453574 d n),
  (∀ P ∈ w515762 W.scale, ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (α γ : σ)
    (a : σ × Fin n → ℝ≥0) (k : ℕ), α ≠ γ → w004246 (fun j => a (α, j)) (fun j => a (γ, j)) →
    2 * k + 8 ≤ ⌈W.scale ^ 10⌉₊ →
    w151421 (W.w515110 P) (w927159 W.scale W.w847019) α γ a k (W.w249695 k (∑ q, (a q : ℝ)))) ∧
  ∀ (k : ℕ) (s : ℝ), (k : ℝ) ≤ W.scale → 0 ≤ s → s ≤ W.scale →
    0 ≤ W.w249695 k s ∧
      W.w249695 k s ≤ n * ((w682037 W.w156421 W.scale : ℕ) : ℝ) ^ 2 / (2 * W.w954426 ^ 2)

def w399359 : Prop := w530430 → w583269

theorem w829716 : w530430 := by
  intro n σ _ _ α γ w713276 a ha k p _ _ W η Λ 𝒥 l hK hη w018422 hl hp E N β χ s hE hN hβ hs
  obtain ⟨b, c, hc, hb, w749115, parts⟩ := w550942.w607179 w713276 ha
  have dep : ∀ (l : Λ) m, w499190 (fun j => w550942.w946033 η Λ a (α, l, j)) (m + 1) ≤
      w499190 (fun j => w550942.w946033 η Λ a (γ, l, j)) m := fun l m => by
    rw [w550942.w389800, w550942.w389800]
    exact mul_le_mul_left (ha m).2.2 _
  have label : ∀ v, w158275 𝒥 (Function.update E α fun ω => E α ω + N v * E γ ω) a =
      𝒥.comb (w550942.v532100 E α γ (w342176 (N v))) (w550942.w946033 η Λ a) := fun v => by
    obtain ⟨χ', h⟩ := w550942.w950199 (N v)
    simpa only [one_mul, w550942.w172087] using w550942.w949576 hE w713276 𝒥 isUnit_one h dep
  obtain ⟨χ', hχ⟩ := w550942.v768555 hs
  simp only [label]
  rw [w550942.w172087, w550942.w172087, w550942.w949576 hE w713276 𝒥 hβ hχ dep,
    w550942.w232714 𝒥 hE, w749115,
    w550942.w436899 hN fun t => 𝒥.comb (w550942.v532100 E α γ t) (w550942.w946033 η Λ a)]
  have card : (Finset.univ.map ⟨_, hN⟩).card = k := by simp
  have main := w550942.w871798 𝒥 hE w713276 hK hη w018422 hl (b := w550942.w946033 η Λ b)
    (fun l m => by simp only [w550942.w938749, w550942.w389800, hb, sub_self]) hc (parts η Λ)
    (card.symm ▸ hp) s
  have size := (w550942.w857473 (Finset.univ.map ⟨_, hN⟩) _ s).trans
    (Finset.sum_le_card_nsmul _ _ _ fun t _ =>
      w550942.w252958 𝒥 (w550942.w418397 hE w713276 t) hη w018422 hl a)
  rw [card] at main size
  refine le_trans ?_ main
  have hκ : 0 ≤ ∑ x ∈ Λ, w080701.lo η x ^ 2 * w080701.v489123 η :=
    Finset.sum_nonneg fun x _ => mul_nonneg (sq_nonneg _) (w550942.w837667 hη w018422)
  have hsum : (∑ j, c j : ℝ) ≤ n := by
    simpa using Finset.sum_le_card_nsmul Finset.univ (fun j => (c j : ℝ)) 1 fun j _ => hc j
  have err := w550942.w266498 (n := n) (k := k) (S := ∑ q, a q) (p := p) (by positivity)
    (w550942.w281221 hη w018422 hl) (size.trans_eq (nsmul_eq_mul _ _))
  nlinarith [mul_le_mul_of_nonneg_right hsum (mul_nonneg hη.le hκ)]

private theorem w414771 {J : ℝ} {P : Nat.Primes} (hP : P ∈ w515762 J) :
    ⌈J ^ 10⌉₊ ≤ (P : ℕ) ∧ J ^ 10 ≤ (P : ℕ) ∧ ((P : ℕ) : ℝ) ≤ 2 * J ^ 10 := by
  unfold w515762 at hP
  obtain ⟨h₁, h₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_subtype.mp hP)).1
  exact ⟨h₁, Nat.ceil_le.mp h₁, (Nat.le_floor_iff (by positivity)).mp h₂⟩

private theorem w544391 {n k t J lam w927159 m s P : ℝ} (hn : 0 ≤ n) (hnt : n ≤ t)
    (ht : 20 ≤ t) (htJ : t ^ 7 ≤ J) (w528198 : 0 ≤ w927159) (w268240 : w927159 ≤ 2 / 5 * lam ^ 2) (hm : 0 ≤ m)
    (hm' : m ≤ 2 * t ^ 2) (hk : 0 ≤ k) (hk' : k ≤ J) (hs : 0 ≤ s) (hs' : s ≤ J)
    (hP : J ^ 10 ≤ P) :
    0 ≤ t⁻¹ ^ 2 * (n * w927159) + 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ∧
      t⁻¹ ^ 2 * (n * w927159) + 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ≤
        n * lam ^ 2 / (2 * t ^ 2) := by
  have ht₀ : 0 < t := by linarith
  have w513829 : 20 ≤ J := ht.trans ((le_self_pow₀ (by linarith) (by norm_num)).trans htJ)
  have hP₀ : 0 < P := lt_of_lt_of_le (by positivity) hP
  have hQ : 2 * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * (10 * t ^ 2) ≤ P :=
    calc _ ≤ 2 * J * (3 * t * J) * (3 * t ^ 2) ^ 2 * (10 * t ^ 2) := by
          gcongr
          · nlinarith [mul_le_mul hnt hs' hs ht₀.le]
          · nlinarith
      _ = 540 * t ^ 7 * J ^ 2 := by ring
      _ ≤ 540 * J * J ^ 2 := by gcongr
      _ = 540 * J ^ 3 := by ring
      _ ≤ J ^ 7 * J ^ 3 := by
          gcongr
          calc (540 : ℝ) ≤ 20 ^ 7 := by norm_num
            _ ≤ J ^ 7 := by gcongr
      _ = J ^ 10 := by ring
      _ ≤ P := hP
  have h₁ : t⁻¹ ^ 2 * (n * w927159) ≤ n * (2 / 5 * lam ^ 2) / t ^ 2 := by
    rw [inv_pow, ← div_eq_inv_mul]
    gcongr
  have h₂ : 2 * n * k * (2 + 2 * n + n * s) * (m + 1) ^ 2 * lam ^ 2 / P ≤
      n * lam ^ 2 * (1 / (10 * t ^ 2)) := by
    rw [div_le_iff₀ hP₀, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hQ (by positivity : 0 ≤ n * lam ^ 2)]
  have h₃ : n * (2 / 5 * lam ^ 2) / t ^ 2 + n * lam ^ 2 * (1 / (10 * t ^ 2)) =
      n * lam ^ 2 / (2 * t ^ 2) := by
    field_simp
    ring
  exact ⟨by positivity, by linarith⟩

theorem w854637 : w399359 := by
  intro w364377 A d n W
  have hT := W.w647818
  have hη := w684300 hT.w865349
  obtain ⟨𝒥, w117811, -⟩ := hT.w515110
  have hl : ∀ x ∈ W.w847019, 0 < x ∧
      w080701.v579514 (v066965 W.scale) x ≤ ((w682037 W.w156421 W.scale : ℕ) : ℝ) :=
    fun x hx => ⟨(hT.mem x hx).1, (hT.mem x hx).2.trans w894491⟩
  refine ⟨fun P hP σ _ _ α γ a k w713276 ha hk => ?_, fun k s hk hs₀ hs => ?_⟩
  · obtain ⟨hc, h₁, h₂⟩ := w414771 hP
    obtain ⟨hK, hζ⟩ := w117811 P h₁ h₂
    have key := w364377 w713276 a ha k P (A.res P) (v066965 W.scale) W.w847019 (𝒥 P h₁ h₂) _ hK hη.1 hη.2
      hl (hk.trans hc)
    rw [hζ]
    intro E N β χ s hE hN hβ hs
    unfold w453574.w249695
    refine (key E N β χ s hE hN hβ hs).trans' (sub_le_sub_left (add_le_add le_rfl ?_) _)
    have hpos : (0 : ℝ) < ⌈W.scale ^ 10⌉₊ := by exact_mod_cast (by omega : 0 < ⌈W.scale ^ 10⌉₊)
    exact div_le_div_of_nonneg_left (by positivity) hpos (by exact_mod_cast hc)
  · have hn : 11 * (n : ℝ) + 20 ≤ W.w954426 := W.w865349.w959163.2.1
    have htJ : W.w954426 ^ 7 ≤ W.scale :=
      (pow_le_pow_right₀ (by linarith) (by omega)).trans W.w865349.w845750
    obtain ⟨hκ, w410963, -, hX⟩ := w414353 W
    exact w544391 (t := W.w954426) (by positivity) (by linarith) (by linarith) htJ
      ((by positivity : (0 : ℝ) ≤ _ / 3).trans hκ) (w410963.trans hX) (by positivity) hT.card
      (by positivity) hk hs₀ hs (Nat.le_ceil _)

end w403962
