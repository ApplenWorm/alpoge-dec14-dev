import P.M48730
import P.M06879
import P.M40786

section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace w439130.E.w790156
open w357961 w357961.w075803 w357961.w075803.w700974 w903466

abbrev v066965 (t : ℝ) : ℝ := t⁻¹ ^ 2
theorem w684300 {t : ℝ} (h : 3 ≤ t) : 0 < v066965 t ∧ v066965 t < 1 / 4 := by
  refine ⟨by positivity, ?_⟩
  rw [v066965, inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]
  nlinarith
abbrev w682037 (b : ℕ) (t : ℝ) : ℕ := ⌈t ^ b⌉₊
theorem w894491 {b : ℕ} {t : ℝ} : t ^ b ≤ w682037 b t := Nat.le_ceil _
abbrev w631246 (A : v746865) (n : ℕ) (J t : ℝ) (Λ : Finset ℝ) : Type 1 :=
  ∀ p : Nat.Primes, J ^ 10 ≤ (p : ℕ) → (p : ℕ) ≤ 2 * J ^ 10 →
      w080701.w090445 (p := p) (A.res p) n (v066965 t) Λ

variable {A : v746865} (d : v622112 A) {n : ℕ} {J t : ℝ} {Λ : Finset ℝ} (𝒥 : w631246 A n J t Λ)

open Classical in
def w076961 (C : ℕ) (l : Λ) (j : Fin n) (z : ℝ) (L : w131897 → ℤ) (y : A.M.F) (w757149 : Finset ℕ) : Prop :=
  A.w152852 y ∧ y.v463997 = 0 ∧ y.step (t + 2) = ⊥ ∧ y.step (-(t + 2)) = ⊤ ∧
    d.D y ≤ (1 + 3 / √t) * (j + 1) * w080701.lo (v066965 t) l * w080701.v489123 (v066965 t) * z + t ^ C ∧
    (w757149.card : ℝ) ≤ t⁻¹ ^ 5 * w473136 J ∧
    ∀ (p : Nat.Primes) h h', p.1 ∉ w757149 → ∀ (E : w131897 → ZMod ((p : ℕ) ^ n)) (I : Finset v642603), w369767 E →
      v973332.w662836 (Setoid.ker E) I → v973332.w662836 (Setoid.ker L) I → w080701.w631387 I (fun ω => E ω ≠ L ω) ≤
          J⁻¹ ^ 4 →
      dist (A.w420401 p y) ((𝒥 p h h').comb (fun _ : Unit => E) fun q => if q.2 =
          (l, j) then 1 else 0) ≤
        2 * t⁻¹ ^ 5

abbrev w927159 (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, w080701.lo (v066965 t) l ^ 2 * w080701.v489123 (v066965 t)
abbrev w394330 (t : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, w080701.lo (v066965 t) l * w080701.v489123 (v066965 t)

structure w556548 (b C : ℕ) (J t : ℝ) (Λ : Finset ℝ)
    (ζ : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n) : Prop where
  w865349 : 3 ≤ t
  mem : ∀ l ∈ Λ, 0 < l ∧ w080701.v579514 (v066965 t) l ≤ t ^ b
  card : (Λ.card : ℝ) ≤ 2 * t ^ 2
  w515110 : ∃ 𝒥 : w631246 A n J t Λ, (∀ P h h', (𝒥 P h h').w576916 ∧ @ζ P =
      @w158275 _ _ _ _ _ _ _ (𝒥 P h h')) ∧
    ∀ (l : Λ) (j : Fin n) (z : ℝ) (L : w131897 → ℤ), C * t ≤ z → z ≤ 2 * J → w080701.v322820 J z L →
      ∃ y w757149, w076961 d 𝒥 C l j z L y w757149

structure w381683 (c : ℝ) (b C : ℕ) (J t κ : ℝ) (ζ : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n)
    (j : Fin n) (z : ℝ)
    (L : w131897 → ℤ) (y : A.M.F) (w757149 : Finset ℕ) (err : Nat.Primes → ℝ) : Prop where
  mean : |y.v463997| ≤ 4 * t ^ 2
  w354834 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes, d.D y + ∑ P ∈ T, err P * Real.log P ≤
    (1 + 3 / √t) * (j + 1) * κ * z +
      2 * t ^ 2 * (t ^ b * t ^ C + 2 * c * (t ^ (b + 5)) ^ 2)
  w057403 : (w757149.card : ℝ) ≤ 2 * t⁻¹ ^ 3 * w473136 J
  red : ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 → P.1 ∉ w757149 →
    ∀ E : Unit → w131897 → ZMod ((P : ℕ) ^ n), (w369767 fun ω α => E α ω) →
    (v780494 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4 →
             dist (A.w420401 P y) (ζ P E (Pi.single ((), j) 1)) ≤
      2 * t ^ 2 * (2 + t ^ b * (2 * t⁻¹ ^ 5) + √(8 * t ^ (b + 5) * err P))

variable {d 𝒥} {C : ℕ} {l : Λ} {j : Fin n} {z : ℝ} {L : w131897 → ℤ} {y : A.M.F} {w757149 : Finset ℕ}

theorem w076961.w694196 (h : w076961 d 𝒥 C l j z L y w757149) : y.v804745 (t + 2) :=
  ⟨fun _ ha => top_le_iff.1 (h.2.2.2.1.ge.trans (y.anti ha)),
    fun _ ha => le_bot_iff.1 ((y.anti ha.le).trans h.2.2.1.le)⟩

open Classical in
theorem w076961.v040221 (h : w076961 d 𝒥 C l j z L y w757149) (hL : Loc L) {P : Nat.Primes} (h₁ h₂)
    (hP : P.1 ∉ w757149)
    {E : Unit → w131897 → ZMod ((P : ℕ) ^ n)} (hE : w369767 fun ω α => E α ω)
    (hat : (v780494 fun ω => ∃ α, E α ω ≠ (L ω : ZMod _)) ≤ J⁻¹ ^ 4) :
    dist (A.w420401 P y) ((𝒥 P h₁ h₂).comb E fun q => if q.2 = (l, j) then 1 else 0) ≤
        2 * t⁻¹ ^ 5 := by
  have w745764 : w369767 (E ()) := (w080701.w834876.1 hE).1 ()
  obtain ⟨I, hI⟩ := w745764.1.v908891 hL
  have w544493 : DependsOn (E ()) (I : Set v642603) := fun _ _ e => congrArg Prod.fst (hI e)
  have w444354 : DependsOn L (I : Set v642603) := fun _ _ e => congrArg Prod.snd (hI e)
  have dep : DependsOn (fun ω => E () ω ≠ L ω) (I : Set v642603) := fun _ _ e => by
    simp only [w544493 e, w444354 e]
  refine h.2.2.2.2.2.2 P h₁ h₂ hP (E ()) I w745764 (w080701.w736670.1 w544493)
      (w080701.w736670.1 w444354) ?_
  rw [← w080701.w432888 dep]
  exact (w016296.w344807 fun ω hω => ⟨(), hω⟩).trans hat

theorem w556548.w119324 {c : ℝ} (hA : d.w339979 c) {b : ℕ} {ζ} (h : w556548 d b C J t Λ ζ)
    (j : Fin n)
    (hz : C * t ≤ z) (hz' : z ≤ 2 * J) (size : w080701.v322820 J z L) : ∃ y w757149 err,
      (A.w152852 y ∧ w904492.w327685 y ⌊t ^ (b + 5)⌋₊) ∧
          w381683 d c b C J t (w927159 t Λ) ζ j z L y w757149 err := by
  classical
  obtain ⟨ht, mem, card, 𝒥, hζ, h⟩ := h
  obtain ⟨hη, w018422⟩ := w684300 ht
  have hΛ : ∀ l ∈ Λ, 0 ≤ w080701.lo (v066965 t) l ∧ w080701.lo (v066965 t) l ≤ t ^ b := fun l hl =>
    ⟨mul_nonneg (mem l hl).1.le (by linarith),
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (mem l hl).1.le) (mem l hl).2⟩
  have hL := size.v807956
  choose y₀ w843214 lift using fun l => h l j z L hz hz' size
  choose y₁ fin w501155 ht₁ w305471 using fun l : Λ =>
    w665973 d (lift l).1 (lift l).w694196 (w080701.lo (v066965 t) l).toNNReal
  have coe : ∀ l : Λ, ((w080701.lo (v066965 t) l).toNNReal : ℝ) = w080701.lo (v066965 t) l :=
      fun l => Real.coe_toNNReal _ (hΛ l l.2).1
  simp only [coe] at w501155 ht₁
  have t₀ : 0 < t := by linarith
  have w886166 : ((Finset.univ : Finset Λ).card : ℝ) ≤ 2 * t ^ 2 := by simpa using card
  have w982453 : ∀ {f : Λ → ℝ} {m : ℝ}, 0 ≤ m → (∀ l, f l ≤ m) → ∑ l, f l ≤ 2 * t ^ 2 * m :=
      fun hm hf =>
    (Finset.sum_le_card_nsmul _ _ _ fun l _ => hf l).trans
      ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right w886166 hm))
  have range := v351515 ht b w886166
  have floor : (⌊t ^ (b + 5)⌋₊ : ℝ) ≤ t ^ (b + 5) := Nat.floor_le (by positivity)
  obtain ⟨y, err, w061016, sum⟩ := w495990 d y₁ hA (r := ⌈t ^ b * (t + 2)⌉₊ + 1)
    (Nat.le_floor (by exact_mod_cast one_le_pow₀ (by linarith : 1 ≤ t))) fin
    (fun l => (w501155 l).v558824 (by gcongr; exact (hΛ l l.2).2)) Finset.univ range
  refine ⟨y, Finset.univ.biUnion w843214, err, ⟨sum.fin, w061016.v558824 range⟩, ?_, sum.w354834,
      fun T => ?_, ?_,
    fun P h₁ h₂ hP E hE hat => ?_⟩
  ·
    have one : ∀ l, |(y₁ l).v463997| ≤ 2 := fun l => by
      have := (w560912.w869930 (w352097.w136977 A) _ _).trans (w305471 l)
      rwa [w560912.w064075, (lift l).2.1, mul_zero, sub_zero] at this
    rw [sum.mean]
    linarith [Finset.abs_sum_le_sum_abs (fun l => (y₁ l).v463997) Finset.univ, w982453 zero_le_two one]
  ·
    have one : ∀ l : Λ, d.D (y₁ l) - (1 + 3 / √t) * (j + 1) *
        (w080701.lo (v066965 t) l ^ 2 * w080701.v489123 (v066965 t)) * z ≤
        t ^ b * t ^ C := fun l => by
      linarith [ht₁ l, mul_le_mul_of_nonneg_left (lift l).2.2.2.2.1 (hΛ l l.2).1,
        mul_le_mul_of_nonneg_right (hΛ l l.2).2 (pow_pos t₀ C).le]
    have all := w982453 (by positivity) one
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
      Finset.sum_coe_sort Λ fun l => w080701.lo (v066965 t) l ^ 2 * w080701.v489123 (v066965 t)] at all
    have w194281 : (Finset.univ : Finset Λ).card * (2 * c * (⌊t ^ (b + 5)⌋₊ : ℝ) ^ 2) ≤
        2 * t ^ 2 * (2 * c * (t ^ (b + 5)) ^ 2) := by
      have := hA.nonneg
      gcongr
    linarith [sum.height T]
  ·
    have union : ((Finset.univ.biUnion w843214).card : ℝ) ≤ ∑ l, ((w843214 l).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    refine union.trans ((w982453 (by positivity) fun l => (lift l).2.2.2.2.2.1).trans_eq ?_)
    change 2 * t ^ 2 * (t⁻¹ ^ 5 * _) = 2 * t⁻¹ ^ 3 * _
    field_simp
  ·
    have zero : (𝒥 P h₁ h₂).comb E 0 = 0 := by simpa using (𝒥 P h₁ h₂).w872667 E 0 0 hE
    have main := sum.red P ((𝒥 P h₁ h₂).comb E)
      (fun l => (w080701.lo (v066965 t) l).toNNReal • fun q => if q.2 =
          (l, j) then (1 : ℝ≥0) else 0) zero
      fun u v => (𝒥 P h₁ h₂).w952185 E u v hE
    have one : ∀ l : Λ, dist (A.w420401 P (y₁ l)) ((𝒥 P h₁ h₂).comb E
        ((w080701.lo (v066965 t) l).toNNReal • fun q => if q.2 = (l, j) then (1 : ℝ≥0) else 0)) ≤
        2 + t ^ b * (2 * t⁻¹ ^ 5) := fun l => by
      have round := ((v746865.w586893 P).dist_le_mul _ _).trans ((one_mul _).trans_le (w305471 l))
      have red := (lift l).v040221 hL h₁ h₂ (fun hb =>
          hP (Finset.mem_biUnion.2 ⟨l, Finset.mem_univ l, hb⟩)) hE hat
      rw [(𝒥 P h₁ h₂).w872667 E _ _ hE]
      rw [v746865.w817772] at round
      refine (dist_triangle _ _ _).trans (add_le_add round ?_)
      rw [w903466.v039638, coe]
      exact mul_le_mul (hΛ l l.2).2 red dist_nonneg (by positivity)
    have w316019 : (Finset.univ : Finset Λ).card * √(8 * (⌊t ^ (b + 5)⌋₊ : ℝ) * err P) ≤
        2 * t ^ 2 * √(8 * t ^ (b + 5) * err P) := by
      have := sum.w354834 P
      gcongr
    rw [(hζ P h₁ h₂).2, w158275, w042595]
    linarith [w982453 (by positivity) one]

open w357961.w560388 w357961.w560388.w480668 in
theorem w381021 {b : ℕ} {θ : ℝ} (h0 : 1 / 2 ≤ θ) (h1 : θ < 1) (hb : 3 ≤ b) (ht : 3 ≤ t)
    (small : 3 * v066965 t < 1 - θ) (range : t ^ b ≤ J) (w513829 : 2 ≤ J)
    (w515110 : w439130.w181769.w370106 d (fun p _ _ _ 𝒥 => w071719 (p := p) 𝒥) n 10 2 b C J t) :
    ∃ ζ ζ' : ∀ P : Nat.Primes, w745122 (p := P) (A.res P) n,
        w556548 d b C J t (w757148 θ (v066965 t) (t ^ b)) ζ ∧
      ∀ P : Nat.Primes, J ^ 10 ≤ (P : ℕ) → (P : ℕ) ≤ 2 * J ^ 10 →
        w703644 (v066965 t) (w757148 θ (v066965 t) (t ^ b)) (w682037 b t) (ζ' P) (ζ P) := by
  classical
  obtain ⟨hη, w018422⟩ := w684300 ht
  have hL : 0 < t ^ b := by positivity
  have mem := w193655 h0 h1 hη w018422 hL
  have pos : ∀ l ∈ w757148 θ (v066965 t) (t ^ b), 0 < l :=
      fun l hl => (half_pos hL).trans_le (mem l hl).1
  obtain ⟨𝒥, hKN, lifts⟩ := w515110 (w757148 θ (v066965 t) (t ^ b)) (fun l hl => ⟨(mem l hl).1,
    le_trans (le_mul_of_one_le_right (pos l hl).le (by linarith)) (mem l hl).2⟩)
        (w238431 h0 hη w018422 hL)
  have low : 27 ≤ t ^ b :=
    le_trans (by norm_num) ((pow_le_pow_left₀ (by norm_num) ht 3).trans
        (pow_le_pow_right₀ (by linarith) hb))
  have high : 2 * t ^ b ≤ J ^ 10 := by
    nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ J) (by norm_num : 2 ≤ 10)]
  choose ζ' w453731 using fun (P : Nat.Primes) (h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10) =>
    w472863 (hKN P h.1 h.2).2 hη.le (w633269 h0 h1 hη w018422 hL small)
      (w960362 h0 h1 hη w018422 low (high.trans h.1)) (w245209 h0 h1 hη w018422)
          (lam := (w682037 b t))
      fun l hl => (mem l hl).2.trans w894491
  refine ⟨fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤
      2 * J ^ 10 then w158275 (𝒥 P h.1 h.2) else fun _ _ => 0,
    fun P => if h : J ^ 10 ≤ (P : ℕ) ∧ (P : ℕ) ≤ 2 * J ^ 10 then ζ' P h else fun _ _ => 0,
    ⟨ht, fun l hl => ⟨pos l hl, (mem l hl).2⟩, (w637915 h0 h1 hη w018422).trans_eq ?_, 𝒥,
      fun P h h' => ⟨(hKN P h h').1, ?_⟩, lifts⟩, fun P h h' => ?_⟩
  · rw [v066965, inv_pow, div_inv_eq_mul]
  · funext σ _
    exact dite_eq_left ⟨h, h'⟩
  · refine (w453731 P ⟨h, h'⟩).congr ?_ ?_ <;> funext σ _ <;> exact dite_eq_left ⟨h, h'⟩

end w439130.E.w790156
