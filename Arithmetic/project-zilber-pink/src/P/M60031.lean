import P.M55184
import P.M21839
import P.M13786
set_option autoImplicit false
noncomputable section
namespace w228282.w642562.w172155
open Matrix Complex w810138 Filter Topology Metric
open w810138.w468798 (w541248 sym w052118 v996760 w925139 v017302 w468274 w177209)
open w810138.w250134 (w455416 w377109 v436134 val w059768 v827334 v405171 v795985 w357067 w418758)
open w810138.w527224 (v574918 v657442 w977481 w590911 w385141 w488775 v074912 w965520 v132272 w364621 w080832 v782116 w617739 w046834 v163401 w849500 w383030 v166931 w892296 w239502)
variable {g r M m n : ℕ}
open w810138.w527224.R (w324987 w919039)
open w228282.w557246 (wt pp w569478)

theorem w340993 {L : ℕ} (hL : 0 < L) {a : v574918 (g + r)} {o : w570889 r} (h : wt a = w569478 o) : w433119 L a :=
  ⟨o, 1, by rw [abs_one]; exact_mod_cast hL, fun j => by rw [Int.cast_one, one_mul, ← w228282.w557246.w742841, ← h]; rfl⟩
theorem w667225 (i : w613553 (g + r)) : wt (Pi.single i 1 : v574918 (g + r)) = 0 ∨
    ∃ p, i = w694113 g r (.inr (.inr p)) ∧ wt (Pi.single i 1 : v574918 (g + r)) = Pi.single p 1 := by
  by_cases h : ∃ p, i = w694113 g r (.inr (.inr p))
  · obtain ⟨p, rfl⟩ := h
    exact .inr ⟨p, rfl, by ext j; simp [wt, Pi.single_apply]⟩
  · exact .inl (funext fun j => Pi.single_eq_of_ne (fun e => h ⟨j, e.symm⟩) _)
theorem w519318 {L : ℕ} (hL : 0 < L) (h2 : IsCoprime (2 : ℤ) L) {A : v460876 (g + r) ℤ}
    (s : w385141 L (Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A)) (h : ∀ a, w433119 L a → (L : ℤ) ∣ v657442 (A *ᵥ a) a) : w385141 L A := by
  have w169351 : ∀ a b, (L : ℤ) ∣ v657442 (A *ᵥ a) b - v657442 (A *ᵥ b) a := fun a b => by
    have : v657442 (A *ᵥ a) b - v657442 (A *ᵥ b) a = a ⬝ᵥ (Aᵀ * J (Fin (g + r)) ℤ + J (Fin (g + r)) ℤ * A) *ᵥ b := by
      rw [w810138.w557246.w640286 a, sub_neg_eq_add, v657442, v657442, add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec,
        dotProduct_mulVec a Aᵀ, vecMul_transpose]
    rw [this]
    exact Finset.dvd_sum (s := Finset.univ) fun i _ =>
      (Finset.dvd_sum (s := Finset.univ) fun j _ => (s i j).mul_right (b j)).mul_left (a i)
  have l1 : ∀ i, w433119 L (Pi.single i 1 : v574918 (g + r)) := fun i => by
    rcases w667225 i with e | ⟨p, -, e⟩
    · exact w340993 (o := none) hL e
    · obtain ⟨o, ho⟩ := w228282.w557246.w591638 p; exact w340993 hL (e.trans ho.symm)
  have w079641 : ∀ i j, i ≠ j → w433119 L (Pi.single i 1 + Pi.single j 1 : v574918 (g + r)) := fun i j hij => by
    rcases w667225 i with e | ⟨p, rfl, e⟩ <;> rcases w667225 j with e' | ⟨p', rfl, e'⟩
    · exact w340993 (o := none) hL (by rw [map_add, e, e', add_zero]; rfl)
    · obtain ⟨o, ho⟩ := w228282.w557246.w591638 p'; exact w340993 hL (by rw [map_add, e, e', zero_add, ho])
    · obtain ⟨o, ho⟩ := w228282.w557246.w591638 p; exact w340993 hL (by rw [map_add, e, e', add_zero, ho])
    · obtain ⟨o, ho⟩ := w228282.w557246.w280999 (i := p) (i' := p') fun e => hij (e ▸ rfl)
      exact w340993 hL (by rw [map_add, e, e', ho])
  have b : ∀ i j, (L : ℤ) ∣ v657442 (A *ᵥ Pi.single j 1) (Pi.single i 1) := fun i j => by
    by_cases e : j = i
    · rw [e]; exact h _ (l1 i)
    have k := dvd_add (dvd_sub (dvd_sub (h _ (w079641 j i e)) (h _ (l1 i))) (h _ (l1 j))) (w169351 (Pi.single j 1) (Pi.single i 1))
    refine h2.symm.dvd_of_dvd_mul_left ?_
    convert k using 1
    simp only [mulVec_add, w810138.w557246.w549792, w810138.w557246.w142327]
    ring
  intro i j
  have := w810138.w557246.w720466 (l := L) (d := A *ᵥ Pi.single j 1) (fun x => by
    rw [w810138.w557246.w640286, dvd_neg, v657442, dotProduct_mulVec]
    refine Finset.dvd_sum (s := Finset.univ) fun i _ => Dvd.dvd.mul_right ?_ _
    have := b i j
    rwa [v657442, dotProduct_mulVec, dotProduct_single, mul_one] at this) i
  simpa using this

theorem w487766 (hA : w360912) (H : w055004) (lw : Lw g M) {c₀ : w529675 g M} {τ : ℂ → w300491 (g + r)} {R : w467740 (g + r)} {e L : ℕ}
    (hR : v568754 M R) (sq : (R.1 - 1) * (R.1 - 1) = 0) (w702372 : 0 < L) (w335936 : IsCoprime (2 * M : ℤ) L)
    (hu : ∀ u ∈ v017302, τ u ∈ w982834 g r ∧ w228282.co M (τ u) (none, c₀) ≠ 0 ∧ τ (u + e) = v089970 R.1 (τ u)) {s₀ ρ : ℚ} {μ k : ℤ} {D : ℕ}
    (hm : s₀ * e = μ) {a : v574918 (g + r)} {η : v574918 g} (w518576 : w383030 (fun u => w204465 L c₀ (τ u) ((4 : ℤ) • a + (2 * L : ℤ) • v504839 η)) ρ)
    (e1 : D * ρ = k * s₀) : w993658 L (R.1 - 1) (-2 * μ) a D k := by
  have M0 := w651982 lw
  obtain ⟨q, hq⟩ : 4 ∣ M := Dvd.dvd.trans (by norm_num) lw.1
  obtain ⟨-, pm, κ, hκ⟩ := hA g r M lw c₀ R hR.1 fun a b => dvd_trans (by norm_num) (hR.2 a b)
  have w579066 : ∀ x, wt ((R.1 - 1) *ᵥ x) = 0 := fun x => funext fun j => by
    rw [sub_mulVec, one_mulVec]; exact sub_eq_zero.2 (w550403 (pm L) x j)
  obtain ⟨ν, hν⟩ : ∃ ν, R.1 = 1 + ν := ⟨R.1 - 1, by abel⟩
  rw [hν, add_sub_cancel_left] at sq w579066 ⊢
  have up : ∀ n : ℕ, ∀ u ∈ v017302, u + n ∈ v017302 := fun n u a => by
    change 0 < (u + n).im
    rw [add_im, natCast_im, add_zero]; exact a
  have it : ∀ (n : ℕ) x, ∀ u ∈ v017302, w204465 L c₀ (τ u) x =
      (w642562.w882505 M ^ κ) ^ n * w204465 L c₀ (τ (u + (n * e : ℕ))) (x + (n : ℤ) • ν *ᵥ x) := fun n x u a => by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨w747348, w583709, w462446⟩ := hu _ (up (n * e) u a)
      rw [ih, (hκ _ w747348 w583709 L w702372).1, ← w462446, ← mul_assoc, ← pow_succ, hν]
      congr 2
      · congr 1; push_cast; ring
      · rw [add_mulVec, one_mulVec, mulVec_add, mulVec_smul, mulVec_mulVec, sq, zero_mulVec]
        push_cast; module
  have w617143 : w642562.w882505 M ^ (8 * M ^ 2) = 1 := w810138.w527224.R.w145105 M0
  generalize hx : (4 : ℤ) • a + (2 * L : ℤ) • v504839 η = x at w518576
  have l1 : (L : ℂ) ≠ 0 := by exact_mod_cast w702372.ne'
  obtain ⟨c, hc⟩ := w292825.w967314 (w := (4 * q ^ 2 * v657442 (ν *ᵥ x) x : ℤ) / L) (T := 8 * M ^ 2 * L * e) w518576 fun u a => by
    obtain ⟨w747348, w583709, -⟩ := hu _ (up (8 * M ^ 2 * L * e) u a)
    rw [it (8 * M ^ 2 * L) x u a, pow_right_comm, pow_mul, w617143, one_pow, one_pow, one_mul,
      (w228282.w557246.w962776 H w702372.ne' w747348 w583709).1.v233583 x (((M : ℤ) ^ 2) • pp (ν *ᵥ x)) (by rw [map_smul]; push_cast; module)
        (by rw [map_smul, w579066, smul_zero]), w810138.w557246.w404260, w977481]
    congr 2
    rw [hq]; push_cast; field_simp; ring
  have w694113 : 8 * M ^ 2 * μ * L ^ 2 * k = D * (L * c - 4 * q ^ 2 * v657442 (ν *ᵥ x) x) := by
    have l1 : (L : ℚ) ≠ 0 := by positivity
    field_simp at hc
    rw [← Int.cast_inj (α := ℚ)]
    push_cast at hc ⊢
    linear_combination D * hc - 8 * M ^ 2 * L ^ 2 * e * e1 - 8 * M ^ 2 * L ^ 2 * k * hm
  refine ⟨4 * q ^ 2 * (8 * v657442 (ν *ᵥ a) (v504839 η) + 8 * v657442 (ν *ᵥ v504839 η) a + 4 * L * v657442 (ν *ᵥ v504839 η) (v504839 η)) - c,
    (2 * M) ^ 2, w335936.pow_left, ?_⟩
  rw [← hx] at w694113
  simp only [mulVec_add, mulVec_smul, w810138.w557246.w549792, w810138.w557246.w142327, w810138.w557246.w404260, w810138.w557246.w732171, hq] at w694113 ⊢
  push_cast at w694113 ⊢
  linear_combination -w694113
theorem w403263 {L D : ℕ} {N N' : v460876 (g + r) ℤ} {s s' k : ℤ} {a : v574918 (g + r)} (w109557 : 0 < D) (h : w993658 L N s a D k)
    (h' : w993658 L N' s' a D k) : (L : ℤ) ∣ v657442 ((s' • N - s • N') *ᵥ a) a := by
  obtain ⟨b, t, h1, h2⟩ := h
  obtain ⟨b', t', w456038, w475049⟩ := h'
  refine (h1.mul_left w456038).symm.dvd_of_dvd_mul_left ⟨t * s * b' - t' * s' * b, mul_left_cancel₀
    (show (D : ℤ) ≠ 0 by positivity) ?_⟩
  simp only [sub_mulVec, smul_mulVec, w810138.w557246.w196417, w810138.w557246.w404260]
  linear_combination t * s * w475049 - t' * s' * h2

section
variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {γ x z : Γ} {ρ σ : ℚ}
def w626960 (γ x : Γ) (ρ : ℚ) : Prop := ∃ (d : ℕ) (a : ℤ), 0 < d ∧ d * ρ = a ∧ x ^ d = γ ^ a
theorem w363233 (h0 : 0 < γ) (h1 : γ ≠ 1) (hx : w626960 γ x ρ) (hz : w626960 γ z σ) (D : ℕ) (k : ℤ) :
    x ^ D = z ^ k ↔ D * ρ = k * σ := by
  obtain ⟨d, a, d0, e1, e2⟩ := hx
  obtain ⟨d', a', w761428, f1, f2⟩ := hz
  have p1 : (x ^ D) ^ (d * d') = γ ^ (a * (D * d' : ℕ)) := by
    rw [_root_.zpow_mul, ← e2, _root_.zpow_natCast, ← pow_mul, ← pow_mul]; congr 1; ring
  have p2 : (z ^ k) ^ (d * d') = γ ^ (a' * (k * d)) := by
    rw [_root_.zpow_mul, ← f2, ← _root_.zpow_natCast (z ^ k), ← _root_.zpow_natCast z, ← _root_.zpow_mul,
      ← _root_.zpow_mul]
    congr 1; push_cast; ring
  rw [← pow_left_inj₀ zero_le zero_le (mul_pos d0 w761428).ne', p1, p2, (zpow_right_injective₀ h0 h1).eq_iff,
    ← Int.cast_inj (α := ℚ)]
  push_cast
  rw [← e1, ← f1, ← mul_right_inj' (show (d : ℚ) * d' ≠ 0 by positivity) (b := D * ρ)]
  constructor <;> intro h <;> linear_combination h
theorem w761289 (h0 : 0 < γ) {E : ℕ} (h : w626960 γ (γ ^ E * x) ρ) : w626960 γ x (ρ - E) := by
  obtain ⟨d, a, d0, e1, e2⟩ := h
  refine ⟨d, a - (E * d : ℕ), d0, by push_cast; linear_combination e1, ?_⟩
  rw [zpow_sub₀ h0.ne', ← e2, mul_pow, ← pow_mul, zpow_natCast, mul_div_cancel_left₀ _ (pow_ne_zero _ h0.ne')]
end
theorem w620292 {s : ℝ} {y : Fin n → ℂ} {u₀ : ℂ} {O : ValuationSubring ℂ} (o : v166931 s y u₀ O) {f w : ℂ → ℂ} (hw : w849500 s y w)
    (w661122 : w383030 w 1) (h : w849500 s y f) {ρ : ℚ} (h0 : 0 ≤ ρ) (a : w383030 f ρ) : w626960 (O.valuation (w u₀)) (O.valuation (f u₀)) ρ := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 h0)
  have e : (ρ.den : ℚ) * ρ = k * 1 := by rw [Rat.den_mul_eq_num, hk]; simp
  refine ⟨ρ.den, k, ρ.pos, by simpa using e, ?_⟩
  rw [zpow_natCast, ← map_pow, ← map_pow]
  exact le_antisymm ((o.2.2 _ _ _ _ (w324987 h _) (w324987 hw _) (w919039 a _) (w919039 w661122 _)).2 e.ge)
    ((o.2.2 _ _ _ _ (w324987 hw _) (w324987 h _) (w919039 w661122 _) (w919039 a _)).2 e.le)
theorem w497554 {s : ℝ} (hs : 0 < s) {f : ℂ → ℂ} {E : ℕ} {ρ : ℚ} (h : w383030 (fun u => (s * ex u) ^ E * f u) ρ) :
    w383030 f (ρ - E) := by
  obtain ⟨c, c0, h⟩ := h
  have s0 : (s : ℂ) ^ E ≠ 0 := pow_ne_zero _ (ofReal_ne_zero.2 hs.ne')
  refine ⟨c / s ^ E, div_ne_zero c0 s0, (h.div_const _).congr fun u => ?_⟩
  have e : ex (ρ * u) = ex u ^ E * ex ((ρ - E : ℚ) * u) := by
    rw [w292825.w118667, ← w292825.w958366]; congr 1; push_cast; ring
  have a := pow_ne_zero E (w292825.w714227 u)
  have b := w292825.w714227 ((ρ - E : ℚ) * u)
  beta_reduce
  rw [e, mul_pow]
  generalize ex ((ρ - E : ℚ) * u) = B at b
  generalize ex u ^ E = A at a
  generalize (s : ℂ) ^ E = C at s0
  field_simp
end w228282.w642562.w172155
