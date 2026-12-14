module

public import P.M14670
import P.M29239
import P.M13393

@[expose] public section

namespace w357961.v810778.v900361
open Finset w933934 Classical
open w552359 (v188849)
open W (F)
open Comp (w843220 w733006 w687516 w042790 w513146 w323031 w410035)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

namespace w261637
variable {H D : Type} [Fintype H] [Fintype D]

lemma w967916 (port : D × Bool ↪ H) (b : Bool) (u : H) : #{p | w000517 port p b = u} ≤ card H := by
  refine (card_le_card_of_injOn (fun p : (D × Bool) × H => cond b p.2 (port p.1))
    (fun _ _ => mem_univ _) fun p hp q hq h => ?_).trans card_univ.le
  have := (mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm
  cases b
  exacts [Prod.ext (port.injective h) this, Prod.ext (port.injective this) h]

lemma w520078 {X' : Type} [Fintype X'] {d h lam C S T : ℕ} {w a M s : X' → ℕ}
    (h1 : ∀ o, w o + d * (h * (d * a o ^ 2)) ≤ 2 * lam * h * s o + C) (h2 : ∑ o, s o = 2 * S)
    (h3 : ∑ o, M o ^ 2 ≤ 2 * ∑ o, a o ^ 2 + T) :
    ∑ o, (w o + d * (h * (d * M o ^ 2))) ≤ 8 * lam * h * S + 2 * C * card X' + d * h * d * T := by
  have hs := Finset.sum_le_sum fun o (_ : o ∈ univ) => h1 o
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, smul_eq_mul, h2] at hs ⊢
  nlinarith [Nat.mul_le_mul_left (d * h * d) h3, Nat.zero_le (∑ o, w o)]

lemma w959023 (cF w879939 m K : ℕ) :
    cF * ((w879939 + 11) * (m * (K + 1)) + 1) + (w879939 * (m * (K + 1)) + 11 * (m * (K + 1))) ≤
    (cF + 1) * ((w879939 + 11) * m + 1) * (K + 1) := by
  nlinarith [Nat.zero_le (cF * K)]

lemma w171503 (a b c e f g B Y : ℕ) :
    a * (11 * B) + (b * (c * (B + Y)) + (e * (f * (B + Y)) + 6 * (g * (B + Y)))) ≤
    (a * 11 + b * c + e * f + 6 * g) * (B + Y) := by
  nlinarith [Nat.zero_le (a * Y)]

end w261637
open w261637

set_option maxHeartbeats 1600000 in
theorem w743637 {H G₁ G : Type} [Fintype H] [Fintype G₁] [Fintype G] (D : Type) [Fintype D]
    [AddCommGroup H] [Nonempty G₁] [Nonempty G] {f₁ : G₁ → Equiv.Perm H} (fl : G → Equiv.Perm H)
    {β ld lam : ℕ} (port : D × Bool ↪ H)
    (hR : w056596 f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ c', ∀ (𝒜 : w892357) (X X' : Type) [Fintype X] [Fintype X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) v nR N K (B : ℕ) (Ψ : ℝ),
    Lift π π' ε v → 𝒜.v364617 → 𝒜.k < 𝒜.km → w619460 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld →
    w645653 𝒜 c nR N (w855738 π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb → c' * (B + card X) * 𝒜.Γ.v115716 c' ≤ 𝒜.nb →
    ∃ (pm : w580425 G₁ G → H → Equiv.Perm X') (w221757 : w580425 G₁ G → Equiv.Perm H) (w306442 : ℝ),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      w645653 (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X + 𝒜.σ₁))
        (w855738 fun k => w313531 ε (pm k) (w221757 k)) (c' * (K + 1)) w306442 ∧
      card G₁ * card G * w306442 ≤ (16 * lam + 2) * card H * Ψ + c' * card X + c' * (𝒜.z * 𝒜.σ₁) := by
  obtain ⟨C, hC⟩ := w758493 hR (w967916 port)
  choose w785338 be hr hbe hsq w618899 using hC
  obtain ⟨w879939, w613851, hE⟩ := w223120 fl β ld (c + (card H * (c + 2) + c) +
    (card D * (2 * card H + 2) + 2 * card H + 6) +
    (card ((D × Bool) × H) * (c + 2) + c) + (2 * card H + 2 * β + card (H × G₁) + 9))
  obtain ⟨cF, hF⟩ := finish port (Sum.elim f₁ fl) w879939
  obtain ⟨m, hm⟩ : ∃ m, m = C * (card ((D × Bool) × H) + 1) + card H := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (cF + 1) * ((w879939 + 11) * m + 1) + ((2 * card H + 2) * 11 +
    card H * (2 * β * card H + 1) * (2 * C) + w879939 * (2 * C + 1) +
    6 * (1 + card (H × (G₁ ⊕ G)) * (w879939 * (2 * C)))) +
    w879939 + cF + 3 +
    (4 * C + card G₁ * card G * cF) + 2 * card G * card H * card G * w879939 := ⟨_, rfl⟩
  refine ⟨t, fun 𝒜 X X' _ _ π π' ε v nR N K B Ψ hL w112801 hk w921091 w790653 hz w156728 hnR hnb => ?_⟩
  obtain ⟨R, Λ, _, _, cl, n, w501155, V, h1, hV, h2, h3, h4, h5⟩ := w790653
  have hX' : card X' ≤ card X := by
    rw [← Fintype.card_congr ε, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hT : (cF + 1) * ((w879939 + 11) * m + 1) * (K + 1) ≤ t * (K + 1) :=
    Nat.mul_le_mul_right _ (by omega)
  have hK1 := ((Nat.le_add_left _ _).trans (w959023 cF w879939 m K)).trans_lt (hT.trans_lt hz)
  let al := fun o ω (p : (D × Bool) × H) => n p.1.1 (w009114 π' ε v o p) ω
  have hε : ∀ g : X → ℕ, ∑ o, ∑ f, g (ε (o, f)) = ∑ x, g x :=
    fun g => (Fintype.sum_prod_type' _).symm.trans (ε.sum_comp g)
  have w415801 := fun k o => w300739.v361912 fun f => h3 k (ε (o, f))
  have hsum : ∀ {Y : Type} [Fintype Y] {g : Y → ℕ}, (∀ i, g i ≤ K) → ∑ i, g i ≤ card Y * K :=
    fun h => by simpa using sum_le_card_nsmul univ _ K fun i _ => h i
  have hHK : card H * K ≤ m * (K + 1) := Nat.mul_le_mul (by omega) (Nat.le_succ K)
  have hCK : ∀ o κ, C * (∑ p, al o κ p + 1) ≤ m * (K + 1) := fun o κ =>
    (Nat.mul_le_mul_left C (Nat.succ_le_succ (hsum (g := al o κ) fun p => h4 _ _ _))).trans
      (by rw [hm]; nlinarith)
  have hB : ∀ κ, w767388 𝒜.σ₁ w501155 κ → ∑ k, ∑ x, n k x κ ≤ B := fun κ hκ => v596482 (h5 κ hκ) w156728
  have hO : ∀ κ, w767388 𝒜.σ₁ w501155 κ → ∑ o, C * (∑ p, al o κ p + 1) ≤ 2 * C * (B + card X) :=
    fun κ hκ => by
    have : ∑ o, ∑ p, al o κ p = _ := w907215 π' ε v fun k x => n k x κ
    simp only [← mul_sum, sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
    nlinarith [Nat.mul_le_mul_left C (hB κ hκ), Nat.mul_le_mul_left C hX']
  obtain ⟨Λ₁, _, ce, ci, hP⟩ := w448528 port hL w415801
    (fun k o ω => by linarith [hsum fun f => h4 k (ε (o, f)) ω, Nat.zero_le (w879939 * (m * (K + 1)))])
    hB h2
  have ho₂ := fun o => w300739.v361912 fun (p : (D × Bool) × H) => h3 p.1.1 (w009114 π' ε v o p)
  obtain ⟨Λ₂, _, μ, w364621, w144888, w144644⟩ := w489104 w618899 ε (al := al) ho₂
    (fun o ω p => (h4 _ _ _).trans (((Nat.le_mul_of_pos_left _ Fintype.card_pos).trans hHK).trans
      (by omega))) (fun o ω => (hCK o ω).trans (by omega)) hO hP
  obtain ⟨R', w907948, _, _, w980239, V', ι, μ', M, cm, hR', hV', w779249, w008207, w625586, w752613, hSt⟩ :=
    hE 𝒜 X X' R Λ₂ ε w501155 V _ (fun o κ => w785338 (al o κ)) w144888 _ ((2 * C + 1) * (B + card X)) w112801 hk
      w921091 hV
      (fun o => ((ho₂ o).map w785338).mono (by omega))
      (fun o κ => (Nat.mul_le_mul_left w879939 ((hr _).trans (hCK o κ))).trans (by omega)) (h1.trans hnR)
      ((Nat.mul_le_mul ((Nat.le_add_left _ B).trans (Nat.le_mul_of_pos_left _ (by omega)))
        (w881320 (by omega))).trans hnb)
      (fun κ hκ => by
        have := sum_le_sum fun o (_ : o ∈ univ) => hr (al o κ)
        simp only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, mul_one]
        nlinarith [hO κ hκ, hX'])
      w144644
  let w479937 := fun o (ω : R' → F) (p : H × (G₁ ⊕ G)) =>
    p.2.elim (fun i => be (al o fun r => ω (ι r)) (p.1, i)) fun _ => M o ω
  have hb : ∀ o ω p, w479937 o ω p ≤ w879939 * (C * (∑ q, al o (fun r => ω (ι r)) q + 1)) := by
    rintro o ω ⟨u, i | i⟩
    exacts [(hbe _ _).trans (Nat.le_mul_of_pos_left _ (by omega)),
      (w625586 o ω).trans (Nat.mul_le_mul_left _ (hr _))]
  obtain ⟨w112439, w282236⟩ : ∃ x : ℝ, x = (8 * lam + 1) * card H * Ψ + 2 * C * card X +
    card G * card H * card G * (w879939 * (𝒜.z * 𝒜.σ₁)) := ⟨_, rfl⟩
  obtain ⟨pm, w221757, w527694, w784496⟩ := hF (𝒜.next 1) X X' R' w907948 π' ε w980239 V'
    (fun k o ω => ∑ f, n k (ε (o, f)) fun i => ω (ι i)) (fun k b j => μ' (μ (ce k b j))) w479937
    (fun v s => s.1.2.elim (fun i => μ' (w364621 v ((s.1.1, i), s.2))) fun i => cm v ((s.1.1, i), s.2))
    ((w879939 + 11) * (m * (K + 1))) _ ((1 + card (H × (G₁ ⊕ G)) * (w879939 * (2 * C))) * (B + card X)) w112439 hV'
    (fun k o => (((w415801 k o).map fun g => ∑ f, g f).comp ι).mono (by omega))
    (by
      rintro o ⟨u, i | i⟩
      exacts [(((ho₂ o).map fun g => be g (u, i)).comp ι).mono (by omega), w008207 o])
    (hSt.congr fun ω a => w279204 (by
      simp [w479937, w265480, w372381, forall_and, and_assoc]))
    (fun k o ω =>
      (hsum fun f => h4 k (ε (o, f)) _).trans (hHK.trans (Nat.le_mul_of_pos_left _ (by omega))))
    (fun o ω p =>
      (hb o ω p).trans ((Nat.mul_le_mul_left _ (hCK _ _)).trans
        (Nat.mul_le_mul_right _ (by omega))))
    (((Nat.le_add_right _ _).trans ((w959023 cF w879939 m K).trans hT)).trans_lt hz)
    (fun ω hω => by
      have hκ := w779249 ω hω
      have h := sum_le_sum fun o (_ : o ∈ univ) => sum_le_card_nsmul univ _ _ fun p _ => hb o ω p
      simp only [smul_eq_mul, card_univ] at h
      rw [← mul_sum, ← mul_sum] at h
      nlinarith [hB _ hκ, Nat.mul_le_mul_left (card (H × (G₁ ⊕ G)) * w879939) (hO _ hκ),
        sum_congr rfl fun k (_ : k ∈ univ) => hε fun x => n k x fun i => ω (ι i)])
    (fun ω hω => by
      have hκ := w779249 ω hω
      set κ : R → F := fun i => ω (ι i)
      have hA : ∑ k, ∑ o, (∑ f, n k (ε (o, f)) κ) ^ 2 ≤ card H * ∑ k, ∑ x, n k x κ ^ 2 := by
        rw [mul_sum]; gcongr with k
        rw [← hε fun x => n k x κ ^ 2, mul_sum]; gcongr with o
        exact sq_sum_le_card_mul_sum_sq.trans_eq (by simp)
      simp only [w479937, sum_const, card_univ, smul_eq_mul, Sum.elim_inl, Sum.elim_inr]
      refine (Nat.cast_le.2 (add_le_add hA (w520078 (fun o => hsq _)
        (w907215 π' ε v fun k x => n k x κ ^ 2) (w752613 ω hω)))).trans ?_
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (h5 _ hκ)
          (by positivity : (0 : ℝ) ≤ (8 * lam + 1) * card H),
        mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ).2 hX') (by positivity : (0 : ℝ) ≤ 2 * C)])
  have w736210 : (card G₁ * card G : ℝ) ≠ 0 := by positivity
  refine ⟨pm, w221757, _, w527694, w784496.mono (by omega) ?_ ?_ ?_ le_rfl, ?_⟩
  · nlinarith [Nat.mul_le_mul_right (card X * 𝒜.z) (by omega : 3 ≤ t)]
  · nlinarith [(w171503 (2 * card H + 2) (card H * (2 * β * card H + 1)) (2 * C) w879939 (2 * C + 1)
      (1 + card (H × (G₁ ⊕ G)) * (w879939 * (2 * C))) B (card X)).trans
      (Nat.mul_le_mul (by omega : _ ≤ t) (Nat.le_add_right _ 𝒜.σ₁))]
  · exact (Nat.le_add_right _ _).trans ((w959023 cF w879939 m K).trans hT)
  · have w885339 : (4 * C + card G₁ * card G * cF : ℝ) ≤ t := by exact_mod_cast (by omega)
    have w119071 : (2 * card G * card H * card G * w879939 : ℝ) ≤ t := by exact_mod_cast (by omega)
    nlinarith [mul_div_cancel₀ w112439 w736210, mul_le_mul_of_nonneg_right w885339 (Nat.cast_nonneg (card X)),
      mul_le_mul_of_nonneg_right w119071 (by positivity : (0 : ℝ) ≤ 𝒜.z * 𝒜.σ₁)]
end
end w357961.v810778.v900361
