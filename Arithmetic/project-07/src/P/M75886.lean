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
  cases b
  · exact card_le_card_of_injOn (t := univ) (fun p => port p.1) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective h) (by simp [w000517] at hp hq; grind)
  · exact card_le_card_of_injOn (t := univ) (fun p => p.2) (by simp) fun p hp q hq h =>
      Prod.ext (port.injective (by simp [w000517] at hp hq; grind)) h

lemma w520078 {X' : Type} [Fintype X'] {d h lam C S T : ℕ} {w a M s : X' → ℕ}
    (h1 : ∀ o, w o + d * (h * (d * a o ^ 2)) ≤ 2 * lam * h * s o + C) (h2 : ∑ o, s o = 2 * S)
    (h3 : ∑ o, M o ^ 2 ≤ 2 * ∑ o, a o ^ 2 + T) :
    ∑ o, (w o + d * (h * (d * M o ^ 2))) ≤ 8 * lam * h * S + 2 * C * card X' + d * h * d * T := by
  have k := sum_le_sum fun o (_ : o ∈ univ) => h1 o
  simp only [sum_add_distrib, ← mul_sum, h2, sum_const, card_univ, smul_eq_mul] at k ⊢
  nlinarith [Nat.mul_le_mul_left (d * h * d) h3, Nat.zero_le (∑ o, w o)]

lemma w959023 (cF w879939 m K : ℕ) : cF * ((w879939 + 11) * (m * (K + 1)) + 1) + (w879939 * (m * (K + 1)) + 11 * (m * (K + 1))) ≤
    (cF + 1) * ((w879939 + 11) * m + 1) * (K + 1) := by nlinarith [Nat.zero_le (cF * K)]

lemma w171503 (a b c e f g B Y : ℕ) : a * (11 * B) + (b * (c * (B + Y)) + (e * (f * (B + Y)) + 6 * (g * (B + Y)))) ≤
    (a * 11 + b * c + e * f + 6 * g) * (B + Y) := by nlinarith [Nat.zero_le (a * Y)]

end w261637
open w261637

theorem w743637 {H G₁ G : Type} [Fintype H] [Fintype G₁] [Fintype G] (D : Type) [Fintype D] [AddCommGroup H]
    [Nonempty G₁] [Nonempty G] {f₁ : G₁ → Equiv.Perm H} (fl : G → Equiv.Perm H) {β ld lam : ℕ} (port : D × Bool ↪ H)
    (hR : w056596 f₁ (card G) β (ld + 1) lam) (c : ℕ) :
    ∃ c', ∀ (𝒜 : w892357) (X X' : Type) [Fintype X] [Fintype X']
    (π : D → Equiv.Perm X) (π' : D → Equiv.Perm X') (ε : X' × H ≃ X) v nR N K (B : ℕ) (Ψ : ℝ), Lift π π' ε v →
    𝒜.v364617 → 𝒜.k < 𝒜.km → w619460 𝒜.𝓕 𝒜.p (𝒜.P.i₀ + 𝒜.k) fl β ld → w645653 𝒜 c nR N (w855738 π) K Ψ → c' * (K + 1) < 𝒜.z →
    card X * card D * Ψ ≤ B ^ 2 → nR ≤ 𝒜.nb → c' * (B + card X) * 𝒜.Γ.v115716 c' ≤ 𝒜.nb →
    ∃ (pm : w580425 G₁ G → H → Equiv.Perm X') (w221757 : w580425 G₁ G → Equiv.Perm H) (w306442 : ℝ),
      (∀ k u, pm k u = 1 ∨ ∃ i, pm k u = π' i) ∧
      w645653 (𝒜.next 1) c' (nR + c' * card X * 𝒜.z) (N + c' * (B + card X + 𝒜.σ₁))
        (w855738 fun k => w313531 ε (pm k) (w221757 k)) (c' * (K + 1)) w306442 ∧
      card G₁ * card G * w306442 ≤ (16 * lam + 2) * card H * Ψ + c' * card X + c' * (𝒜.z * 𝒜.σ₁) := by
  obtain ⟨C, hp⟩ := w758493 hR (w967916 port)
  choose w785338 be hr hb hE hP using hp
  obtain ⟨c₁, hc₁⟩ : ∃ c₁, c₁ = card H * (c + 2) + c := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂, c₂ = card ((D × Bool) × H) * (c + 2) + c := ⟨_, rfl⟩
  obtain ⟨w879939, w613851, hep⟩ := w223120 fl β ld (c + c₁ + (card D * (2 * card H + 2) + 2 * card H + 6) + c₂ +
    (2 * card H + 2 * β + card (H × G₁) + 9))
  obtain ⟨cF, hfin⟩ := finish port (Sum.elim f₁ fl) w879939
  obtain ⟨m, hm⟩ : ∃ m, m = C * (card ((D × Bool) × H) + 1) + card H := ⟨_, rfl⟩
  obtain ⟨w905124, w517172⟩ : ∃ w905124, w905124 = (2 * card H + 2) * 11 + card H * (2 * β * card H + 1) * (2 * C) + w879939 * (2 * C + 1) +
    6 * (1 + card (H × (G₁ ⊕ G)) * w879939 * (2 * C)) := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = (cF + 1) * ((w879939 + 11) * m + 1) + w905124 + w879939 + cF + 3 + (4 * C + card G₁ * card G * cF) +
    2 * (card G * card H * card G * w879939) := ⟨_, rfl⟩
  refine ⟨t, fun 𝒜 X X' _ _ π π' ε v nR N K B Ψ hL ok hk hH ⟨R, Λ, _, _, cl, n, w501155, V, h1, hV, h2, h3, h4, h5⟩
    hz hB hnR hnb => ?_⟩
  have w038255 : 0 < t := by omega
  obtain ⟨K₁, hK₁⟩ : ∃ K₁, K₁ = m * (K + 1) := ⟨_, rfl⟩
  have hK : cF * ((w879939 + 11) * K₁ + 1) + (w879939 * K₁ + 11 * K₁) ≤ t * (K + 1) :=
    le_trans (hK₁ ▸ w959023 ..) (Nat.mul_le_mul_right _ (by omega : (cF + 1) * ((w879939 + 11) * m + 1) ≤ t))
  have hX : card X' ≤ card X := by
    rw [← Fintype.card_congr ε, Fintype.card_prod]; exact Nat.le_mul_of_pos_right _ Fintype.card_pos
  have hW : ∀ ω, w767388 𝒜.σ₁ w501155 ω → ∑ k, ∑ x, n k x ω ≤ B := fun ω hω => v596482 (h5 ω hω) hB
  have w747348 : ∀ k o ω, ∑ f, n k (ε (o, f)) ω ≤ K₁ := fun k o ω =>
    (sum_le_card_nsmul _ _ K fun _ _ => h4 ..).trans (hK₁ ▸ Nat.mul_le_mul (by simp; omega) (by omega))
  let al : X' → (R → F) → (D × Bool) × H → ℕ := fun o ω p => n p.1.1 (w009114 π' ε v o p) ω
  have w583709 : ∀ o ω, C * (∑ p, al o ω p + 1) ≤ K₁ := fun o ω => by
    have := Nat.succ_le_succ (sum_le_card_nsmul univ (al o ω) K fun p _ => h4 ..)
    refine (Nat.mul_le_mul_left _ (this.trans (w263462 (Nat.lt_add_one _)))).trans ?_
    rw [← mul_assoc, hK₁]
    exact Nat.mul_le_mul_right _ (by rw [card_univ]; omega)
  have w462446 : ∀ ω, w767388 𝒜.σ₁ w501155 ω → ∑ o, C * (∑ p, al o ω p + 1) ≤ 2 * C * (B + card X) := fun ω hω => by
    have := hW ω hω
    rw [← mul_sum, sum_add_distrib, mul_comm 2, mul_assoc, w907215 π' ε v fun k x => n k x ω]
    exact Nat.mul_le_mul_left _ (by simp; omega)
  have w802905 : ∀ k o, w300739 𝒜.Γ c₁ fun ω f => n k (ε (o, f)) ω := fun k o => hc₁ ▸ w300739.v361912 fun f => h3 k _
  have w538570 : ∀ o, w300739 𝒜.Γ c₂ (al o) := fun o => hc₂ ▸ w300739.v361912 fun p : (D × Bool) × H => h3 p.1.1 _
  obtain ⟨Λ₁, _, ce, ci, s1⟩ := w448528 port hL w802905 (fun k o ω => by have := w747348 k o ω; omega) hW h2
  obtain ⟨Λ₂, _, μ₂, w364621, w144888, s2⟩ := w489104 hP ε w538570 (cl := ci)
    (fun o ω p => (h4 ..).trans ((K.le_succ.trans (Nat.le_mul_of_pos_left _ w038255)).trans hz.le))
    (fun o ω => by have := w583709 o ω; omega) w462446 s1
  obtain ⟨R', w907948, _, _, w980239, V', ι, μ₃, M, cm, hR', hV', hG, w580566, hM, hM2, w624511⟩ :=
    hep 𝒜 X X' R Λ₂ ε w501155 V _ (fun o ω => w785338 (al o ω)) w144888 _ ((2 * C + 1) * (B + card X)) ok hk hH hV
      (fun o => ((w538570 o).map w785338).mono (by omega))
      (fun o ω => (Nat.mul_le_mul_left _ ((hr _).trans (w583709 o ω))).trans (by omega)) (h1.trans hnR)
      ((Nat.mul_le_mul ((Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ w038255)) (w881320 (by omega))).trans hnb)
      (fun ω hω => by
        have := (sum_le_sum fun o _ => hr (al o ω)).trans (w462446 ω hω)
        rw [sum_add_distrib, add_mul]
        simp; omega) s2
  obtain ⟨w479937, hbe⟩ : ∃ w479937 : X' → (R' → F) → H × (G₁ ⊕ G) → ℕ,
    w479937 = fun o ω p => p.2.elim (fun i => be (al o fun j => ω (ι j)) (p.1, i)) fun _ => M o ω := ⟨_, rfl⟩
  have w810668 : ∀ o ω p, w479937 o ω p ≤ w879939 * (C * (∑ p, al o (fun j => ω (ι j)) p + 1)) := by
    rintro o ω ⟨u, i | i⟩
    · exact hbe ▸ (hb ..).trans (Nat.le_mul_of_pos_left _ (by omega))
    · exact hbe ▸ (hM ..).trans (Nat.mul_le_mul_left _ (hr _))
  have key := hfin (𝒜.next 1) X X' R' w907948 π' ε w980239 V'
    (fun k o ω => ∑ f, n k (ε (o, f)) fun j => ω (ι j)) (fun k b j => μ₃ (μ₂ (ce k b j))) w479937
    (fun u s => s.1.2.elim (fun i => μ₃ (w364621 u ((s.1.1, i), s.2))) fun i => cm u ((s.1.1, i), s.2))
    ((w879939 + 11) * K₁) _ ((1 + card (H × (G₁ ⊕ G)) * w879939 * (2 * C)) * (B + card X))
    ((8 * lam + 1) * card H * Ψ + (2 * C * card X + card G * card H * card G * (w879939 * (𝒜.z * 𝒜.σ₁)) : ℕ)) hV'
    (fun k o => (((w802905 k o).comp ι).map fun s => ∑ f, s f).mono (by omega)) ?_ (w624511.congr fun ω a => ?_)
    (fun k o ω => (w747348 ..).trans (Nat.le_mul_of_pos_left _ (by omega)))
    (fun o ω p => (w810668 ..).trans (Nat.mul_le_mul (by omega) (w583709 ..))) (by dsimp only; omega)
    (fun ω hω => ?_) fun ω hω => ?_
  · obtain ⟨pm, w221757, w527694, key⟩ := key
    refine ⟨pm, w221757, _, w527694, key.mono (by omega) (hR'.trans (add_le_add h1 ?_)) ?_ (by omega) le_rfl, ?_⟩
    · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    · rw [add_assoc, add_assoc, add_assoc]
      refine Nat.add_le_add_left (le_trans ?_ (Nat.mul_le_mul (by omega : w905124 ≤ t) (Nat.le_add_right ..))) _
      exact w517172 ▸ w171503 ..
    · have hG : (0 : ℝ) < card G₁ * card G := by exact_mod_cast Nat.mul_pos Fintype.card_pos Fintype.card_pos
      have w456038 := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (card X) (by omega : 4 * C + card G₁ * card G * cF ≤ t))
      have w475049 := (Nat.cast_le (α := ℝ)).2
        (Nat.mul_le_mul_right (𝒜.z * 𝒜.σ₁) (by omega : 2 * (card G * card H * card G * w879939) ≤ t))
      rw [mul_add, mul_left_comm, mul_div_cancel₀ _ hG.ne']
      push_cast at w456038 w475049 ⊢
      linarith
  · rintro o ⟨u, i | i⟩
    · exact hbe ▸ (((w538570 o).comp ι).map (be · (u, i))).mono (by omega)
    · exact hbe ▸ w580566 o
  · simp only [hbe, w933934.w265480, Prod.forall, Sum.forall, forall_and, and_assoc, Sum.elim_inl, Sum.elim_inr, w372381]
  · have w456038 := hW _ (hG ω hω)
    simp only [← ε.sum_comp, Fintype.sum_prod_type] at w456038
    have w475049 := Nat.mul_le_mul_left (card (H × (G₁ ⊕ G)) * w879939) (w462446 _ (hG ω hω))
    rw [add_mul, one_mul, mul_assoc _ (2 * C)]
    refine add_le_add (w456038.trans (Nat.le_add_right ..)) (le_trans ?_ w475049)
    rw [mul_sum]
    exact sum_le_sum fun o _ => (sum_le_card_nsmul _ _ _ fun p _ => w810668 o ω p).trans_eq (mul_assoc ..).symm
  · obtain ⟨S, hS⟩ : ∃ S, S = ∑ k, ∑ x, n k x (fun j => ω (ι j)) ^ 2 := ⟨_, rfl⟩
    have w450000 : (S : ℝ) ≤ Ψ := by rw [hS]; exact_mod_cast h5 _ (hG ω hω)
    have w456038 : ∑ k, ∑ o, (∑ f, n k (ε (o, f)) fun j => ω (ι j)) ^ 2 ≤ card H * S := by
      simp only [hS, ← ε.sum_comp, Fintype.sum_prod_type, mul_sum (s := (univ : Finset D)),
        mul_sum (s := (univ : Finset X'))]
      exact sum_le_sum fun k _ => sum_le_sum fun o _ => sq_sum_le_card_mul_sum_sq
    have w475049 := w520078 (fun o => hE (al o fun j => ω (ι j)))
      (hS ▸ w907215 π' ε v fun k x => n k x (fun j => ω (ι j)) ^ 2) (hM2 ω hω)
    have w303567 := (Nat.cast_le (α := ℝ)).2 (add_le_add w456038 (w475049.trans
      (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left (2 * C) hX) _) _)))
    simp only [hbe, Sum.elim_inl, Sum.elim_inr, sum_const, card_univ, smul_eq_mul]
    refine w303567.trans ?_
    push_cast
    linarith [mul_le_mul_of_nonneg_left w450000 (by positivity : (0 : ℝ) ≤ (8 * lam + 1) * card H)]

end
end w357961.v810778.v900361
