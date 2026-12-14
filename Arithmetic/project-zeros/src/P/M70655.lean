module

public import P.M93599

@[expose] public section

open Finset
set_option warn.classDefReducibility false
noncomputable section
namespace w357961.v174784.w114273
variable {ρ κ Ω : Type} {E : Finset ℝ} {I : Finset w656522} {j : ℕ} {L : ℝ}

def w637552 (x : κ → w142571 w656522) (I : Finset w656522) (E : Finset ℝ) (j : ℕ) : w034878 κ E (w731238 I j)
  | none => ⊥
  | some q => Setoid.ker (w731238.w501155 (x q.1 q.2))

def w459037 (R : w034878 κ E Ω) (x' : w142571 w656522) (I : Finset w656522) (j : ℕ) :
    w034878 κ E (Ω × w731238 I j) := fun q =>
  (R q).prod (w637552 (fun _ => x') I E j q)

theorem w742183 (hj : #I ≤ j) :
    w156585 I j * v489123 j ^ 2 ≤ 2 * Real.log (Fintype.card (v176951 I)) := by
  have := w731238.v221347 hj
  have hc : Fintype.card (w731238 I j) ≤ Fintype.card (v176951 I) ^ 2 ^ j :=
    (Fintype.card_le_of_injective (fun ω : w731238 I j => ω.1) fun _ _ h => Subtype.ext h).trans_eq
      (by simp)
  have hL : w156585 I j ≤ ((2 ^ j : ℕ) : ℝ) * Real.log (Fintype.card (v176951 I)) := by
    rw [w156585, ← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Fintype.card_pos) (by exact_mod_cast hc)
  rw [v489123, Real.sq_sqrt (by positivity)]
  push_cast at hL
  calc w156585 I j * (2 / 2 ^ j) ≤ 2 ^ j * Real.log (Fintype.card (v176951 I)) * (2 / 2 ^ j) := by gcongr
    _ = _ := by field_simp

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : w142571 w656522}

theorem w181814 (he : w057328 E n e) (hx : x'.v887503) (hE : w947874 x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : w731238 I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', w637552 (fun _ => x') I E j q ω ω' ↔
        ∀ k, w915689 q ∈ w841928 E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * v489123 j / 2 * Real.log (N k) = w514920 x' I j := by
  obtain ⟨⟨I', hI⟩, h0⟩ := hx
  set Y : Fin (n + 2) → v973332 w656522 := Fin.snoc (fun k => x' (e k)) ⊤
  have w556062 : Monotone Y := by
    intro a b hab
    induction b using Fin.lastCases with
    | last => simp [Y]
    | cast b =>
      induction a using Fin.lastCases with
      | last => exact absurd hab (not_le.2 (Fin.castSucc_lt_last b))
      | cast a =>
        simpa [Y] using hI.mono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, fr, hN, hfr⟩ := w911203 hj Y w556062
    (by rw [show (0 : Fin (n + 2)) = Fin.castSucc 0 from rfl]; simp [Y, he.zero, h0 0 le_rfl])
    (by simp [Y])
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a⟩) ω ω'
    · change (⊥ : Setoid (w731238 I j)) ω ω' ↔ _
      simp only [Setoid.bot_def]
      rw [← fr.injective.eq_iff, funext_iff]
      simp [w915689, w072629]
    · obtain ⟨α, -, hα⟩ := mem_image.1 (show (a : ℝ) ∈ univ.image fun α : Fin n => e α.succ by
        rw [he.image]; exact a.2)
      have h := hfr α.succ.castSucc ω ω'
      simp only [Y, Fin.snoc_castSucc] at h
      change w731238.w501155 (x' a) ω = w731238.w501155 (x' a) ω' ↔ _
      rw [← hα, h]
      simp only [w915689, w618652, ← hα, Fin.castSucc_le_castSucc_iff, he.mono.le_iff_le]
  · have h := he.abel (fun m => w856124 (Y m) I j) (by simp [Y, w874901])
    rw [w117853 ⟨I', hI⟩ e he.mono he.zero (by rw [he.image]; exact hE)]
    simp only [hN, Y, Fin.snoc_castSucc] at h ⊢
    rw [← h, mul_sum]; exact sum_congr rfl fun k _ => by ring

theorem v479324.w898391 (C : v479324 ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω]
    (R : w034878 κ E Ω) (hC : w683969 C.φ j L) (he : w057328 E n e) (hL : 0 < L) (hx : x'.v887503)
    (hE : w947874 x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.v494687 (w459037 R x' I j) β = C.v494687 R fun i => β i + γ) ∧
      L * w156585 I j + w514920 x' I j ≤ γ ∧
      γ ≤ L * w156585 I j + w514920 x' I j +
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (v176951 I)) / L := by
  obtain ⟨N, fr, hfr, hsum⟩ := w181814 (κ := κ) he hx hE hj
  have := w731238.v221347 hj
  have : Nonempty (∀ k, Fin (N k)) := ⟨fr (Classical.arbitrary _)⟩
  have hN (k) : 0 < N k := Fin.pos_iff_nonempty.2 ⟨fr (Classical.arbitrary _) k⟩
  have w463900 (k) : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have w043832 : w156585 I j = ∑ k, Real.log (N k) := by
    rw [w156585, Fintype.card_congr fr, Fintype.card_pi]
    push_cast [Fintype.card_fin]
    exact Real.log_prod fun k _ => Nat.cast_ne_zero.2 (hN k).ne'
  have hL' := hL.le
  refine ⟨∑ k, C.φ.g (w841928 E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · rw [← C.w737682 ((Equiv.refl Ω).prodCongr fr.symm)
      (R' := fun q => (w459037 R x' I j q).comap ((Equiv.refl Ω).prodCongr fr.symm))
      (fun _ _ _ => Iff.rfl)]
    refine C.w522746 R N hN _ (fun _ => w072629 _) (fun p ⟨ω, u⟩ ⟨ω', u'⟩ => ?_) β
    change R p ω ω' ∧ w637552 (fun _ => x') I E j p (fr.symm u) (fr.symm u') ↔ _
    simp [hfr]
  · rw [w043832, ← hsum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      have := mul_le_mul_of_nonneg_right (hC.w465365 he hL k).1 (w463900 k); linarith
  · have h1 : ∑ k, C.φ.g (w841928 E (e k)) * Real.log (N k) ≤
        L * w156585 I j + w514920 x' I j + (e (Fin.last n) * v489123 j) ^ 2 / (4 * L) * w156585 I j := by
      rw [w043832, ← hsum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        have := mul_le_mul_of_nonneg_right (hC.w465365 he hL k).2 (w463900 k); linarith
    refine h1.trans ?_
    gcongr _ + ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hL]
    nlinarith [mul_le_mul_of_nonneg_left (w742183 hj)
        (mul_nonneg (sq_nonneg (e (Fin.last n))) hL'),
      mul_nonneg (mul_nonneg (sq_nonneg (e (Fin.last n))) hL')
        (Real.log_natCast_nonneg (Fintype.card (v176951 I)))]

end w357961.v174784.w114273
