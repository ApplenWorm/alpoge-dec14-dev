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

def w459037 (R : w034878 κ E Ω) (x' : w142571 w656522) (I : Finset w656522) (j : ℕ) : w034878 κ E (Ω × w731238 I j) := fun q =>
  (R q).prod (w637552 (fun _ => x') I E j q)

theorem w108622 {R : w034878 κ E Ω} {x' : w142571 w656522} {q} {a b : Ω × w731238 I j} :
    w459037 R x' I j q a b ↔ R q a.1 b.1 ∧ w637552 (fun _ => x') I E j q a.2 b.2 := Iff.rfl

theorem w742183 (hj : #I ≤ j) : w156585 I j * v489123 j ^ 2 ≤ 2 * Real.log (Fintype.card (v176951 I)) := by
  have := w731238.v221347 hj
  have h1 : Fintype.card (w731238 I j) ≤ Fintype.card (v176951 I) ^ 2 ^ j :=
    (Fintype.card_le_of_injective (fun ω : w731238 I j => ω.1) Subtype.val_injective).trans_eq
      (by rw [Fintype.card_fun, Fintype.card_fin])
  have h2 : w156585 I j ≤ 2 ^ j * Real.log (Fintype.card (v176951 I)) := by
    refine (Real.log_le_log (by exact_mod_cast Fintype.card_pos) (Nat.cast_le.2 h1)).trans_eq ?_
    rw [Nat.cast_pow, Real.log_pow, Nat.cast_pow, Nat.cast_ofNat]
  rw [v489123, Real.sq_sqrt (by positivity)]
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
  field_simp

variable {n : ℕ} {e : Fin (n + 1) → ℝ} {x' : w142571 w656522}

theorem w181814 (he : w057328 E n e) (hx : x'.v887503) (hE : w947874 x' E) (hj : #I ≤ j) :
    ∃ (N : Fin (n + 1) → ℕ) (fr : w731238 I j ≃ ∀ k, Fin (N k)),
      (∀ (q : Option (κ × E)) ω ω', w637552 (fun _ => x') I E j q ω ω' ↔
        ∀ k, w915689 q ∈ w841928 E (e k) → fr ω k = fr ω' k) ∧
      ∑ k, e k * v489123 j / 2 * Real.log (N k) = w514920 x' I j := by
  have hmono : Monotone x' := hx.1.elim fun _ h => h.mono
  set Y : Fin (n + 2) → v973332 w656522 := Fin.snoc (α := fun _ => v973332 w656522) (fun k => x' (e k)) ⊤ with hY
  have hc (k : Fin (n + 1)) : Y k.castSucc = x' (e k) := Fin.snoc_castSucc ..
  have hl : Y (Fin.last _) = ⊤ := Fin.snoc_last ..
  have w684205 : Monotone Y := fun a b hab => by
    cases b using Fin.lastCases with
    | last => exact hl ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt (Fin.castSucc_lt_last b)).ne
      rw [hc, hc]
      exact hmono (he.mono.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  have h0 : Y 0 ≤ w253013 I := by
    rw [← Fin.castSucc_zero, hc, he.zero, hx.2 0 le_rfl]
    exact bot_le
  obtain ⟨N, fr, hN, hfr⟩ := w911203 hj Y w684205 h0 hl
  refine ⟨N, fr, ?_, ?_⟩
  · rintro (_ | ⟨i, a, ha⟩) ω ω'
    · exact ⟨fun h k _ => by rw [show ω = ω' from h],
        fun h => fr.injective (funext fun k => h k (w072629 _))⟩
    · obtain ⟨α, rfl⟩ := he.v688826 ha
      have h1 := hfr α.succ.castSucc ω ω'
      rw [hc] at h1
      refine h1.trans (forall_congr' fun k => imp_congr_left ?_)
      exact (Fin.castSucc_le_castSucc_iff.trans he.mono.le_iff_le.symm).trans (w618652 (a := ⟨_, ha⟩)).symm
  · have h1 := he.abel (fun m => w856124 (Y m) I j) (by rw [hl, w874901])
    rw [w117853 hx.1 e he.mono he.zero (he.image ▸ hE)]
    simp only [← hN] at h1
    simp only [hc] at h1
    rw [← h1, mul_sum]
    exact sum_congr rfl fun k _ => by ring

theorem v479324.w898391 (C : v479324 ρ κ E) [Fintype ρ] [Fintype κ] [Fintype Ω] [Nonempty Ω] (R : w034878 κ E Ω)
    (hC : w683969 C.φ j L) (he : w057328 E n e) (hL : 0 < L) (hx : x'.v887503) (hE : w947874 x' E) (hj : #I ≤ j) :
    ∃ γ : ℝ, (∀ β, C.v494687 (w459037 R x' I j) β = C.v494687 R fun i => β i + γ) ∧ L * w156585 I j + w514920 x' I j ≤ γ ∧
      γ ≤ L * w156585 I j + w514920 x' I j + e (Fin.last n) ^ 2 * Real.log (Fintype.card (v176951 I)) / L := by
  have := w731238.v221347 hj
  obtain ⟨N, fr, hfr, hA⟩ := w181814 (κ := κ) he hx hE hj
  have hN (k : Fin (n + 1)) : 0 < N k := (fr (Classical.arbitrary _) k).pos
  have w463900 (k : Fin (n + 1)) : 0 ≤ Real.log (N k) := Real.log_natCast_nonneg _
  have hΛ : w156585 I j = ∑ k, Real.log (N k) := by
    rw [w156585, Fintype.card_congr fr, Fintype.card_pi, Nat.cast_prod,
      Real.log_prod fun k _ => by simpa using (hN k).ne']
    simp only [Fintype.card_fin]
  refine ⟨∑ k, C.φ.g (w841928 E (e k)) * Real.log (N k), fun β => ?_, ?_, ?_⟩
  · let e' := (Equiv.refl Ω).prodCongr fr.symm
    have := fr.symm.nonempty_congr.2 this
    rw [← C.w737682 (R' := fun q => (w459037 R x' I j q).comap e') e' (fun _ _ _ => Iff.rfl)]
    refine C.w522746 R N hN _ (fun _ => w072629 _) (fun q a b => w108622.trans ?_) β
    simp [e', hfr]
  · rw [hΛ, ← hA, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun k _ => by
      linarith [mul_le_mul_of_nonneg_right (hC.w465365 he hL k).1 (w463900 k)]
  · have h1 : ∑ k, C.φ.g (w841928 E (e k)) * Real.log (N k) ≤
        L * w156585 I j + w514920 x' I j + (e (Fin.last n) * v489123 j) ^ 2 / (4 * L) * w156585 I j := by
      rw [hΛ, ← hA, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ => by
        linarith [mul_le_mul_of_nonneg_right (hC.w465365 he hL k).2 (w463900 k)]
    have h2 := mul_le_mul_of_nonneg_left (w742183 hj)
      (by positivity : 0 ≤ e (Fin.last n) ^ 2 / (4 * L))
    have h3 : 0 ≤ e (Fin.last n) ^ 2 * Real.log (Fintype.card (v176951 I)) / L :=
      div_nonneg (mul_nonneg (sq_nonneg _) (Real.log_natCast_nonneg _)) hL.le
    have h4 : e (Fin.last n) ^ 2 / (4 * L) * (2 * Real.log (Fintype.card (v176951 I))) =
        e (Fin.last n) ^ 2 * Real.log (Fintype.card (v176951 I)) / L / 2 := by
      field_simp
      ring
    have h5 : (e (Fin.last n) * v489123 j) ^ 2 / (4 * L) * w156585 I j =
        e (Fin.last n) ^ 2 / (4 * L) * (w156585 I j * v489123 j ^ 2) := by ring
    linarith

end w357961.v174784.w114273
