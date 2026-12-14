import P.M44318

noncomputable section
namespace w439130.w208215.v479324
variable {K : Type} {F : Type} [NormedField K] [IsAlgClosed K] [Field F] [Algebra K F] {t : F} [w972389 K t]
  (C : v479324 K t) {k : ℕ} {f f' f'' g : w321541 K t}
include C
theorem w089312 (hf : w354531 k f) (h : ∀ (R : v035323 K t) v, R.ρ v f ≠ 0) (hg : w354531 k g) : ∃ c, w915899 c ∧ o153732 c ≤ o153732 g ∧
    ∀ π s d, w915899 π → π ≠ 0 → g - c * f = π * s → w915899 d → o153732 (s - d * f) < 1 → o153732 s < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  obtain ⟨c, hc, ho⟩ := opt C.h2 C.spec R (fun _ : Fin 1 => f) (fun _ => hf) R.root (fun a _ e i => by
    rw [Fin.sum_univ_one] at e
    rw [Subsingleton.elim i 0]; exact (mul_eq_zero.1 e).resolve_right (h R _)) hg
  exact ⟨c 0, (hc 0).1, (hc 0).2, fun π s d a1 a2 a3 w560602 w531508 => ho π s (fun _ => d) a1 a2
    (by rwa [Fin.sum_univ_one]) (fun _ => w560602) (by rwa [Fin.sum_univ_one])⟩
theorem w728362 (hf : w354531 k f) (hf' : w354531 k f') (h : ∀ (R : v035323 K t) v, ∀ a ∈ (R.G v).C, ∀ b ∈ (R.G v).C,
    a * R.ρ v f + b * R.ρ v f' = 0 → a = 0 ∧ b = 0) (hg : w354531 k g) : ∃ c c', w915899 c ∧ w915899 c' ∧ o153732 c ≤ o153732 g ∧ o153732 c' ≤ o153732 g ∧
    ∀ π s d d', w915899 π → π ≠ 0 → g - (c * f + c' * f') = π * s → w915899 d → w915899 d' → o153732 (s - (d * f + d' * f')) < 1 →
      o153732 s < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  obtain ⟨c, hc, ho⟩ := opt C.h2 C.spec R ![f, f'] (Fin.forall_fin_two.2 ⟨hf, hf'⟩) R.root (fun a m e => by
    rw [Fin.sum_univ_two] at e
    exact Fin.forall_fin_two.2 (h R _ _ (m 0) _ (m 1) e)) hg
  exact ⟨c 0, c 1, (hc 0).1, (hc 1).1, (hc 0).2, (hc 1).2, fun π s d d' a1 a2 a3 w560602 w531508 w142267 => ho π s ![d, d'] a1 a2
    (by rw [Fin.sum_univ_two]; exact a3) (Fin.forall_fin_two.2 ⟨w560602, w531508⟩) (by rw [Fin.sum_univ_two]; exact w142267)⟩
theorem w811379 (hf : w354531 k f) (hf' : w354531 k f') (hf'' : w354531 k f'') (h : ∀ (R : v035323 K t) v, ∀ a ∈ (R.G v).C,
    ∀ b ∈ (R.G v).C, ∀ c ∈ (R.G v).C, a * R.ρ v f + b * R.ρ v f' + c * R.ρ v f'' = 0 → a = 0 ∧ b = 0 ∧ c = 0)
    (hg : w354531 k g) : ∃ c c' c'', w915899 c ∧ w915899 c' ∧ w915899 c'' ∧ o153732 c ≤ o153732 g ∧ o153732 c' ≤ o153732 g ∧ o153732 c'' ≤ o153732 g ∧
    ∀ π s d d' d'', w915899 π → π ≠ 0 → g - (c * f + c' * f' + c'' * f'') = π * s → w915899 d → w915899 d' → w915899 d'' →
      o153732 (s - (d * f + d' * f' + d'' * f'')) < 1 → o153732 s < 1 := by
  obtain ⟨R, -⟩ := C.red [] trivial
  have three : ∀ {P : Fin 3 → Prop}, P 0 ∧ P 1 ∧ P 2 → ∀ i, P i := fun ⟨a, b, c⟩ i => by
    fin_cases i
    exacts [a, b, c]
  obtain ⟨c, hc, ho⟩ := opt C.h2 C.spec R ![f, f', f''] (three ⟨hf, hf', hf''⟩) R.root (fun a m e => by
    rw [Fin.sum_univ_three] at e
    exact three (h R _ _ (m 0) _ (m 1) _ (m 2) e)) hg
  exact ⟨c 0, c 1, c 2, (hc 0).1, (hc 1).1, (hc 2).1, (hc 0).2, (hc 1).2, (hc 2).2,
    fun π s d d' d'' a1 a2 a3 w560602 w531508 w142267 a7 => ho π s ![d, d', d''] a1 a2 (by rw [Fin.sum_univ_three]; exact a3)
      (three ⟨w560602, w531508, w142267⟩) (by rw [Fin.sum_univ_three]; exact a7)⟩
end w439130.w208215.v479324
