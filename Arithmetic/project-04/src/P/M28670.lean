import P.M06414
import P.M35194

namespace w439130.w101341

open MvPolynomial NumberField Height Module V.w618655 v518328 w494928 w402975

variable {G G₁ G' : ℕ → ℕ}

def w900408 (G : ℕ → ℕ) : Prop := ∀ (g M r : ℕ) (B : Fin r → MvPolynomial (Fin (M + 1)) ℤ) (e : Fin r → ℕ)
  (X : w379801 M), v999155 g B e ![] → X.v074912 g → (∃ j, aeval X.x (B j) ≠ 0) → (0 < X.n → w166620 X B) →
  ∀ (F : Type) [Field F] [NumberField F] (y : Fin (M + 1) → F), w440010 X.x y → w536890 (G g) (y ∘ X.T) ∨
    logHeight y ≤ G g * v655071 B e y + G (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

theorem w214810 {M r a a' b b' : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ} {F : Type} [Field F]
    [NumberField F] {y : Fin (M + 1) → F} (ha : a ≤ a') (hb : b ≤ b') :
    a * v655071 B e y + b * (1 + Real.log |(discr F : ℝ)|) ≤ a' * v655071 B e y + b' * (1 + Real.log |(discr F : ℝ)|) :=
  add_le_add (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ha)
    (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _))
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hb) (zero_le_one.trans (w859535 F)))

theorem w684054 {M r g s : ℕ} {B : Fin r → MvPolynomial (Fin (M + 1)) ℤ} {e : Fin r → ℕ} (hd : v999155 g B e ![])
    (h : g ≤ s) : v999155 s B e ![] :=
  ⟨hd.1.trans h, fun j => ⟨(hd.2.1 j).1, w586498 h (hd.2.1 j).2⟩, (·.elim0)⟩

theorem w592110 {m₀ : ℕ → ℕ} (levels : w057328 m₀) (pos : ∀ n, 0 < n → 0 < m₀ n) (le : ∀ n, m₀ n ≤ G n)
    (hL : Lift G G') (level : w680124.w175543 G) : w900408 G' := by
  intro g M r B e X hd hX ne gen F _ _ y hy
  have hM := hd.1
  have hG := hL.1
  have hn := X.v815322
  have two : g + 2 ≤ G^[1] g := hG.w188650 g
  have w352388 : g + 2 ≤ G^[2] g := hG.up two (by norm_num)
  obtain ⟨m, f, m₁, m₂, sec, ind⟩ : ∃ (m : ℕ) (f : Fin (X.n + 1) → X.K), 0 < m ∧ m ≤ G^[2] g ∧
      (∀ i, X.w884518 B m 0 (f i)) ∧ AlgebraicIndependent ℚ fun i : Fin X.n => f i.succ / f 0 := by
    rcases Nat.eq_zero_or_pos X.n with n₀ | n₀
    · have : IsEmpty (Fin X.n) := n₀ ▸ Fin.isEmpty
      exact ⟨1, 1, one_pos, by omega, fun i O _ hO => absurd (X.v584922 n₀ O hO.1) hO.2.1,
        algebraicIndependent_empty_type⟩
    obtain ⟨f, reg, ind⟩ := levels M r X B e n₀ (fun j => (hd.2.1 j).1) ne (gen n₀)
    exact ⟨_, f, pos _ n₀, (le _).trans (hG.v073861 (show X.n ≤ G^[1] g by omega)), reg, ind⟩
  have hb : G (G^[2] g + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le (hG.v073861 (hG.v707039
    (hG.w324033 le_rfl (Nat.le_add_right _ _)) ((Nat.le_add_left _ _).trans (hG.w016201 2 _)))) (by norm_num)
  have ha : G (G^[2] g) ≤ G' g := hL.le (hG.v073861 le_rfl) (by norm_num)
  exact (level (G^[2] g) M r m B e X f (w684054 hd (by omega)) (hX.mono (by omega)) m₁ m₂ ne sec ind F y hy).imp
    (w211533 ha) fun h => h.trans (w214810 ha hb)

theorem w310231 (hG : w767388 G) (le : ∀ b, G b ≤ G₁ b) (hL : Lift G₁ G') (w727006 : v074912.v602443 G) (w691511 : v633830 G G₁)
    (field : w900408 G) : w659887 G' := by
  intro g M r B e hd F _ _ y hy ne
  have hM := hd.1
  obtain ⟨s, X, a, b, hX, sp, free⟩ := w691511 (g + 2) M F y (by omega) hy
  have h₁ := hL.1
  have nine : G^[9] s ≤ G₁^[2] g := b.trans (h₁.v073861 (h₁.w188650 g))
  have top : s ≤ G₁^[2] g := (hG.w016201 9 s).trans nine
  have one : G s ≤ G^[9] s := hG.up (i := 1) le_rfl (by norm_num)
  by_cases gen : 0 < X.n → w166620 X B
  · have hb : G (s + finrank ℚ F) ≤ G' (g + finrank ℚ F) := hL.le ((le _).trans (h₁.v073861 (h₁.v707039 (top.trans
      (h₁.w324033 le_rfl (Nat.le_add_right _ _))) ((Nat.le_add_left _ _).trans (h₁.w016201 2 _))))) (by norm_num)
    exact .inl (((field s M r B e X (w684054 hd (by omega)) hX (ne.imp fun j => mt (sp _)) gen F y sp).resolve_left
      fun h => free (w211533 one h)).trans (w214810 (hL.le (one.trans nine) (by norm_num)) hb))
  rw [Classical.not_imp] at gen
  refine .inr ⟨X, gen.1, hX.mono (hL.le top (by norm_num)), sp, fun ρ hρ zero => ?_, gen.2⟩
  by_contra h
  obtain ⟨H, H₀, H₁, H₂⟩ := w727006.2.2.2.2.2.2.2.2.1 X.w328027 s _ X.x X.T ρ rfl hX (w586498 (by omega) hρ) h
  exact free ⟨H, H₀, w586498 one H₁, H₂ F y sp zero⟩

end w439130.w101341
