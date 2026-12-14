import P.M65210
import P.M28137

open scoped NNReal BigOperators
noncomputable section
namespace w403962.w895625
open w357961 w357961.w560388.w846893 MvPolynomial
open w357961.w560388 (w689164 w850890)

variable [v074912]

section lists

private theorem w944778 {α : Type} (L : List α) (q : α → Bool) (a : α → ℝ) :
    ((L.filter q).map a).sum = (L.map fun f => if q f = true then a f else 0).sum := by
  induction L with
  | nil => simp
  | cons h t ih =>
    by_cases hq : q h = true
    · simp [hq, ih]
    · simp [hq, ih]

theorem w519988 {α : Type} [Fintype α] (q : α → Bool) (a : α → ℝ) :
    (((Finset.univ : Finset α).toList.filter q).map a).sum =
      ∑ f ∈ Finset.univ.filter (fun f => q f = true), a f := by
  rw [w944778, Finset.sum_filter]
  exact Finset.sum_map_toList _ _

end lists

section spec
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ} {p : ℕ} [Fact p.Prime]

private theorem w718215 (hn : 0 < n) (l : v823908.w988133 ι κ φ s) : v823908.w651953 ι κ φ n s l
    ≤ n := by
  rcases l with m | c | w825404 | w874362 | u <;> simp [v823908.w651953] <;> omega

theorem w812873 (i j : Fin s) (f : φ) :
    (.inr (.inr (.inl (j, f))) : v823908.w988133 ι κ φ s) ∈ (v823908.w692926 κ i : Finset
        (v823908.w988133 ι κ φ s)) := by
  simp [v823908.w692926]

theorem w203052 {i j : Fin s} (h : j ≤ i) : (v823908.w692926 κ j : Finset (v823908.w988133 ι
    κ φ s)) ⊆ v823908.w692926 κ i := by
  intro l hl
  rcases l with m | c | w825404 | ⟨j', m⟩ | u <;> simp [v823908.w692926] at hl ⊢
  exact hl.trans h

theorem w809611 (i : Fin s) : (v823908.w962057 κ : Finset (v823908.w988133 ι κ φ s)) ⊆
    v823908.w692926 κ i := by
  intro l hl
  rcases l with m | c | w825404 | ⟨j', m⟩ | u
      <;> simp [v823908.w692926, v823908.w962057] at hl ⊢

def w242690 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) :
    v823908.w988133 ι κ φ s → MvPolynomial (Fin d) ℤ
  | .inl m => X (e m)
  | .inr (.inl c) => rename e (ρ c)
  | .inr (.inr (.inl (j, f))) => rename e (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then X (e m) else 0
  | .inr (.inr (.inr (.inr _))) => 0

private def w267720 (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s) (w : ι → ℤ) :
    v823908.w988133 ι κ φ s → ℤ
  | .inl m => w m
  | .inr (.inl c) => eval w (ρ c)
  | .inr (.inr (.inl (j, f))) => eval w (u j f)
  | .inr (.inr (.inr (.inl (j, m)))) => if j ≤ i then w m else 0
  | .inr (.inr (.inr (.inr _))) => 0

theorem w563781 {d : ℕ} (e : ι ≃ Fin d) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (w : ι → ℤ) (l : v823908.w988133 ι κ φ s) :
    eval (fun a => w (e.symm a)) (w242690 e ρ u i l) = w267720 ρ u i w l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u' <;> simp only [w242690, w267720] <;> (try split_ifs) <;>
    simp [eval_rename, Function.comp_def]

theorem w036628 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ) (i : Fin s)
    (g : ι → Fin (v823908.w300870 ι n s k + 1)) (l : v823908.w988133 ι κ φ s) :
    v823908.w193424 (s := s) (k := k) n z ρ u (.inr (.inr (i, g))) l = w267720 ρ u i
        (fun m => (g m : ℤ)) l := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  all_goals first
    | rfl
    | (simp only [w491099, w267720]; split_ifs <;> rfl)

theorem w385640 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s)
    (hρ : ∀ c, (p : ℤ) ^ n ∣ eval z (ρ c)) (l : v823908.w988133 ι κ φ s) :
    w267720 ρ u i z l ≡ v823908.w193424 (s := s) (k := k) n z ρ u (.inr (.inl i)) l [ZMOD (p : ℤ) ^
            n] := by
  rcases l with m | c | ⟨j, f⟩ | ⟨j, m⟩ | u'
  · exact Int.ModEq.refl _
  · exact Int.modEq_zero_iff_dvd.2 (hρ c)
  · exact Int.ModEq.refl _
  · simp only [w267720, v823908.w193424]
    split_ifs <;> exact Int.ModEq.refl _
  · exact Int.ModEq.refl _

theorem w201932 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    {i j : Fin s} (h : j ≤ i) (l : v823908.w988133 ι κ φ s) (hl : l ∈ (v823908.w692926 κ j :
        Finset (v823908.w988133 ι κ φ s))) :
    v823908.w193424 (s := s) (k := k) n z ρ u (.inr (.inl j)) l = v823908.w193424 (s := s)
        (k := k) n z ρ u (.inr
        (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u'
  all_goals first
    | rfl
    | (simp [v823908.w692926] at hl; simp [v823908.w193424, hl, hl.trans h])

theorem w761740 (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ) (u : ℕ → φ → MvPolynomial ι ℤ)
    (i : Fin s) (l : v823908.w988133 ι κ φ s) (hl : l ∈ (v823908.w962057 κ : Finset
        (v823908.w988133 ι κ φ s))) :
    v823908.w193424 (s := s) (k := k) n z ρ u (.inl ()) l = v823908.w193424 (s := s) (k :=
        k) n z ρ u (.inr (.inl i)) l := by
  rcases l with m | c | ⟨j', f⟩ | ⟨j', m⟩ | u' <;> simp [v823908.w962057] at hl <;> rfl

theorem w313520 (hn : 0 < n) {z : ι → ℤ} {ρ : κ → MvPolynomial ι ℤ} {u : ℕ → φ → MvPolynomial ι ℤ}
    {y' : v823908.v819083 ι s (v823908.w300870 ι n s k) → v823908.w988133 ι κ φ s → ℤ} (hy :
        v823908.w797570 p n y' (v823908.w193424 (s := s) (k := k) n z ρ u))
    {v w : v823908.v819083 ι s (v823908.w300870 ι n s k)} {l : v823908.w988133 ι κ φ s}
    (h : v823908.w193424 (s := s) (k := k) n z ρ u v l = v823908.w193424 (s := s) (k := k)
        n z ρ u w l) :
    y' v l ≡ y' w l [ZMOD (p : ℤ) ^ v823908.w651953 ι κ φ n s l] :=
  ((hy v l).trans (by rw [h]; exact (hy w l).symm)).of_dvd (pow_dvd_pow _ (w718215 hn l))

end spec

section w625674

private theorem w641291 {k : ℕ} (hk : 1 ≤ k) : 0 < v823908.w929299 k := by
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold v823908.w929299
  exact div_pos one_pos (mul_pos (by norm_num) (pow_pos w532320 2))

private theorem w796844 {k : ℕ} (hk : 1 ≤ k) : v823908.w929299 k / (k : ℝ) ^ 2 ≤ 1 := by
  have w578897 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ w578897
  rw [div_le_one (by linarith)]
  unfold v823908.w929299
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith

theorem w228027 {k s j : ℕ} (hk : 1 ≤ k) (hj : 1 ≤ j) : v823908.w749975 k s 1 ≤
    v823908.w749975 k s j := by
  have w532320 : (0 : ℝ) < k := by exact_mod_cast hk
  unfold v823908.w749975
  rw [if_neg one_ne_zero, if_neg (by omega)]
  apply mul_le_mul_of_nonneg_left _ (by unfold v823908.w871036; positivity)
  exact pow_le_pow_of_le_one (div_nonneg (w641291 hk).le (sq_nonneg _)) (w796844 hk) (by omega)

end w625674

end w403962.w895625
