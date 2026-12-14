module

public import P.M34854

@[expose] public section

noncomputable section
open scoped BigOperators

namespace w920300.v349236.w785909.v873289

open w357961 w357961.w080701 w883580.Field w920300.v349236.w785909

variable {S : w923560} {D : Type} [Fintype D] [DecidableEq D] (L : w673210 S D)

theorem w492874 (P j : ℕ) (a T T' : ℤ) (h : T % P = T' % P) : v219170 P j a T = v219170 P j a T' := by
  have h' : T ≡ T' [ZMOD P] := h
  unfold v219170
  split_ifs
  · rw [(h'.add_right (a % P)).eq]
  · rw [(h'.sub_left (a % P)).eq]

theorem w682233 (j : ℕ) (ω : w131897) (c : D) :
    (S.P : ℤ) * L.T (j + 1) ω c = L.T j ω c - v219170 S.P j (L.w627666 j ω c) (L.T j ω c) := by
  have hd : (S.P : ℤ) ∣ L.T j ω c - v219170 S.P j (L.w627666 j ω c) (L.T j ω c) := by
    refine Int.dvd_of_emod_eq_zero ?_
    rw [Int.sub_emod, v776857.w136500, sub_self, Int.zero_emod]
  simp only [w673210.T]
  exact Int.mul_ediv_cancel' hd

theorem w311034 (ω ω' : w131897) (c : D) (i : ℕ)
    (h : ∀ l < i, v219170 S.P l (L.w627666 l ω c) (L.T l ω c) = v219170 S.P l (L.w627666 l ω' c) (L.T l ω' c)) :
    L.T 0 ω c - L.T 0 ω' c = (S.P : ℤ) ^ i * (L.T i ω c - L.T i ω' c) := by
  induction i with
  | zero => simp
  | succ i ih =>
    have e1 := w682233 L i ω c
    have e2 := w682233 L i ω' c
    rw [h i (by omega)] at e1
    rw [ih (fun l hl => h l (by omega))]
    linear_combination (-(S.P : ℤ) ^ i) * e1 + (S.P : ℤ) ^ i * e2

theorem w344230 (k : ℕ) (ω ω' : w131897) (c : D) :
    L.v163401 k ω c = L.v163401 k ω' c ↔ (S.P : ℤ) ^ k ∣ L.T 0 ω' c - L.T 0 ω c := by
  have e : ∀ w354301 : w131897, L.v163401 k w354301 c = ((L.T 0 w354301 c : ℤ) : ZMod (S.P ^ k)) := fun w354301 => by
    simp [w673210.v163401, w249855, w673210.T]
  rw [e, e, ZMod.intCast_eq_intCast_iff_dvd_sub, Nat.cast_pow]

theorem w244447 (l : ℕ) (ω ω' : w131897) (c : D) (ha : L.w627666 l ω c = L.w627666 l ω' c) :
    L.δ l ω c = L.δ l ω' c ↔ L.T l ω c % S.P = L.T l ω' c % S.P := by
  have hs : w524161 l * w524161 l = 1 := by
    unfold w524161
    rw [← mul_pow]
    norm_num
  simp only [w673210.δ, ha]
  rw [ZMod.intCast_eq_intCast_iff']
  constructor
  · intro h
    have h1 := (Int.ModEq.add_left_cancel' (L.w627666 l ω' c) h).mul_left (w524161 l)
    rw [← mul_assoc, ← mul_assoc, hs, one_mul, one_mul] at h1
    exact h1
  · intro h
    exact ((show L.T l ω c ≡ L.T l ω' c [ZMOD S.P] from h).mul_left (w524161 l)).add_left (L.w627666 l ω' c)

theorem w305066 (j : ℕ) (hj : j < S.r) :
    w704569 (fun ω => (L.v163401 (j + 1) ω, L.V ω, L.A ω))
      (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨hδ, hV, hA⟩ := h
  refine ⟨?_, hV, hA⟩
  funext c
  have ha : ∀ l, L.w627666 l ω c = L.w627666 l ω' c := fun l => by simp only [w673210.w627666, hV, hA]
  have hT : ∀ l ≤ j, L.T l ω c % S.P = L.T l ω' c % S.P := fun l hl =>
    (w244447 L l ω ω' c (ha l)).1 (congrFun (congrFun hδ ⟨l, by omega⟩) c)
  have w430034 : ∀ l < j + 1,
      v219170 S.P l (L.w627666 l ω' c) (L.T l ω' c) = v219170 S.P l (L.w627666 l ω c) (L.T l ω c) := by
    intro l hl
    rw [ha l]
    exact w492874 _ _ _ _ _ (hT l (by omega)).symm
  rw [w344230 L, w311034 L ω' ω c (j + 1) w430034]
  exact dvd_mul_right _ _

theorem w169304 (j : ℕ) (hj : j < S.r) :
    w704569 (fun ω => ((fun i : Fin (j + 1) => L.δ i ω), L.V ω, L.A ω))
      (fun ω => (L.v163401 (j + 1) ω, L.V ω, L.A ω)) := by
  intro ω ω' h
  simp only [Prod.mk.injEq] at h ⊢
  obtain ⟨hres, hV, hA⟩ := h
  refine ⟨?_, hV, hA⟩
  funext i c
  have ha : ∀ l, L.w627666 l ω c = L.w627666 l ω' c := fun l => by simp only [w673210.w627666, hV, hA]
  have hdvd : (S.P : ℤ) ^ (j + 1) ∣ L.T 0 ω' c - L.T 0 ω c :=
    (w344230 L (j + 1) ω ω' c).1 (congrFun hres c)
  have hP : (S.P : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne S.P
  have key : ∀ m ≤ j + 1, ∀ l < m, L.T l ω c % S.P = L.T l ω' c % S.P := by
    intro m
    induction m with
    | zero => intro _ l hl; omega
    | succ m ih =>
      intro hm l hl
      have ih' := ih (by omega)
      by_cases hlm : l < m
      · exact ih' l hlm
      · have hl' : l = m := by omega
        rw [hl']
        have w430034 : ∀ l' < m,
            v219170 S.P l' (L.w627666 l' ω' c) (L.T l' ω' c) = v219170 S.P l' (L.w627666 l' ω c) (L.T l' ω c) := by
          intro l' w033420
          rw [ha l']
          exact w492874 _ _ _ _ _ (ih' l' w033420).symm
        rw [w311034 L ω' ω c m w430034] at hdvd
        have h1 : (S.P : ℤ) ^ m * S.P ∣ (S.P : ℤ) ^ m * (L.T m ω' c - L.T m ω c) := by
          rw [← pow_succ]
          exact (pow_dvd_pow _ hm).trans hdvd
        have h2 := (mul_dvd_mul_iff_left (pow_ne_zero m hP)).1 h1
        exact Int.modEq_iff_dvd.2 h2
  exact (w244447 L i ω ω' c (ha i)).2 (key (j + 1) le_rfl i i.isLt)

end w920300.v349236.w785909.v873289
