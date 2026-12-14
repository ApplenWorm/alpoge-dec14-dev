module

public import P.M85243
public import P.M01722
public import P.M84161
public import P.M74183
public import P.M70893

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v476208.w952138

open w883580 w357961 w357961.w080701 w903466

variable {q q' w856897 M : ℕ} [NeZero q] [NeZero q'] [NeZero w856897] [NeZero M]

def w630159 (X₁ : w131897 → ZMod q) (E : w131897 → ZMod w856897) (X' : w131897 → ZMod q') : w131897 → ZMod q :=
  fun o => X₁ o + ((E o).val : ZMod q) + ((w856897 * (X' o).val : ℕ) : ZMod q)

def w486163 (r : w131897 → ZMod w856897) (B'' : w131897 → ZMod M) (X₁ : w131897 → ZMod q) (E : w131897 → ZMod w856897) : w131897 → ZMod (w856897 * M) :=
  fun o => (((r o).val + w856897 * (B'' o).val : ℕ) : ZMod (w856897 * M)) - ((X₁ o).val : ZMod (w856897 * M)) -
    ((E o).val : ZMod (w856897 * M))

def w820418 (r : w131897 → ZMod w856897) (B'' : w131897 → ZMod M) (X' : w131897 → ZMod q') : w131897 → ZMod (w856897 * M) :=
  fun o => (((r o).val + w856897 * (v156606 B'' (w136914 X') o).val : ℕ) : ZMod (w856897 * M))

theorem w583152 {a b : ℕ} (ha : a < w856897) (hb : b < M) : a + w856897 * b < w856897 * M := by
  have hb' : b + 1 ≤ M := hb
  have h1 : w856897 * (b + 1) ≤ w856897 * M := Nat.mul_le_mul (le_refl w856897) hb'
  rw [mul_add_one] at h1
  omega

def v219170 (t : ZMod w856897 × ZMod M) : ZMod (w856897 * M) := ((t.1.val + w856897 * t.2.val : ℕ) : ZMod (w856897 * M))

theorem w640805 (t : ZMod w856897 × ZMod M) : (v219170 t).val = t.1.val + w856897 * t.2.val := by
  unfold v219170
  rw [ZMod.val_natCast]
  exact Nat.mod_eq_of_lt (w583152 (ZMod.val_lt _) (ZMod.val_lt _))

theorem w863448 : Function.Injective (v219170 (w856897 := w856897) (M := M)) := by
  intro s t h
  have h' := congrArg ZMod.val h
  rw [w640805, w640805] at h'
  have hm : (s.1.val + w856897 * s.2.val) % w856897 = (t.1.val + w856897 * t.2.val) % w856897 := by rw [h']
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _),
    Nat.mod_eq_of_lt (ZMod.val_lt _)] at hm
  rw [hm] at h'
  have h2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (NeZero.ne w856897)) (Nat.add_left_cancel h')
  exact Prod.ext (ZMod.val_injective _ hm) (ZMod.val_injective _ h2)

def w040919 : ZMod w856897 × ZMod M ≃ ZMod (w856897 * M) :=
  Equiv.ofBijective v219170 ((Fintype.bijective_iff_injective_and_card _).2
    ⟨w863448, by simp [ZMod.card]⟩)

theorem w945056 (X₁ : w131897 → ZMod q) (E : w131897 → ZMod w856897) (X' : w131897 → ZMod q')
    (hU : w369767 (fun o => (X₁ o, E o, X' o))) :
    ∃ (r : w131897 → ZMod w856897) (B'' : w131897 → ZMod M), w369767 (fun o => (r o, B'' o, X' o, X₁ o, E o)) := by
  obtain ⟨R, hR, hi⟩ := w264918 (ZMod w856897 × ZMod M) hU.1
  have h2 : w369767 (v908891 R (fun o => (X₁ o, E o, X' o))) := w250976.2 ⟨hR, hU, hi⟩
  let e : (ZMod w856897 × ZMod M) × (ZMod q × ZMod w856897 × ZMod q') ≃
      ZMod w856897 × ZMod M × ZMod q' × ZMod q × ZMod w856897 :=
    { toFun := fun t => (t.1.1, t.1.2, t.2.2.2, t.2.1, t.2.2.1)
      invFun := fun s => ((s.1, s.2.1), (s.2.2.2.1, s.2.2.2.2, s.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨fun o => (R o).1, fun o => (R o).2, w063112.w523873 h2 e⟩

variable {r : w131897 → ZMod w856897} {B'' : w131897 → ZMod M} {X₁ : w131897 → ZMod q} {E : w131897 → ZMod w856897} {X' : w131897 → ZMod q'}

theorem w894243 (hU : w369767 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    w369767 (v908891 r B'') ∧ Indep (v908891 r B'') (v908891 X' (v908891 X₁ E)) := by
  let e1 : ZMod w856897 × ZMod M × ZMod q' × ZMod q × ZMod w856897 ≃
      (ZMod w856897 × ZMod M) × (ZMod q' × (ZMod q × ZMod w856897)) :=
    { toFun := fun t => ((t.1, t.2.1), (t.2.2.1, (t.2.2.2.1, t.2.2.2.2)))
      invFun := fun s => (s.1.1, s.1.2, s.2.1, s.2.2.1, s.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : w369767 (v908891 (v908891 r B'') (v908891 X' (v908891 X₁ E))) := w063112.w523873 hU e1
  have hs := w250976.1 h
  exact ⟨hs.1, hs.2.2⟩

theorem w869908 (hU : w369767 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    w369767 (v908891 r (v156606 B'' (w136914 X'))) ∧ Indep (v908891 r (v156606 B'' (w136914 X'))) (v908891 X' (v908891 X₁ E)) := by
  obtain ⟨hu, hi⟩ := w894243 hU
  exact Indep.w381272 hu hi
    (fun z => (Equiv.refl (ZMod w856897)).prodCongr (Equiv.addRight (((z.1.val : ℤ) : ZMod M))))

theorem w440496 (hU : w369767 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    w369767 (w820418 r B'' X') ∧ Indep (w820418 r B'' X') (v908891 X' (v908891 X₁ E)) := by
  obtain ⟨hu, hi⟩ := w869908 hU
  have hf : w704569 (w820418 r B'' X') (v908891 r (v156606 B'' (w136914 X'))) := by
    intro ω ω' h
    exact congrArg v219170 h
  exact ⟨w063112.w523873 hu w040919, hi.mono hf (w063112.w656511 _)⟩

theorem w748492 (hU : w369767 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    w369767 (w486163 r B'' X₁ E) ∧ Indep (w486163 r B'' X₁ E) (v908891 X' (v908891 X₁ E)) := by
  obtain ⟨hu, hi⟩ := w894243 hU
  have hf : w704569 (fun o => v219170 (r o, B'' o)) (v908891 r B'') := fun ω ω' h => congrArg v219170 h
  have w527015 : w369767 (fun o => v219170 (r o, B'' o)) := w063112.w523873 hu w040919
  have w603770 : Indep (fun o => v219170 (r o, B'' o)) (v908891 X' (v908891 X₁ E)) :=
    hi.mono hf (w063112.w656511 _)
  exact Indep.w381272 w527015 w603770 (fun z => (Equiv.subRight ((z.2.1.val : ZMod (w856897 * M)))).trans
    (Equiv.subRight ((z.2.2.val : ZMod (w856897 * M)))))

theorem w906557 (hU : w369767 (fun o => (r o, B'' o, X' o, X₁ o, E o))) : w369767 X₁ ∧ Indep X₁ (v908891 E X') := by
  let e2 : ZMod w856897 × ZMod M × ZMod q' × ZMod q × ZMod w856897 ≃
      (ZMod q × (ZMod w856897 × ZMod q')) × (ZMod w856897 × ZMod M) :=
    { toFun := fun t => ((t.2.2.2.1, (t.2.2.2.2, t.2.2.1)), (t.1, t.2.1))
      invFun := fun s => (s.2.1, s.2.2, s.1.2.2, s.1.1, s.1.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : w369767 (v908891 (v908891 X₁ (v908891 E X')) (v908891 r B'')) := w063112.w523873 hU e2
  have hs := w250976.1 (w063112.w812984 h)
  exact ⟨hs.1, hs.2.2⟩

theorem w539932 (hU : w369767 (fun o => (r o, B'' o, X' o, X₁ o, E o))) : w369767 B'' ∧ Indep B'' X' := by
  let w694113 : ZMod w856897 × ZMod M × ZMod q' × ZMod q × ZMod w856897 ≃
      (ZMod M × ZMod q') × (ZMod w856897 × (ZMod q × ZMod w856897)) :=
    { toFun := fun t => ((t.2.1, t.2.2.1), (t.1, (t.2.2.2.1, t.2.2.2.2)))
      invFun := fun s => (s.2.1, s.1.1, s.1.2, s.2.2.1, s.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h : w369767 (v908891 (v908891 B'' X') (v908891 r (v908891 X₁ E))) := w063112.w523873 hU w694113
  have hs := w250976.1 (w063112.w812984 h)
  exact ⟨hs.1, hs.2.2⟩

theorem w572878 : w704569 (w630159 X₁ E X') (v908891 X' (v908891 X₁ E)) := by
  intro ω ω' h
  simp only [v908891, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  simp only [w630159, h1, h2, h3]

theorem w919237 (hU : w369767 (fun o => (r o, B'' o, X' o, X₁ o, E o))) : w369767 (w630159 X₁ E X') := by
  obtain ⟨hu, hi⟩ := w906557 hU
  have hm : w630159 X₁ E X' =
      fun ω => X₁ ω + (((E ω).val : ZMod q) + ((w856897 * (X' ω).val : ℕ) : ZMod q)) :=
    funext fun ω => by simp only [w630159, add_assoc]
  rw [hm]
  exact (Indep.w381272 hu hi
    (fun z => Equiv.addRight (((z.1.val : ZMod q)) + ((w856897 * z.2.val : ℕ) : ZMod q)))).1

theorem w727006 (hU : w369767 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    w369767 (fun o => (r o, B'' o, X' o, v908891 X₁ E o)) ∧
    w369767 (v156606 B'' (w136914 X')) ∧ Indep (v156606 B'' (w136914 X')) r ∧
    w369767 (w820418 r B'' X') ∧ Indep (w820418 r B'' X') (v908891 X₁ E) ∧
    w369767 (w630159 X₁ E X') ∧ Indep (w630159 X₁ E X') (w486163 r B'' X₁ E) ∧
    Indep (w486163 r B'' X₁ E) (v908891 X' (v908891 X₁ E)) ∧
    w704569 (v908891 r (v908891 B'' (v908891 X₁ E))) (v908891 (w486163 r B'' X₁ E) (v908891 X₁ E)) := by
  have hV := w869908 hU
  have hVs := w250976.1 hV.1
  have hW := w440496 hU
  have hB := w748492 hU
  refine ⟨hU, hVs.2.1, hVs.2.2.symm, hW.1,
    hW.2.mono (w063112.w656511 _) (w063112.w240671 _ _), w919237 hU,
    hB.2.symm.mono w572878 (w063112.w656511 _), hB.2, ?_⟩
  intro ω ω' h
  simp only [v908891, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2, h3⟩ := h
  simp only [w486163] at h1
  rw [h2, h3] at h1
  have hd : v219170 (r ω, B'' ω) = v219170 (r ω', B'' ω') := sub_left_inj.1 (sub_left_inj.1 h1)
  have hp := w863448 hd
  simp only [Prod.mk.injEq] at hp
  exact ⟨hp.1, hp.2, h2, h3⟩

theorem w290422 (o : w131897) : w136914 (w820418 r B'' X') o = ((r o).val : ℤ) + (w856897 : ℤ) * w136914 (v156606 B'' (w136914 X')) o := by
  show ((v219170 (r o, v156606 B'' (w136914 X') o)).val : ℤ) =
    ((r o).val : ℤ) + (w856897 : ℤ) * ((v156606 B'' (w136914 X') o).val : ℤ)
  rw [w640805]
  push_cast
  ring

theorem w711215 (hU : w369767 (fun o => (r o, B'' o, X' o, X₁ o, E o))) :
    v780494 (fun o => w136914 (w820418 r B'' X') o ≠ ((w486163 r B'' X₁ E o).val : ℤ) + ((1 : ℕ) : ℤ) * w136914 (w630159 X₁ E X') o) ≤
      2 * w856897 * q' / q + q' / M + q / (w856897 * M) := by
  obtain ⟨w955620, hBX⟩ := w539932 hU
  obtain ⟨w815779, w598021⟩ := w906557 hU
  obtain ⟨w527015, w603770⟩ := w440496 hU
  have p1 := w401992 (X := B'') (V := w136914 X') w955620
    (hBX.mono (w063112.w656511 _) (fun ω ω' h => by simp only [w136914, h])) (m := (q' : ℝ))
    (fun ω => by
      have h := (ZMod.val_lt (X' ω)).le
      simp only [w136914, Int.cast_natCast]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h)
  have hsx : v156606 X₁ (fun ω => ((E ω).val : ℤ) + (w856897 : ℤ) * ((X' ω).val : ℤ)) = w630159 X₁ E X' := by
    funext ω
    simp only [v156606, w630159]
    push_cast
    ring
  have p2 := w401992 (X := X₁) (V := fun ω => ((E ω).val : ℤ) + (w856897 : ℤ) * ((X' ω).val : ℤ)) w815779
    (w598021.mono (w063112.w656511 _) (fun ω ω' h => by
      simp only [v908891, Prod.mk.injEq] at h
      simp only [h.1, h.2])) (m := (w856897 : ℝ) * q')
    (fun ω => by
      have h := w583152 (M := q') (ZMod.val_lt (E ω)) (ZMod.val_lt (X' ω))
      have h' : ((E ω).val : ℝ) + (w856897 : ℝ) * (X' ω).val ≤ (w856897 : ℝ) * q' := by exact_mod_cast h.le
      push_cast
      rw [abs_of_nonneg (by positivity)]
      exact h')
  rw [hsx] at p2
  have w042049 := w401992 (X := w820418 r B'' X') (V := fun ω => -w136914 (w630159 X₁ E X') ω) w527015
    (w603770.mono (w063112.w656511 _) (fun ω ω' h => by simp only [w136914, w572878 ω ω' h]))
    (m := (q : ℝ))
    (fun ω => by
      have h := (ZMod.val_lt (w630159 X₁ E X' ω)).le
      simp only [w136914, Int.cast_neg, Int.cast_natCast, abs_neg]
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast h)
  have w959590 : v780494 (fun ω => w136914 (w630159 X₁ E X') ω ≠ w136914 X₁ ω + (((E ω).val : ℤ) + (w856897 : ℤ) * ((X' ω).val : ℤ)) ∨
      w136914 (v156606 (w820418 r B'' X') (fun ω => -w136914 (w630159 X₁ E X') ω)) ω ≠
        w136914 (w820418 r B'' X') ω + -w136914 (w630159 X₁ E X') ω) ≤ (w856897 : ℝ) * q' / q + q / ((w856897 * M : ℕ) : ℝ) :=
    (v724198.w268309
      (B := fun ω => w136914 (w630159 X₁ E X') ω ≠ w136914 X₁ ω + (((E ω).val : ℤ) + (w856897 : ℤ) * ((X' ω).val : ℤ)))
      (C := fun ω => w136914 (v156606 (w820418 r B'' X') (fun ω => -w136914 (w630159 X₁ E X') ω)) ω ≠
        w136914 (w820418 r B'' X') ω + -w136914 (w630159 X₁ E X') ω)
      (fun ω h2 h3 hh => hh.elim h2 h3)).trans (add_le_add p2 w042049)
  refine (v724198.w268309 (B := fun ω => w136914 (v156606 B'' (w136914 X')) ω ≠ w136914 B'' ω + w136914 X' ω)
    (C := fun ω => w136914 (w630159 X₁ E X') ω ≠ w136914 X₁ ω + (((E ω).val : ℤ) + (w856897 : ℤ) * ((X' ω).val : ℤ)) ∨
      w136914 (v156606 (w820418 r B'' X') (fun ω => -w136914 (w630159 X₁ E X') ω)) ω ≠
        w136914 (w820418 r B'' X') ω + -w136914 (w630159 X₁ E X') ω) ?_).trans ?_
  · intro ω n1 w910547
    push_neg at n1 w910547
    obtain ⟨w570428, w074350⟩ := w910547
    have hV : (v156606 B'' (w136914 X') ω).val = (B'' ω).val + (X' ω).val := by
      have h : ((v156606 B'' (w136914 X') ω).val : ℤ) = ((B'' ω).val : ℤ) + ((X' ω).val : ℤ) := n1
      exact_mod_cast h
    have hX : (w630159 X₁ E X' ω).val = (X₁ ω).val + ((E ω).val + w856897 * (X' ω).val) := by
      have h : ((w630159 X₁ E X' ω).val : ℤ) =
          ((X₁ ω).val : ℤ) + (((E ω).val : ℤ) + (w856897 : ℤ) * ((X' ω).val : ℤ)) := w570428
      exact_mod_cast h
    have key : v156606 (w820418 r B'' X') (fun ω => -w136914 (w630159 X₁ E X') ω) ω = w486163 r B'' X₁ E ω := by
      show (((r ω).val + w856897 * (v156606 B'' (w136914 X') ω).val : ℕ) : ZMod (w856897 * M)) +
          ((-(((w630159 X₁ E X' ω).val : ℕ) : ℤ) : ℤ) : ZMod (w856897 * M)) = w486163 r B'' X₁ E ω
      rw [hV, hX]
      simp only [w486163]
      push_cast
      ring
    have h3 : ((w486163 r B'' X₁ E ω).val : ℤ) = w136914 (w820418 r B'' X') ω + -w136914 (w630159 X₁ E X') ω := by
      rw [← key]
      exact w074350
    intro w713276
    apply w713276
    rw [h3]
    push_cast
    ring
  · refine (add_le_add p1 w959590).trans ?_
    have hnn : 0 ≤ (w856897 : ℝ) * q' / q := by positivity
    have e2 : 2 * (w856897 : ℝ) * q' / q = (w856897 : ℝ) * q' / q + (w856897 : ℝ) * q' / q := by ring
    push_cast
    linarith [e2]

end w920300.v476208.w952138
