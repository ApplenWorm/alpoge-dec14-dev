module

public import P.M98809
public import P.M94378
public import P.M26091
public import P.M30734

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w707759

open w357961 w357961.w080701 w357961.w560388 w903466

variable {p : ℕ} [Fact p.Prime] {n r : ℕ} [NeZero (p ^ n)] {ν Θ D : Type} [Fintype ν] [DecidableEq ν]
  [Fintype Θ] [Fintype D] [DecidableEq D] {q₁ : ℕ} [NeZero q₁] {Λ : Type} [Fintype Λ] [DecidableEq Λ]

theorem w898399 (F₀ : Fin (r + 1) × ν → w131897 → D → ZMod (p ^ n))
    (Q : Fin (r + 1) × ν → w131897 → D → Fin (q₁ / p ^ n)) {T : w131897 → Θ}
    (w133356 : w369767 (v908891 (v908891 (fun o x => F₀ x o) fun o x => Q x o) T))
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) :
    w369767 (v908891 (fun o (i : (Fin (r + 1) × ν) × Λ) => R (F₀ i.1 o) i.2) fun o => (T o, fun x j => Q x o j)) := by
  classical
  set Φ : ((Fin (r + 1) × ν → D → ZMod (p ^ n)) × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) × Θ →
      ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) × (Θ × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) :=
    fun z => (fun i => R (z.1.1 i.1) i.2, (z.2, z.1.2)) with hΦ
  have hb : Function.Bijective Φ := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · simp only [hΦ, Prod.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      have hf : a.1.1 = b.1.1 := funext fun x => R.injective (funext fun k => congrFun h1 (x, k))
      exact Prod.ext (Prod.ext hf h3) h2
    · refine ⟨((fun x => R.symm fun k => y.1 (x, k), y.2.2), y.2.1), ?_⟩
      simp only [hΦ, Equiv.apply_symm_apply]
  exact w352282.w879404 w133356 hb

theorem w515610 (F₀ : Fin (r + 1) × ν → w131897 → D → ZMod (p ^ n))
    (Q : Fin (r + 1) × ν → w131897 → D → Fin (q₁ / p ^ n)) {T : w131897 → Θ}
    (w133356 : w369767 (v908891 (v908891 (fun o x => F₀ x o) fun o x => Q x o) T))
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) (l : Fin (r + 1)) :
    w369767 (v908891 (fun o (i : {i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1}) => R (F₀ i.1.1 o) i.1.2)
      (v908891 T (v908891 (fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => F₀ x o)
        fun o (x : {x : Fin (r + 1) × ν // x.1 < l}) => Q x o))) := by
  classical
  set Φ : ((Fin (r + 1) × ν → D → ZMod (p ^ n)) × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) × Θ →
      (({i : (Fin (r + 1) × ν) × Λ // l ≤ i.1.1} → ZMod (p ^ n)) ×
        (Θ × (({x : Fin (r + 1) × ν // x.1 < l} → D → ZMod (p ^ n)) ×
          ({x : Fin (r + 1) × ν // x.1 < l} → D → Fin (q₁ / p ^ n))))) ×
      ({x : Fin (r + 1) × ν // ¬x.1 < l} → D → Fin (q₁ / p ^ n)) :=
    fun z => ((fun i => R (z.1.1 i.1.1) i.1.2, (z.2, ((fun x => z.1.1 x), fun x => z.1.2 x))), fun x => z.1.2 x)
    with hΦ
  have hb : Function.Bijective Φ := by
    refine ⟨fun a b h => ?_, fun y => ?_⟩
    · simp only [hΦ, Prod.mk.injEq] at h
      obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := h
      have hf : a.1.1 = b.1.1 := by
        funext x
        by_cases hx : x.1 < l
        · exact congrFun h3 ⟨x, hx⟩
        · exact R.injective (funext fun k => congrFun h1 ⟨(x, k), not_lt.1 hx⟩)
      have hq : a.1.2 = b.1.2 := by
        funext x
        by_cases hx : x.1 < l
        · exact congrFun h4 ⟨x, hx⟩
        · exact congrFun h5 ⟨x, hx⟩
      exact Prod.ext (Prod.ext hf hq) h2
    · refine ⟨((fun x => if hx : x.1 < l then y.1.2.2.1 ⟨x, hx⟩ else R.symm fun k => y.1.1 ⟨(x, k), not_lt.1 hx⟩,
        fun x => if hx : x.1 < l then y.1.2.2.2 ⟨x, hx⟩ else y.2 ⟨x, hx⟩), y.1.2.1), ?_⟩
      obtain ⟨⟨g, t, fl, ql⟩, w626589⟩ := y
      refine Prod.ext (Prod.ext (funext fun i => ?_) (Prod.ext rfl (Prod.ext (funext fun x => ?_) (funext fun x => ?_))))
        (funext fun x => ?_)
      · have hi : ¬i.1.1.1 < l := not_lt.2 i.2
        simp only [hΦ, dif_neg hi, Equiv.apply_symm_apply]
      · simp only [hΦ, dif_pos x.2]
      · simp only [hΦ, dif_pos x.2]
      · simp only [hΦ, dif_neg x.2]
  have w315701 : w369767 (Φ ∘ fun o => ((fun x => F₀ x o, fun x => Q x o), T o)) := w352282.w879404 w133356 hb
  exact w369767.v206528 (E' := fun o => (Φ ((fun x => F₀ x o, fun x => Q x o), T o)).2) w315701

theorem w516234 (F₀ : Fin (r + 1) × ν → w131897 → D → ZMod (p ^ n))
    (Q : Fin (r + 1) × ν → w131897 → D → Fin (q₁ / p ^ n)) {T : w131897 → Θ}
    (w133356 : w369767 (v908891 (v908891 (fun o x => F₀ x o) fun o x => Q x o) T))
    (R : (D → ZMod (p ^ n)) ≃ (Λ → ZMod (p ^ n))) (u : (Fin (r + 1) × ν) × Λ → (ZMod (p ^ n))ˣ)
    (φ : (Fin (r + 1) × ν) × Λ → Θ → ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) →
      (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)) → ZMod (p ^ n))
    (hφ : ∀ i t (Y Y' : (Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) (w987681 w000507 : Fin (r + 1) × ν → D → Fin (q₁ / p ^ n)),
      (∀ j, j.1.1 < i.1.1 → Y j = Y' j) → (∀ x, x.1 < i.1.1 → w987681 x = w000507 x) → φ i t Y w987681 = φ i t Y' w000507)
    (l : Fin (r + 1)) :
    w369767 (fun o (i : {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l}) =>
      (u i : ZMod (p ^ n)) * R (F₀ i.1.1 o) i.1.2 + φ i (T o) (fun j => R (F₀ j.1 o) j.2) fun x => Q x o) := by
  classical
  have h0 := w898399 F₀ Q w133356 R
  set Ψ : ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) × (Θ × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) →
      ((Fin (r + 1) × ν) × Λ → ZMod (p ^ n)) × (Θ × (Fin (r + 1) × ν → D → Fin (q₁ / p ^ n))) :=
    fun z => (fun i => if i.1.1 < l then (u i : ZMod (p ^ n)) * z.1 i + φ i z.2.1 z.1 z.2.2 else z.1 i, z.2)
    with hΨ
  have hinj : Function.Injective Ψ := by
    intro a b h
    simp only [hΨ, Prod.mk.injEq] at h
    obtain ⟨h1, h2⟩ := h
    suffices H : ∀ m : ℕ, ∀ i : (Fin (r + 1) × ν) × Λ, (i.1.1 : ℕ) < m → a.1 i = b.1 i by
      exact Prod.ext (funext fun i => H _ i (Nat.lt_succ_self _)) h2
    intro m
    induction m with
    | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi
      have w800715 : ∀ j : (Fin (r + 1) × ν) × Λ, j.1.1 < i.1.1 → a.1 j = b.1 j := fun j hj =>
        ih j (lt_of_lt_of_le (Fin.lt_def.1 hj) (Nat.lt_succ_iff.1 hi))
      have hi' := congrFun h1 i
      split_ifs at hi' with hk
      · rw [hφ i a.2.1 a.1 b.1 a.2.2 a.2.2 w800715 (fun _ _ => rfl), h2] at hi'
        exact (Units.mul_right_inj (u i)).1 (add_right_cancel hi')
      · exact hi'
  have hb : Function.Bijective Ψ := Finite.injective_iff_bijective.1 hinj
  have w015004 : w369767 (Ψ ∘ fun o => ((fun i : (Fin (r + 1) × ν) × Λ => R (F₀ i.1 o) i.2), (T o, fun x j => Q x o j))) :=
    w352282.w879404 h0 hb
  have h1 := w369767.v206528 (E := fun o => (Ψ ((fun i : (Fin (r + 1) × ν) × Λ => R (F₀ i.1 o) i.2), (T o, fun x j => Q x o j))).1)
    (E' := fun o => (Ψ ((fun i : (Fin (r + 1) × ν) × Λ => R (F₀ i.1 o) i.2), (T o, fun x j => Q x o j))).2) w015004
  have h2 := w369767.v206528 (w263571 (e := fun i o => (Ψ ((fun i => R (F₀ i.1 o) i.2), (T o, fun x j => Q x o j))).1 i) h1
    fun i : (Fin (r + 1) × ν) × Λ => i.1.1 < l)
  refine w369767.w461396 h2 fun ω ω' => ?_
  have e : ∀ ω, (fun (i : {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l}) =>
      (Ψ ((fun i => R (F₀ i.1 ω) i.2), (T ω, fun x j => Q x ω j))).1 i) =
      fun (i : {i : (Fin (r + 1) × ν) × Λ // i.1.1 < l}) =>
        (u i : ZMod (p ^ n)) * R (F₀ i.1.1 ω) i.1.2 + φ i (T ω) (fun j => R (F₀ j.1 ω) j.2) fun x => Q x ω := by
    intro ω
    funext i
    simp only [hΨ, if_pos i.2]
  rw [e ω, e ω']

end w920300.v493898.w707759
