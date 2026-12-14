module

public import P.M20006
public import P.M26815
public import P.M34854

@[expose] public section

noncomputable section
open scoped BigOperators
namespace w920300.w541013.w928397.w944486
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

theorem w921931 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : w369767 Z)
    (hZ' : w369767 Z') (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') [Nonempty Γ] : Fintype.card Γ = Fintype.card Δ := by
  obtain ⟨w644953, -⟩ := w512847.surjective (Classical.arbitrary Γ)
  have e1 := w512847.2 (Z w644953)
  have e2 := hZ'.2 (Z' w644953)
  have ev : (fun ω => Z ω = Z w644953) = fun ω => Z' ω = Z' w644953 := funext fun ω => propext (h ω w644953)
  rw [ev, e2] at e1
  have hΓ : (0 : ℝ) < Fintype.card Γ := by exact_mod_cast Fintype.card_pos
  have hΔ : (0 : ℝ) < Fintype.card Δ := by
    have : Nonempty Δ := ⟨Z' w644953⟩
    exact_mod_cast Fintype.card_pos
  have := e1
  rw [one_div, one_div, inv_inj] at this
  exact_mod_cast this.symm

theorem w859778 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {Z : w131897 → Γ} {Z' : w131897 → Δ} (w512847 : w369767 Z)
    (h : ∀ ω ω', Z ω = Z ω' ↔ Z' ω = Z' ω') (hc : Fintype.card Γ = Fintype.card Δ) : w369767 Z' := by
  classical
  let e := Fintype.equivOfCardEq hc
  refine w369767.w461396 (w063112.w523873 w512847 e) fun ω ω' => ?_
  rw [e.injective.eq_iff]
  exact h ω ω'

theorem w942965 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : w541013 L} {Γ : ℕ → Type}
    [∀ i, Fintype (Γ i)] (Y : ∀ i, w131897 → Γ i) {n : ℕ} (hU : w369767 fun ω (i : Fin n) => Y i ω)
    {𝒦 : Set E.w.W.M.F} (h : w062227 𝒦) (hm : ∀ i < n, w851296 E.w.W (Y i) ∈ 𝒦) :
    ∀ k ≤ n, w851296 E.w.W (fun ω (i : Fin k) => Y i ω) = w381257 (Finset.range k) fun i => w851296 E.w.W (Y i) := by
  classical
  intro k
  induction k with
  | zero =>
    intro _
    rw [Finset.range_zero, w368836.w715694, ← w246748 (W := E.w.W) ()]
    exact w715882 (fun _ _ _ => funext fun i => i.elim0) fun _ _ _ => rfl
  | succ k ih =>
    intro hk
    have w999132 : k < n := hk
    let a : Fin n := ⟨k, w999132⟩
    have hs := w063112.w523873 hU (Equiv.piSplitAt a fun i : Fin n => Γ i)
    obtain ⟨-, -, hI⟩ := (w250976 (E := Y k) (E' := fun ω (j : {j : Fin n // j ≠ a}) => Y j ω)).1 hs
    have hI' : w357961.w080701.Indep (Y k) (fun ω (i : Fin k) => Y i ω) := by
      refine hI.mono (fun ω ω' e => e) fun ω ω' e => funext fun i => ?_
      have := congrFun e ⟨⟨i, by omega⟩, fun h' => by
        have := congrArg Fin.val h'
        simp [a] at this
        omega⟩
      exact this
    have w188036 : w851296 E.w.W (fun ω (i : Fin (k + 1)) => Y i ω) =
        w851296 E.w.W (v908891 (Y k) (fun ω (i : Fin k) => Y i ω)) := by
      refine w715882 (fun ω ω' e => ?_) (fun ω ω' e => ?_)
      · have e' : (Y k ω, fun i : Fin k => Y i ω) = (Y k ω', fun i : Fin k => Y i ω') := e
        obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e'
        funext i
        obtain ⟨i, w802658⟩ := i
        rcases Nat.lt_succ_iff_lt_or_eq.1 w802658 with hi | hi
        · exact congrFun e2 ⟨i, hi⟩
        · subst hi
          exact e1
      · show (Y k ω, fun i : Fin k => Y i ω) = (Y k ω', fun i : Fin k => Y i ω')
        refine Prod.ext ?_ (funext fun i => ?_)
        · exact congrFun e ⟨k, by omega⟩
        · exact congrFun e ⟨i, by omega⟩
    rw [w188036, (w878789 hI').1, Finset.range_add_one, w032843.w665105 h Finset.notMem_range_self
      fun i hi => hm i (by simp at hi; omega), ih (by omega)]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : w541013 L}

theorem w718441 (F : E.w168529) {m : ℕ} (C : w131897 → Fin m)
    (hU : w369767 (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)))
    (hC : w704569 C (fun ω => (F.X.V ω, F.X.A ω)))
    (w320070 : w704569 (fun ω => (F.X.V ω, F.X.A ω)) (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))) :
    ∃ 𝒦 : Set E.w.W.M.F, w062227 𝒦 ∧ (∀ i < F.S.r, w851296 E.w.W (F.X.δ i) ∈ 𝒦) ∧
      (∀ i < F.S.r, w851296 E.w.W (F.X.H i) ∈ 𝒦) ∧ w851296 E.w.W C ∈ 𝒦 ∧
      (∀ j < F.S.r, w851296 E.w.W (fun ω => (F.X.δ j ω, F.X.H j ω)) = w851296 E.w.W (F.X.δ j) ⊞₂ w851296 E.w.W (F.X.H j)) ∧
      ∀ j < F.S.r, w851296 E.w.W (fun ω => ((fun i : Fin (j + 1) => F.X.δ i ω), ((fun i : Fin F.S.r => F.X.H i ω), C ω))) =
        w381257 (Finset.range (j + 1)) (fun i => w851296 E.w.W (F.X.δ i)) ⊞₂
          (w381257 (Finset.range F.S.r) (fun i => w851296 E.w.W (F.X.H i)) ⊞₂ w851296 E.w.W C) := by
  classical
  obtain ⟨w271445, hr⟩ : ∃ w271445, F.S.r = w271445 + 1 := ⟨F.S.r - 1, by have := F.S.w879364; omega⟩
  have hj0 : w271445 < F.S.r := by omega
  have u1 : w369767 (fun ω => (F.X.v163401 (w271445 + 1) ω, F.X.V ω, F.X.A ω)) := by
    refine w859778 (v349236.w785909.v949032.w541602 F.X) (fun ω ω' => ?_) ?_
    · simp only [Prod.mk.injEq]
      rw [w046107.w344230, w046107.w344230]
      exact and_congr (forall_congr' fun c => by rw [hr]) Iff.rfl
    · simp only [Fintype.card_prod]
      congr 1
      simp only [Fintype.card_fun, ZMod.card, hr]
  have w780697 : w369767 (fun ω => ((fun i : Fin (w271445 + 1) => F.X.δ i ω), F.X.V ω, F.X.A ω)) := by
    refine w859778 u1 (fun ω ω' => ⟨fun e => v349236.w785909.v873289.w169304 F.X w271445 hj0 ω ω' e,
      fun e => v349236.w785909.v873289.w305066 F.X w271445 hj0 ω ω' e⟩) ?_
    simp only [Fintype.card_prod]
    congr 1
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [← pow_mul, ← pow_mul, mul_comm]
  have w878171 : w369767 (fun ω => (F.X.V ω, F.X.A ω)) :=
    ((w250976 (E := F.X.v163401 (w271445 + 1)) (E' := fun ω => (F.X.V ω, F.X.A ω))).1 u1).2.1
  have w441061 : ∀ ω ω', (F.X.V ω, F.X.A ω) = (F.X.V ω', F.X.A ω') ↔
      ((fun j : Fin F.S.r => F.X.H j ω), C ω) = ((fun j : Fin F.S.r => F.X.H j ω'), C ω') :=
    fun ω ω' => ⟨fun e => Prod.ext (v349236.w785909.w673210.w943960 F.X ω ω' e) (hC ω ω' e),
      fun e => w320070 ω ω' e⟩
  have hcard := w921931 w878171 hU w441061
  have w991243 : w369767 (fun ω => ((fun i : Fin (w271445 + 1) => F.X.δ i ω), ((fun j : Fin F.S.r => F.X.H j ω), C ω))) := by
    refine w859778 w780697 (fun ω ω' => ⟨fun e => ?_, fun e => ?_⟩) ?_
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 ((w441061 ω ω').1 e2)
    · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 e
      exact Prod.ext e1 ((w441061 ω ω').2 e2)
    · simp only [Fintype.card_prod] at hcard ⊢
      rw [hcard]
  let Γ : Option (Fin (w271445 + 1) ⊕ Fin F.S.r) → Type := fun o => match o with
    | none => Fin m
    | some (Sum.inl _) => w778835 E.w.D F.S.P
    | some (Sum.inr j) => w778835 E.w.D (F.S.w997774 j)
  have : ∀ o, Fintype (Γ o) := fun o => match o with
    | none => inferInstanceAs (Fintype (Fin m))
    | some (Sum.inl _) => inferInstanceAs (Fintype (w778835 E.w.D F.S.P))
    | some (Sum.inr j) => inferInstanceAs (Fintype (w778835 E.w.D (F.S.w997774 j)))
  let X : ∀ o, w131897 → Γ o := fun o => match o with
    | none => C
    | some (Sum.inl i) => F.X.δ i
    | some (Sum.inr j) => F.X.H j
  let e2 : ((Fin (w271445 + 1) → w778835 E.w.D F.S.P) × ((j : Fin F.S.r) → w778835 E.w.D (F.S.w997774 j)) × Fin m) ≃
      ∀ o, Γ o :=
    { toFun := fun t o => match o with
        | none => t.2.2
        | some (Sum.inl i) => t.1 i
        | some (Sum.inr j) => t.2.1 j
      invFun := fun g => (fun i => g (some (Sum.inl i)), fun j => g (some (Sum.inr j)), g none)
      left_inv := fun t => rfl
      right_inv := fun g => by funext o; rcases o with _ | i | j <;> rfl }
  have hX : w369767 (fun ω o => X o ω) := by
    have h2 := w063112.w523873 w991243 e2
    convert h2 using 1
    funext ω o
    rcases o with _ | i | j <;> rfl
  obtain ⟨𝒦, h, hmem⟩ := w545372.w652383 (E := E) hX
  have w728815 : ∀ i < w271445 + 1, w851296 E.w.W (F.X.δ i) ∈ 𝒦 := fun i hi => hmem (some (Sum.inl ⟨i, hi⟩))
  have w403411 : ∀ i < F.S.r, w851296 E.w.W (F.X.H i) ∈ 𝒦 := fun i hi => hmem (some (Sum.inr ⟨i, hi⟩))
  have w906346 : w851296 E.w.W C ∈ 𝒦 := hmem none
  obtain ⟨w525843, -, hI⟩ := (w250976 (E := fun ω (i : Fin (w271445 + 1)) => F.X.δ i ω)
    (E' := fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω))).1 w991243
  obtain ⟨w774246, -, w280451⟩ := (w250976 (E := fun ω (j : Fin F.S.r) => F.X.H j ω) (E' := C)).1 hU
  have w016052 := w942965 (E := E) (fun i => F.X.δ i) w525843 h w728815
  have w816214 := w942965 (E := E) (fun i => F.X.H i) w774246 h w403411
  refine ⟨𝒦, h, fun i hi => w728815 i (by omega), w403411, w906346, fun j hj => ?_, fun j hj => ?_⟩
  · have hI1 : w357961.w080701.Indep (F.X.δ j) (F.X.H j) :=
      hI.mono (fun ω ω' e => congrFun e ⟨j, by omega⟩) (fun ω ω' e => congrFun (Prod.ext_iff.1 e).1 ⟨j, hj⟩)
    exact (w878789 hI1).1
  · have hI2 : w357961.w080701.Indep (fun ω (i : Fin (j + 1)) => F.X.δ i ω)
        (fun ω => ((fun j : Fin F.S.r => F.X.H j ω), C ω)) :=
      hI.mono (fun ω ω' e => funext fun i => congrFun e ⟨i, by omega⟩) (fun ω ω' e => e)
    refine ((w878789 hI2).1).trans ?_
    rw [w016052 (j + 1) (by omega)]
    congr 1
    refine ((w878789 w280451).1).trans ?_
    rw [w816214 F.S.r le_rfl]

end w920300.w541013.w928397.w944486

end
