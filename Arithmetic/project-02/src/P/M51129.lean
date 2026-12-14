import P.M99098
import P.M73608

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (v645707 w623087 w169362)

namespace w685675

variable {p : ℕ} [Fact p.Prime]

theorem w935860 {L : Type*} [w694147 L] (e : w357961.w560388.w033884 L) (x y : w560912 L) :
    dist (e • x) (e • y) = dist x y :=
  w560912.w327571 _ _ _ (w357961.w560388.w033884.w335579 e x y)

def w998301 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (d : ℤ) : Matrix Unit (A ⊕ B) ℤ :=
  Matrix.of fun _ x => (Pi.single (Sum.inr b) 1 : A ⊕ B → ℤ) x + d * (Pi.single (Sum.inl l) 1 : A ⊕ B → ℤ) x

theorem w411220 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} (b : B) (l : A) (d : ℤ)
    (Y : A ⊕ B → ZMod q) (u : Unit) :
    ∑ x, ((w998301 b l d u x : ℤ) : ZMod q) * Y x = Y (Sum.inr b) + d * Y (Sum.inl l) := by
  simp [w998301, add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem w508172 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ} [NeZero q]
    {Y : A ⊕ B → w131897 → ZMod q} (hY : w369767 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) :
    w369767 fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω := by
  let f : (A ⊕ B → ZMod q) →+ ZMod q :=
    { toFun := fun g => g (Sum.inr b) + d * g (Sum.inl l), map_zero' := by simp,
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
  have hf : Function.Surjective f := fun x => ⟨Pi.single (Sum.inr b) x, by simp [f]⟩
  exact hY.comp (w080701.w904530 f hf)

theorem w902985 {q : ℕ} [NeZero q] {E : w131897 → ZMod q} (hE : w369767 E) : w369767 fun ω (_ : Unit) => E ω := by
  let f : ZMod q →+ (Unit → ZMod q) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => ⟨g (), funext fun _ => rfl⟩
  exact hE.comp (w080701.w904530 f hf)

theorem w468377 {C : Type} (w : Matrix Unit C (v608917 p)) (x : C) (h : (w () x).coeff 0 ≠ 0) : w012146 w := by
  refine linearIndependent_unique_iff.2 fun e => h ?_
  exact congrFun e x

theorem w211881 {W : w080701.w630197 p} [NeZero p] {n : ℕ} {ζ : w745122 W n} {ξ : w672285 W n} {κ : ℝ}
    (rule : w970193 ζ ξ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Y : A ⊕ B → w131897 → ZMod (p ^ n)} (hY : w369767 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) (a : Unit × Fin n → ℝ≥0) :
    ξ Y ((w998301 b l d).map (Int.cast : ℤ → v608917 p)) a =
      ζ (fun _ : Unit => fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω) a := by
  have hU := w902985 (w508172 hY b l d)
  have e : (fun (u : Unit) ω => ∑ x, ((w998301 b l d u x : ℤ) : ZMod (p ^ n)) * Y x ω) =
      fun _ ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω :=
    funext fun u => funext fun ω => w411220 b l d (fun x => Y x ω) u
  have pull := rule.pull Y (w998301 b l d) (1 : Matrix Unit Unit (v608917 p)) a hY
    (by simpa only [w411220] using hU)
    (w468377 _ () (by simp))
  rw [e, Matrix.one_mul, rule.base _ a hU] at pull
  exact pull.symm

theorem w860223 {q : ℕ} {U X X' : w131897 → ZMod q} (hX : w080701.Loc X) (hX' : w080701.Loc X') (d : ℤ) :
    w080701.H (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) ≤ w080701.H fun ω => X ω - X' ω := by
  have e : (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) = fun ω => (d : ZMod q) * (X ω - X' ω) :=
    funext fun ω => by ring
  rw [e]
  exact w080701.w899499 ((hX.v908891 hX').w966344 fun ω ω' h => congrArg (fun x => x.1 - x.2) h)
    fun ω ω' h => congrArg (fun x => (d : ZMod q) * x) h

theorem w845286 {W : w080701.w630197 p} [NeZero p] {n : ℕ} {ζ : w745122 W n} {ξ : w672285 W n} {κ κ₁ : ℝ}
    {l : ℝ≥0} (rule : w970193 ζ ξ κ) (hz : w216828 ζ κ κ₁ l) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B] {Z Z' : A → w131897 → ZMod (p ^ n)} {V : B → w131897 → ZMod (p ^ n)}
    (hY : w369767 fun ω α => Sum.elim Z V α ω) (hY' : w369767 fun ω α => Sum.elim Z' V α ω) (b : B) (k : A) (d : ℤ)
    (j : Fin n) :
    dist (ξ (Sum.elim Z V) ((w998301 b k d).map (Int.cast : ℤ → v608917 p)) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) ((w998301 b k d).map (Int.cast : ℤ → v608917 p)) (Pi.single ((), j) 1)) ≤
      4 * l * √(w080701.H fun ω => Z k ω - Z' k ω) := by
  rw [w211881 rule hY, w211881 rule hY']
  refine (hz.mod _ _ _ (w508172 hY b k d) (w508172 hY' b k d)).trans ?_
  have w512847 : w080701.Loc fun ω => Z k ω := hY.1.w966344 fun ω ω' e => congrFun e (Sum.inl k)
  have hZ' : w080701.Loc fun ω => Z' k ω := hY'.1.w966344 fun ω ω' e => congrFun e (Sum.inl k)
  have hH := w860223 (U := V b) w512847 hZ' d
  have hs : ∑ i, (Pi.single ((), j) 1 : Unit × Fin n → ℝ≥0) ((), i) = 1 := by simp [Pi.single_apply]
  simp only [Sum.elim_inr, Sum.elim_inl, hs, NNReal.coe_one, mul_one]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH) (by positivity)

theorem w293996 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ) :
    w846462 b k c (0 : w080701.w702044 p) = (w998301 b k 0).map (Int.cast : ℤ → v608917 p) := by
  ext u x
  rcases x with x | x <;> simp [w846462, w998301, Pi.single_apply]

theorem w940433 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (k : A) (c : ℕ)
    (t : (w080701.w702044 p)ˣ) :
    w419834 (Sum.inr b) t (w846462 b k c (t : w080701.w702044 p)) = Matrix.of fun u x =>
      WittVector.teichmuller p (t : w080701.w702044 p) * (w998301 b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → v608917 p) u x := by
  ext u x
  rcases x with x | x <;> simp [w846462, w998301, w419834, Pi.single_apply] <;> split_ifs <;> simp [mul_comm]

end w685675

open w685675 w122698 in
theorem w082958 : w685675 := by
  intro w188591 p _ _ W n ζ ξ κ _ _ _ _ rule κ₁ l hz A B _ _ _ _ Z Z' V hY hY' w796801 b k c t j
  by_cases ht : t = 0
  · subst ht
    rw [w293996]
    exact w845286 rule hz hY hY' b k 0 j
  set w753228 : (w080701.w702044 p)ˣ := Units.mk0 t ht
  set r := (w998301 b k ((p : ℤ) ^ c)).map (Int.cast : ℤ → v608917 p)
  set a : Unit × Fin n → ℝ≥0 := Pi.single ((), j) 1
  obtain ⟨N, hN, hN'⟩ := w796801 b
  have w681908 : w012146 (w846462 b k c t) := w468377 _ (Sum.inr b) (by simp [w846462])
  have w908846 : w012146 r := w468377 _ (Sum.inr b) (by simp [r, w998301])
  have hu : ∀ _ : Unit, IsUnit (WittVector.teichmuller p t) := fun _ => w753228.isUnit.map (WittVector.teichmuller p)
  have scale : ∀ {Y : A ⊕ B → w131897 → ZMod (p ^ n)}, (w369767 fun ω α => Y α ω) →
      ξ Y (w419834 (Sum.inr b) w753228 (w846462 b k c t)) a = ξ Y r a := fun hY => by
    rw [show t = (w753228 : w080701.w702044 p) from rfl, w940433]
    exact rule.unit _ _ _ _ hY w908846 hu
  set T := fun D => w357961.w560388.w287216 (N.tor p D (w717125 D w753228))
  have w755041 : ∀ {Y : A ⊕ B → w131897 → ZMod (p ^ n)}, (w369767 fun ω α => Y α ω) →
      w849707 ζ ξ Y (Sum.inr b) N →
        ∃ e : ℝ, ∀ᶠ D in atTop, w623087 (T D • ξ Y (w846462 b k c t) a) (ξ Y r a) (e / (p : ℝ) ^ D) :=
    fun hY hN => by
      rw [← scale hY]
      exact hN.2 (w846462 b k c t) a w753228 w681908
  obtain ⟨c₁, h₁⟩ := w755041 hY hN
  obtain ⟨c₂, h₂⟩ := w755041 hY' hN'
  have w608561 : ∀ (y y' : W.M.F) (e : ℝ), 0 ≤ e → w623087 y y' e → dist y y' ≤ e :=
    fun y y' e he h => (w188591 p W.M fun _ => y).2.2 y y' e W.mass he h
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨D, w731726, w027689, w049386, w214590⟩ := (h₁.and (h₂.and ((w881325 (p := p) c₁ (half_pos hε)).and
    (w881325 (p := p) c₂ (half_pos hε))))).exists
  have d₁ := w608561 _ _ _ (half_pos hε).le (w731726.mono w049386)
  have d₂ := w608561 _ _ _ (half_pos hε).le (w027689.mono w214590)
  have bound := w845286 rule hz hY hY' b k ((p : ℤ) ^ c) j
  rw [← w935860 (T D)]
  rw [dist_comm] at d₂
  linarith [dist_triangle4 (T D • ξ (Sum.elim Z V) (w846462 b k c t) a) (ξ (Sum.elim Z V) r a) (ξ (Sum.elim Z' V) r a)
    (T D • ξ (Sum.elim Z' V) (w846462 b k c t) a)]

end w439130.w906888.w565755.v249888
