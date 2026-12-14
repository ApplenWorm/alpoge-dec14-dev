import P.M71539
import P.M33362
import P.M54853
import P.M41287
import P.M19389

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (v645707 w623087 w169362)

namespace w821288

variable {p : ℕ} {σ : Type} [DecidableEq σ]

section w406757
variable [Fact p.Prime]

def v779946 (α γ : σ) (y : v608917 p) : Matrix σ σ (v608917 p) := 1 + Matrix.single α γ y

theorem w762734 [Fintype σ] {α γ : σ} (w713276 : α ≠ γ) (x y : v608917 p) : v779946 α γ x * v779946 α γ y =
    v779946 α γ (x + y) := by
  simp only [v779946, add_mul, mul_add, one_mul, mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ w713276.symm, add_zero,
    Matrix.single_add]
  abel

theorem w582815 [Fintype σ] {α γ : σ} (w713276 : α ≠ γ) (y : v608917 p) : IsUnit (v779946 α γ y) :=
  IsUnit.of_mul_eq_one (v779946 α γ (-y)) (by
      rw [w762734 w713276, add_neg_cancel, v779946, Matrix.single_zero, add_zero])

theorem w733904 [Fintype σ] {w : Matrix σ σ (v608917 p)} (h : IsUnit w) : w012146 w := by
  have h' := h.map (WittVector.constantCoeff (p := p) (R := w080701.w702044 p)).mapMatrix
  have := Matrix.linearIndependent_rows_of_isUnit h'
  unfold w012146
  convert this using 1
  funext a l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem w121889 {α γ : σ} (w713276 : α ≠ γ) (y : v608917 p) :
    (1 : Matrix σ σ (v608917 p)).updateRow α
        (Pi.single α (1 : v608917 p) + y • (Pi.single γ (1 : v608917 p) : σ → v608917 p)) =
      v779946 α γ y := by
  refine Matrix.ext fun r c => ?_
  by_cases hr : r = α
  · subst hr
    by_cases hc : c = r
    · subst hc; simp [v779946, Matrix.updateRow_apply, w713276.symm]
    · by_cases hc' : c = γ
      · subst hc'; simp [v779946, Matrix.updateRow_apply, hc, Matrix.one_apply_ne w713276]
      · simp [v779946, Matrix.updateRow_apply, hc, hc', Ne.symm hc, Ne.symm hc']
  · simp [v779946, Matrix.updateRow_apply, hr, Ne.symm hr]

def w212652 (α γ : σ) (c : ℤ) : Matrix σ σ ℤ := 1 + Matrix.single α γ c

theorem w336548 (α γ : σ) (c : ℤ) :
    (w212652 α γ c).map (Int.cast : ℤ → v608917 p) = v779946 α γ (c : v608917 p) := by
  refine Matrix.ext fun r c => ?_
  simp only [w212652, v779946, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply]
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem w235518 [Fintype σ] {n : ℕ} (E : σ → w131897 → ZMod (p ^ n)) {α γ : σ} (w713276 : α ≠ γ)
    (c : ℕ) :
    (fun β ω => ∑ δ, ((w212652 α γ ((p : ℤ) ^ c)) β δ : ZMod (p ^ n)) * E δ ω) =
      Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ c * 1 * E γ ω) := by
  funext β ω
  by_cases hβ : β = α
  · subst hβ
    simp [w212652, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul,
        Finset.sum_add_distrib]
  · simp [w212652, hβ, Ne.symm hβ, Matrix.add_apply, Matrix.one_apply]

theorem w274713 {n : ℕ} (b : Fin n → ℝ≥0) {l l' : ℕ} (h : l ≤ l') : w499190 b l' ≤ w499190 b l := by
  unfold w499190
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | omega

def v811799 (γ : σ) (s : v608917 p) (w : Matrix σ σ (v608917 p)) : Matrix σ σ (v608917 p) :=
  Matrix.of fun r c => (if r = γ then s else 1) * w r c

theorem w273702 [Fintype σ] (γ : σ) {s : v608917 p} (hs : IsUnit s) {w : Matrix σ σ (v608917 p)}
    (hw : IsUnit w) :
    IsUnit (v811799 γ s w) := by
  have e : v811799 γ s w = Matrix.diagonal (fun r => if r = γ then s else 1) * w := by
    refine Matrix.ext fun r c => ?_
    simp [v811799, Matrix.diagonal_mul]
  rw [e]
  refine IsUnit.mul ((Matrix.isUnit_diagonal).2 (Pi.isUnit_iff.2 fun r => ?_)) hw
  split_ifs
  · exact hs
  · exact isUnit_one

theorem w161167 {α γ : σ} (w713276 : α ≠ γ) (t : (w080701.w702044 p)ˣ) (z : v608917 p) :
    w419834 γ t (v811799 γ (WittVector.teichmuller p
        ((t⁻¹ : (w080701.w702044 p)ˣ) : w080701.w702044 p)) (v779946 α γ z)) =
      v779946 α γ (z * WittVector.teichmuller p (t : w080701.w702044 p)) := by
  have ht : WittVector.teichmuller p (t : w080701.w702044 p) * WittVector.teichmuller p
      ((t⁻¹ : (w080701.w702044 p)ˣ) : w080701.w702044 p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [Units.val_inv_eq_inv_val] at ht
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr
      simp only [w419834, v811799, v779946, Matrix.of_apply, Matrix.add_apply,
          Matrix.single_apply, ite_true, w713276,
        false_and, ite_false, add_zero, Matrix.one_apply_eq, mul_one, Units.val_inv_eq_inv_val]
      exact ht
    · by_cases w468997 : r = α
      · subst w468997; simp [w419834, v811799, v779946, Matrix.single_apply, hr, mul_comm]
      · simp [w419834, v811799, v779946, Matrix.single_apply, hr, Ne.symm w468997,
            Matrix.one_apply_ne hr]
  · by_cases hr : r = γ
    · subst hr; simp [w419834, v811799, v779946, Matrix.single_apply, hc, Ne.symm hc,
          Matrix.one_apply_ne (Ne.symm hc)]
    · simp [w419834, v811799, v779946, Matrix.single_apply, hc, Ne.symm hc, hr]

theorem w997725 (γ : σ) (t : (w080701.w702044 p)ˣ) :
    w419834 γ t (1 : Matrix σ σ (v608917 p)) =
        v811799 γ (WittVector.teichmuller p (t : w080701.w702044 p)) 1 := by
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr; simp [w419834, v811799]
    · simp [w419834, v811799, hr, Matrix.one_apply_ne hr]
  · by_cases hr : r = c
    · subst hr; simp [w419834, v811799, hc]
    · simp [w419834, v811799, hc, Matrix.one_apply_ne hr]

end w406757

section Rule
variable [Fact p.Prime] [Fintype σ]
variable [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n} {ξ : w672285 W n}

theorem w510785 (hU : w915736 ξ) (E : σ → w131897 → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (γ : σ)
    {s : v608917 p}
    (hs : IsUnit s) {w : Matrix σ σ (v608917 p)} (hE : w369767 fun ω β => E β ω) (hw : IsUnit w) :
    ξ E (v811799 γ s w) a = ξ E w a :=
  hU E w a (fun r => if r = γ then s else 1) hE (w733904 hw) fun r => by
    split_ifs
    · exact hs
    · exact isUnit_one

theorem w793441 (lim : w521680) (hξ : w606012 ζ ξ) (hU : w915736 ξ) (a : σ × Fin n → ℝ≥0)
    {α γ : σ}
    (w713276 : α ≠ γ) (i : ℕ) (w378092 : ∀ m, w499190 (fun j => a (α, j)) (m + i) ≤ w499190 (fun j => a (γ, j)) m)
    (k : ℕ) :
    ∀ j, n ≤ j + k → ∀ (E : σ → w131897 → ZMod (p ^ n)) (χ : v608917 p), (w369767 fun ω β => E β ω) →
      ξ E (v779946 α γ ((p : v608917 p) ^ (i + j) * χ)) a = ζ E a := by
  induction k with
  | zero =>
    intro j hj E χ hE
    rw [hξ.congr E _ 1 a hE (w733904 (w582815 w713276 _)) ?_, hξ.base E a hE]
    intro r c
    have e : v779946 α γ ((p : v608917 p) ^ (i + j) * χ) r c - (1 : Matrix σ σ (v608917 p)) r c =
        Matrix.single α γ ((p : v608917 p) ^ (i + j) * χ) r c := by
      simp [v779946]
    rw [e, Matrix.single_apply]
    split_ifs
    · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
    · exact dvd_zero _
  | succ k ih =>
    intro j hj E χ hE
    obtain ⟨t, χ', hχ'⟩ := w320743 p 1 χ
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hχ'
    have hχ : χ = WittVector.teichmuller p (t 0) + p * χ' := by rw [← hχ']; ring1
    by_cases h0 : t 0 = 0
    · have e : (p : v608917 p) ^ (i + j) * χ = (p : v608917 p) ^ (i + (j + 1)) * χ' := by
        rw [hχ, h0, WittVector.teichmuller_zero]; ring1
      rw [e]
      exact ih (j + 1) (by omega) E χ' hE
    set u : (w080701.w702044 p)ˣ := Units.mk0 (t 0) h0
    set s : v608917 p := WittVector.teichmuller p ((u⁻¹ : (w080701.w702044 p)ˣ) : w080701.w702044 p)
    have w082701 : WittVector.teichmuller p (u : w080701.w702044 p) * s = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hs : IsUnit s := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact w082701)
    set z : v608917 p := (p : v608917 p) ^ (i + j) + (p : v608917 p) ^ (i + (j + 1)) * (χ' * s)
    have hz : z * WittVector.teichmuller p (u : w080701.w702044 p) = (p : v608917 p) ^ (i + j) * χ := by
      rw [hχ]
      have hts' := w082701
      simp only [u, Units.val_mk0] at hts'
      simp only [z, u, Units.val_mk0]
      linear_combination ((p : v608917 p) ^ (i + (j + 1)) * χ') * hts'
    have hF := w235518 (p := p) E w713276 (i + j)
    have w745764 : w369767 fun ω β => ∑ δ, ((w212652 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E
        δ ω := by
      have hF' : ∀ β ω, ∑ δ, ((w212652 α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω =
          Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ (i + j) * 1 * E γ ω) β ω :=
              fun β ω =>
        congrFun (congrFun hF β) ω
      simp only [hF']
      convert w550942.w440379 hE w713276 isUnit_one ((p : ZMod (p ^ n)) ^ (i + j) * 1) using 3
      simp [Function.update_apply]
    have w684102 : ∀ m, w499190 (fun l => a (α, l)) (m + (i + j)) ≤ w499190 (fun l => a (γ, l)) m := fun m =>
      (w274713 _ (by omega)).trans (w378092 m)
    have hmid : ξ E (v779946 α γ z) a = ζ E a := by
      have e : v779946 α γ z = v779946 α γ ((p : v608917 p) ^ (i + (j + 1)) * (χ' * s)) *
          (w212652 α γ ((p : ℤ) ^ (i + j))).map (Int.cast : ℤ → v608917 p) := by
        have hz' : (p : v608917 p) ^ (i + (j + 1)) * (χ' * s) +
            (((p : ℤ) ^ (i + j) : ℤ) : v608917 p) = z := by
          simp only [z]; push_cast; ring
        rw [w336548, w762734 w713276, hz']
      rw [e, ← hξ.pull E _ _ a hE w745764 (w733904 (w582815 w713276 _)),
        ih (j + 1) (by omega) _ (χ' * s) w745764, hF, hξ.w381272 E a α γ (i + j) 1 w713276 hE w684102]
    obtain ⟨N, -, hN⟩ := hξ.w208618 E γ hE
    have hA := hN (v811799 γ s (v779946 α γ z)) a u
        (w733904 (w273702 γ hs (w582815 w713276 z)))
    beta_reduce at hA
    rw [w161167 w713276, hz, w510785 hU E a γ hs hE (w582815 w713276 z),
        hmid] at hA
    have hB := hN (1 : Matrix σ σ (v608917 p)) a u (w733904 isUnit_one)
    beta_reduce at hB
    rw [w997725, w510785 hU E a γ (IsUnit.of_mul_eq_one _ w082701) hE isUnit_one,
      hξ.base E a hE] at hB
    exact (lim p W.M _).2.1 _ _ hA hB

end Rule

end w821288

open w821288 in
theorem w992848 : w821288 := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hξ _ hU σ _ _ E a α γ i χ w713276 hE w378092
  rw [w121889 w713276]
  simpa using w793441 lim hξ hU a w713276 i w378092 n 0 (by omega) E χ hE

end w439130.w906888.w565755.v249888

end

end

section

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

def w998301 {A B : Type} [DecidableEq A] [DecidableEq B] (b : B) (l : A) (d : ℤ) :
    Matrix Unit (A ⊕ B) ℤ :=
  Matrix.of fun _ x => (Pi.single (Sum.inr b) 1 : A ⊕ B → ℤ) x + d *
      (Pi.single (Sum.inl l) 1 : A ⊕ B → ℤ) x

theorem w411220 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ}
    (b : B) (l : A) (d : ℤ)
    (Y : A ⊕ B → ZMod q) (u : Unit) :
    ∑ x, ((w998301 b l d u x : ℤ) : ZMod q) * Y x = Y (Sum.inr b) + d * Y (Sum.inl l) := by
  simp [w998301, add_mul, Finset.sum_add_distrib, Pi.single_apply]

theorem w508172 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {q : ℕ}
    [NeZero q]
    {Y : A ⊕ B → w131897 → ZMod q} (hY : w369767 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ) :
    w369767 fun ω => Y (Sum.inr b) ω + d * Y (Sum.inl l) ω := by
  let f : (A ⊕ B → ZMod q) →+ ZMod q :=
    { toFun := fun g => g (Sum.inr b) + d * g (Sum.inl l), map_zero' := by simp,
      map_add' := fun _ _ => by simp only [Pi.add_apply]; ring }
  have hf : Function.Surjective f := fun x => ⟨Pi.single (Sum.inr b) x, by simp [f]⟩
  exact hY.comp (w080701.w904530 f hf)

theorem w902985 {q : ℕ} [NeZero q] {E : w131897 → ZMod q} (hE : w369767 E) : w369767 fun ω (_ : Unit) =>
    E ω := by
  let f : ZMod q →+ (Unit → ZMod q) :=
    { toFun := fun x _ => x, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hf : Function.Surjective f := fun g => ⟨g (), funext fun _ => rfl⟩
  exact hE.comp (w080701.w904530 f hf)

theorem w468377 {C : Type} (w : Matrix Unit C (v608917 p)) (x : C) (h : (w () x).coeff 0 ≠ 0) :
    w012146 w := by
  refine linearIndependent_unique_iff.2 fun e => h ?_
  exact congrFun e x

theorem w211881 {W : w080701.w630197 p} [NeZero p] {n : ℕ} {ζ : w745122 W n}
    {ξ : w672285 W n} {κ : ℝ}
    (rule : w970193 ζ ξ κ) {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {Y : A ⊕ B → w131897 → ZMod (p ^ n)} (hY : w369767 fun ω α => Y α ω) (b : B) (l : A) (d : ℤ)
    (a : Unit × Fin n → ℝ≥0) :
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

theorem w860223 {q : ℕ} {U X X' : w131897 → ZMod q} (hX : w080701.Loc X) (hX' : w080701.Loc X')
    (d : ℤ) :
    w080701.H (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) ≤ w080701.H fun ω =>
        X ω - X' ω := by
  have e : (fun ω => (U ω + d * X ω) - (U ω + d * X' ω)) = fun ω => (d : ZMod q) * (X ω - X' ω) :=
    funext fun ω => by ring
  rw [e]
  exact w080701.w899499 ((hX.v908891 hX').w966344 fun ω ω' h => congrArg (fun x => x.1 - x.2) h)
    fun ω ω' h => congrArg (fun x => (d : ZMod q) * x) h

theorem w845286 {W : w080701.w630197 p} [NeZero p] {n : ℕ} {ζ : w745122 W n}
    {ξ : w672285 W n} {κ κ₁ : ℝ}
    {l : ℝ≥0} (rule : w970193 ζ ξ κ) (hz : w216828 ζ κ κ₁ l) {A B : Type} [Fintype A]
        [DecidableEq A] [Fintype B]
    [DecidableEq B] {Z Z' : A → w131897 → ZMod (p ^ n)} {V : B → w131897 → ZMod (p ^ n)}
    (hY : w369767 fun ω α => Sum.elim Z V α ω) (hY' : w369767 fun ω α => Sum.elim Z' V α ω) (b : B)
    (k : A) (d : ℤ)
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
      WittVector.teichmuller p (t : w080701.w702044 p) * (w998301 b k ((p : ℤ) ^ c)).map
          (Int.cast : ℤ → v608917 p) u x := by
  ext u x
  rcases x with x | x <;> simp [w846462, w998301, w419834, Pi.single_apply] <;> split_ifs <;>
      simp [mul_comm]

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
  have hu : ∀ _ : Unit, IsUnit (WittVector.teichmuller p t) :=
      fun _ => w753228.isUnit.map (WittVector.teichmuller p)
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
  obtain ⟨D, w731726, w027689, w049386, w214590⟩ := (h₁.and
      (h₂.and ((w881325 (p := p) c₁ (half_pos hε)).and
    (w881325 (p := p) c₂ (half_pos hε))))).exists
  have d₁ := w608561 _ _ _ (half_pos hε).le (w731726.mono w049386)
  have d₂ := w608561 _ _ _ (half_pos hε).le (w027689.mono w214590)
  have bound := w845286 rule hz hY hY' b k ((p : ℤ) ^ c) j
  rw [← w935860 (T D)]
  rw [dist_comm] at d₂
  linarith [dist_triangle4 (T D • ξ (Sum.elim Z V) (w846462 b k c t) a) (ξ (Sum.elim Z V) r a)
      (ξ (Sum.elim Z' V) r a)
    (T D • ξ (Sum.elim Z' V) (w846462 b k c t) a)]

end w439130.w906888.w565755.v249888

end

end
