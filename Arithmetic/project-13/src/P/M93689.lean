import P.M60458

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w641170

variable {p : ℕ} [Fact p.Prime]

def w278056 {A : Type} (a b c d : v608917 p) (w : Matrix Bool A (v608917 p)) : Matrix Bool A (v608917 p) :=
  fun α l => if α then c * w false l + d * w true l else a * w false l + b * w true l

theorem w712048 {A : Type} (t : v608917 p) (w : Matrix Bool A (v608917 p)) :
    w019550 t w = w278056 1 t 0 1 w := by
  funext α l
  cases α <;> simp [w019550, w771942, w278056]

theorem w235460 {A : Type} {w : Matrix Bool A (v608917 p)} (hw : w012146 w) {a b c d : v608917 p}
    (h : IsUnit (a * d - b * c)) : w012146 (w278056 a b c d w) := by
  have h0 : a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0 ≠ 0 := by
    have := (h.map (WittVector.constantCoeff (p := p) (R := w080701.w702044 p))).ne_zero
    simpa [map_sub, map_mul] using this
  unfold w012146 at hw ⊢
  rw [Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have key := hw (fun α => if α then g true * d.coeff 0 + g false * b.coeff 0
      else g true * c.coeff 0 + g false * a.coeff 0) (by
    funext l
    have := congr_fun hg l
    simp only [Fintype.sum_bool, w278056, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, ite_true, Bool.false_eq_true, ite_false] at this ⊢
    linear_combination this)
  have w456038 := key true
  have w475049 := key false
  simp only [ite_true, Bool.false_eq_true, ite_false] at w456038 w475049
  intro α
  cases α
  · have e : g false * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination d.coeff 0 * w475049 - c.coeff 0 * w456038
    exact (mul_eq_zero.mp e).resolve_right h0
  · have e : g true * (a.coeff 0 * d.coeff 0 - b.coeff 0 * c.coeff 0) = 0 := by
      linear_combination a.coeff 0 * w456038 - b.coeff 0 * w475049
    exact (mul_eq_zero.mp e).resolve_right h0

variable {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n} {ξ : w672285 W n} {κ : ℝ}
  {A : Type} [Fintype A] [DecidableEq A] {Z : A → w131897 → ZMod (p ^ n)}

theorem w397154 (hξ : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω))
    {M M' : Matrix Bool A (v608917 p)}
    (hM : w012146 M) (a : Bool × Fin n → ℝ≥0) (α γ : Bool) (χ : v608917 p) (hαγ : α ≠ γ)
    (w378092 : ∀ m, w499190 (fun i => a (α, i)) m ≤ w499190 (fun i => a (γ, i)) m)
    (hM' : M' = M.updateRow α (M α + χ • M γ)) : ξ Z M a = ξ Z M' a := by
  subst hM'
  have := hξ.w381272 Z M a α γ 0 χ hαγ w512847 hM (fun m => by simpa using w378092 m)
  simpa only [pow_zero, one_mul] using this.symm

theorem w300615 (hξ : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω))
    {M M' : Matrix Bool A (v608917 p)}
    (hM : w012146 M) (a : Bool × Fin n → ℝ≥0) (u : Bool → v608917 p) (hu : ∀ α, IsUnit (u α))
    (hM' : M' = Matrix.of fun α l => u α * M α l) : ξ Z M' a = ξ Z M a := by
  subst hM'
  exact hξ.unit Z M a u w512847 hM hu

theorem w372332 (j : Fin n) (m : ℕ) :
    w499190 (fun i => w685963 j (true, i)) m ≤ w499190 (fun i => w685963 j (false, i)) m := by
  have hr : w499190 (fun i => w685963 j (false, i)) m = if m ≤ (j : ℕ) then 1 else 0 := by
    unfold w499190 w685963
    rw [Fintype.sum_eq_single j (fun i hi => by simp [hi])]
    simp
  rw [hr]
  unfold w499190 w685963
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero (fun i _ => by simp; omega)]
    exact zero_le
  · rw [Fintype.sum_eq_single (⟨(j : ℕ) - 1, by have := j.isLt; omega⟩ : Fin n) (fun i hi => ?_)]
    · simp only
      split_ifs <;> first | rfl | exact zero_le | omega
    · have : (i : ℕ) + 1 ≠ j := fun h => hi (Fin.ext (by simp; omega))
      simp [this]

theorem w825816 (hξ : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω))
    {w : Matrix Bool A (v608917 p)}
    (hw : w012146 w) (j : Fin n) {N N' : v608917 p} (h : IsUnit (N' - N)) :
    ξ Z (w019550 N w) (w685963 j) = ξ Z (w278056 1 N 1 N' w) (w685963 j) := by
  set χ : v608917 p := ↑h.unit⁻¹
  have hχ : χ * (N' - N) = 1 := h.val_inv_mul
  have w070970 : IsUnit χ := h.unit⁻¹.isUnit
  rw [w712048]
  calc ξ Z (w278056 1 N 0 1 w) (w685963 j) = ξ Z (w278056 1 N χ (χ * N') w) (w685963 j) :=
        w397154 (M := w278056 1 N 0 1 w) hξ w512847 (w235460 hw (by simp)) _ true false χ
            (by decide)
          (w372332 j) (by
            funext α l
            cases α
            · simp [w278056, Matrix.updateRow_apply]
            · simp [w278056, Matrix.updateRow_apply]
              linear_combination (w true l) * hχ)
    _ = ξ Z (w278056 1 N 1 N' w) (w685963 j) :=
        w300615 (M := w278056 1 N 1 N' w) hξ w512847
            (w235460 hw (by convert h using 1; ring)) _ (fun α => if α then χ else 1)
          (fun α => by cases α <;> simp [w070970])
          (by
            funext α l
            cases α
            · simp [w278056]
            · simp [w278056]
              ring)

theorem w064002 (hξ : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω))
    {w : Matrix Bool A (v608917 p)}
    {N N' : v608917 p} (hM : w012146 (w278056 1 N 1 N' w)) (a : Bool × Fin n → ℝ≥0) :
    ξ Z (w278056 1 N' 1 N w) a = ξ Z (w278056 1 N 1 N' w) fun q => a (!q.1, q.2) := by
  have e := hξ.sub Z (w278056 1 N 1 N' w) ⟨(! ·), Bool.not_injective⟩
      (fun q => a (!q.1, q.2)) w512847 hM
    (fun q hq => absurd ⟨!q.1, by simp⟩ hq)
  rw [e]
  have hsub : (w278056 1 N 1 N' w).submatrix (⟨(! ·), Bool.not_injective⟩ : Bool ↪ Bool) id =
      w278056 1 N' 1 N w := by
    funext α l
    cases α <;> simp [w278056]
  rw [hsub]
  congr 1
  funext q
  simp

theorem w119548 (j : Fin n) :
    (w685963 j + fun q => w685963 j (!q.1, q.2)) = w176423 j := by
  funext q
  rcases q with ⟨α, i⟩
  cases α <;> simp [w685963, w176423, add_comm]

theorem w506307 (hξ : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω))
    {w : Matrix Bool A (v608917 p)}
    (hw : w012146 w) (j : Fin n) {N N' : v608917 p} (h : IsUnit (N' - N)) (s : v608917 p) :
    ξ Z (w278056 1 N 1 N' w) (w176423 j) = ξ Z (w019550 s w) (w176423 j) := by
  rw [w712048]
  calc ξ Z (w278056 1 N 1 N' w) (w176423 j) = ξ Z (w278056 1 N 0 (N' - N) w) (w176423 j) :=
        w397154 (M := w278056 1 N 1 N' w) hξ w512847
            (w235460 hw (by convert h using 1; ring)) _ true
          false (-1) (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [w278056, Matrix.updateRow_apply]
            · simp [w278056, Matrix.updateRow_apply]
              ring)
    _ = ξ Z (w278056 1 N 0 1 w) (w176423 j) :=
        w300615 (M := w278056 1 N 0 1 w) hξ w512847 (w235460 hw (by simp)) _
          (fun α => if α then N' - N else 1) (fun α => by cases α <;> simp [h]) (by
            funext α l
            cases α
            · simp [w278056]
            · simp [w278056])
    _ = ξ Z (w278056 1 s 0 1 w) (w176423 j) :=
        w397154 (M := w278056 1 N 0 1 w) hξ w512847
            (w235460 hw (by simp)) _ false true (s - N)
          (by decide) (fun _ => le_rfl) (by
            funext α l
            cases α
            · simp [w278056, Matrix.updateRow_apply]
              ring
            · simp [w278056, Matrix.updateRow_apply])

end w641170

open w641170 in
theorem w691806 : w641170 := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z w j N N' s w512847 hw h
  have h' : IsUnit (N' - N) := by simpa using h.neg
  have hM : w012146 (w278056 1 N 1 N' w) := w235460 hw (by convert h' using 1; ring)
  rw [w825816 hξ w512847 hw j h', w825816 hξ w512847 hw j h, w064002 hξ w512847 hM,
      ← hξ.add Z _ _ _ w512847 hM,
    w119548, w506307 hξ w512847 hw j h' s]

end w439130.w906888.w565755.w569116

end

end

section

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

private theorem w862840 {p : ℕ} [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) {k : ℕ}
    {N : Fin (k + 2) → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N)
    (a b : W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    v568159 p N (Fin.cons a (Fin.cons b 0) : Fin (k + 2) → W.M.F) s = a ⊞₂ b := by
  classical
  have w254759 : N 0 ≠ N 1 := hN.ne (by simp)
  unfold v568159
  refine (w080701.w144377 p _ s (N := {N 0, N 1}) ?_ ?_).trans ?_
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl <;> exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  · intro w hw hw'
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hw
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw'
    rw [hN.extend_apply]
    refine Fin.cases (fun h => absurd rfl h.1) (fun i h => ?_) v hw'
    exact Fin.cases (fun h' => absurd rfl h'.2) (fun j _ => rfl) i h
  · refine (w080701.w357515 p _ s w254759).trans ?_
    rw [hN.extend_apply, hN.extend_apply]
    rfl

private theorem w102576 {p : ℕ} [Fact p.Prime] [NeZero p] (W : w080701.w630197 p) {k : ℕ}
    {N : Fin k → OnePoint (AlgebraicClosure (ZMod p))} (hN : Function.Injective N)
    (z z' : Fin k → W.M.F)
    (s : OnePoint (AlgebraicClosure (ZMod p))) :
    dist (v568159 p N z s) (v568159 p N z' s) ≤ ∑ v, dist (z v) (z' v) := by
  classical
  unfold v568159
  refine (w080701.w228926 p _ _ _ s).trans_eq ?_
  rw [Finset.sum_image hN.injOn]
  simp only [hN.extend_apply]

theorem w514070 : w910544 := by
  intro p _ _ W k N u s hN
  have hK : Function.Injective (fun v => w910115 (N v : ZMod p)) := fun v w h =>
    hN ((algebraMap (ZMod p) (AlgebraicClosure (ZMod p))).injective (OnePoint.coe_injective h))
  set u' : Fin (k + 2) → W.M.F := Fin.cons (u 0) (Fin.cons (u 1) 0)
  have w286148 := w862840 W hK (u 0) (u 1) (w356867 s)
  calc dist (v568159 p (fun v => w910115 (N v : ZMod p)) u (w356867 s)) (u 0 ⊞₂ u 1)
      = dist (v568159 p (fun v => w910115 (N v : ZMod p)) u (w356867 s))
          (v568159 p (fun v => w910115 (N v : ZMod p)) u' (w356867 s)) := by rw [w286148]
    _ ≤ ∑ v, dist (u v) (u' v) := w102576 W hK u u' _
    _ = ∑ v : Fin k, w903466.w225675 (u v.succ.succ) := by
      simp [Fin.sum_univ_succ, u', w903466.w225675]

end w439130.w906888.w565755.w569116

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.w569116
open w357961 w357961.w075803 w903466 w439130.w906888

namespace w524236

variable {p : ℕ} [Fact p.Prime] {A : Type}

theorem w912958 (t : v608917 p) (w : Matrix Bool A (v608917 p)) (α : Bool) (l : A) :
    (w019550 t w α l).coeff 0 =
      (w α l).coeff 0 + if α = false then t.coeff 0 * (w true l).coeff 0 else 0 := by
  cases α <;> simp [w019550, w771942, WittVector.add_coeff_zero, WittVector.mul_coeff_zero]

theorem w449766 (t : v608917 p) {w : Matrix Bool A (v608917 p)} (hw : w012146 w) :
    w012146 (w019550 t w) := by
  unfold w012146 at *
  rw [Fintype.linearIndependent_iff] at *
  intro g hg
  have key := hw (fun α => if α then g true + g false * t.coeff 0 else g false) (by
    rw [Fintype.sum_bool] at hg ⊢
    funext l
    have e := congrFun hg l
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        w912958] at e ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, add_zero] at e ⊢
    linear_combination e)
  have h0 : g false = 0 := by simpa using key false
  have h1 : g true = 0 := by simpa [h0] using key true
  intro i
  cases i <;> assumption

theorem w930013 {a b : ℤ} (h : (a : ZMod p) ≠ (b : ZMod p)) :
    IsUnit ((a : v608917 p) - (b : v608917 p)) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  rw [← WittVector.constantCoeff_apply, map_sub, map_intCast, map_intCast]
  intro e
  apply h
  have e' : algebraMap (ZMod p) (w080701.w702044 p) (a : ZMod p) =
      algebraMap (ZMod p) (w080701.w702044 p) (b : ZMod p) := by
    simpa [sub_eq_zero] using e
  exact (algebraMap (ZMod p) (w080701.w702044 p)).injective e'

end w524236

open w524236

theorem w669697 : w524236 := by
  intro w254772 w501723 w740395 w941219 w275426 p _ _ W n ζ ξ κ _ _ _ _ w736285 w686387 A _ _ Z w j k N c s w512847 hw
      hinj hunit
    hc0 hc1 hcle
  show dist (v568159 p (fun v => w910115 (N v : ZMod p))
      (fun v => c v • ξ Z (w019550 (N v : v608917 p) w) (w685963 j))
      (w356867 s)) ((∑ v, c v) • ξ Z (w019550 s w) (w685963 j)) ≤ √(2 * κ)
  have hframe : ∀ t : v608917 p, w012146 (w019550 t w) := fun t => w449766 t hw
  have w254702 : ∀ v, w225675 (ξ Z (w019550 (N v : v608917 p) w) (w685963 j)) =
      w225675 (ξ Z (w019550 s w) (w685963 j)) := by
    intro v
    have h1 := (w501723 p W n ζ ξ κ w736285 Z (w019550 (N v : v608917 p) w) j w512847 (hframe _)).1
    have h2 := (w501723 p W n ζ ξ κ w736285 Z (w019550 s w) j w512847 (hframe s)).1
    exact (pow_left_inj₀ (w903466.w603083 _) (w903466.w603083 _) two_ne_zero).1 (h1.trans h2.symm)
  obtain ⟨-, g2, w731638⟩ := w501723 p W n ζ ξ κ w736285 Z (w019550 s w) j w512847 (hframe s)
  have w713276 : (N 0 : ZMod p) ≠ (N 1 : ZMod p) := fun e => by
    have := congrArg Fin.val (hinj e)
    simp at this
  have w286148 := w254772 p W n ζ ξ κ w736285 Z w j (N 0) (N 1) s w512847 hw (w930013 w713276)
  have w048269 := w275426 p W k N (fun v =>
      c v • ξ Z (w019550 (N v : v608917 p) w) (w685963 j)) s hinj
  simp only [hc0, hc1, one_smul, w286148, w903466.w889675, w254702] at w048269
  rw [← Finset.sum_mul] at w048269
  have w459568 := w941219 p W n ζ ξ κ w736285 w686387 Z w j (k + 2) N c s w512847 hw hinj hunit hcle
  have hsum : ∑ v, c v = (∑ v : Fin k, c v.succ.succ) + 2 := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.succ_zero_eq_one, hc0, hc1]
    ring
  have w591984 : ∑ v, (c v : ℝ) = ((∑ v : Fin k, c v.succ.succ : ℝ≥0) : ℝ) + 2 := by
    rw [← NNReal.coe_sum, hsum]
    push_cast
    ring
  rw [w591984] at w459568
  rw [hsum]
  exact w740395 p W _ _ _ _ κ w459568 (by exact_mod_cast w048269) g2 w731638

end w439130.w906888.w565755.w569116

end

end
