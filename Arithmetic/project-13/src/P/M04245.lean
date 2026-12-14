import P.M63128
import P.M11445
import P.M93689
import P.M60458

open Filter
open scoped NNReal BigOperators OnePoint
noncomputable section
open w357961 w357961.w075803 w903466 w357961.w560388 w357961.w080701

open w357961 w357961.w075803 w903466 w357961.w560388 w357961.w080701

namespace w439130.w906888.w565755.w569116.w639570

section w532075
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : w080701.w630197 p} {n : ℕ} {ζ : w745122 W n}
  {ξ : w672285 W n}
  {κ : ℝ} {A : Type} [Fintype A] [DecidableEq A] (Z : A → w131897 → ZMod (p ^ n)) (α γ : A) (j : Fin n)

def w701434 : Unit × Bool → w131897 → ZMod (p ^ n) := fun x => if x.2 then Z γ else Z α

variable {Z α γ j}

omit [Fact p.Prime] in
theorem w590648 (w512847 : w369767 (fun ω α => Z α ω)) (h : α ≠ γ) :
    w369767 (fun ω x => w701434 Z α γ x ω) := by
  let f : (A → ZMod (p ^ n)) →+ (Unit × Bool → ZMod (p ^ n)) :=
    AddMonoidHom.pi fun x => Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (if x.2 then γ else α)
  have hf : Function.Surjective f := fun c =>
    ⟨fun a => if a = α then c ((), false) else c ((), true), by
      funext x
      rcases x with ⟨⟨⟩, b⟩
      cases b <;> simp [f, Ne.symm h]⟩
  convert w512847.comp (w904530 f hf) using 1
  funext ω x
  rcases x with ⟨⟨⟩, b⟩
  cases b <;> simp [f, w701434]

omit [NeZero p] in
theorem w837729 (h : α ≠ γ) (z : v608917 p) :
    w012146 (w470101 α γ z (1 : Matrix A A (v608917 p))) := by
  have e : (fun a l => ((w470101 α γ z (1 : Matrix A A (v608917 p))) a l).coeff 0) =
      Matrix.transvection α γ (z.coeff 0) := by
    funext a l
    simp only [w470101, w771942, Matrix.transvection, Finset.univ_unique, Finset.sum_singleton]
    rw [← WittVector.constantCoeff_apply]
    simp only [Matrix.one_apply, Matrix.single_apply, Matrix.add_apply]
    rw [map_add]
    split_ifs <;> simp_all [WittVector.constantCoeff_apply]
  unfold w012146
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero
      (by rw [Matrix.det_transvection_of_ne _ _ h]; exact one_ne_zero)

def w078414 (γ : A) (j : Fin n) : A × Fin n → ℝ≥0 :=
  fun x => if x.1 = γ ∧ (x.2 : ℕ) + 1 = j then 1 else 0

omit [NeZero p] in
theorem w980481 : w012146 (1 : Matrix A A (v608917 p)) := by
  have e : (fun a l => ((1 : Matrix A A (v608917 p)) a l).coeff 0) = (1 : Matrix A A (w702044 p)) := by
    funext a l
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  unfold w012146
  rw [e]
  exact Matrix.linearIndependent_rows_of_det_ne_zero (by rw [Matrix.det_one]; exact one_ne_zero)

omit [NeZero p] in
theorem w431916 (z : v608917 p) : w012146 (w442346 () z) := by
  unfold w012146
  rw [linearIndependent_unique_iff]
  intro e
  have := congrFun e ((), false)
  simp [w442346] at this

omit [Fintype A] in
theorem w229922 : w646265 α γ j = Pi.single (α, j) 1 + w078414 γ j := by
  funext x
  rcases x with ⟨a, i⟩
  simp only [w646265, w078414, Pi.add_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases h1 : a = α ∧ i = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp
  · simp only [h1, ↓reduceIte, zero_add]

theorem w334709 (fr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : v608917 p) :
    ξ Z (w470101 α γ z 1) (w646265 α γ j) =
      ξ (w701434 Z α γ) (w442346 () z) (Pi.single ((), j) 1) ⊞₂ ξ Z 1 (w078414 γ j) := by
  have hw := w837729 h z
  rw [w229922, fr.add _ _ _ _ w512847 hw]
  let w430405 : Unit ↪ A := ⟨fun _ => α, fun _ _ _ => rfl⟩
  let w514469 : Unit ↪ A := ⟨fun _ => γ, fun _ _ _ => rfl⟩
  have w132190 : ∀ u, w430405 u = α := fun _ => rfl
  have w809444 : ∀ u, w514469 u = γ := fun _ => rfl
  have s1 := fr.sub Z (w470101 α γ z 1) w430405 (Pi.single (α, j) 1) w512847 hw fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have s2 := fr.sub Z (w470101 α γ z 1) w514469 (w078414 γ j) w512847 hw fun q hq => by
    simp only [w078414]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  have w624511 := fr.sub Z 1 w514469 (w078414 γ j) w512847 w980481 fun q hq => by
    simp only [w078414]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), e.1.symm⟩ hq
  let L : Matrix (Unit × Bool) A ℤ := fun x a => if a = (if x.2 then γ else α) then 1 else 0
  have hL : w701434 Z α γ = fun x ω => ∑ β, (L x β : ZMod (p ^ n)) * Z β ω := by
    funext x ω
    rcases x with ⟨_, b⟩
    cases b <;> simp [L, w701434]
  have pl := fr.pull Z L (w442346 () z) (Pi.single ((), j) 1) w512847 (by
    convert w590648 w512847 h using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) (w431916 z)
  rw [← hL] at pl
  rw [s1, s2, w624511, pl]
  congr 1
  · congr 1
    · funext u l
      simp [w132190, w470101, w771942, w442346, Matrix.mul_apply, L, Fintype.sum_prod_type,
          Matrix.one_apply,
        Matrix.map]
      by_cases hl : l = α
      · simp [hl, h, Ne.symm h]
      · by_cases hg : l = γ
        · simp [hg, h, Ne.symm h]
        · simp [hl, hg, Ne.symm hl, Ne.symm hg]
    · funext q
      rcases q with ⟨⟨⟩, i⟩
      simp [w132190, Pi.single_apply]
  · congr 1
    funext u l
    simp [w809444, w470101, w771942, Matrix.one_apply, h]

omit [Fintype A] in
theorem w836365 (h : α ≠ γ) (m : ℕ) :
    w075803.w499190 (fun i => w646265 α γ j (α, i)) (m + 1) ≤
        w075803.w499190 (fun i => w646265 α γ j (γ, i)) m := by
  have hα : ∀ i, w646265 α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [w646265, h]
  have hγ : ∀ i, w646265 α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [w646265, Ne.symm h]
  unfold w075803.w499190
  simp only [hα, hγ]
  by_cases hm : m + 1 ≤ (j : ℕ)
  · rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
    simp only [hm, ↓reduceIte]
    have hj : (j : ℕ) - 1 < n := by omega
    refine le_trans ?_ (Finset.single_le_sum (f := fun i : Fin n => if m ≤ (i : ℕ) then
      (if (i : ℕ) + 1 = j then (1 : ℝ≥0) else 0) else 0) (fun _ _ => zero_le)
          (Finset.mem_univ ⟨(j : ℕ) - 1, hj⟩))
    simp only
    simp only [show m ≤ (j : ℕ) - 1 by omega, show (j : ℕ) - 1 + 1 = j by omega, ↓reduceIte,
                                                                            le_refl]
  · rw [Finset.sum_eq_zero fun i _ => ?_]
    · exact zero_le
    by_cases hi : i = j
    · subst hi
      simp [hm]
    · simp [hi]

theorem w631988 (fr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : v608917 p) :
    ξ Z (w470101 α γ z 1) (w646265 α γ j) =
      ξ Z (w470101 α γ (WittVector.teichmuller p (z.coeff 0)) 1) (w646265 α γ j) := by
  set t := WittVector.teichmuller p (z.coeff 0)
  have w441061 : z - t ∈ RingHom.ker (WittVector.constantCoeff (p := p) (R := w702044 p)) := by
    rw [RingHom.mem_ker, map_sub, WittVector.constantCoeff_apply, WittVector.constantCoeff_apply]
    simp [t]
  rw [WittVector.ker_constantCoeff, Ideal.mem_span_singleton'] at w441061
  obtain ⟨χ, hχ⟩ := w441061
  have e : w470101 α γ z (1 : Matrix A A (v608917 p)) =
      (w470101 α γ t (1 : Matrix A A (v608917 p))).updateRow α
      (w470101 α γ t (1 : Matrix A A (v608917 p)) α +
          ((p : v608917 p) ^ 1 * χ) • w470101 α γ t 1 γ) := by
    funext a l
    by_cases ha : a = α
    · subst ha
      simp [w470101, w771942, Matrix.updateRow_self, Matrix.one_apply, h]
      have hz : z = t + (p : v608917 p) * χ := by linear_combination (-1 : v608917 p) * hχ
      rw [hz]
      split_ifs <;> ring
    · simp [w470101, w771942, Matrix.updateRow_ne ha, Ne.symm ha]
  rw [e, fr.w381272 Z _ _ α γ 1 χ h w512847 (w837729 h t) (w836365 h)]

theorem w453227 (fr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω)) (a : A) (i : Fin n) :
    ζ (fun _ : Unit => Z a) (Pi.single ((), i) 1) = ξ Z 1 (Pi.single (a, i) 1) := by
  have hu : w369767 (fun ω (_ : Unit) => Z a ω) :=
    w512847.comp (w904530 (AddMonoidHom.pi fun _ : Unit =>
        Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) a)
      fun c => ⟨fun _ => c (), rfl⟩)
  let L : Matrix Unit A ℤ := fun _ l => if l = a then 1 else 0
  have hL : (fun (_ : Unit) ω => Z a ω) = fun u ω => ∑ β, (L u β : ZMod (p ^ n)) * Z β ω := by
    funext u ω
    simp [L]
  let ia : Unit ↪ A := ⟨fun _ => a, fun _ _ _ => rfl⟩
  have hia : ∀ u, ia u = a := fun _ => rfl
  have w582664 := fr.sub Z 1 ia (Pi.single (a, i) 1) w512847 w980481 fun q hq => by
    simp only [Pi.single_apply]
    exact ite_eq_right_iff.2 fun e => absurd ⟨(), by rw [e]; rfl⟩ hq
  have pl := fr.pull Z L 1 (Pi.single ((), i) 1) w512847 (by
    convert hu using 3 with ω x
    exact (congrFun (congrFun hL x) ω).symm) w980481
  rw [← hL] at pl
  rw [← fr.base _ _ hu, pl, w582664]
  congr 1
  · funext u l
    simp [hia, Matrix.one_apply, L, Matrix.map, eq_comm]
  · funext q
    rcases q with ⟨⟨⟩, k⟩
    simp [hia, Pi.single_apply]

def w549251 (α γ : A) (j : Fin n) : A × Fin n → ℝ≥0 := w646265 γ α j

omit [Fintype A] in
theorem w930104 (a : A) (hj : (j : ℕ) = 0) : w078414 a j = 0 := by
  funext x
  simp [w078414, hj]

omit [Fintype A] in
theorem w093602 (a : A) {k : ℕ} (hk : (j : ℕ) = k + 1) :
    w078414 a j = Pi.single (a, ⟨k, by omega⟩) 1 := by
  funext x
  rcases x with ⟨l, i⟩
  simp only [w078414, Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, hk]
  congr 1
  simp only [eq_iff_iff, and_congr_right_iff]
  intro
  omega

theorem w755798 (fr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω)) :
    ξ Z 1 (0 : A × Fin n → ℝ≥0) = 0 := by
  have := fr.smul Z 1 0 (0 : A × Fin n → ℝ≥0) w512847 w980481
  rwa [zero_smul, w903466.v720974] at this

def w447114 (κ : ℝ) (a b : A × Fin n → ℝ≥0) : ℝ := ∑ x, ∑ y, (a x : ℝ) * v376252 A n κ x y * b y

theorem w541666 (a a' c : A × Fin n → ℝ≥0) : w447114 κ (a + a') c =
    w447114 κ a c + w447114 κ a' c := by
  simp only [w447114, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]

theorem w421319 (a c c' : A × Fin n → ℝ≥0) : w447114 κ a (c + c') =
    w447114 κ a c + w447114 κ a c' := by
  simp only [w447114, Pi.add_apply, NNReal.coe_add, mul_add, Finset.sum_add_distrib]

theorem w748682 (c : A × Fin n → ℝ≥0) : w447114 κ 0 c = 0 := by simp [w447114]

theorem w262932 (a : A × Fin n → ℝ≥0) : w447114 κ a 0 = 0 := by simp [w447114]

theorem w797059 (x y : A × Fin n) : w447114 κ (Pi.single x 1) (Pi.single y 1) =
    v376252 A n κ x y := by
  simp only [w447114, Pi.single_apply, apply_ite NNReal.toReal, NNReal.coe_one, NNReal.coe_zero,
      ite_mul, one_mul,
    zero_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem w011121 (fr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω)) (h : α ≠ γ) :
    w530770 (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (w646265 α γ j)) = ((j : ℕ) + 1) * κ ∧
    w530770 (ξ Z 1 (Pi.single (α, j) 1)) (ξ Z 1 (w549251 α γ j)) = (j : ℕ) * κ ∧
    w225675 (ξ Z 1 (w646265 α γ j)) ^ 2 = (2 * (j : ℕ) + 1) * κ := by
  rw [← w206583, fr.gram _ _ _ _ w512847 w980481, fr.gram _ _ _ _ w512847 w980481,
      fr.gram _ _ _ _ w512847 w980481]
  change w447114 κ _ _ = _ ∧ w447114 κ _ _ = _ ∧ w447114 κ _ _ = _
  rw [w549251, w229922, w229922]
  simp only [w541666, w421319, w797059]
  by_cases hj : (j : ℕ) = 0
  · simp only [w930104 _ hj, w748682, w262932, v376252, hj]
    simp [h]
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    simp only [w093602 _ hk, w797059, v376252, hk]
    simp [h, Ne.symm h]
    ring

def w282036 (α γ : A) : Matrix Bool A (v608917 p) :=
  fun b l => (1 : Matrix A A (v608917 p)) (if b then γ else α) l

def w379551 (h : α ≠ γ) : Bool ↪ A :=
  ⟨fun b => if b then γ else α, fun b b' e => by cases b <;> cases b' <;> simp_all [Ne.symm h]⟩

omit [Fintype A] [DecidableEq A] in
theorem w416787 (h : α ≠ γ) (b : Bool) : w379551 h b = if b then γ else α := rfl

omit [NeZero p] [Fintype A] in
theorem w646409 (h : α ≠ γ) (z : v608917 p) :
    w019550 z (w282036 α γ) = (w470101 α γ z (1 : Matrix A A (v608917 p))).submatrix
        (w379551 h) id := by
  funext b l
  cases b <;> simp [w019550, w470101, w771942, w282036, w416787, Matrix.one_apply, h]

omit [NeZero p] in
theorem w449766 (h : α ≠ γ) (z : v608917 p) : w012146 (w019550 z (w282036 α γ)) := by
  rw [w646409 h]
  exact (w837729 h z).comp _ (w379551 h).injective

theorem w309994 (fr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω)) (h : α ≠ γ)
    (z : v608917 p) :
    ξ Z (w470101 α γ z 1) (w646265 α γ j) =
        ξ Z (w019550 z (w282036 α γ)) (w685963 j) := by
  rw [fr.sub Z _ (w379551 h) _ w512847 (w837729 h z) fun q hq => ?_, w646409 h]
  · congr 1
    funext q
    rcases q with ⟨b, i⟩
    cases b <;> simp [w646265, w685963, w416787, h, Ne.symm h]
  · have hα : q.1 ≠ α := fun e => hq ⟨false, by simp [w416787, e]⟩
    have hγ : q.1 ≠ γ := fun e => hq ⟨true, by simp [w416787, e]⟩
    simp [w646265, hα, hγ]

theorem w347626 (fr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω)) (h : α ≠ γ) {a b : w702044 p}
    (hab : a ≠ b) :
    w530770 (ξ Z (w470101 α γ (WittVector.teichmuller p a) 1) (w646265 α γ j))
      (ξ Z (w470101 α γ (WittVector.teichmuller p b) 1) (w646265 α γ j)) =
          2 * (j : ℕ) * κ := by
  rw [w309994 fr w512847 h, w309994 fr w512847 h]
  set ta := WittVector.teichmuller p a
  set tb := WittVector.teichmuller p b
  have hu : IsUnit (ta - tb) := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    rw [← WittVector.constantCoeff_apply, map_sub, WittVector.constantCoeff_apply,
        WittVector.constantCoeff_apply]
    simpa [ta, tb, sub_eq_zero] using hab
  have hw : w012146 (w282036 α γ : Matrix Bool A (v608917 p)) :=
      w980481.comp _ (w379551 h).injective
  have P := w691806 p W n ζ ξ κ fr Z (w282036 α γ) j ta tb ta w512847 hw hu
  obtain ⟨G₁, G₂, -⟩ := w169287 p W n ζ ξ κ fr Z (w019550 ta (w282036 α γ)) j w512847
      (w449766 h ta)
  have box := w539883.w319931 (ξ Z (w019550 ta (w282036 α γ)) (w685963 j))
    (ξ Z (w019550 tb (w282036 α γ)) (w685963 j))
  rw [P, G₂, G₁] at box
  linarith

omit [Fintype A] in
theorem w272623 (h : α ≠ γ) :
    v296260 n κ (fun i => w646265 α γ j (α, i)) - v296260 n κ
        (fun i => w646265 α γ j (γ, i)) = κ := by
  have hα : ∀ i, w646265 α γ j (α, i) = if i = j then 1 else 0 := fun i => by
    simp [w646265, h]
  have hγ : ∀ i, w646265 α γ j (γ, i) = if (i : ℕ) + 1 = j then 1 else 0 := fun i => by
    simp [w646265, Ne.symm h]
  simp only [w075803.v296260, hα, hγ]
  rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp)]
  by_cases hj : (j : ℕ) = 0
  · rw [Finset.sum_eq_zero fun i _ => by simp; omega]
    simp [hj]
  · have hj' : (j : ℕ) - 1 < n := by omega
    rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, hj'⟩ (fun i _ hi => by
      have w713276 : ¬((i : ℕ) + 1 = j) := fun e => hi (Fin.ext (by simp; omega))
      simp [w713276]) (by simp)]
    have e1 : (((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) + 1 = (j : ℕ)) := by simp only; omega
    simp only [e1, ↓reduceIte]
    have e2 : ((((⟨(j : ℕ) - 1, hj'⟩ : Fin n) : ℕ) : ℝ) + 1) = (j : ℕ) := by exact_mod_cast e1
    rw [e2]
    simp
    ring

variable (b : v741353 ζ κ (fun _ : Unit => (j : ℕ)) (w701434 Z α γ))

theorem w296621 (fr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω)) (side : Bool) :
    w169362 (b.w553964 ()) ((b.X ()).ζ (v657442 ((p : ZMod (p ^ ((j : ℕ) + 1))) • v663444 side.toNat))) =
      ξ Z 1 (w078414 (if side then γ else α) j) := by
  by_cases hj : (j : ℕ) = 0
  · have hp0 : (p : ZMod (p ^ ((j : ℕ) + 1))) = 0 := by
      rw [hj, zero_add, pow_one]
      exact ZMod.natCast_self p
    rw [hp0, _root_.zero_smul, show v657442 (0 : w617383 p _) = ⊥ from Submodule.span_singleton_eq_bot.2 rfl,
      (b.X ()).w727006.bot, w930104 _ hj,
      w755798 fr w512847]
    exact w322504.w608777 _ _
  · obtain ⟨k, hk⟩ : ∃ k, (j : ℕ) = k + 1 := ⟨(j : ℕ) - 1, by omega⟩
    have w999132 : k < n := by omega
    have hln : ∀ a : w617383 p (j : ℕ), v657442 ((p : ZMod (p ^ ((j : ℕ) + 1))) • a) =
        v642264 a ((⟨k, w999132⟩ : Fin n) + 1) := by
      intro a
      simp only [w560388.v642264, v657442]
      congr 2
      rw [show (j : ℕ) + 1 - ((k : ℕ) + 1) = 1 by omega, pow_one]
    rw [hln, w093602 _ hk]
    cases side
    · have e := b.w166783 () 0 ⟨k, w999132⟩ (by simp; omega)
      simp only [v040221, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
      refine e.trans ?_
      exact w453227 fr w512847 α _
    · have e := b.w919275 () ⟨k, w999132⟩ (by simp; omega)
      refine e.trans ?_
      exact w453227 fr w512847 γ _

theorem w662368 (fr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω)) :
    w169362 (b.w553964 ()) ((b.X ()).ζ (v657442 ((p : ZMod (p ^ ((j : ℕ) + 1))) • v663444 1))) =
        ξ Z 1 (w078414 γ j) :=
  w296621 b fr w512847 true

theorem w126339 (fr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω)) :
    w169362 (b.w553964 ()) ((b.X ()).ζ (v657442 (v663444 0))) = ξ Z 1 (Pi.single (α, j) 1) := by
  have e := b.w166783 () 0 j le_rfl
  simp only [v040221, ZMod.val_zero, Nat.cast_zero, _root_.zero_smul, add_zero] at e
  have hln : v657442 (v663444 0 : w617383 p (j : ℕ)) = w560388.v642264 (v663444 0) ((j : ℕ) + 1) := by
    simp [w560388.v642264, v657442]
  rw [hln]
  exact e.trans (w453227 fr w512847 α j)

theorem w735376 (fr : w970193 ζ ξ κ) (w512847 : w369767 (fun ω α => Z α ω)) :
    w169362 (b.w553964 ()) ((b.X ()).ζ (v657442 (v663444 1)) ⊞₂ (b.X ()).ζ
        (v657442 ((p : ZMod (p ^ ((j : ℕ) + 1))) • v663444 0))) =
      ξ Z 1 (w549251 α γ j) := by
  rw [w169362, w322504.w127528]
  have e := b.w919275 () j le_rfl
  have hln : v657442 (v663444 1 : w617383 p (j : ℕ)) = w560388.v642264 (v663444 1) ((j : ℕ) + 1) := by
    simp [w560388.v642264, v657442]
  rw [hln, e, show ζ (fun _ : Unit => w701434 Z α γ ((), true)) (Pi.single ((), j) 1) =
      ξ Z 1 (Pi.single (γ, j) 1)
    from w453227 fr w512847 γ j]
  have low := w296621 b fr w512847 false
  simp only [Bool.toNat_false, Bool.false_eq_true, ite_false] at low
  rw [w169362] at low
  rw [low, w549251, w229922, fr.add _ _ _ _ w512847 w980481]
end w532075
end w439130.w906888.w565755.w569116.w639570
