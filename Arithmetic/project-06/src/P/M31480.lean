import P.M25068

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755
open w357961 w357961.w075803 w903466 w357961.w560388 w439130.w906888
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w401407
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem w091115 {i : ℕ} (hi : i ≠ 0) {x y : v608917 p} (h : (p : v608917 p) ^ i ∣ x - y) : x.coeff 0 = y.coeff 0 := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg WittVector.constantCoeff hc
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hi, zero_mul, sub_eq_zero] at e
  exact e

theorem w208252 {z : ℤ} (hz : ((z : v608917 p)).coeff 0 ≠ 0) (N : ℕ) : IsUnit (z : ZMod (p ^ (N + 1))) := by
  have hz' : (z : w702044 p) ≠ 0 := by
    have e : ((z : v608917 p)).coeff 0 = (z : w702044 p) := map_intCast (WittVector.constantCoeff (p := p) (R := w702044 p)) z
    rwa [e] at hz
  rw [w080701.w791363, w080701.w117678, pow_zero, Nat.div_one, ZMod.natCast_val,
    ZMod.cast_intCast (dvd_pow_self p N.succ_ne_zero)]
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact hz' ((CharP.intCast_eq_zero_iff (w702044 p) p z).2 h0)

theorem w374796 {A : Type} [Fintype A] [DecidableEq A] {Z : A → w131897 → ZMod (p ^ n)}
    (w512847 : w369767 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n))) :
    w369767 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (↑ha.unit⁻¹ * y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same, ← mul_assoc,
      ha.mul_val_inv, one_mul]⟩
  exact w512847.comp (w080701.w904530 f hf)

theorem w980481 : w012146 (1 : Matrix Unit Unit (v608917 p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

theorem w558893 {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → v608917 p) (hr : (r a).coeff 0 ≠ 0) :
    w012146 (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (v608917 p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → v608917 p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold w012146
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply, hab, ite_false,
      WittVector.zero_coeff, mul_zero, add_zero] at ha
    exact (mul_eq_zero.1 ha).resolve_right hr
  subst hs
  have hb := congrFun h b
  simpa using hb

section Rule
variable [NeZero p] {W : w630197 p} {ζ : w745122 W n} {ξ : w672285 W n} {κ : ℝ}

theorem w571412 (F : w970193 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → w131897 → ZMod (p ^ n)}
    (w512847 : w369767 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n))) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : v608917 p)) d = ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d w512847 (w374796 w512847 L ha) w980481
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (w374796 w512847 L ha)] at h
  rw [h]
  rfl

theorem w787105 (F : w970193 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → w131897 → ZMod (p ^ n)}
    (w512847 : w369767 fun ω α => Z α ω) (r s : A → v608917 p) (hw : w012146 (Matrix.of ![r, s])) (j : Fin n) :
    ξ Z (Matrix.of ![r, s]) (Pi.single (0, j) 1) = ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hz : ∀ q : Fin 2 × Fin n, q.1 ∉ Set.range i → (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) q = 0 :=
    fun q hq => Pi.single_eq_of_ne (fun e => hq ⟨(), by rw [e]; rfl⟩) _
  rw [F.sub Z _ i _ w512847 hw hz]
  congr 1
  funext q
  rcases q with ⟨⟨⟩, k⟩
  by_cases e : k = j
  · subst e
    simp only [i, Pi.single_eq_same]
    exact Pi.single_eq_same (M := fun _ : Fin 2 × Fin n => ℝ≥0) ((0 : Fin 2), k) 1
  · simp [e, i]

theorem w432547 (F : w970193 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → w131897 → ZMod (p ^ n)}
    (w512847 : w369767 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) (r : A → v608917 p) (hr : (r a).coeff 0 ≠ 0) (x : v608917 p)
    {i : ℕ} (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => r + ((p : v608917 p) ^ i * x) • Pi.single b 1) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  have hr' : ((r + ((p : v608917 p) ^ i * x) • Pi.single b 1 : A → v608917 p) a).coeff 0 ≠ 0 := by
    simpa [Pi.single_apply, hab] using hr
  have w378092 : ∀ k, w499190 (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + i) ≤
      w499190 (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold w499190
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.w381272 Z (Matrix.of ![r, Pi.single b 1]) _ 0 1 i x (by decide) w512847 (w558893 hab r hr) w378092
  have row : (Matrix.of ![r, Pi.single b 1]).updateRow 0
      ((Matrix.of ![r, Pi.single b 1]) 0 + ((p : v608917 p) ^ i * x) • (Matrix.of ![r, Pi.single b 1]) 1) =
      Matrix.of ![r + ((p : v608917 p) ^ i * x) • Pi.single b 1, Pi.single b 1] := by
    ext α l
    fin_cases α <;> simp
  rw [row] at sh
  rw [← w787105 F w512847 _ _ (w558893 hab r hr), ← sh, w787105 F w512847 _ _ (w558893 hab _ hr')]

theorem w993299 (F : w970193 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → w131897 → ZMod (p ^ n)}
    (w512847 : w369767 fun ω α => Z α ω) (w : A → v608917 p) (r : A → ℤ) {k₀ : A} (hk₀ : (w k₀).coeff 0 ≠ 0) {i : ℕ}
    (hi : i ≠ 0) (hwr : ∀ k, (p : v608917 p) ^ i ∣ w k - r k) (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ β => (r β : v608917 p)) (Pi.single ((), j) 1) := by
  have hc : IsUnit (w k₀) := WittVector.isUnit_of_coeff_zero_ne_zero _ hk₀
  have hrc : ((r k₀ : v608917 p)).coeff 0 = (w k₀).coeff 0 := (w091115 hi (hwr k₀)).symm
  obtain ⟨v, w573381⟩ : ∃ v : v608917 p, w k₀ * v = 1 := ⟨_, hc.mul_val_inv⟩
  obtain ⟨u, w428303⟩ : ∃ u : v608917 p, u = (r k₀ : v608917 p) * v := ⟨_, rfl⟩
  have huc : u * w k₀ = r k₀ := by rw [w428303, mul_assoc, mul_comm v, w573381, mul_one]
  have hu : IsUnit u := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero u fun h0 => hk₀ ?_
    have e := congrArg WittVector.constantCoeff huc
    rw [map_mul] at e
    change u.coeff 0 * (w k₀).coeff 0 = ((r k₀ : v608917 p)).coeff 0 at e
    rw [h0, zero_mul, hrc] at e
    exact e.symm
  have hw : w012146 (Matrix.of fun _ : Unit => w) :=
    linearIndependent_unique_iff.2 fun h => hk₀ (by simpa using congrFun h k₀)
  have scale : ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) :=
    F.unit Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) (fun _ => u) w512847 hw fun _ => hu
  rw [← scale]
  have hd : ∀ k, (p : v608917 p) ^ i ∣ (r k : v608917 p) - u * w k := by
    intro k
    have e : (r k : v608917 p) - u * w k = -(w k - r k) + (w k₀ - r k₀) * v * w k := by
      linear_combination (-(w k)) * w428303 + (-(w k)) * w573381
    rw [e]
    exact (hwr k).neg_right.add (((hwr k₀).mul_right _).mul_right _)
  choose y hy using hd
  obtain ⟨x, hx⟩ : ∃ x : A → v608917 p, x = fun k => if k = k₀ then 0 else y k := ⟨_, rfl⟩
  have hx₀ : x k₀ = 0 := by simp [hx]
  have w872577 : (u * w k₀).coeff 0 ≠ 0 := by
    rw [huc, hrc]
    exact hk₀
  have step : ∀ T : Finset A, ξ Z (Matrix.of fun _ : Unit =>
      (fun k => u * w k) + ∑ b ∈ T, ((p : v608917 p) ^ i * x b) • Pi.single b 1) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert b T w108647 ih =>
      rw [Finset.sum_insert w108647, add_left_comm, add_comm (((p : v608917 p) ^ i * x b) • Pi.single b 1)]
      by_cases hb : b = k₀
      · subst hb
        rw [hx₀, mul_zero, zero_smul, add_zero, ih]
      · have zero : (∑ b' ∈ T, ((p : v608917 p) ^ i * x b') • (Pi.single b' 1 : A → v608917 p)) k₀ = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun b' _ => ?_
          by_cases e : b' = k₀
          · subst e
            simp [hx₀]
          · simp [Ne.symm e]
        rw [w432547 F w512847 (Ne.symm hb) _ (by rw [Pi.add_apply, zero, add_zero]; exact w872577) _ j hj, ih]
  rw [← step Finset.univ]
  congr 2
  funext _ k
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hk : k = k₀
  · subst hk
    rw [hx₀, mul_zero, add_zero]
    exact huc
  · rw [show x k = y k by simp [hx, hk], ← hy k]
    ring

end Rule

theorem w381226 {A : Type} [Fintype A] {j N : ℕ} (h : j ≤ N) (L : A → ℤ) (Z : A → ZMod (p ^ N)) :
    w080701.v040221 p j (∑ β, (L β : ZMod (p ^ N)) * Z β) = ∑ β, (L β : ZMod (p ^ j)) * w080701.v040221 p j (Z β) := by
  simp only [w080701.w659106 h, map_sum, map_mul, map_intCast]

section Dense
variable [NeZero p] {W : w630197 p} {D : v873289 W} (S : w911996 D) (U : Set ℝ) [W.IsDense]

theorem w672778 (hγ : w727035 p (w868153 U)) {m o : ℕ} (ho : o < m + 1) {L : w131897 → ZMod (p ^ (m + 1))}
    (hL : w369767 fun ω (_ : Unit) => L ω) :
    S.v248192 (w868153 U) (o + 1) (fun _ : Unit => fun ω => w080701.v040221 p (o + 1) (L ω)) (Pi.single ((), Fin.last o) 1) =
      S.v248192 (w868153 U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : w369767 fun ω (_ : Unit) => w080701.v040221 p (o + 1) (L ω) :=
    w095198 hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.w092956 hγ hL', S.w092956 hγ hL, Fin.val_last]
  rw [← S.w122130 (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl

end Dense
end w401407

open w401407 in
theorem w942764 : w401407 := by
  intro p _ _ W _ D S U lam m _ _ ok o ho ξ w005195 hξ w474137 A _ _ Z w w512847 hw hr
  choose r hr using hr
  obtain ⟨k₀, hk₀⟩ : ∃ k, (w () k).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact (linearIndependent_unique_iff.1 hw) (funext fun k => h k)
  have hrk : ((r k₀ : v608917 p)).coeff 0 ≠ 0 := by
    rwa [← w091115 (Nat.succ_ne_zero o) (hr k₀)]
  have hZ' : w369767 fun ω α => w080701.v040221 p (o + 1) (Z α ω) :=
    w095198 w512847 (k := fun _ => o + 1) fun _ => by omega
  have low := w474137.1.1.congr (fun α ω => w080701.v040221 p (o + 1) (Z α ω)) w (Matrix.of fun _ β => (r β : v608917 p))
    (Pi.single ((), Fin.last o) 1) hZ' hw fun _ l => hr l
  have h1 := low.trans (w571412 w474137.2 hZ' r (w208252 hrk o) _)
  have h2 := (w993299 hξ.2 w512847 (w ()) r hk₀ (Nat.succ_ne_zero o) hr ⟨o, ho⟩ (by simp)).trans
    (w571412 hξ.2 w512847 r (w208252 hrk m) _)
  have e : (fun ω => ∑ β, (r β : ZMod (p ^ (o + 1))) * w080701.v040221 p (o + 1) (Z β ω)) =
      fun ω => w080701.v040221 p (o + 1) (∑ β, (r β : ZMod (p ^ (m + 1))) * Z β ω) :=
    funext fun ω => (w381226 (by omega) r fun β => Z β ω).symm
  rw [e] at h1
  exact h1.trans ((w672778 S U ok.pf ho (w374796 w512847 r (w208252 hrk m))).trans h2.symm)

end w439130.w906888.w565755
