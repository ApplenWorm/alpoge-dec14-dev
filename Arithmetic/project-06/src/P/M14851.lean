import P.M78562

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888
open w357961 w357961.w075803 w903466 w357961.w560388
open w357961.w080701 (w702044 w617383 w234091 v663444 w630197 v873289 Core)

namespace w248249
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {n : ℕ}

theorem w773667 {A : Type} [Fintype A] [DecidableEq A] {Z : A → w131897 → ZMod (p ^ n)}
    (w512847 : w369767 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) :
    w369767 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp [ha]⟩
  exact w512847.comp (w080701.w904530 f hf)

theorem w980481 : w012146 (1 : Matrix Unit Unit (v608917 p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

theorem w544865 {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → v608917 p) (hr : r a = 1) :
    w012146 (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (v608917 p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → v608917 p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold w012146
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by simpa [hr, Pi.single_apply, hab] using ha
  subst hs
  have hb := congrFun h b
  simpa using hb

section Rule
variable [NeZero p] {ζ : w745122 W n} {ξ : w672285 W n} {κ : ℝ}

theorem w571412 (F : w970193 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → w131897 → ZMod (p ^ n)}
    (w512847 : w369767 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : v608917 p)) d = ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d w512847 (w773667 w512847 L ha) w980481
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (w773667 w512847 L ha)] at h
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

theorem w752947 (F : w970193 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → w131897 → ZMod (p ^ n)}
    (w512847 : w369767 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) {c : ℕ} {t : w702044 p} (w : Matrix Unit A (v608917 p))
    (ha : w () a = 1) (hb : w () b = (p : v608917 p) ^ c * WittVector.teichmuller p t)
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) (j : Fin n) (hj : (j : ℕ) < c) :
    ξ Z w (Pi.single ((), j) 1) = ζ (fun _ : Unit => Z a) (Pi.single ((), j) 1) := by
  have fr := w544865 hab (w ()) ha
  have fr' := w544865 (p := p) hab (Pi.single a 1) (by simp)
  have hw : w = Matrix.of fun _ : Unit => w () := by
    ext u l
    rfl
  have w378092 : ∀ k, w499190 (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + c) ≤
      w499190 (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold w499190
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.w381272 Z (Matrix.of ![w (), Pi.single b 1]) _ 0 1 c (-WittVector.teichmuller p t) (by decide) w512847 fr w378092
  have row : (Matrix.of ![w (), Pi.single b 1]).updateRow 0
      ((Matrix.of ![w (), Pi.single b 1]) 0 + ((p : v608917 p) ^ c * -WittVector.teichmuller p t) •
        (Matrix.of ![w (), Pi.single b 1]) 1) = Matrix.of ![Pi.single a 1, Pi.single b 1] := by
    ext α l
    fin_cases α
    · simp only [Matrix.updateRow_self, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases la : l = a
      · subst la
        simp [ha, hab]
      by_cases lb : l = b
      · subst lb
        simp [hb, la]
      · simp [h0 l la lb, la, lb]
    · simp
  rw [row] at sh
  rw [hw, ← w787105 F w512847 _ _ fr, ← sh, w787105 F w512847 _ _ fr']
  have e : (Matrix.of fun _ : Unit => (Pi.single a 1 : A → v608917 p)) =
      Matrix.of fun _ β => (((Pi.single a (1 : ℤ) : A → ℤ) β : ℤ) : v608917 p) := by
    ext u l
    by_cases la : l = a
    · subst la
      simp
    · simp [la]
  rw [e, w571412 F w512847 _ (a := a) (by simp)]
  congr 2
  funext u ω
  rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem w819956 (F : w970193 ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → w131897 → ZMod (p ^ n)}
    (w512847 : w369767 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) {c : ℕ} (u : (w702044 p)ˣ) (w : Matrix Unit A (v608917 p))
    (ha : w () a = 1) (hb : w () b = (p : v608917 p) ^ c * WittVector.teichmuller p (u : w702044 p))
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) {N : w816164 W.M} (hN : w849707 ζ ξ Z b N) (d : Unit × Fin n → ℝ≥0) :
    w775657 p (fun D => w287216 (N.tor p D (w717125 D u)) •
        ζ (fun _ : Unit => fun ω => ∑ β, ((Pi.single a 1 + p ^ c • Pi.single b 1 : A → ℤ) β : ZMod (p ^ n)) * Z β ω) d)
      (ξ Z w d) := by
  set L : A → ℤ := Pi.single a 1 + p ^ c • Pi.single b 1
  have hL : L a = 1 := by simp [L, hab]
  have fr : w012146 (Matrix.of fun (_ : Unit) β => (L β : v608917 p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    have := congrFun h a
    simp [hL] at this
  have sc : w419834 b u (Matrix.of fun (_ : Unit) β => (L β : v608917 p)) = w := by
    ext v l
    rcases v with ⟨⟩
    by_cases lb : l = b
    · subst lb
      simp [w419834, L, hb, Pi.single_apply, hab.symm, mul_comm]
    by_cases la : l = a
    · subst la
      simp [w419834, L, ha, lb]
    · simp [w419834, L, h0 l la lb, la, lb]
  have h := hN.2 (Matrix.of fun (_ : Unit) β => (L β : v608917 p)) d u fr
  rw [sc] at h
  rw [← w571412 F w512847 L hL d]
  exact h

end Rule

theorem w666648 (lim : w521680) {M : w322504.{0} (w702044 p)} {x x' : ℕ → M.F} {y y' : M.F}
    (hx : w775657 p x y) (hx' : w775657 p x' y')
    (w305471 : ∃ C : ℝ, ∀ᶠ D in atTop, w623087 (x D) (x' D) (C / (p : ℝ) ^ D)) : y = y' := by
  obtain ⟨C, hC⟩ := w305471
  obtain ⟨c', hc'⟩ := hx'
  have hy' : w775657 p x y' := ⟨C + c', (hC.and hc').mono fun D h => by
    rw [add_div]
    exact h.1.trans h.2⟩
  exact (lim p M x).2.1 y y' hx hy'

theorem w866054 {A : Type} [Fintype A] [DecidableEq A] {Z : A → w131897 → ZMod (p ^ n)} (w512847 : w369767 fun ω α => Z α ω)
    (a : A) : w369767 fun ω (_ : Unit) => Z a ω := by
  have h := w773667 w512847 (Pi.single a 1) (a := a) (by simp)
  convert h using 3 with ω u
  rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp

section Dense
variable [NeZero p] {D : v873289 W} (S : w911996 D) (U : Set ℝ) [W.IsDense]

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
end w248249

end w439130.w906888
