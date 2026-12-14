module
public import P.M69096
public import P.M34407

@[expose] public section

noncomputable section
namespace w439130.v875870.w961165
open w439130.v875870 w439130.V.w618655

private lemma w814784 {σ : Type} {P : MvPolynomial σ ℤ} {g g' : ℕ} (h : g ≤ g')
    (hP : v992012 g P) :
    v992012 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private lemma w077248 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, w814784 h hb, hz⟩

private lemma w759716 {G : ℕ → ℕ} (hG : w767388 G) (b r : ℕ) : b ≤ G^[r] b := by
  induction r with
  | zero => exact le_rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    have h1 : G^[r] b + 2 ≤ (G^[r] b + 2) ^ (G^[r] b + 2) := Nat.le_self_pow (by omega) _
    have h2 := hG.2 (G^[r] b)
    omega

theorem w430485 {G : ℕ → ℕ} (hG : w767388 G) (hL : v074912.v602443 G) {K : Type} [Field K]
    [CharZero K] {n b : ℕ} {τ : Fin n → K} (hτ : AlgebraicIndependent ℚ τ) (hn : n ≤ b)
    (d : Fin n → Derivation ℚ K K)
    (hd : ∀ l j, w854558 b τ (d l (τ j))) {h : K} (hh : w854558 b τ h) (L : List (Fin n)) :
    w854558 (G^[L.length] b) τ (w761390 d L h) := by
  induction L with
  | nil => exact hh
  | cons l L ih =>
    rw [List.length_cons, Function.iterate_succ_apply']
    have hb : b ≤ G^[L.length] b := w759716 hG b L.length
    let E : w198150 := { K := K, τ := Fin n, y := τ, indep := hτ }
    have w887369 : E.w889322 (G^[L.length] b) (fun j => d l (E.y j)) :=
      ⟨by simpa [E] using hn.trans hb, by simpa [E] using hn.trans hb,
        fun j => w077248 hb (hd l j)⟩
    exact hL.2.2.2.2.2.2.2.1 E (G^[L.length] b) (d l) (w761390 d L h) w887369 ih

end w439130.v875870.w961165
