import P.M39371
import P.M37035
import P.M88644

noncomputable section

namespace w439130.w705092.Cone.w184492
open MvPolynomial w439130.V.w618655

variable {n : ℕ}

private abbrev w328027 (X : w523590 n) : w198150 := ⟨X.K, Fin n, X.τ, X.basis.1⟩

private theorem w586498 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : v992012 g P) :
    v992012 g' P := (w951798 σ σ g g' P P).1 h hP

private theorem w002415 {σ : Type} (g : ℕ) : v992012 g (1 : MvPolynomial σ ℤ) := by
  have := (w951798 σ σ g g 1 1).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  simpa using this

private theorem w721313 {σ : Type} (i : σ) : v992012 1 (X i : MvPolynomial σ ℤ) :=
  (w951798 σ σ 1 1 (X i) (X i)).2.2.1 i

private theorem w231464 {σ : Type} (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) :=
  (w951798 σ σ g g 0 0).2.1

private theorem w248387 {σ : Type} {g g' : ℕ} {P R : MvPolynomial σ ℤ} (hP : v992012 g P)
    (hR : v992012 g' R) : v992012 (g + g') (P * R) :=
  (w951798 σ σ g g' P R).2.2.2.2.2.2.1 hP hR

private theorem w266155 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P) (k : ℕ) :
    v992012 (k * g) (P ^ k) :=
  (w951798 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

private theorem w766518 {σ : Type} (i : σ) (k : ℕ) : v992012 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using w266155 (w721313 i) k

private theorem w459499 {σ τ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (hP : v992012 g P)
    (f : σ → MvPolynomial τ ℤ) (hf : ∀ i, v992012 g' (f i)) : v992012 (g + g * g') (aeval f P) :=
  (w951798 σ τ g g' P P).2.2.2.2.2.2.2.2.2.2.2.1 hP f hf

private theorem w968506 {g g' : ℕ} {τ K : Type} [CommRing K] {y : τ → K} {x : K} (h : g ≤ g')
    (hx : w854558 g y x) : w854558 g' y x := by
  obtain ⟨H, hH, hB, hz⟩ := hx
  exact ⟨H, hH, w586498 h hB, hz⟩

private theorem w722959 {G : ℕ → ℕ} (w277716 : v074912.v602443 G) {X : w523590 n} {ι : Type} {g : ℕ}
    (w : ι → X.K) (hw : ∀ l, w854558 g X.τ (w l)) {P : MvPolynomial ι ℤ} (hP : v992012 g P) :
    w854558 (G g) X.τ (aeval w P) :=
  (w277716.2.1 (w328027 X) g ι).1 w (aeval w P) hw ⟨P, 1, hP, w002415 g, by simp, by rw [map_one]; exact one_mul (aeval w P : X.K)⟩

private theorem w794293 {G : ℕ → ℕ} (w277716 : v074912.v602443 G) {X : w523590 n} {g : ℕ} {a : X.K}
    (ha : w854558 g X.τ a) : w854558 (G g) X.τ a⁻¹ :=
  (w277716.1 (w328027 X) g a a ha ha).2.2.2.1

private theorem v795506 (Q : System) {K : Type} [Field K] (x : Fin Q.N → K) (p : Fin Q.N) :
    Q.pow x p = aeval x (if 0 < Q.wt p then (X p ^ (Q.W / (Q.wt p).toNat) : MvPolynomial (Fin Q.N) ℤ) else 0) := by
  unfold System.pow; split_ifs <;> simp

theorem w934832 {G : ℕ → ℕ} (w277716 : v074912.v602443 G) {Q : System} {X : w523590 n}
    {x : Fin Q.N → X.K} {s : ℕ} (hW : Q.W ≤ s) (hx : ∀ p, w854558 s X.τ (x p)) (p : Fin Q.N) :
    w854558 (G s) X.τ (Q.pow x p) := by
  rw [v795506]
  refine w722959 w277716 x hx ?_
  split_ifs
  · exact w586498 ((Nat.div_le_self _ _).trans hW) (w766518 p _)
  · exact w231464 s

theorem w256413 {G : ℕ → ℕ} (w277716 : v074912.v602443 G) {Q : System} {X : w523590 n}
    {x : Fin Q.N → X.K} {a : X.K} {s : ℕ} (hW : Q.W ≤ s) (hx : ∀ p, w854558 s X.τ (x p))
    (ha : w854558 s X.τ a) (p : Fin Q.N) (e : ℕ) :
    w854558 (G (s + Q.W + e)) X.τ (Q.pow x p * a ^ e) := by
  let w : Option (Fin Q.N) → X.K := fun o => o.elim a x
  have hw : ∀ l, w854558 (s + Q.W + e) X.τ (w l) := by
    rintro (_ | q)
    · exact w968506 (by omega) ha
    · exact w968506 (by omega) (hx q)
  have key : Q.pow x p * a ^ e = aeval w ((if 0 < Q.wt p then
      (MvPolynomial.X (some p) ^ (Q.W / (Q.wt p).toNat) : MvPolynomial (Option (Fin Q.N)) ℤ) else 0) *
      MvPolynomial.X none ^ e) := by
    unfold System.pow; split_ifs <;> simp [w]
  rw [key]
  refine w722959 w277716 w hw (w586498 ?_ (w248387 (g := Q.W) ?_ (w766518 none e)))
  · omega
  · split_ifs
    · exact w586498 (Nat.div_le_self _ _) (w766518 _ _)
    · exact w231464 _

private theorem w856186 {Q : System} (hL : Q.v602443) (p : Fin Q.N) : (Q.wt p).natAbs ≤ Q.W := by
  by_cases h : Q.wt p = 0
  · simp [h]
  · have hd := hL.weights.2.1 p h
    exact Nat.le_of_dvd hL.weights.1 (Int.natAbs_dvd_natAbs.2 hd |>.trans (by simp))

private def w686110 (Q : System) (p : Fin Q.N) : MvPolynomial (Fin Q.N ⊕ Bool) ℤ :=
  MvPolynomial.X (Sum.inl p) * if 0 ≤ Q.wt p then MvPolynomial.X (Sum.inr false) ^ (Q.wt p).toNat
    else MvPolynomial.X (Sum.inr true) ^ (-Q.wt p).toNat

private theorem w381124 (Q : System) {K : Type} [Field K] (z : Fin Q.N → K) (a : K) (p : Fin Q.N) :
    aeval (Sum.elim z fun b => if b then a else a⁻¹) (w686110 Q p) = Q.v563462 a⁻¹ z p := by
  unfold w686110 System.v563462
  split_ifs with h
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le h
    simp [hk, mul_comm]
  · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -Q.wt p by omega)
    have hw : Q.wt p = -(k : ℤ) := by omega
    simp [hw, mul_comm]

private theorem w279946 {Q : System} (hL : Q.v602443) {s : ℕ} (hW : Q.W ≤ s) (p : Fin Q.N) :
    v992012 (1 + s) (w686110 Q p) := by
  have hp := w856186 hL p
  unfold w686110
  refine w248387 (w721313 _) ?_
  split_ifs
  · exact w586498 (by omega) (w766518 _ _)
  · exact w586498 (by omega) (w766518 _ _)

theorem w372017 {G : ℕ → ℕ} (hG : w767388 G) (w277716 : v074912.v602443 G) {Q : System} {X : w523590 n}
    {z : Fin Q.N → X.K} {a : X.K} {s : ℕ} (hL : Q.v602443) (hQ : Q.v074912 s) (hz : ∀ p, w854558 s X.τ (z p))
    (ha : w854558 s X.τ a) :
    (∀ p, w854558 (G^[4] s) X.τ (Q.v563462 a⁻¹ z p)) ∧
      ∀ S l, w854558 (G^[4] s) X.τ (aeval (Q.v563462 a⁻¹ z) (Q.δ S l))⁻¹ := by
  have w547274 : ∀ b, b + 2 ≤ G b := fun b =>
    le_trans (Nat.le_self_pow (by omega) _) (hG.2 b)
  have hsG : s + 2 ≤ G s := w547274 s
  have hW : Q.W ≤ s := by have := hQ.1; omega
  let w : Fin Q.N ⊕ Bool → X.K := Sum.elim z fun b => if b then a else a⁻¹
  have hw : ∀ l, w854558 (G s) X.τ (w l) := by
    rintro (q | _ | _)
    · exact w968506 (by omega) (hz q)
    · exact w794293 w277716 ha
    · exact w968506 (by omega) ha
  have w974735 : ∀ b, b ≤ G b := fun b => by have := w547274 b; omega
  have w341115 : G^[3] s ≤ G^[4] s := by
    rw [Function.iterate_succ_apply']; exact w974735 _
  have w777271 : G^[2] s ≤ G^[4] s := by
    refine le_trans ?_ w341115; rw [Function.iterate_succ_apply' G 2]; exact w974735 _
  have w269974 : ∀ p, w854558 (G^[2] s) X.τ (Q.v563462 a⁻¹ z p) := fun p => by
    rw [← w381124]
    exact w722959 w277716 w hw (w586498 (by omega) (w279946 hL hW p))
  refine ⟨fun p => w968506 w777271 (w269974 p), fun S l => ?_⟩
  have hB : v992012 (s + s * (1 + s)) (aeval (w686110 Q) (Q.δ S l)) :=
    w459499 ((hQ.2 l).2 S).2 _ (w279946 hL hW)
  have hle : s + s * (1 + s) ≤ G s := by
    have h1 : (s + 2) ^ 2 ≤ (s + 2) ^ (s + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have h2 := hG.2 s
    nlinarith
  have w107972 : aeval (Q.v563462 a⁻¹ z) (Q.δ S l) = aeval w (aeval (w686110 Q) (Q.δ S l)) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    rw [show (fun i => aeval w (w686110 Q i)) = Q.v563462 a⁻¹ z from funext (w381124 Q z a)]
  rw [w107972]
  exact w968506 w341115 (w794293 w277716 (w722959 w277716 w hw (w586498 hle hB)))

end w439130.w705092.Cone.w184492
