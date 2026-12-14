module
public import P.M04412
public import P.M43471
public import P.M35996
public import P.M81379
public import P.M37342
public import P.M68225

@[expose] public section

noncomputable section
namespace w439130.V.w618655.v477383
open w357961 w357961.w560388.w846893 w439130.V.v748001 w439130.V.v756704 w439130.V.v756704.w054419
open w439130.w966260.Core (v827334)
open Fintype (card)
open w439130.V.w618655.v074912.w027337 (w586498 w248387 w266155)
open w439130.V.w618655.w798481.w134627 (w903527)

namespace w324776
open Polynomial

variable {σ : Type}

theorem w231464 (g : ℕ) : v992012 g (0 : MvPolynomial σ ℤ) := by
  simp [v992012]

theorem w002415 : v992012 0 (1 : MvPolynomial σ ℤ) := by
  simp [v992012, MvPolynomial.support_one]

theorem w721313 (i : σ) : v992012 1 (MvPolynomial.X i : MvPolynomial σ ℤ) := by
  simp [v992012, MvPolynomial.support_X, MvPolynomial.totalDegree_X]

theorem w069882 {a b : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (h : a ≤ b) (hP : w596923 a P) :
    w596923 b P :=
  ⟨hP.1.trans h, fun k => w586498 h (hP.2 k)⟩

theorem w903165 {a c N : ℕ} (f : ℕ → MvPolynomial σ ℤ) (hf : ∀ i, v992012 a (f i)) (hN : N + 1 ≤ 2 ^ c) :
    v992012 (a + c) (∑ i ∈ Finset.range (N + 1), f i) := by
  refine ⟨(MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ => (hf i).1.trans (by omega)), ?_⟩
  refine (w439130.w966260.w930355.w856059 _ f).trans ?_
  calc ∑ i ∈ Finset.range (N + 1), w439130.w966260.w930355.w526300 (f i) ≤ ∑ _i ∈ Finset.range (N + 1), 2 ^ a :=
        Finset.sum_le_sum fun i _ => (hf i).2
    _ = (N + 1) * 2 ^ a := by simp
    _ ≤ 2 ^ c * 2 ^ a := Nat.mul_le_mul_right _ hN
    _ = 2 ^ (a + c) := by rw [pow_add, mul_comm]

theorem w533134 {a b : ℕ} {P Q : Polynomial (MvPolynomial σ ℤ)} (hP : w596923 a P)
    (hQ : w596923 b Q) : w596923 (2 * a + b) (P * Q) := by
  refine ⟨(natDegree_mul_le).trans (by have := hP.1; have := hQ.1; omega), fun k => ?_⟩
  have hsum : (P * Q).coeff k = ∑ i ∈ Finset.range (P.natDegree + 1),
      P.coeff i * (if i ≤ k then Q.coeff (k - i) else 0) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow, Finset.sum_mul, finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  rw [hsum]
  refine w586498 (by omega) (w903165 (a := a + b) (c := a) _ (fun i => ?_) ?_)
  · split_ifs
    · exact w248387 (hP.2 i) (hQ.2 _)
    · rw [mul_zero]; exact w231464 _
  · exact (Nat.succ_le_succ hP.1).trans (Nat.lt_two_pow_self)

theorem w142686 {a : ℕ} {P : Polynomial (MvPolynomial σ ℤ)} (hP : w596923 a P) (k : ℕ) :
    w596923 (k * (2 * a)) (P ^ k) := by
  induction k with
  | zero =>
    refine ⟨by simp, fun j => ?_⟩
    rw [pow_zero, coeff_one]
    split_ifs
    · exact w586498 (Nat.zero_le _) w002415
    · exact w231464 _
  | succ k ih =>
    rw [pow_succ']
    exact w069882 (le_of_eq (by ring)) (w533134 hP ih)

theorem w444646 {a b : ℕ} {c : MvPolynomial σ ℤ} {P : Polynomial (MvPolynomial σ ℤ)} (hc : v992012 a c)
    (hP : w596923 b P) : w596923 (a + b) (C c * P) :=
  ⟨natDegree_C_mul_le c P |>.trans (hP.1.trans (Nat.le_add_left _ _)), fun k => by
    rw [coeff_C_mul]; exact w248387 hc (hP.2 k)⟩


variable {γ Φ B : Type} {s : ℕ}

theorem w522914 {g : ℕ} {q : MvPolynomial (γ ⊕ Fin s) ℤ} (h : v992012 g q) : v992012 g (w354809 q) :=
  w903527 _ h

theorem w875865 {g : ℕ} {q : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)} (h : w596923 g q) :
    w596923 g (q.map w354809) :=
  ⟨natDegree_map_le.trans h.1, fun k => by rw [coeff_map]; exact w522914 (h.2 k)⟩

theorem w979113 (j : Bool) : v992012 1 (w361522 (γ := γ) (s := s) j) :=
  w721313 _

theorem w968226 {g : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ} (hdl : v992012 g dl) (a b : ℕ) :
    v992012 (a * g + 2 * (b + 1)) (v198511 dl a b) :=
  w586498 (le_of_eq (by ring))
    (w248387 (w266155 (w522914 hdl) a) (w266155 (w248387 (w979113 false) (w979113 true)) (b + 1)))

theorem w190521 {g p t : ℕ} {dl : MvPolynomial (γ ⊕ Fin s) ℤ} (hdl : v992012 g dl) {a b k : ℕ} (j : Bool)
    {z : ℤ} {P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)} (hP : w596923 p P)
    (ht : ((b : ℤ) + 1 + z).toNat ≤ t) : w596923 (a * g + (b + 1) + t + p) (w136368 dl a b k j z P) := by
  have hc : v992012 ((a - k) * g + (b + 1) * 1 + ((b : ℤ) + 1 + z).toNat * 1)
      (w354809 dl ^ (a - k) * w361522 (!j) ^ (b + 1) * w361522 j ^ ((b : ℤ) + 1 + z).toNat) :=
    w248387 (w248387 (w266155 (w522914 hdl) (a - k)) (w266155 (w979113 _) (b + 1)))
      (w266155 (w979113 j) _)
  have hak : (a - k) * g ≤ a * g := Nat.mul_le_mul_right _ (Nat.sub_le a k)
  exact w069882 (by omega) (w444646 hc hP)

theorem w076562 : w596923 0 (1 : Polynomial (MvPolynomial σ ℤ)) := by
  simpa using w142686 (a := 0) (P := (1 : Polynomial (MvPolynomial σ ℤ))) ⟨by simp, fun k => by
    rw [coeff_one]; split_ifs
    · exact w002415
    · exact w231464 _⟩ 0


theorem w164318 [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : v827334 γ s Φ B} (hM : w674945 g 𝓜)
    (f : Φ) : w596923 g (w745937 𝓜 f) :=
  w875865 (hM.2.2.2.1 f)

theorem w526068 [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : v827334 γ s Φ B}
    (hM : w674945 g 𝓜) {κ : v943885 Φ B s} (hκ : w216022 g κ) (a b : ℕ) (i : v298554 Φ s) :
    w596923 (a * g + (b + 1) + (b + 2 + 2 * g) + 3 * g) (w567920 𝓜 a b κ i) := by
  rcases i with (_ | f) | (_ | i) | i
  · exact w190521 hM.2.1 _ (w069882 (by omega) (w164318 hM _)) (by omega)
  · exact w190521 hM.2.1 _ (w069882 (by omega)
      (w533134 (w164318 hM f) (w164318 hM _))) (by omega)
  · exact w190521 hM.2.1 _ (w069882 (Nat.zero_le _) w076562) (by omega)
  · have := hκ.1 i
    exact w190521 hM.2.1 _ (w069882 (by omega) (w164318 hM _)) (by omega)
  · have := hκ.1 i
    have := hκ.2
    exact w190521 hM.2.1 _ (w069882 (by omega) (w164318 hM _)) (by omega)

theorem w290038 [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : v827334 γ s Φ B}
    (hM : w674945 g 𝓜) (κ : v943885 Φ B s) {l D : ℕ} (hl : l ≤ g) (hD : D ≤ g) (a b : ℕ) :
    w596923 (a * g + (b + 1) + (b + 2 + 2 * g) + 6 * g * g) (w103371 𝓜 l D a b κ) := by
  have hP := w533134 (w142686 (w164318 hM (𝓜.w353116 κ.frame)) l)
    (w142686 (w164318 hM κ.top) D)
  have hlg := Nat.mul_le_mul_right (2 * g) hl
  have w105040 := Nat.mul_le_mul_right (2 * g) hD
  exact w190521 hM.2.1 _ (w069882 (by nlinarith) hP) (by omega)

theorem w578595 {φ : Type} [Fintype φ] {κ : φ → v943885 Φ B s} {g : ℕ} (hs : s ≤ g) (hφ : card φ ≤ g)
    (hκ : ∀ f, w216022 g (κ f)) : w942959 κ ≤ g * (g * g + g) := by
  have hf : ∀ f, ∑ i, ((κ f).e i).natAbs + (κ f).N ≤ g * g + g := fun f => by
    have h1 : ∑ i, ((κ f).e i).natAbs ≤ ∑ _i : Fin s, g := Finset.sum_le_sum fun i _ => (hκ f).1 i
    have h2 : s * g ≤ g * g := Nat.mul_le_mul_right _ hs
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    have := (hκ f).2
    omega
  calc w942959 κ ≤ ∑ _f : φ, (g * g + g) := Finset.sum_le_sum fun f _ => hf f
    _ = card φ * (g * g + g) := by simp
    _ ≤ g * (g * g + g) := Nat.mul_le_mul_right _ hφ

def w099463 (g a b : ℕ) : ℕ := a * g + 2 * (b + 1) + (b + 2 + 2 * g) + 6 * g * g + 3 * g

theorem w846640 [Fintype γ] [Fintype Φ] [Fintype B] {g : ℕ} {𝓜 : v827334 γ s Φ B} (hM : w674945 g 𝓜)
    {φ : Type} [Fintype φ] (κ : φ → v943885 Φ B s) {l D : ℕ} (hl : l ≤ g) (hD : D ≤ g) (hκ : ∀ f, w216022 g (κ f)) :
    w420545 (w099463 g (l + D + 2) (w942959 κ)) (v738330 𝓜 κ l D) := by
  unfold w099463
  refine ⟨w586498 (by nlinarith) (w968226 hM.2.1 _ _),
    w069882 (by nlinarith) (w875865 hM.2.2.1),
    fun f i => w069882 (by nlinarith) (w526068 hM (hκ f) _ _ i),
    fun f => w069882 (by nlinarith) (w290038 hM (κ f) hl hD _ _)⟩

theorem w934774 {G : ℕ → ℕ} (hG : w767388 G) {g a b : ℕ} (ha : a ≤ g + 2) (hb : b ≤ g * (g * g + g)) :
    w099463 g a b ≤ G (G g) := by
  have h1 : (g + 2) ^ 2 ≤ G g := (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 g)
  have h2 := hG.2 (G g)
  have w535100 := Nat.mul_le_mul_right g ha
  have h3 : w099463 g a b ≤ 4 * ((g + 2) ^ 2 * (g + 2)) := by unfold w099463; nlinarith
  have h4 : (g + 2) ^ 2 * (g + 2) ≤ G g * G g := Nat.mul_le_mul h1 (by nlinarith)
  have h5 : G g + 2 ≤ (G g + 2) ^ G g := Nat.le_self_pow (by nlinarith) _
  have w911673 : G g * G g ≤ (G g + 2) ^ 2 := by nlinarith
  rw [pow_add] at h2
  calc w099463 g a b ≤ 4 * (G g * G g) := h3.trans (Nat.mul_le_mul_left _ h4)
    _ ≤ (G g + 2) ^ G g * (G g + 2) ^ 2 := Nat.mul_le_mul (by nlinarith) w911673
    _ ≤ G (G g) := h2


end w324776

open w324776 in
theorem w783495 : w324776 := by
  intro G G' hL γ Φ B _ _ _ s 𝓜 φ _ κ l D g hM hg hκ
  refine ⟨v738330 𝓜 κ l D, ?_, ?_, ?_, ?_⟩
  · have hb : w942959 κ ≤ g * (g * g + g) := w578595 (by have := hM.1; omega) (by omega) hκ
    have hle : w099463 g (l + D + 2) (w942959 κ) ≤ G' g :=
      Lift.le hL (i := 2) (w934774 hL.1 (by omega) hb) (by norm_num)
    obtain ⟨h1, h2, h3, h4⟩ := w846640 hM κ (l := l) (D := D) (by omega) (by omega) hκ
    exact ⟨w586498 hle h1, w069882 hle h2, fun f i => w069882 hle (h3 f i),
      fun f => w069882 hle (h4 f)⟩
  · intro I hI S _ c x Θ hc hD hW
    have hd : w021680 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD (by
      show w021680 c x (v198511 _ _ _) = 0
      rw [w727557, h, zero_pow (by omega), zero_mul])
    have hW' : w930919 c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← w073878]; exact hW
    have h := (hI S c (x ∘ Sum.inl) Θ (fun f => (w021680 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ * w930919 c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    show w930919 c x Θ (Polynomial.derivative (𝓜.W.map w354809)) ≠ 0
    rw [Polynomial.derivative_map, w073878]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW w512847 hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
    have w575570 : IsUnit (w021680 c' x (v738330 𝓜 κ l D).D) := WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have w938349 := w575570
    change IsUnit (w021680 c' x (v198511 _ _ _)) at w938349
    rw [w727557, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega), IsUnit.mul_iff] at w938349
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := w938349
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    set u : Bool → (WittVector p S)ˣ := fun j => (hxu j).unit
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    set v : Φ → WittVector p S := fun f => ↑U⁻¹ * w930919 c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have w573381 : ∀ f, w021680 c' (x ∘ Sum.inl) 𝓜.dl * v f = w930919 c' (x ∘ Sum.inl) Θ (𝓜.el f) := fun f => by
      rw [← hU]; exact U.mul_inv_cancel_left _
    have hW' : w930919 c' (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rw [← w073878]; exact hW
    have hZ' : Z = (κ f).w719260 𝓜 v u := funext fun i => w575570.mul_left_cancel ((w512847 i).trans
      (w114823 𝓜 w573381 u hx (κ f) (by omega) (w127123 κ f) i))
    have hβ' : β = (κ f).w464261 𝓜 l D v u := w575570.mul_left_cancel (hβ.trans
      (w040031 𝓜 w573381 u hx (κ f) (by omega) (w322750 κ f)))
    rw [hZ', hβ']
    exact hF S (fun i => x (.inl i)) Θ v u (hU ▸ U.isUnit) hW' w573381
  · intro F _ c t ϑ v u hdl hW w573381 x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have ht : x ∘ Sum.inl = t := rfl
    have hv' : ∀ f, w021680 c (x ∘ Sum.inl) 𝓜.dl * v f = w930919 c (x ∘ Sum.inl) ϑ (𝓜.el f) := by
      rw [ht]; exact w573381
    have hD : w021680 c x (v738330 𝓜 κ l D).D ≠ 0 := by
      show w021680 c x (v198511 _ _ _) ≠ 0
      rw [w727557, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) (pow_ne_zero _ (mul_ne_zero (Units.ne_zero _) (Units.ne_zero _)))
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · show w930919 c x ϑ (𝓜.W.map w354809) = 0
      rw [w073878]; exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact w114823 𝓜 hv' u hx (κ f) (by omega) (w127123 κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact w040031 𝓜 hv' u hx (κ f) (by omega) (w322750 κ f)

end w439130.V.w618655.v477383
