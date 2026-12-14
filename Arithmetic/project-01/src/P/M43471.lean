module
public import P.M18985

@[expose] public section

noncomputable section
namespace w439130.V.v756704
open w357961 w357961.w560388.w846893
open w439130.w966260.Core (v827334)

namespace w054419
variable {γ Φ B : Type} {s : ℕ}

abbrev w122100 : γ ⊕ Fin s → γ ⊕ (Fin s ⊕ Bool) := Sum.map id Sum.inl

def w354809 : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  (MvPolynomial.rename (w122100 (γ := γ) (s := s))).toRingHom

def w361522 (j : Bool) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ := MvPolynomial.X (Sum.inr (Sum.inr j))

def v198511 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  w354809 dl ^ a * (w361522 false * w361522 true) ^ (b + 1)

def w136368 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b k : ℕ) (j : Bool) (z : ℤ)
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  Polynomial.C (w354809 dl ^ (a - k) * w361522 (!j) ^ (b + 1) * w361522 j ^ ((b : ℤ) + 1 + z).toNat) * P

def w745937 (𝓜 : v827334 γ s Φ B) (g : Φ) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) := (𝓜.el g).map w354809

def w567920 (𝓜 : v827334 γ s Φ B) (a b : ℕ) (κ : v943885 Φ B s) :
    v298554 Φ s → Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)
  | .inl none => w136368 𝓜.dl a b 1 κ.side 0 (w745937 𝓜 (𝓜.inv κ.top))
  | .inl (some g) => w136368 𝓜.dl a b 2 κ.side 0 (w745937 𝓜 g * w745937 𝓜 (𝓜.inv κ.top))
  | .inr (.inl none) => w136368 𝓜.dl a b 0 κ.side 1 1
  | .inr (.inl (some i)) => w136368 𝓜.dl a b 1 κ.side (-κ.e i) (w745937 𝓜 (𝓜.fr κ.frame i))
  | .inr (.inr i) => w136368 𝓜.dl a b 1 κ.side (κ.e i + κ.ε) (w745937 𝓜 (𝓜.inv (𝓜.fr κ.frame i)))

def w103371 (𝓜 : v827334 γ s Φ B) (l D a b : ℕ) (κ : v943885 Φ B s) : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  w136368 𝓜.dl a b (l + D) κ.side (-(κ.N : ℤ)) (w745937 𝓜 (𝓜.w353116 κ.frame) ^ l * w745937 𝓜 κ.top ^ D)

def w942959 {φ : Type} [Fintype φ] (κ : φ → v943885 Φ B s) : ℕ := ∑ f, (∑ i, ((κ f).e i).natAbs + (κ f).N)

def v738330 (𝓜 : v827334 γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → v943885 Φ B s) (l D : ℕ) :
    v748001 γ (Fin s ⊕ Bool) (v298554 Φ s) φ where
  D := v198511 𝓜.dl (l + D + 2) (w942959 κ)
  W := 𝓜.W.map w354809
  z f := w567920 𝓜 (l + D + 2) (w942959 κ) (κ f)
  β f := w103371 𝓜 l D (l + D + 2) (w942959 κ) (κ f)
  monic := 𝓜.monic.1.map _

theorem w127123 {φ : Type} [Fintype φ] (κ : φ → v943885 Φ B s) (f : φ) (i : Fin s) :
    ((κ f).e i).natAbs ≤ w942959 κ :=
  calc ((κ f).e i).natAbs ≤ ∑ i, ((κ f).e i).natAbs :=
        Finset.single_le_sum (f := fun i => ((κ f).e i).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    _ ≤ ∑ i, ((κ f).e i).natAbs + (κ f).N := Nat.le_add_right _ _
    _ ≤ w942959 κ := Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

theorem w322750 {φ : Type} [Fintype φ] (κ : φ → v943885 Φ B s) (f : φ) : (κ f).N ≤ w942959 κ :=
  (Nat.le_add_left _ _).trans (Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f))

section Eval
variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ Bool → S) (Θ : S)

theorem w787716 (q : MvPolynomial (γ ⊕ Fin s) ℤ) : w021680 c x (w354809 q) = w021680 c (x ∘ Sum.inl) q := by
  simp [w021680, w354809, MvPolynomial.eval₂_rename, Sum.elim_comp_map]

theorem w992047 (j : Bool) : w021680 c x (w361522 j) = x (.inr j) := by
  simp [w021680, w361522]

theorem w727557 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    w021680 c x (v198511 dl a b) = w021680 c (x ∘ Sum.inl) dl ^ a * (x (.inr false) * x (.inr true)) ^ (b + 1) := by
  simp [v198511, w787716, w992047]

theorem w266687 (P P' : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    w930919 c x Θ (P * P') = w930919 c x Θ P * w930919 c x Θ P' := by
  simp [w930919]

theorem w410136 (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (n : ℕ) :
    w930919 c x Θ (P ^ n) = w930919 c x Θ P ^ n := by
  rw [w930919, w930919, Polynomial.eval₂_pow]

theorem w073878 (P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w930919 c x Θ (P.map w354809) = w930919 c (x ∘ Sum.inl) Θ P := by
  rw [w930919, Polynomial.eval₂_map]
  congr 1
  exact RingHom.ext (w787716 c x)

variable {c x Θ}

theorem w163450 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) (dl : MvPolynomial (γ ⊕ Fin s) ℤ) {a b k : ℕ}
    (j : Bool) {z : ℤ} (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (w : S) (hk : k ≤ a) (hz : -z ≤ b)
    (hP : w930919 c x Θ P = w021680 c (x ∘ Sum.inl) dl ^ k * w) :
    w930919 c x Θ (w136368 dl a b k j z P) = w021680 c x (v198511 dl a b) * (w * ((u j ^ z : Sˣ) : S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, a = k + r := ⟨a - k, by omega⟩
  have hm : ((((b : ℤ) + 1 + z).toNat : ℕ) : ℤ) = z + ((b + 1 : ℕ) : ℤ) := by
    rw [Int.toNat_of_nonneg (by omega)]; push_cast; ring
  have hu : (u j : S) ^ ((b : ℤ) + 1 + z).toNat = ((u j ^ z : Sˣ) : S) * (u j : S) ^ (b + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 1
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add, hm]
  rw [w136368, w266687, hP, w930919, Polynomial.eval₂_C, w727557]
  simp only [map_mul, map_pow, w787716, w992047, hx, Nat.add_sub_cancel_left, hu]
  cases j <;> simp only [Bool.not_false, Bool.not_true] <;> ring

variable (𝓜 : v827334 γ s Φ B) {v : Φ → S}
  (w573381 : ∀ f, w021680 c (x ∘ Sum.inl) 𝓜.dl * v f = w930919 c (x ∘ Sum.inl) Θ (𝓜.el f))
include w573381

theorem w937626 (g : Φ) : w930919 c x Θ (w745937 𝓜 g) = w021680 c (x ∘ Sum.inl) 𝓜.dl * v g := by
  rw [w745937, w073878, w573381]

theorem w114823 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {a b : ℕ} (κ : v943885 Φ B s)
    (ha : 2 ≤ a) (hb : ∀ i, (κ.e i).natAbs ≤ b) (i : v298554 Φ s) :
    w930919 c x Θ (w567920 𝓜 a b κ i) = w021680 c x (v198511 𝓜.dl a b) * κ.w719260 𝓜 v u i := by
  rcases i with (_ | g) | (_ | i) | i
  · refine (w163450 u hx 𝓜.dl κ.side _ (v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [w937626 𝓜 w573381, pow_one])).trans ?_
    simp [v943885.w719260]
  · refine (w163450 u hx 𝓜.dl κ.side _ (v g * v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [w266687, w937626 𝓜 w573381, w937626 𝓜 w573381]; ring)).trans ?_
    simp [v943885.w719260]
  · refine (w163450 u hx 𝓜.dl κ.side _ 1 (by omega) (by omega)
      (by simp [w930919])).trans ?_
    simp [v943885.w719260]
  · have := hb i
    refine (w163450 u hx 𝓜.dl κ.side _ (v (𝓜.fr κ.frame i)) (by omega) (by omega)
      (by rw [w937626 𝓜 w573381, pow_one])).trans ?_
    rfl
  · have := hb i
    refine (w163450 u hx 𝓜.dl κ.side _ (v (𝓜.inv (𝓜.fr κ.frame i))) (by omega) (by omega)
      (by rw [w937626 𝓜 w573381, pow_one])).trans ?_
    rfl

theorem w040031 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {l D a b : ℕ} (κ : v943885 Φ B s)
    (ha : l + D ≤ a) (hN : κ.N ≤ b) :
    w930919 c x Θ (w103371 𝓜 l D a b κ) = w021680 c x (v198511 𝓜.dl a b) * κ.w464261 𝓜 l D v u := by
  refine (w163450 u hx 𝓜.dl κ.side _ (v (𝓜.w353116 κ.frame) ^ l * v κ.top ^ D) ha (by omega)
    (by rw [w266687, w410136, w410136, w937626 𝓜 w573381, w937626 𝓜 w573381]; ring)).trans ?_
  simp [v943885.w464261, zpow_neg, inv_pow]

end Eval
end w054419

open w054419 in
theorem w717876 : w641554 := by
  intro γ Φ B s 𝓜 φ _ κ l D
  refine ⟨v738330 𝓜 κ l D, ?_, ?_, ?_⟩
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

end w439130.V.v756704
