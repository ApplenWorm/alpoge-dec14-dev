import P.M56347

noncomputable section

namespace w403962.w487073

open w357961 w357961.w560388.w846893

variable {γ Φ B : Type} {s : ℕ}

namespace w641554

def w354809 : MvPolynomial (γ ⊕ Fin s) ℤ →+* MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  (MvPolynomial.rename (Sum.map id Sum.inl)).toRingHom

def w361522 (j : Bool) : MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  MvPolynomial.X (.inr (.inr j))

def v198511 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ :=
  w354809 dl ^ a * (w361522 false * w361522 true) ^ (b + 1)

def w136368 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b k : ℕ) (j : Bool) (z : ℤ)
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  .C (w354809 dl ^ (a - k) * w361522 (!j) ^ (b + 1) * w361522 j ^ ((b : ℤ) + 1 + z).toNat) * P

def w745937 (𝓜 : w759676.w972680 γ s Φ B) (g : Φ) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  (𝓜.el g).map w354809

def w567920 (𝓜 : w759676.w972680 γ s Φ B) (a b : ℕ) (κ : w241067 Φ B s) :
    v298554 Φ s → Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)
  | .inl none => w136368 𝓜.dl a b 1 κ.side 0 (w745937 𝓜 (𝓜.inv κ.top))
  | .inl (some g) => w136368 𝓜.dl a b 2 κ.side 0 (w745937 𝓜 g * w745937 𝓜 (𝓜.inv κ.top))
  | .inr (.inl none) => w136368 𝓜.dl a b 0 κ.side 1 1
  | .inr (.inl (some i)) => w136368 𝓜.dl a b 1 κ.side (-κ.e i) (w745937 𝓜 (𝓜.fr κ.frame i))
  | .inr (.inr i) =>
    w136368 𝓜.dl a b 1 κ.side (κ.e i + κ.ε) (w745937 𝓜 (𝓜.inv (𝓜.fr κ.frame i)))

def w103371 (𝓜 : w759676.w972680 γ s Φ B) (l D a b : ℕ) (κ : w241067 Φ B s) :
    Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ) :=
  w136368 𝓜.dl a b (l + D) κ.side (-(κ.N : ℤ)) (w745937 𝓜 (𝓜.w353116 κ.frame) ^ l * w745937 𝓜 κ.top ^ D)

def w942959 {φ : Type} [Fintype φ] (κ : φ → w241067 Φ B s) : ℕ :=
  ∑ f, (∑ i, ((κ f).e i).natAbs + (κ f).N)

def v738330 (𝓜 : w759676.w972680 γ s Φ B) {φ : Type} [Fintype φ] (κ : φ → w241067 Φ B s)
    (l D : ℕ) : w413887 γ (Fin s ⊕ Bool) (v298554 Φ s) φ where
  D := v198511 𝓜.dl (l + D + 2) (w942959 κ)
  W := 𝓜.W.map w354809
  z f := w567920 𝓜 (l + D + 2) (w942959 κ) (κ f)
  β f := w103371 𝓜 l D (l + D + 2) (w942959 κ) (κ f)
  monic := 𝓜.monic.1.map _

private theorem w338639 {φ : Type} [Fintype φ] (κ : φ → w241067 Φ B s) (f : φ) :
    ∑ i, ((κ f).e i).natAbs + (κ f).N ≤ w942959 κ :=
  Finset.single_le_sum (f := fun f => ∑ i, ((κ f).e i).natAbs + (κ f).N)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ f)

theorem w127123 {φ : Type} [Fintype φ] (κ : φ → w241067 Φ B s) (f : φ)
    (i : Fin s) : ((κ f).e i).natAbs ≤ w942959 κ :=
  ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
    (Nat.le_add_right _ _)).trans (w338639 κ f)

theorem w322750 {φ : Type} [Fintype φ] (κ : φ → w241067 Φ B s) (f : φ) :
    (κ f).N ≤ w942959 κ :=
  (Nat.le_add_left _ _).trans (w338639 κ f)

section Eval

variable {S : Type} [CommRing S] (c : γ → S) (x : Fin s ⊕ Bool → S) (Θ : S)

private theorem w017030 (q : MvPolynomial (γ ⊕ Fin s) ℤ) :
    w002467 c x (w354809 q) = w002467 c (x ∘ Sum.inl) q := by
  simp [w002467, w354809, MvPolynomial.eval₂_rename, Sum.elim_comp_map]

private theorem w205618 (j : Bool) : w002467 c x (w361522 j) = x (.inr j) := by
  simp [w002467, w361522]

theorem w727557 (dl : MvPolynomial (γ ⊕ Fin s) ℤ) (a b : ℕ) :
    w002467 c x (v198511 dl a b) =
      w002467 c (x ∘ Sum.inl) dl ^ a * (x (.inr false) * x (.inr true)) ^ (b + 1) := by
  simp [v198511, w017030, w205618]

private theorem w462235 (P P' : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) :
    w678977 c x Θ (P * P') = w678977 c x Θ P * w678977 c x Θ P' :=
  Polynomial.eval₂_mul _ _

private theorem w965698 (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ))
    (n : ℕ) :
    w678977 c x Θ (P ^ n) = w678977 c x Θ P ^ n :=
  Polynomial.eval₂_pow _ _ _

theorem w073878 (P : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)) :
    w678977 c x Θ (P.map w354809) = w678977 c (x ∘ Sum.inl) Θ P := by
  rw [w678977, Polynomial.eval₂_map]
  exact congrArg (Polynomial.eval₂ · Θ P) (RingHom.ext (w017030 c x))

variable {c x Θ}

private theorem w355703 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j)
    (dl : MvPolynomial (γ ⊕ Fin s) ℤ) {a b k : ℕ} (j : Bool) {z : ℤ}
    (P : Polynomial (MvPolynomial (γ ⊕ (Fin s ⊕ Bool)) ℤ)) (w : S) (hk : k ≤ a) (hz : -z ≤ b)
    (hP : w678977 c x Θ P = w002467 c (x ∘ Sum.inl) dl ^ k * w) :
    w678977 c x Θ (w136368 dl a b k j z P) =
      w002467 c x (v198511 dl a b) * (w * ((u j ^ z : Sˣ) : S)) := by
  obtain ⟨r, rfl⟩ : ∃ r, a = k + r := ⟨a - k, by omega⟩
  have hu : (u j : S) ^ ((b : ℤ) + 1 + z).toNat = ((u j ^ z : Sˣ) : S) * (u j : S) ^ (b + 1) := by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast,
      ← zpow_natCast, ← zpow_add, Int.toNat_of_nonneg (by omega)]
    push_cast; ring_nf
  rw [w136368, w462235, hP, w678977, Polynomial.eval₂_C, w727557]
  simp only [map_mul, map_pow, w017030, w205618, hx,
    Nat.add_sub_cancel_left, hu]
  cases j <;> simp only [Bool.not_false, Bool.not_true] <;> ring

variable (𝓜 : w759676.w972680 γ s Φ B) {v : Φ → S}
  (w573381 : ∀ f, w002467 c (x ∘ Sum.inl) 𝓜.dl * v f =
    w678977 c (x ∘ Sum.inl) Θ (𝓜.el f))
include w573381

private theorem w372987 (g : Φ) :
    w678977 c x Θ (w745937 𝓜 g) = w002467 c (x ∘ Sum.inl) 𝓜.dl * v g := by
  rw [w745937, w073878, w573381]

theorem w114823 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {a b : ℕ}
    (κ : w241067 Φ B s) (ha : 2 ≤ a) (hb : ∀ i, (κ.e i).natAbs ≤ b) (i : v298554 Φ s) :
    w678977 c x Θ (w567920 𝓜 a b κ i) =
      w002467 c x (v198511 𝓜.dl a b) * κ.w719260 𝓜 v u i := by
  have hl := w372987 𝓜 w573381
  rcases i with (_ | g) | (_ | i) | i
  · exact (w355703 u hx _ _ _ (v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [hl, pow_one])).trans (by simp [w241067.w719260])
  · exact (w355703 u hx _ _ _ (v g * v (𝓜.inv κ.top)) (by omega) (by omega)
      (by rw [w462235, hl, hl]; ring)).trans
      (by simp [w241067.w719260])
  · exact (w355703 u hx _ _ _ 1 (by omega) (by omega)
      (by simp [w678977])).trans (by simp [w241067.w719260])
  · exact w355703 u hx _ _ _ (v (𝓜.fr κ.frame i)) (by omega)
      (by have := hb i; omega) (by rw [hl, pow_one])
  · exact w355703 u hx _ _ _ (v (𝓜.inv (𝓜.fr κ.frame i))) (by omega)
      (by have := hb i; omega) (by rw [hl, pow_one])

theorem w040031 (u : Bool → Sˣ) (hx : ∀ j, x (.inr j) = u j) {l D a b : ℕ}
    (κ : w241067 Φ B s) (ha : l + D ≤ a) (hN : κ.N ≤ b) :
    w678977 c x Θ (w103371 𝓜 l D a b κ) =
      w002467 c x (v198511 𝓜.dl a b) * κ.w464261 𝓜 l D v u := by
  refine (w355703 u hx _ _ _ (v (𝓜.w353116 κ.frame) ^ l * v κ.top ^ D) ha (by omega)
    ?_).trans (by simp [w241067.w464261, zpow_neg, inv_pow])
  rw [w462235, w965698, w965698,
    w372987 𝓜 w573381, w372987 𝓜 w573381]
  ring

end Eval

end w641554

open w641554 in
theorem w713136 (γ Φ B : Type) (s : ℕ) (𝓜 : w759676.w972680 γ s Φ B) (φ : Type)
    [Finite φ] (κ : φ → w241067 Φ B s) (l D : ℕ) :
    ∃ 𝒜 : w413887 γ (Fin s ⊕ Bool) (v298554 Φ s) φ,
      (∀ I, w472808 𝓜 I → 𝒜.w940079 I) ∧
      (∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (c : γ → WittVector p (w080701.w702044 p)) (f : φ) Q R,
        (κ f).w042895 𝓜 l D p n c Q R → 𝒜.w215566 p n c f Q R) ∧
      ∀ (F : Type) [Field F] (c : γ → F) (t : Fin s → F) (ϑ : F) (v : Φ → F) (u : Bool → Fˣ),
        w002467 c t 𝓜.dl ≠ 0 → w678977 c t ϑ 𝓜.W = 0 →
        (∀ f, w002467 c t 𝓜.dl * v f = w678977 c t ϑ (𝓜.el f)) →
        let x : Fin s ⊕ Bool → F := Sum.elim t fun j => u j
        w002467 c x 𝒜.D ≠ 0 ∧ w678977 c x ϑ 𝒜.W = 0 ∧
          (∀ f i, w678977 c x ϑ (𝒜.z f i) / w002467 c x 𝒜.D =
            (κ f).w719260 𝓜 v u i) ∧
          ∀ f, w678977 c x ϑ (𝒜.β f) / w002467 c x 𝒜.D =
            (κ f).w464261 𝓜 l D v u := by
  have := Fintype.ofFinite φ
  refine ⟨v738330 𝓜 κ l D, fun I hI S _ c x Θ hc hD hW => ?_, ?_, ?_⟩
  · have hd : w002467 c (x ∘ Sum.inl) 𝓜.dl ≠ 0 := fun h => hD <| by
      change w002467 c x (v198511 _ _ _) = 0
      rw [w727557, h, zero_pow (by omega), zero_mul]
    have hW' : w678977 c (x ∘ Sum.inl) Θ 𝓜.W = 0 := by rwa [← w073878]
    have h := (hI S c (x ∘ Sum.inl) Θ
      (fun f => (w002467 c (x ∘ Sum.inl) 𝓜.dl)⁻¹ *
        w678977 c (x ∘ Sum.inl) Θ (𝓜.el f))
      hc (isUnit_iff_ne_zero.mpr hd) hW' fun f => mul_inv_cancel_left₀ hd _).1
    change w678977 c x Θ (Polynomial.derivative (𝓜.W.map w354809)) ≠ 0
    rw [Polynomial.derivative_map, w073878]
    exact h.ne_zero
  · intro p _ n c f Q R hF S _ _ _ x Θ β Z c' hD0 hW w512847 hβ
    have : CharP S p := charP_of_injective_algebraMap (algebraMap (w080701.w702044 p) S).injective p
    have w575570 : IsUnit (w002467 c' x (v738330 𝓜 κ l D).D) :=
      WittVector.isUnit_of_coeff_zero_ne_zero _ hD0
    have w938349 : IsUnit (w002467 c' x (v198511 _ _ _)) := w575570
    rw [w727557, IsUnit.mul_iff, isUnit_pow_iff (by omega), isUnit_pow_iff (by omega),
      IsUnit.mul_iff] at w938349
    obtain ⟨⟨U, hU⟩, hx0, hx1⟩ := w938349
    have hxu : ∀ j, IsUnit (x (.inr j)) := fun j => by cases j <;> assumption
    let u j := (hxu j).unit
    let v f := ↑U⁻¹ * w678977 c' (x ∘ Sum.inl) Θ (𝓜.el f)
    have w573381 : ∀ f, w002467 c' (x ∘ Sum.inl) 𝓜.dl * v f =
        w678977 c' (x ∘ Sum.inl) Θ (𝓜.el f) :=
      fun f => by rw [← hU]; exact U.mul_inv_cancel_left _
    have hx : ∀ j, x (.inr j) = u j := fun j => (hxu j).unit_spec.symm
    have hZ' : Z = (κ f).w719260 𝓜 v u := funext fun i => w575570.mul_left_cancel <| (w512847 i).trans <|
      w114823 𝓜 w573381 u hx (κ f) (by omega) (w127123 κ f) i
    have hβ' : β = (κ f).w464261 𝓜 l D v u := w575570.mul_left_cancel <| hβ.trans <|
      w040031 𝓜 w573381 u hx (κ f) (by omega) (w322750 κ f)
    rw [hZ', hβ']
    exact hF S (x ∘ Sum.inl) Θ v u (hU ▸ U.isUnit) (by rwa [← w073878]) w573381
  · intro F _ c t ϑ v u hdl hW w573381 x
    have hx : ∀ j, x (.inr j) = u j := fun _ => rfl
    have hv' : ∀ f, w002467 c (x ∘ Sum.inl) 𝓜.dl * v f =
        w678977 c (x ∘ Sum.inl) ϑ (𝓜.el f) := w573381
    have hD : w002467 c x (v738330 𝓜 κ l D).D ≠ 0 := by
      change w002467 c x (v198511 _ _ _) ≠ 0
      rw [w727557, hx, hx]
      exact mul_ne_zero (pow_ne_zero _ hdl) <|
        pow_ne_zero _ (mul_ne_zero (u _).ne_zero (u _).ne_zero)
    refine ⟨hD, ?_, fun f i => ?_, fun f => ?_⟩
    · change w678977 c x ϑ (𝓜.W.map w354809) = 0
      rw [w073878]
      exact hW
    · rw [div_eq_iff hD, mul_comm]
      exact w114823 𝓜 hv' u hx (κ f) (by omega) (w127123 κ f) i
    · rw [div_eq_iff hD, mul_comm]
      exact w040031 𝓜 hv' u hx (κ f) (by omega) (w322750 κ f)

end w403962.w487073

end
