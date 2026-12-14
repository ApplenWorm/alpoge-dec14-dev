import P.M94889

noncomputable section

open Filter Equiv

namespace w439130.w705092.w494574.w459383
open w439130.w705092.Order w439130.w705092.v256363

variable {d : ℕ} {V : Type} [DecidableEq V] [Fintype V]

section Walk
variable (hw : w014962) (ε : Fin (d + 2) → Sym2 V)
include hw

private theorem w413248 (v : V) : v380217 ε v 1 = v := (hw d V ε v).2.1

private theorem w784523 (v : V) (g h : Order.v895175 (d + 2)) : v380217 ε v (g * h) = v380217 ε (v380217 ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).1

private theorem w033457 (v : V) (g h : Order.v895175 (d + 2)) :
    v809484 ε v (g * h) = v809484 ε v g * v809484 ε (v380217 ε v g) h :=
  (((hw d V ε v).2.2.2.2 g).1 h).2

private theorem w944533 (v : V) (g : Order.v895175 (d + 2)) : v380217 ε v (v809484 ε v g) = v380217 ε v g :=
  ((hw d V ε v).2.2.2.2 g).2.1

private theorem w871390 (v : V) (g : Order.v895175 (d + 2)) : v809484 ε v (v809484 ε v g) = v809484 ε v g :=
  ((hw d V ε v).2.2.2.2 g).2.2.1

private theorem w498426 {v : V} {A : Order.v895175 (d + 2)} (hA : v380217 ε v A = v) : v380217 ε v A⁻¹ = v := by
  have h := w784523 hw ε v A A⁻¹
  rwa [mul_inv_cancel, w413248 hw, hA, eq_comm] at h

private theorem w394024 {v : V} {B : Order.v895175 (d + 2)} (hB : v380217 ε v B = v) (n : ℤ) :
    v380217 ε v (B ^ n) = v := by
  induction n using Int.induction_on with
  | zero => simpa using w413248 hw ε v
  | succ n ih => rw [zpow_add_one, w784523 hw, ih, hB]
  | pred n ih => rw [zpow_sub_one, w784523 hw, ih, w498426 hw ε hB]

private theorem w624943 {v : V} {A : Order.v895175 (d + 2)} (hA : v380217 ε v A = v) (x : Order.v895175 (d + 2)) :
    v809484 ε v (A⁻¹ * v809484 ε v x * A) = v809484 ε v (A⁻¹ * x * A) := by
  have hA' := w498426 hw ε hA
  rw [w033457 hw, w033457 hw, w784523 hw, hA', w871390 hw, w944533 hw,
    w033457 hw, w033457 hw, w784523 hw, hA']

end Walk

private theorem w241070 (hw : w014962) (ε : Fin (d + 2) → Sym2 V) (w : V) (n : ℕ) :
    v380217 ε w (v394181 .univ ^ n) = (fun u => v380217 ε u (v394181 .univ))^[n] w := by
  induction n with
  | zero => simpa using w413248 hw ε w
  | succ n ih => rw [pow_succ, w784523 hw, ih, Function.iterate_succ_apply']

private theorem w063270 (hw : w014962) {ε : Fin (d + 2) → Sym2 V} (hε : w447035 ε) (w : V) :
    v380217 ε w (v394181 .univ ^ Fintype.card V) = w := by
  set f : V → V := fun u => v380217 ε u (v394181 .univ)
  have w571671 : ∀ a b, ∃ n : ℕ, f^[n] a = b := fun a b => by
    obtain ⟨n, hn⟩ := hε a b
    exact ⟨n, (w241070 hw ε a n).symm.trans hn⟩
  have hper : w ∈ Function.periodicPts f := by
    obtain ⟨n, hn⟩ := w571671 (f w) w
    exact Function.mk_mem_periodicPts n.succ_pos (by
      show f^[n + 1] w = w
      rwa [Function.iterate_succ_apply])
  have hbij : Function.Bijective fun k : Fin (Function.minimalPeriod f w) => f^[k] w := by
    refine ⟨fun a b hab => Fin.ext (Function.iterate_injOn_Iio_minimalPeriod a.2 b.2 hab), fun b => ?_⟩
    obtain ⟨n, hn⟩ := w571671 w b
    exact ⟨⟨n % Function.minimalPeriod f w,
      Nat.mod_lt _ (Function.minimalPeriod_pos_of_mem_periodicPts hper)⟩,
      Function.iterate_mod_minimalPeriod_eq.trans hn⟩
  have hcard : Fintype.card V = Function.minimalPeriod f w := by
    rw [← Fintype.card_of_bijective hbij, Fintype.card_fin]
  rw [w241070 hw ε w, hcard]
  exact Function.iterate_minimalPeriod


private theorem w782738 (hw : w014962) {ε : Fin (d + 2) → Sym2 V} (hε : w447035 ε) (w : V) (n : ℤ) :
    v380217 ε w ((v394181 .univ ^ Fintype.card V) ^ n) = w :=
  w394024 hw ε (w063270 hw hε w) n

private theorem w280227 (hw : w014962) {ε : Fin (d + 2) → Sym2 V} (hε : w447035 ε) {v : V}
    {y : Order.v895175 (d + 2)} (hy : w932892 ε .univ v y) (n : ℤ) :
    w932892 ε .univ v (((v394181 .univ ^ Fintype.card V) ^ n)⁻¹ * y * (v394181 .univ ^ Fintype.card V) ^ n) := by
  set A := (v394181 (d := d + 2) .univ ^ Fintype.card V) ^ n
  intro m hm
  apply hy m
  have hA' : v380217 ε v A⁻¹ = v := by
    rw [← zpow_neg]; exact w782738 hw hε v (-n)
  have hc : Commute A (v394181 .univ ^ m) := by
    simp only [A, ← zpow_natCast, ← zpow_mul]; exact Commute.zpow_zpow_self _ _ _
  have e1 := w624943 hw ε hA' (A⁻¹ * y * A)
  have e2 := w624943 hw ε hA' (v394181 .univ ^ m)
  rw [hm, e2, inv_inv, hc.eq, mul_assoc, mul_inv_cancel, mul_one] at e1
  rw [e1]; congr 1; group

section w722607
variable {Γ : Type} [Group Γ] {W : Γ → ℤ}

private theorem w355808 (hinv : ∀ g, W g⁻¹ = -W g) (x y : Γ) : w939607 W y x = -w939607 W x y := by
  unfold w939607
  have : y⁻¹ * x = (x⁻¹ * y)⁻¹ := by group
  rw [this, hinv]; ring

private theorem w097058 (hinv : ∀ g, W g⁻¹ = -W g) (x : Γ) : w939607 W x x = 0 := by
  have h1 : W 1 = 0 := by have := hinv 1; rw [inv_one] at this; linarith
  unfold w939607; rw [inv_mul_cancel, h1]; ring

private theorem w651435 (x y z : Γ) :
    w939607 W x z = w939607 W x y + w939607 W y z - w939607 W (x⁻¹ * y) (x⁻¹ * z) := by
  unfold w939607
  have : (x⁻¹ * y)⁻¹ * (x⁻¹ * z) = y⁻¹ * z := by group
  rw [this]; ring

private theorem w480048 {δ : Γ} (hW : w984691 W δ) {x y z : Γ} (hx : x ≠ 1) (hy : y ≠ 1) (hz : z ≠ 1)
    (hxy : w939607 W x y = 1) (hyz : w939607 W y z = 1) : w939607 W x z = 1 := by
  rcases eq_or_ne x y with rfl | hxy'
  · rw [w097058 hW.inv] at hxy; exact absurd hxy (by norm_num)
  rcases eq_or_ne y z with rfl | w374205
  · rw [w097058 hW.inv] at hyz; exact absurd hyz (by norm_num)
  rcases eq_or_ne x z with rfl | hxz
  · rw [w355808 hW.inv, hxy] at hyz; exact absurd hyz (by norm_num)
  · have h1 := hW.unit x z hx hz hxz
    have h2 := hW.unit (x⁻¹ * y) (x⁻¹ * z) (by rwa [Ne, inv_mul_eq_one]) (by rwa [Ne, inv_mul_eq_one])
      (fun e => w374205 (mul_left_cancel e))
    have := w651435 (W := W) x y z
    omega

end w722607

omit [Fintype V] in
private theorem w008216 (w645889 : v635669) {ε : Fin (d + 2) → Sym2 V}
    {φ : MulAut (Order.v895175 (d + 2))} (hφ : w891620 φ ε ε) {n : ℕ} (hn : 0 < n) (h : w847327 (φ ^ n) ε) :
    w847327 φ ε := by
  intro w g
  have hW := w645889 d
  let x : ℕ → Order.v895175 (d + 2) := fun k => v809484 ε w ((φ ^ k) g)
  have hsucc : ∀ k, (φ ^ (k + 1)) g = φ ((φ ^ k) g) := fun k => by rw [pow_succ', MulAut.mul_apply]
  have w313712 : ∀ k, x k = 1 ↔ x 0 = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => show v809484 ε w ((φ ^ (k + 1)) g) = 1 ↔ _; rw [hsucc, (hφ.2 w _).2.1]; exact ih
  have w424931 : ∀ k, w939607 w077945 (x (k + 1)) (x (k + 2)) = w939607 w077945 (x k) (x (k + 1)) := by
    intro k
    show w939607 w077945 (v809484 ε w ((φ ^ (k + 1)) g)) (v809484 ε w ((φ ^ (k + 1 + 1)) g)) =
      w939607 w077945 (v809484 ε w ((φ ^ k) g)) (v809484 ε w ((φ ^ (k + 1)) g))
    rw [hsucc (k + 1), hsucc k]
    exact (hφ.2 w _).2.2 _
  have hper : x n = x 0 := by
    show v809484 ε w ((φ ^ n) g) = v809484 ε w ((φ ^ 0) g)
    rw [pow_zero]; exact h w g
  by_contra w713276
  have h1 : x 1 ≠ x 0 := by
    show v809484 ε w ((φ ^ 1) g) ≠ v809484 ε w ((φ ^ 0) g)
    rwa [pow_one, pow_zero]
  by_cases h0 : x 0 = 1
  · exact h1 (((w313712 1).2 h0).trans h0.symm)
  have hne1 : ∀ k, x k ≠ 1 := fun k hk => h0 ((w313712 k).1 hk)
  have hconst : ∀ k, w939607 w077945 (x k) (x (k + 1)) = w939607 w077945 (x 0) (x 1) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [w424931, ih]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rcases hW.unit (x 0) (x 1) (hne1 0) (hne1 1) h1.symm with hs | hs
  · have key : ∀ k, w939607 w077945 (x 0) (x (k + 1)) = 1 := by
      intro k
      induction k with
      | zero => exact hs
      | succ k ih => exact w480048 hW (hne1 0) (hne1 _) (hne1 _) ih ((hconst _).trans hs)
    have := key m
    rw [hper, w097058 hW.inv] at this
    exact absurd this (by norm_num)
  · have key : ∀ k, w939607 w077945 (x (k + 1)) (x 0) = 1 := by
      intro k
      induction k with
      | zero => rw [w355808 hW.inv, hs]; rfl
      | succ k ih =>
        exact w480048 hW (hne1 _) (hne1 _) (hne1 0) (by rw [w355808 hW.inv, hconst, hs]; rfl) ih
    have := key m
    rw [hper, w097058 hW.inv] at this
    exact absurd this (by norm_num)


section Carry
variable (hc : w108579) {ε ε' ε'' : Fin (d + 2) → Sym2 V} {φ ψ : MulAut (Order.v895175 (d + 2))}
include hc

private theorem w006381 (h : w891620 φ ε ε') : w891620 φ⁻¹ ε' ε := ((hc d V ε).2.1 φ ε' h).1

private theorem w094877 (h : w891620 φ ε ε') (h' : w891620 ψ ε' ε'') : w891620 (ψ * φ) ε ε'' :=
  ((hc d V ε).2.1 φ ε' h).2.1 ψ ε'' h'

private theorem w873678 (h : w891620 φ ε ε') (w : V) (a b : Order.v895175 (d + 2)) :
    v809484 ε' w (φ a) = v809484 ε' w (φ b) ↔ v809484 ε w a = v809484 ε w b :=
  (((hc d V ε).2.1 φ ε' h).2.2 w a).1 b

private theorem w217979 (h : w891620 φ ε ε') (w : V) (g : Order.v895175 (d + 2)) :
    w932892 ε' .univ w (φ g) ↔ w932892 ε .univ w g :=
  (((hc d V ε).2.1 φ ε' h).2.2 w g).2

private theorem w614492 (hβ : w891620 ψ ε' ε) : w847327 (ψ * (φ * ψ⁻¹)) ε ↔ w847327 φ ε' := by
  constructor
  · intro h w y
    have := h w (ψ y)
    simp only [MulAut.mul_apply, MulAut.inv_apply_self] at this
    exact (w873678 hc hβ w _ _).1 this
  · intro h w x
    have := (w873678 hc hβ w (φ (ψ⁻¹ x)) (ψ⁻¹ x)).2 (h w _)
    simpa [MulAut.mul_apply] using this

end Carry

private def w428991 (hc : w108579) (ε : Fin (d + 2) → Sym2 V) : Subgroup (MulAut (Order.v895175 (d + 2))) where
  carrier := {φ | w891620 φ ε ε}
  one_mem' := (hc d V ε).1
  mul_mem' ha hb := w094877 hc hb ha
  inv_mem' ha := w006381 hc ha

open Classical in
private def v245830 (ε₀ ε : Fin (d + 2) → Sym2 V) : MulAut (Order.v895175 (d + 2)) :=
  if h : ∃ β, w891620 β ε ε₀ then h.choose else 1

omit [Fintype V] in
private theorem w887428 {ε₀ ε : Fin (d + 2) → Sym2 V} (h : ∃ β, w891620 β ε ε₀) :
    w891620 (v245830 ε₀ ε) ε ε₀ := by
  unfold v245830
  split_ifs
  exact h.choose_spec

private theorem w711146 (hc : w108579) {ε₀ ε ε' : Fin (d + 2) → Sym2 V} {φ : MulAut (Order.v895175 (d + 2))}
    (h : ∃ β, w891620 β ε ε₀) (hφ : w891620 φ ε ε') :
    v245830 ε₀ ε' * (φ * (v245830 ε₀ ε)⁻¹) ∈ w428991 hc ε₀ :=
  w094877 hc (w094877 hc (w006381 hc (w887428 h)) hφ)
    (w887428 ⟨_, w094877 hc (w006381 hc hφ) (w887428 h)⟩)

private abbrev w328635 (ε : Fin (d + 2) → Sym2 V) (v : V) : Type :=
  {t : Order.v895175 (d + 2) // v809484 ε v t = t ∧ w932892 ε .univ v t}

private def w205077 (hw : w014962) (ε : Fin (d + 2) → Sym2 V) (v : V) (g : Order.v895175 (d + 2))
    (hg : w932892 ε .univ v g) : w328635 ε v :=
  ⟨v809484 ε v g, w871390 hw ε v g, fun n => by rw [w871390 hw]; exact hg n⟩

private def w662611 (hw : w014962) (hc : w108579) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (φ : w428991 hc ε) (t : w328635 ε v) : w328635 ε v :=
  w205077 hw ε v (φ.1 t.1) ((w217979 hc φ.2 v t.1).2 t.2.2)

private theorem w499872 (hw : w014962) (hc : w108579) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (φ ψ : w428991 hc ε) (t : w328635 ε v) :
    w662611 hw hc ε v (φ * ψ) t = w662611 hw hc ε v φ (w662611 hw hc ε v ψ t) := by
  apply Subtype.ext
  show v809484 ε v ((φ.1 * ψ.1) t.1) = v809484 ε v (φ.1 (v809484 ε v (ψ.1 t.1)))
  rw [MulAut.mul_apply]
  exact (w873678 hc φ.2 v _ _).2 (w871390 hw ε v _).symm

private theorem w230903 (hw : w014962) (hc : w108579) (ε : Fin (d + 2) → Sym2 V) (v : V)
    (t : w328635 ε v) : w662611 hw hc ε v 1 t = t :=
  Subtype.ext t.2.1

private def w858885 (hw : w014962) (hc : w108579) (ε : Fin (d + 2) → Sym2 V) (v : V) :
    w428991 hc ε →* Perm (w328635 ε v) where
  toFun φ :=
    { toFun := w662611 hw hc ε v φ
      invFun := w662611 hw hc ε v φ⁻¹
      left_inv := fun t => by rw [← w499872, inv_mul_cancel, w230903]
      right_inv := fun t => by rw [← w499872, mul_inv_cancel, w230903] }
  map_one' := Equiv.ext fun t => w230903 hw hc ε v t
  map_mul' φ ψ := Equiv.ext fun t => w499872 hw hc ε v φ ψ t

private theorem w281743 (hw : w014962) {ε : Fin (d + 2) → Sym2 V} (hε : w447035 ε) {v : V}
    {c : w328635 ε v → w328635 ε v → ℝ}
    (hshift : ∀ s t t' : w328635 ε v, t'.1 = v809484 ε v ((v394181 .univ ^ Fintype.card V)⁻¹ * t.1 *
      v394181 .univ ^ Fintype.card V) → c s t' = c s t + 1)
    (s t₁ : w328635 ε v) (n : ℤ) (t : w328635 ε v)
    (ht : t.1 = v809484 ε v (((v394181 .univ ^ Fintype.card V) ^ n)⁻¹ * t₁.1 *
      (v394181 .univ ^ Fintype.card V) ^ n)) :
    c s t = c s t₁ + n := by
  set B := v394181 (d := d + 2) .univ ^ Fintype.card V
  have hB : v380217 ε v B = v := w063270 hw hε v
  let u : ℤ → w328635 ε v := fun k => w205077 hw ε v ((B ^ k)⁻¹ * t₁.1 * B ^ k) (w280227 hw hε t₁.2.2 k)
  have hu : ∀ k : ℤ, v809484 ε v ((B ^ (k + 1))⁻¹ * t₁.1 * B ^ (k + 1)) = v809484 ε v (B⁻¹ * (u k).1 * B) := by
    intro k
    show _ = v809484 ε v (B⁻¹ * v809484 ε v ((B ^ k)⁻¹ * t₁.1 * B ^ k) * B)
    rw [w624943 hw ε hB]
    congr 1; rw [zpow_add_one]; group
  induction n using Int.induction_on generalizing t with
  | zero =>
    have : t = t₁ := Subtype.ext (by simpa [t₁.2.1] using ht)
    simp [this]
  | succ k ih =>
    have h1 := ih (u k) rfl
    have h2 := hshift s (u k) t (ht.trans (hu k))
    rw [h2, h1]; push_cast; ring
  | pred k ih =>
    have h1 := ih (u (-k)) rfl
    have h2 := hshift s t (u (-k)) (by
      have := hu (-k - 1)
      rw [sub_add_cancel] at this
      show v809484 ε v ((B ^ (-(k : ℤ)))⁻¹ * t₁.1 * B ^ (-(k : ℤ))) = _
      rw [this, ht]; rfl)
    have : c s t = c s (u (-k)) - 1 := by linarith
    rw [this, h1]; push_cast; ring

theorem w990801 : w334585 := by
  intro w395860 hoff w683248 d V _ _ ε v w161146 hopen
  have w645889 := w395860.w957958
  have hw := w395860.w631696
  have hc := w395860.w940264
  have hres := w395860.w378114
  classical
  set H := w428991 hc ε
  obtain ⟨N, hanti, hN, hfix⟩ := hres d V ε H fun _ h => h
  obtain ⟨c, w214026, hshift, hinv⟩ := w683248 d V ε v w161146
  obtain ⟨g₀, -, hg₀⟩ := hoff d V ε .univ v hopen
  set K : Subgroup H := ⨅ j, N j
  have hK : ∀ φ : H, φ ∈ K ↔ w847327 φ.1 ε := fun φ => by
    rw [Subgroup.mem_iInf, hfix]
  have : K.Normal := Subgroup.normal_iInf_normal fun j => (hN j).1
  have hKN : ∀ j, K ≤ N j := fun j => iInf_le _ j
  have w441061 : K ≤ (w858885 hw hc ε v).ker := fun φ hφ =>
    (MonoidHom.mem_ker).2 <| Equiv.ext fun t => Subtype.ext <| ((hK φ).1 hφ v t.1).trans t.2.1
  set ρ := QuotientGroup.lift K (w858885 hw hc ε v) w441061
  let t₀ : w328635 ε v := w205077 hw ε v g₀ hg₀
  have hmem : ∀ (φ : H) j, (φ : H ⧸ K) ∈ (N j).map (QuotientGroup.mk' K) ↔ φ ∈ N j := by
    intro φ j
    refine ⟨fun ⟨ψ, hψ, he⟩ => ?_, fun h => ⟨φ, h, rfl⟩⟩
    have h1 : ψ⁻¹ * φ ∈ N j := hKN j (QuotientGroup.eq.1 he)
    simpa using (N j).mul_mem hψ h1
  refine ⟨{
    G := H ⧸ K
    N := fun j => (N j).map (QuotientGroup.mk' K)
    residual := ⟨fun j => ⟨(hN j).1.map _ (QuotientGroup.mk'_surjective K), ?_⟩, ?_⟩
    anti := fun i j hij => Subgroup.map_mono (hanti hij)
    free := ?_
    T := w328635 ε v
    act := MulAction.compHom _ ρ
    c := c
    w292255 := w214026
    w475532 := ?_
    κ := fun ε₁ φ ε₂ => if h : (∃ β, w891620 β ε₁ ε) ∧ w891620 φ ε₁ ε₂ then
      ((⟨_, w711146 hc h.1 h.2⟩ : H) : H ⧸ K) else 1
    pt := fun ε₁ g => if h : (∃ β, w891620 β ε₁ ε) ∧ w932892 ε₁ .univ v g then
      w205077 hw ε v (v245830 ε ε₁ g) ((w217979 hc (w887428 h.1) v g).2 h.2) else t₀
    w727006 := ?_ }⟩
  · have := (hN j).2
    exact Subgroup.FiniteIndex.map_of_surjective _ (QuotientGroup.mk'_surjective K)
  · intro g hg
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    have hφ : ¬w847327 φ.1 ε := fun hf => hg ((QuotientGroup.eq_one_iff φ).2 ((hK φ).2 hf))
    rw [hfix] at hφ
    push Not at hφ
    obtain ⟨j₀, w095346⟩ := hφ
    exact eventually_atTop.2 ⟨j₀, fun j hj hm => w095346 (hanti hj ((hmem φ j).1 hm))⟩
  · intro g n hn hgn
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, hK] at hgn
    rw [QuotientGroup.eq_one_iff, hK]
    exact w008216 w645889 φ.2 hn (by simpa using hgn)
  · intro g s t
    obtain ⟨φ, rfl⟩ := QuotientGroup.mk_surjective g
    exact hinv φ.1 φ.2 s t _ _ rfl rfl
  · intro ε₁ h₁
    refine ⟨fun φ ε₂ hφ => ⟨fun ψ ε₃ hψ => ?_, fun g hg => ?_⟩, fun φ hφ => ?_, fun g hg n s => ?_⟩
    · have h₂ : ∃ β, w891620 β ε₂ ε := ⟨_, w094877 hc (w006381 hc hφ) (w887428 h₁)⟩
      have h₃ : w891620 (ψ * φ) ε₁ ε₃ := w094877 hc hφ hψ
      simp only [h₁, hφ, h₂, hψ, h₃, and_self, ↓reduceDIte]
      rw [← QuotientGroup.mk_mul]
      congr 1
      apply Subtype.ext
      simp only [Subgroup.coe_mul]
      group
    · have h₂ : ∃ β, w891620 β ε₂ ε := ⟨_, w094877 hc (w006381 hc hφ) (w887428 h₁)⟩
      have hg₂ : w932892 ε₂ .univ v (φ g) := (w217979 hc hφ v g).2 hg
      simp only [h₁, hφ, h₂, hg, hg₂, and_self, ↓reduceDIte]
      apply Subtype.ext
      show v809484 ε v ((v245830 ε ε₂ * (φ * (v245830 ε ε₁)⁻¹)) (v809484 ε v (v245830 ε ε₁ g))) =
        v809484 ε v (v245830 ε ε₂ (φ g))
      rw [(w873678 hc (w711146 hc h₁ hφ) v _ _).2 (w871390 hw ε v _)]
      simp only [MulAut.mul_apply, MulAut.inv_apply_self]
    · simp only [h₁, hφ, and_self, ↓reduceDIte]
      rw [QuotientGroup.eq_one_iff, hK]
      exact w614492 hc (w887428 h₁)
    · have hβ := w887428 h₁
      set β := v245830 ε ε₁
      set B := v394181 (d := d + 2) .univ ^ Fintype.card V
      have w462571 : v394181 (d := d + 2) .univ ^ ((Fintype.card V : ℤ) * n) = B ^ n := by
        rw [zpow_mul, zpow_natCast]
      have hy : w932892 ε .univ v (β g) := (w217979 hc hβ v g).2 hg
      have w971392 : β ((B ^ n)⁻¹ * g * B ^ n) = (B ^ n)⁻¹ * β g * B ^ n := by
        simp only [B, map_mul, map_inv, map_zpow, map_pow, hβ.1]
      have w575261 : w932892 ε₁ .univ v ((B ^ n)⁻¹ * g * B ^ n) :=
        (w217979 hc hβ v _).1 (by rw [w971392]; exact w280227 hw w161146 hy n)
      rw [w462571]
      simp only [h₁, hg, w575261, and_self, ↓reduceDIte]
      refine w281743 hw w161146 hshift s _ n _ ?_
      show v809484 ε v (β ((B ^ n)⁻¹ * g * B ^ n)) = _
      rw [w971392, ← w624943 hw ε (w782738 hw w161146 v n)]
      rfl

end w439130.w705092.w494574.w459383
