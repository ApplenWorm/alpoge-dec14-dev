module

public import P.M61352
import P.M01316

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961.w560388
open w903466 w357961.w080701
variable {K : Type} [Field K] {M M' : w322504.{0} K} {p n : ℕ} (L : ZMod (p ^ n) → w816164 M) (D : ℕ)

def w585824 (w : ZMod (p ^ n)) : (v879065 M)ˣ := (L (w * 2⁻¹)).tor p D (-1) * (L 0).tor p D (-1)
open Classical in
def w506758 (w : ZMod (p ^ n)) (τ : K) : (v879065 M)ˣ :=
  if h : τ = 0 then 1 else ((L 0).tor p D (Units.mk0 τ h))⁻¹ * w585824 L D w * (L 0).tor p D (Units.mk0 τ h)
def w472139 (ξ : WittVector p K) : (v879065 M)ˣ :=
  (List.ofFn fun j : Fin n => w506758 L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (ξ.coeff j ^ p ^ (n - 1 - j))).prod

theorem w229724 (w : ZMod (p ^ n)) : w506758 L D w 0 = 1 := dite_eq_left rfl

theorem w963566 {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) (w : ZMod (p ^ n)) (τ : K) :
    Units.map (w520144 Φ).toMonoidHom (w506758 L D w τ) = w506758 (fun z => (L z).map h) D w τ := by
  unfold w506758 w585824
  split_ifs
  · exact map_one _
  · simp only [map_mul, map_inv, w816164.w383202 _ h]

private def w499598 : Subalgebra K (v879065 M) where
  carrier := {x | (∀ φ, (∀ z, (L z).w697109 φ) → Commute φ x) ∧ ∀ T, (∀ z, (L z).w911999 T) → Stab x T}
  mul_mem' hx hy := ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩
  add_mem' hx hy := ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.v122109 T).smul a⟩

private theorem w052395 (z : ZMod (p ^ n)) (f : ℝ → K) : (L z).v688623 f ∈ w499598 L :=
  ⟨fun _ h => (h z f).symm, fun _ h => w816164.w522434 (h z) f⟩

private theorem w558256 {G : w067741 M} (hπ : ∀ a, G.π a ∈ w499598 L) (x : v879065 M)
    (h : ∀ a b, G.π a * x * G.π b ∈ w499598 L) : x ∈ w499598 L := by
  refine ⟨fun φ hφ => w264258.w887587 G fun a b => ?_, fun T hT => G.w768415 fun a b => (h a b).2 T hT⟩
  calc G.π a * (φ * x) * G.π b = φ * (G.π a * x * G.π b) := by
        rw [← mul_assoc, ← ((hπ a).1 φ hφ).eq, mul_assoc φ, mul_assoc φ]
    _ = G.π a * (x * φ) * G.π b := by
        rw [((h a b).1 φ hφ).eq, mul_assoc _ _ φ, ← ((hπ b).1 φ hφ).eq, ← mul_assoc, mul_assoc _ x]

variable [Fact p.Prime]

private theorem w091843 (hL : ∀ z, (L z).w807418 = (L 0).w807418) : ∃ G : w067741 M, (∀ i, G.π i = (L 0).v780494 p D i) ∧
    ∀ (w : ZMod (p ^ n)) (j : Fin n), (∃ c, w112401.w599573 G (w499598 L) (fun τ => (w506758 L D w (τ j)).1) c) ∧
      ∃ c, w112401.w599573 G (w499598 L) (fun τ => (w506758 L D w (τ j))⁻¹.1) c := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨G, π, fn, -, lt⟩ := (L 0).w931247 hp D
  refine ⟨G, π, fun w j => ?_⟩
  obtain ⟨G', -, w858927, -, w815567⟩ := (L (w * 2⁻¹)).w931247 hp D
  have w118672 : ∀ i, G'.v269580 i = G.v269580 i := fun i => by rw [lt, w815567, hL]
  have hπ : ∀ a, G.π a ∈ w499598 L := fun a => π a ▸ w052395 L 0 _
  have tor : ∀ t : Kˣ, ((L 0).tor p D t).1 = G.v688623 fun i => (t : K) ^ i := fun t => (fn _).symm
  have w488423 : ∀ (u : (v879065 M)ˣ) (f : K → (v879065 M)ˣ), u.1 ∈ w499598 L → (∀ a b, b < a → G.π a * u.1 * G.π b = 0) →
      (∀ a, G.π a * u.1 * G.π a = G.π a) → f 0 = 1 →
      (∀ t (h : t ≠ 0), f t = ((L 0).tor p D (Units.mk0 t h))⁻¹ * u * (L 0).tor p D (Units.mk0 t h)) →
      ∃ c, w112401.w599573 G (w499598 L) (fun τ => (f (τ j)).1) c := fun u f mem up diag f₀ f₁ => by
    refine w112401.w866945 (f := fun t => (f t).1) (w558256 L hπ) hπ mem up diag (fun t a b => ?_) j
    rcases eq_or_ne t 0 with rfl | ht
    · rw [f₀]
      exact w112401.w822807 up diag a b
    · rw [f₁ t ht, ← map_inv, Units.val_mul, Units.val_mul, tor, tor, Units.val_inv_eq_inv_val]
      exact w112401.w720721 up ht a b
  let s : ℤ → K := fun i => ((-1 : Kˣ) : K) ^ i
  have w833695 : ∀ i, s i * s i = 1 := fun i => by simp [s, ← mul_zpow]
  have w711678 : ((L 0).tor p D (-1)).1 = G.v688623 s := by simp only [tor, s]
  have w904169 : ((L (w * 2⁻¹)).tor p D (-1)).1 = G'.v688623 s := by
    simp only [w816164.w808315, w858927, s]
  have val : (w585824 L D w).1 = G'.v688623 s * G.v688623 s := by rw [w585824, Units.val_mul, w711678, w904169]
  have val' : (w585824 L D w)⁻¹.1 = G.v688623 s * G'.v688623 s := by
    rw [w585824, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, w711678, w904169]
  have mem₀ : G.v688623 s ∈ w499598 L := fn s ▸ w052395 L 0 _
  have mem₁ : G'.v688623 s ∈ w499598 L := w858927 s ▸ w052395 L _ _
  have block : ∀ a b, G.π a * (w585824 L D w).1 * G.π b = s b • (G.π a * G'.v688623 s * G.π b) := fun a b => by
    rw [val, ← mul_assoc, mul_assoc _ (G.v688623 s), G.w984951, mul_smul_comm]
  have w707157 : ∀ a b, G.π a * (w585824 L D w)⁻¹.1 * G.π b = s a • (G.π a * G'.v688623 s * G.π b) := fun a b => by
    rw [val', ← mul_assoc, G.w459284, smul_mul_assoc, smul_mul_assoc]
  constructor
  · refine w488423 (w585824 L D w) (w506758 L D w) (val ▸ mul_mem mem₁ mem₀) (fun a b h => ?_) (fun a => ?_) (w229724 L D w)
      fun t ht => dite_eq_right ht
    · rw [block, w112401.w706167 w118672 s h, _root_.smul_zero]
    · rw [block, w112401.w649141 w118672, smul_smul, w833695, one_smul]
  · refine w488423 (w585824 L D w)⁻¹ (fun t => (w506758 L D w t)⁻¹) (val' ▸ mul_mem mem₀ mem₁) (fun a b h => ?_) (fun a => ?_)
      (by rw [w229724, inv_one]) fun t ht => ?_
    · rw [w707157, w112401.w706167 w118672 s h, _root_.smul_zero]
    · rw [w707157, w112401.w649141 w118672, smul_smul, w833695, one_smul]
    · rw [w506758, dite_eq_right ht, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]

omit [Fact p.Prime] in
private theorem w296833 {N : w816164 M} {G : w067741 M} (π : ∀ i, G.π i = N.v780494 p D i) {A : Subalgebra K (v879065 M)}
    {F : (Fin n → K) → v879065 M} {c : MvPowerSeries (Fin n) (v879065 M)} (h : w112401.w599573 G A F c)
    {f : WittVector p K → v879065 M} (hf : ∀ ξ, f ξ = F fun j => ξ.coeff j ^ p ^ (n - 1 - j)) :
    v897839 N D f fun I => MvPowerSeries.coeff I c where
  zero := h.zero
  deg I a := by simpa only [π] using h.deg I a
  up ξ a b hab := by simpa only [π, hf] using h.up _ a b hab
  poly ξ a k := by
    simpa only [π, hf, w112401.hom, Finset.sum_mul, smul_mul_assoc, w755072] using h.poly _ a k

theorem w841286 : w472139 L D 0 = 1 := by
  refine List.prod_eq_one fun u hu => ?_
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hu
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), w229724]
set_option linter.unusedSectionVars false in
theorem w951938 {ξ w005195 : WittVector p K} (h : ∀ j < n, ξ.coeff j = w005195.coeff j) : w472139 L D ξ = w472139 L D w005195 :=
  congrArg (fun f => (List.ofFn f).prod) (funext fun j => by rw [h j j.2])
set_option linter.unusedSectionVars false in
theorem w698757 {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) (ξ : WittVector p K) :
    Units.map (w520144 Φ).toMonoidHom (w472139 L D ξ) = w472139 (fun z => (L z).map h) D ξ := by
  rw [w472139, w472139, map_list_prod, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod) (funext fun j => w963566 L D h _ _)
theorem w059339 (hL : ∀ z, (L z).w807418 = (L 0).w807418) : ∃ co w803227 : (Fin n →₀ ℕ) → v879065 M,
    v897839 (L 0) D (fun ξ => (w472139 L D ξ).1) co ∧ v897839 (L 0) D (fun ξ => (w472139 L D ξ)⁻¹.1) w803227 ∧
    (∀ φ, (∀ z, (L z).w697109 φ) → (∀ ξ, Commute φ (w472139 L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (w803227 I)) ∧
    ∀ T, (∀ z, (L z).w911999 T) →
      (∀ ξ, Stab (w472139 L D ξ).1 T ∧ Stab (w472139 L D ξ)⁻¹.1 T) ∧ ∀ I, Stab (co I) T ∧ Stab (w803227 I) T := by
  obtain ⟨G, π, w488423⟩ := w091843 L D hL
  let l := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (w506758 L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).1
  let l' := List.ofFn fun (j : Fin n) (τ : Fin n → K) => (w506758 L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j))⁻¹.1
  obtain ⟨c, hc⟩ := w112401.w625725 (G := G) (A := w499598 L) l fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
    exact (w488423 _ j).1
  obtain ⟨c', hc'⟩ := w112401.w625725 (G := G) (A := w499598 L) l'.reverse fun f hf => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
    exact (w488423 _ j).2
  have val : ∀ ξ, (w472139 L D ξ).1 = l.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [w472139, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
    rfl
  have val' : ∀ ξ, (w472139 L D ξ)⁻¹.1 = l'.reverse.prod fun j => ξ.coeff j ^ p ^ (n - 1 - j) := fun ξ => by
    rw [w472139, List.prod_inv_reverse, ← Units.coeHom_apply, map_list_prod, Pi.list_prod_apply, List.map_reverse,
      List.map_reverse, List.map_ofFn, List.map_ofFn, List.map_ofFn]
    rfl
  refine ⟨_, _, w296833 D π hc val, w296833 D π hc' val', fun φ hφ => ⟨fun ξ => ?_, fun I => ?_⟩,
    fun T hT => ⟨fun ξ => ?_, fun I => ?_⟩⟩
  · exact val ξ ▸ (hc.mem _).1 φ hφ
  · exact ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩
  · exact ⟨val ξ ▸ (hc.mem _).2 T hT, val' ξ ▸ (hc'.mem _).2 T hT⟩
  · exact ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩

end w357961.w560388
