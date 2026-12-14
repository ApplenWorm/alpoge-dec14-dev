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
  if h : τ = 0 then 1
  else ((L 0).tor p D (Units.mk0 τ h))⁻¹ * w585824 L D w * (L 0).tor p D (Units.mk0 τ h)
def w472139 (ξ : WittVector p K) : (v879065 M)ˣ :=
  (List.ofFn fun j : Fin n =>
    w506758 L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (ξ.coeff j ^ p ^ (n - 1 - j))).prod

theorem w229724 (w : ZMod (p ^ n)) : w506758 L D w 0 = 1 := by simp [w506758]

theorem w963566 {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) (w : ZMod (p ^ n)) (τ : K) :
    Units.map (w520144 Φ).toMonoidHom (w506758 L D w τ) = w506758 (fun z => (L z).map h) D w τ := by
  simp only [w506758, w585824]
  split_ifs <;> simp only [map_mul, map_inv, map_one, w816164.w383202 _ h]

private def w499598 : Subalgebra K (v879065 M) where
  carrier := {x | (∀ φ, (∀ z, (L z).w697109 φ) → Commute φ x) ∧ ∀ T, (∀ z, (L z).w911999 T) → Stab x T}
  mul_mem' hx hy :=
    ⟨fun φ h => (hx.1 φ h).mul_right (hy.1 φ h), fun T h => (hx.2 T h).mul (hy.2 T h)⟩
  add_mem' hx hy :=
    ⟨fun φ h => (hx.1 φ h).add_right (hy.1 φ h), fun T h => (hx.2 T h).add (hy.2 T h)⟩
  algebraMap_mem' a := ⟨fun φ _ => Algebra.commute_algebraMap_right a φ, fun T _ => by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (Stab.v122109 T).smul a⟩

private theorem w052395 (z : ZMod (p ^ n)) (f : ℝ → K) : (L z).v688623 f ∈ w499598 L :=
  ⟨fun φ h => (h z f).symm, fun T h => w816164.w522434 (h z) f⟩

private theorem w558256 {G : w067741 M} (hπ : ∀ a, G.π a ∈ w499598 L) (x : v879065 M)
    (h : ∀ a b, G.π a * x * G.π b ∈ w499598 L) : x ∈ w499598 L := by
  refine ⟨fun φ hφ => w264258.w887587 G fun a b => ?_,
    fun T hT => G.w768415 fun a b => (h a b).2 T hT⟩
  have ha := ((hπ a).1 φ hφ).eq
  have hb := ((hπ b).1 φ hφ).eq
  calc G.π a * (φ * x) * G.π b = φ * (G.π a * x * G.π b) := by
        rw [← mul_assoc, ← ha]; simp only [mul_assoc]
    _ = G.π a * x * G.π b * φ := ((h a b).1 φ hφ).eq
    _ = G.π a * (x * φ) * G.π b := by rw [mul_assoc _ _ φ, ← hb]; simp only [mul_assoc]

variable [Fact p.Prime]

private theorem w091843 (hL : ∀ z, (L z).w807418 = (L 0).w807418) :
    ∃ G : w067741 M, (∀ i, G.π i = (L 0).v780494 p D i) ∧ ∀ (w : ZMod (p ^ n)) (j : Fin n),
      (∃ c, w112401.w599573 G (w499598 L) (fun τ => (w506758 L D w (τ j)).1) c) ∧
      ∃ c, w112401.w599573 G (w499598 L) (fun τ => (w506758 L D w (τ j))⁻¹.1) c := by
  obtain ⟨G, hπ, w044520, -, hlt⟩ := (L 0).w931247 (Fact.out : p.Prime).ne_zero D
  have hA a : G.π a ∈ w499598 L := hπ a ▸ w052395 L 0 _
  have tor (t : Kˣ) : ((L 0).tor p D t).1 = G.v688623 fun i => (t : K) ^ i := (w044520 _).symm
  have w488423 (v : (v879065 M)ˣ) (g : K → (v879065 M)ˣ) (w586492 : g 0 = 1)
      (gt : ∀ t (ht : t ≠ 0),
        g t = ((L 0).tor p D (Units.mk0 t ht))⁻¹ * v * (L 0).tor p D (Units.mk0 t ht))
      (w573381 : v.1 ∈ w499598 L) (up : ∀ a b, b < a → G.π a * v.1 * G.π b = 0)
      (diag : ∀ a, G.π a * v.1 * G.π a = G.π a) (j : Fin n) :
      ∃ c, w112401.w599573 G (w499598 L) (fun τ => (g (τ j)).1) c :=
    w112401.w866945 (f := fun t => (g t).1) (w558256 L hA) hA w573381 up diag
      (fun t a b => by
      by_cases ht : t = 0
      · subst ht
        rw [w586492, Units.val_one]
        exact w112401.w822807 up diag a b
      · rw [gt t ht, Units.val_mul, Units.val_mul, ← map_inv, tor, tor]
        simpa using w112401.w720721 up ht a b) j
  refine ⟨G, hπ, fun w j => ?_⟩
  obtain ⟨G', -, w641080, -, hlt'⟩ := (L (w * 2⁻¹)).w931247 (Fact.out : p.Prime).ne_zero D
  have hh i : G'.v269580 i = G.v269580 i := by rw [hlt, hlt', hL]
  let s : ℤ → K := fun i => (-1) ^ i
  have w833695 a : s a * s a = 1 := by simp [s, ← mul_zpow]
  have e : (w585824 L D w).1 = G'.v688623 s * G.v688623 s := by rw [w585824, Units.val_mul, tor, w816164.w808315, w641080]; rfl
  have e' : (w585824 L D w)⁻¹.1 = G.v688623 s * G'.v688623 s := by
    rw [w585824, mul_inv_rev, ← map_inv, ← map_inv, inv_neg_one, Units.val_mul, tor, w816164.w808315, w641080]
    rfl
  have m1 : G.v688623 s ∈ w499598 L := w044520 s ▸ w052395 L 0 _
  have w066881 : G'.v688623 s ∈ w499598 L := w641080 s ▸ w052395 L _ _
  have w683382 a b : G.π a * (G'.v688623 s * G.v688623 s) * G.π b = s b • (G.π a * G'.v688623 s * G.π b) := by
    rw [← mul_assoc, mul_assoc _ (G.v688623 s), G.w984951, mul_smul_comm]
  have w812347 a b : G.π a * (G.v688623 s * G'.v688623 s) * G.π b = s a • (G.π a * G'.v688623 s * G.π b) := by
    rw [← mul_assoc, G.w459284, smul_mul_assoc, smul_mul_assoc]
  have d a : s a • (G.π a * G'.v688623 s * G.π a) = G.π a := by
    rw [w112401.w649141 hh, smul_smul, w833695, one_smul]
  exact ⟨w488423 _ _ (w229724 L D w) (fun t ht => by simp [w506758, ht]) (e ▸ mul_mem w066881 m1)
      (fun a b hab => by rw [e, w683382, w112401.w706167 hh s hab, _root_.smul_zero])
      (fun a => by rw [e, w683382, d]) j,
    w488423 _ (fun t => (w506758 L D w t)⁻¹) (by simp [w229724]) (fun t ht => by simp [w506758, ht, mul_assoc])
      (e' ▸ mul_mem m1 w066881)
      (fun a b hab => by rw [e', w812347, w112401.w706167 hh s hab, _root_.smul_zero])
      (fun a => by rw [e', w812347, d]) j⟩

omit [Fact p.Prime] in
private theorem w296833 {N : w816164 M} {G : w067741 M} (π : ∀ i, G.π i = N.v780494 p D i)
    {A : Subalgebra K (v879065 M)}
    {F : (Fin n → K) → v879065 M} {c : MvPowerSeries (Fin n) (v879065 M)} (h : w112401.w599573 G A F c)
    {f : WittVector p K → v879065 M} (hf : ∀ ξ, f ξ = F fun j => ξ.coeff j ^ p ^ (n - 1 - j)) :
    v897839 N D f fun I => MvPowerSeries.coeff I c :=
  ⟨h.zero, fun I a => by simpa [π] using h.deg I a,
    fun ξ a b hab => by rw [hf, ← π, ← π]; exact h.up _ a b hab,
    fun ξ a k => by
      rw [hf, ← π, ← π, h.poly, w112401.hom, Finset.sum_mul]
      simp only [smul_mul_assoc, w755072]⟩

theorem w841286 : w472139 L D 0 = 1 := List.prod_eq_one fun x hx => by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
  rw [WittVector.zero_coeff, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero), w229724]
set_option linter.unusedSectionVars false in
theorem w951938 {ξ w005195 : WittVector p K} (h : ∀ j < n, ξ.coeff j = w005195.coeff j) :
    w472139 L D ξ = w472139 L D w005195 := by
  simp only [w472139, fun j : Fin n => h j j.2]
set_option linter.unusedSectionVars false in
theorem w698757 {Φ : M.tov747052.Hom M'.tov747052} (h : w322504.w289513 Φ) (ξ : WittVector p K) :
    Units.map (w520144 Φ).toMonoidHom (w472139 L D ξ) = w472139 (fun z => (L z).map h) D ξ := by
  simp only [w472139, map_list_prod, List.map_ofFn, Function.comp_def, w963566 L D h]
theorem w059339 (hL : ∀ z, (L z).w807418 = (L 0).w807418) : ∃ co w803227 : (Fin n →₀ ℕ) → v879065 M,
    v897839 (L 0) D (fun ξ => (w472139 L D ξ).1) co ∧ v897839 (L 0) D (fun ξ => (w472139 L D ξ)⁻¹.1) w803227 ∧
    (∀ φ, (∀ z, (L z).w697109 φ) →
      (∀ ξ, Commute φ (w472139 L D ξ).1) ∧ ∀ I, Commute φ (co I) ∧ Commute φ (w803227 I)) ∧
    ∀ T, (∀ z, (L z).w911999 T) →
      (∀ ξ, Stab (w472139 L D ξ).1 T ∧ Stab (w472139 L D ξ)⁻¹.1 T) ∧
        ∀ I, Stab (co I) T ∧ Stab (w803227 I) T := by
  obtain ⟨G, hπ, w819663⟩ := w091843 L D hL
  have val (l : List (v879065 M)ˣ) : (l.prod : v879065 M) = (l.map (↑)).prod :=
    map_list_prod (Units.coeHom _) l
  obtain ⟨c, hc⟩ : ∃ c, w112401.w599573 G (w499598 L)
      (fun τ => (List.ofFn fun j : Fin n =>
        w506758 L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).prod.1) c := by
    convert w112401.w625725 (List.ofFn fun j : Fin n => fun τ : Fin n → K =>
      (w506758 L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).1) fun f hf => ?_ using 3
    · funext τ
      rw [val, Pi.list_prod_apply, List.map_ofFn, List.map_ofFn]
      rfl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hf
      exact (w819663 _ j).1
  obtain ⟨c', hc'⟩ : ∃ c, w112401.w599573 G (w499598 L)
      (fun τ => (List.ofFn fun j : Fin n =>
        w506758 L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j)).prod⁻¹.1) c := by
    convert w112401.w625725 (List.ofFn fun j : Fin n => fun τ : Fin n → K =>
      (w506758 L D ((p : ZMod (p ^ n)) ^ (j : ℕ)) (τ j))⁻¹.1).reverse fun f hf => ?_ using 3
    · funext τ
      simp only [List.prod_inv_reverse, val, Pi.list_prod_apply, List.map_reverse, List.map_ofFn]
      rfl
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hf)
      exact (w819663 _ j).2
  exact ⟨_, _, w296833 D hπ hc fun _ => rfl, w296833 D hπ hc' fun _ => rfl, fun φ hφ =>
    ⟨fun ξ => (hc.mem _).1 φ hφ, fun I => ⟨(hc.coeff_mem I).1 φ hφ, (hc'.coeff_mem I).1 φ hφ⟩⟩,
    fun T hT => ⟨fun ξ => ⟨(hc.mem _).2 T hT, (hc'.mem _).2 T hT⟩,
      fun I => ⟨(hc.coeff_mem I).2 T hT, (hc'.coeff_mem I).2 T hT⟩⟩⟩

end w357961.w560388
