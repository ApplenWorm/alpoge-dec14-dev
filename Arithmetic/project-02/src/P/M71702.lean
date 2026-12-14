import P.M31453
import Mathlib.RingTheory.Localization.BaseChange

noncomputable section
namespace w439130.v240138.w501209
open TensorProduct

theorem w391150 {R S A B : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [Algebra R S] [Algebra R A]
    [Algebra R B] (g : A →ₐ[R] B) (hg : Function.Injective g) (h : A) (hu : IsUnit (g h))
    (hs : ∀ y, ∃ (n : ℕ) (a : A), y * g h ^ n = g a) :
    (∀ z, Algebra.TensorProduct.map (AlgHom.id R S) g z = 0 → ∃ n : ℕ, (1 ⊗ₜ h) ^ n * z = 0) ∧
      ∀ z, ∃ u w, IsUnit u ∧ z * u = Algebra.TensorProduct.map (AlgHom.id R S) g w := by
  let := g.toRingHom.toAlgebra
  have : IsScalarTower R A B := .of_algebraMap_eq fun a => (g.commutes a).symm
  have : IsLocalization.Away h B := .mk h hu hs fun a b e => ⟨0, by rw [hg e]⟩
  let := (Algebra.TensorProduct.map (AlgHom.id R S) g).toRingHom.toAlgebra
  have : IsScalarTower S (S ⊗[R] A) (S ⊗[R] B) := .of_algebraMap_eq fun a => by
    simp [RingHom.algebraMap_toAlgebra]
  have H := IsLocalization.tensorProduct_tensorProduct_right R S (Submonoid.powers h) B
    (by ext; simp [RingHom.algebraMap_toAlgebra])
  refine ⟨fun z e => ?_, fun z => ?_⟩
  · obtain ⟨⟨_, _, ⟨n, rfl⟩, rfl⟩, e'⟩ := (H.map_eq_zero_iff _ _ z).1 e
    exact ⟨n, by simpa using e'⟩
  · obtain ⟨⟨w, u⟩, e⟩ := H.surj _ z
    exact ⟨_, w, H.map_units _ u, e⟩

theorem v205547 {R S A B T : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing T] [Algebra R S]
    [Algebra R A] [Algebra R B] [Algebra R T] (g : A →ₐ[R] B) (p : S ⊗[R] B →ₐ[R] T) (q : S ⊗[R] A →ₐ[R] T)
    (e : ∀ a y, p (a ⊗ₜ g y) = q (a ⊗ₜ y)) (z : S ⊗[R] A) :
    p (Algebra.TensorProduct.map (AlgHom.id R S) g z) = q z := by
  induction z with
  | tmul a y => rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, e]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem w594527 {R S A B T : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing T] [Algebra R S]
    [Algebra R A] [Algebra R B] [Algebra R T] (g : A →ₐ[R] B) (p : S ⊗[R] B →ₐ[R] T) (q : S ⊗[R] A →ₐ[R] T)
    (e : ∀ a y, p (a ⊗ₜ g y) = q (a ⊗ₜ y)) (hg : Function.Injective g) (h : A) (hu : IsUnit (g h))
    (hs : ∀ y, ∃ (n : ℕ) (a : A), y * g h ^ n = g a) :
    ((∀ z, p z = 0 → z = 0) → ∀ z, q z = 0 → ∃ n : ℕ, (1 ⊗ₜ h) ^ n * z = 0) ∧
      ((∀ z, q z = 0 → z = 0) → ∀ z, p z = 0 → z = 0) := by
  obtain ⟨a, b⟩ := w391150 (S := S) g hg h hu hs
  refine ⟨fun hi z e' => a z (hi _ ((v205547 g p q e z).trans e')), fun hi z e0 => ?_⟩
  obtain ⟨u, w, hu, e'⟩ := b z
  have : w = 0 := hi w (by rw [← v205547 g p q e, ← e', map_mul, e0, zero_mul])
  rw [this, map_zero] at e'
  exact hu.mul_left_eq_zero.1 e'

theorem w742638 {R L : Type} [CommRing R] [CommRing L] {A B : Subring L} [Algebra R A] [Algebra R B] (h : A ≤ B)
    (c : ∀ a, (algebraMap R A a : L) = algebraMap R B a) : ∃ g : A →ₐ[R] B, ∀ y, (g y : L) = y :=
  ⟨{ Subring.inclusion h with commutes' := fun a => Subtype.ext (c a) }, fun _ => rfl⟩

variable {K L : Type} [Field K] [Field L] [Algebra K L] {R R' : Subring K} [Algebra R R']
  (H : ∀ a : R, (algebraMap R R' a : K) = a)

def mul (s : Set L) : R' ⊗[R] gen R s →ₐ[R] L := Algebra.TensorProduct.lift
  { (algebraMap K L).comp R'.subtype with commutes' := fun a => congrArg (algebraMap K L) (H a) }
  { (gen R s).subtype with commutes' := fun _ => rfl } fun _ _ => .all _ _

theorem w106063 (s : Set L) (a : R') (y : gen R s) : mul H s (a ⊗ₜ y) = algebraMap K L a * y := rfl

omit [Algebra R R'] in
theorem w860478 (s : Set L) (a : R) : (algebraMap R (gen R s) a : L) = algebraMap K L a := rfl

theorem w225081 (s : Set L) : (∃ e : R' ⊗[R] gen R s ≃+* gen R' s, ∀ a y, (e (a ⊗ₜ y) : L) = algebraMap K L a * y) ↔
    ∀ z, mul H s z = 0 → z = 0 := by
  constructor
  · rintro ⟨e, he⟩ z hz
    have : ∀ z, mul H s z = e z := fun z => by
      induction z with
      | tmul a y => exact (he a y).symm
      | add x y hx hy => simp only [map_add, hx, hy, Subring.coe_add]
    exact e.map_eq_zero_iff.1 (Subtype.ext ((this z).symm.trans hz))
  · intro hi
    have le : R ≤ R' := fun a ha => by
      have := (algebraMap R R' ⟨a, ha⟩).2
      rwa [H] at this
    have hm : ∀ z, (mul H s).toRingHom z ∈ gen R' s := fun z => by
      induction z with
      | tmul a y => exact mul_mem (w394308 a.2) (w095858 le le_rfl y.2)
      | add x y hx hy => rw [map_add]; exact add_mem hx hy
    have hr : gen R' s ≤ (mul H s).toRingHom.range := w199476.2
      ⟨fun a ha => ⟨⟨a, ha⟩ ⊗ₜ 1, (w106063 H ..).trans (mul_one _)⟩,
        fun y hy => ⟨1 ⊗ₜ ⟨y, w551681 hy⟩, (w106063 H ..).trans (by simp)⟩⟩
    refine ⟨.ofBijective ((mul H s).toRingHom.codRestrict _ hm) ⟨(injective_iff_map_eq_zero _).2 fun z e =>
      hi z (congrArg Subtype.val e), fun y => ?_⟩, fun _ _ => rfl⟩
    obtain ⟨z, e⟩ := hr y.2
    exact ⟨z, Subtype.ext e⟩

theorem w782104 {s t : Set L} (le : gen R s ≤ gen R t) (h : gen R s) (h0 : (h : L) ≠ 0) (hu : (h : L)⁻¹ ∈ gen R t)
    (hs : ∀ y ∈ gen R t, ∃ n : ℕ, (h : L) ^ n * y ∈ gen R s) :
    ((∀ z, mul H t z = 0 → z = 0) → ∀ z, mul H s z = 0 → ∃ n : ℕ, (1 ⊗ₜ h) ^ n * z = 0) ∧
      ((∀ z, mul H s z = 0 → z = 0) → ∀ z, mul H t z = 0 → z = 0) := by
  obtain ⟨g, hg⟩ := w742638 (R := R) le fun a => (w860478 s a).trans (w860478 t a).symm
  refine w594527 g (mul H t) (mul H s) (fun a y => by rw [w106063, w106063, hg]) (fun x y e => Subtype.ext ?_) h
    (.of_mul_eq_one ⟨_, hu⟩ (Subtype.ext ?_)) fun y => ?_
  · rw [← hg, e, hg]
  · rw [Subring.coe_mul, hg, Subring.coe_one]
    exact mul_inv_cancel₀ h0
  · obtain ⟨n, e⟩ := hs y y.2
    refine ⟨n, ⟨_, e⟩, Subtype.ext ?_⟩
    rw [Subring.coe_mul, Subring.coe_pow, hg, hg]
    exact mul_comm _ _

theorem w969277 {T ι : Type} [CommRing T] (J : Finset ι) (β h : ι → T) (e : ∑ c ∈ J, β c * h c = 1) (z : T)
    (hz : ∀ c ∈ J, ∃ n : ℕ, h c ^ n * z = 0) : z = 0 := by
  have : (1 : T) ∈ (Ideal.torsionOf T T z).radical :=
    e ▸ Ideal.sum_mem _ fun c hc => Ideal.mul_mem_left _ _ (hz c hc)
  obtain ⟨n, hn⟩ := this
  simpa [Ideal.mem_torsionOf_iff] using hn

end w439130.v240138.w501209
