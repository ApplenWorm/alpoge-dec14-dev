module

public import P.M80466

@[expose] public section

namespace w439130.w611278.v160468

variable {p : ℕ} {V K : Type} [CommRing V] [CommRing K] {first : V →+* K} {second : V → K}
  {ε : K}

private theorem w272191 (hbij : Function.Bijective fun v => (first v, second v)) (x : K × K) :
    first ((Equiv.ofBijective _ hbij).symm x) = x.1 :=
  congrArg Prod.fst ((Equiv.ofBijective _ hbij).apply_symm_apply x)

private theorem w079718 (hbij : Function.Bijective fun v => (first v, second v))
    (x : K × K) : second ((Equiv.ofBijective _ hbij).symm x) = x.2 :=
  congrArg Prod.snd ((Equiv.ofBijective _ hbij).apply_symm_apply x)

private theorem w668043 (hbij : Function.Bijective fun v => (first v, second v))
    {v w : V} (h₁ : first v = first w) (h₂ : second v = second w) : v = w :=
  hbij.1 (Prod.ext h₁ h₂)

private noncomputable def w637658 (hV : w221475 p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : w221475 p π ε δ) : B →+* V where
  toFun b := (Equiv.ofBijective _ hbij).symm (π b, δ b)
  map_one' := w668043 hbij (by simp [w272191])
    (by rw [w079718 hbij, hV.v117787, hδ.v117787])
  map_mul' a b := w668043 hbij (by simp [w272191])
    (by simp only [w079718, hV.map_mul, hδ.map_mul, w272191])
  map_zero' := w668043 hbij (by simp [w272191])
    (by rw [w079718 hbij, hV.v558892, hδ.v558892])
  map_add' a b := w668043 hbij (by simp [w272191])
    (by simp only [w079718, hV.map_add, hδ.map_add, w272191, map_add])

private theorem w563731 (hV : w221475 p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : w221475 p π ε δ) (b : B) :
    first (w637658 hV hbij π δ hδ b) = π b :=
  w272191 hbij _

private theorem w970322 (hV : w221475 p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) {B : Type} [CommRing B]
    (π : B →+* K) (δ : B → K) (hδ : w221475 p π ε δ) (b : B) :
    second (w637658 hV hbij π δ hδ b) = δ b :=
  w079718 hbij _

private theorem w756759 [Fact p.Prime] (hV : w221475 p first ε second)
    (hbij : Function.Bijective fun v => (first v, second v)) : IsNilpotent (RingHom.ker first) := by
  refine ⟨2, le_bot_iff.1 ?_⟩
  rw [sq, Ideal.mul_le]
  intro v w573381 w hw
  rw [RingHom.mem_ker] at w573381 hw
  refine (Submodule.mem_bot _).2 (w668043 hbij ?_ ?_)
  · rw [map_mul, w573381, zero_mul, map_zero]
  · rw [hV.map_mul, w573381, hw, zero_pow (Fact.out : p.Prime).ne_zero, hV.v558892]
    ring

theorem w715811 : w213582 := by
  intro w633072 p _ B A K _ _ _ _ _ _ π ε δ hδ
  obtain ⟨V, _, first, second, hV, hbij⟩ := w633072 p K ε
  let := (w637658 hV hbij _ δ hδ).toAlgebra
  let := (π.comp (algebraMap B A)).toAlgebra
  let f : A →ₐ[B] K := { π with commutes' := fun _ => rfl }
  let g : V →ₐ[B] K := { first with commutes' := w563731 hV hbij _ δ hδ }
  have hg : Function.Surjective g := fun k =>
    ⟨(Equiv.ofBijective _ hbij).symm (k, 0), w272191 hbij _⟩
  let L := Algebra.FormallySmooth.liftOfSurjective f g hg (w756759 hV hbij)
  have hL : first.comp (L : A →+* V) = π :=
    RingHom.ext (Algebra.FormallySmooth.liftOfSurjective_apply f g hg _)
  exact ⟨fun a => second (L a), hL ▸ hV.comp (L : A →+* V), fun b =>
    (congrArg second (L.commutes b)).trans (w970322 hV hbij _ δ hδ b)⟩

end w439130.w611278.v160468
