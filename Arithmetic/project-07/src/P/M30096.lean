module
public import P.M48761

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.w838338
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.w214750

namespace w334095

theorem w125865 {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A) (y : ι → S)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    eval₂ ψ y (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (ψ ∘ c) y) f := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    simp only [eq_intCast, map_intCast]
    exact map_intCast (eval₂Hom ψ y) a
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem w094006 {π ι A S : Type} [CommRing A] [CommRing S] (ψ : A →+* S) (c : π → A)
    (f : MvPolynomial (π ⊕ ι) ℤ) :
    map ψ (aeval (Sum.elim (fun k => C (c k)) X) f) = aeval (Sum.elim (fun k => C (ψ (c k))) X) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp [hf, hg]
  | mul_X f n hf => cases n <;> simp [hf]

theorem w926277 {ι R S : Type} [Fintype ι] [DecidableEq ι] [CommRing R] [CommRing S] (ψ : R →+* S)
    (T : Finset ι) (ρ : ι → MvPolynomial ι R) :
    w252790 T (fun i => map ψ (ρ i)) = map ψ (w252790 T ρ) := by
  unfold w252790
  refine Eq.trans ?_ (RingHom.map_det (map ψ) _).symm
  congr 1
  funext i j
  exact pderiv_map

end w334095

open w334095 in
theorem w697785 : w334095 := by
  intro w557112 w127870 hlift K F π ι _ _ _ _ _ z p T ρ x hp w682047 het
  classical
  let c : π → z.A := fun k => ⟨p k, hp k⟩
  let w709331 : ι → MvPolynomial ι z.A := fun i => aeval (Sum.elim (fun k => C (c k)) X) (ρ i)
  have w107972 : (fun k => C (z.φ (c k))) = fun k => (C ((z.val ∘ p) k) : MvPolynomial ι F) := by
    funext k
    simp [c, v294081.val, hp k]
  have w428092 : (fun i => map z.φ (w709331 i)) = fun i => v126221.subst (z.val ∘ p) (ρ i) := by
    funext i
    simp only [w709331, w094006, w107972, v126221.subst]
  have w835976 : ∀ f : MvPolynomial ι z.A, aeval x (map z.φ f) = eval₂ z.φ x f := by
    intro f
    simp [aeval_def, eval₂_map]
  have heval : ∀ i, eval₂ z.φ x (w709331 i) = aeval x (v126221.subst (z.val ∘ p) (ρ i)) := by
    intro i
    rw [← congrFun w428092 i, w835976]
  set P := RingHom.ker (eval₂Hom z.φ x) with hP
  have hPprime : P.IsPrime := RingHom.ker_isPrime _
  have hmem : ∀ i ∉ T, w709331 i ∈ P := by
    intro i hi
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, heval i]
    exact het.1 i hi
  have w083319 : w252790 T w709331 ∉ P := by
    intro h
    rw [hP, RingHom.mem_ker, coe_eval₂Hom, ← w835976, ← w926277, w428092] at h
    exact w557112 ι F F T _ x het h
  obtain ⟨q, hq, w681560, w840748, w679150⟩ := w127870 ι z.A T w709331 P hPprime hmem w083319
  obtain ⟨K', _, _, x', z', hloc, hA, hx, w579418, hind, hadj⟩ := hlift K F ι z T x q hq w682047 w681560 w679150
  refine ⟨K', inferInstance, inferInstance, x', z', hloc, hA, hx, fun i hi => ?_, hind, hadj⟩
  have h := w579418 (w709331 i) (w840748 i hi)
  rwa [w125865] at h

end w439130.v262029.w374723.w838338
