import P.M64299
import P.M13713
import P.M12641
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w901613.w091329
open MvPolynomial Filter w955610 E291425 w901613.w546555
noncomputable section

theorem w527313 {K F : Type} [Field K] [Field F] (f : K →+* F) (G : Finset (Germ w769829 K)) :
    ∀ᶠ n in w769829, ∃ z : w439130.V.v294081 (Germ w769829 K) F, ∀ g ∈ G, g ∈ z.A ∧ z.val g = f (w460362 g n) := by
  let ψ : MvPolynomial G ℤ →+* ℕ → K := eval₂Hom (Int.castRingHom _) fun g => w460362 g.1
  have x : ∀ g : G, ψ (X g) = w460362 g.1 := fun g => eval₂Hom_X' _ _ g
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian _ : (RingHom.ker ((w656176 K).comp ψ)).FG)
  filter_upwards [(eventually_all_finset s).2 fun P hP => Germ.coe_eq.1 (show (ψ P : Germ w769829 K) = ((0 : ℕ → K) : Germ w769829 K)
    from RingHom.mem_ker.1 (hs ▸ Submodule.subset_span hP : P ∈ RingHom.ker ((w656176 K).comp ψ)))] with n h
  have le : RingHom.ker ((w656176 K).comp ψ) ≤ RingHom.ker (f.comp ((Pi.evalRingHom _ n).comp ψ)) :=
    hs ▸ Submodule.span_le.2 fun P hP => (congrArg f (h P hP)).trans f.map_zero
  obtain ⟨z, hz⟩ := w771794.v950857 _ _ fun P h => le h
  refine ⟨z, fun g hg => ?_⟩
  obtain ⟨h1, h2⟩ := hz g (X ⟨g, hg⟩) 1 (by rw [map_one]; exact one_ne_zero) (by
    rw [map_one, mul_one]; exact ((congrArg (w656176 K) (x ⟨g, hg⟩)).trans (w370679 g)).symm)
  exact ⟨h1, h2.trans (by rw [map_one, div_one]; exact congrArg (fun p : ℕ → K => f (p n)) (x ⟨g, hg⟩))⟩

theorem w333088 {K L : Type} [Field K] [Field L] (f : K →+* L) :
    ∃ φ : Germ w769829 K →+* Germ w769829 L, ∀ a, ∀ᶠ n in w769829, w460362 (φ a) n = f (w460362 a n) :=
  ⟨{ toFun := Germ.map f
     map_one' := congrArg (w656176 L) (_root_.funext fun _ => f.map_one)
     map_zero' := congrArg (w656176 L) (_root_.funext fun _ => f.map_zero)
     map_mul' := fun a b => Germ.inductionOn₂ a b fun _ _ => congrArg (w656176 L) (_root_.funext fun _ => f.map_mul _ _)
     map_add' := fun a b => Germ.inductionOn₂ a b fun _ _ => congrArg (w656176 L) (_root_.funext fun _ => f.map_add _ _) },
    fun a => w893990 (f := fun n => f (w460362 a n)) (congrArg (Germ.map f) (w370679 a).symm)⟩

def w117276 : w704041 w687479 1 →ₐ[w687479] Polynomial w687479 := aeval ![1, Polynomial.X]

theorem w395555 (G : w704041 w687479 1) (P : w687479) : (w117276 G).eval P = eval ![1, P] G :=
  (w457270 _ P G).trans (congrArg (aeval · G) (_root_.funext fun i => by fin_cases i <;> simp))

theorem w043381 (G : w704041 w687479 1) : (w117276 G).derivative = w117276 (pderiv 1 G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp [w117276]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.derivative_mul, hp, Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]
    fin_cases i <;> simp [w117276] <;> ring

theorem w667821 {t : Fin 2 → w687479} (h : t 0 ≠ 0) : t = t 0 • ![1, t 1 / t 0] := by
  funext i
  fin_cases i
  · simp
  · simp [mul_div_cancel₀ _ h]

theorem w455451 {G : w704041 w687479 1} {e : ℕ} (h : G.IsHomogeneous e) {t : Fin 2 → w687479} (h0 : t 0 ≠ 0) :
    eval t G = t 0 ^ e * (w117276 G).eval (t 1 / t 0) := by rw [w395555, ← v565175 h, ← w667821 h0]

theorem w349139 {G : w704041 w687479 1} {e : ℕ} (h : G.IsHomogeneous e) (h0 : G ≠ 0) : w117276 G ≠ 0 := fun c =>
  mul_ne_zero (X_ne_zero 0) h0 (MvPolynomial.funext fun t => by
    rw [map_mul, eval_X, map_zero]
    by_cases z : t 0 = 0
    · rw [z, zero_mul]
    · rw [w455451 h z, c, Polynomial.eval_zero, mul_zero, mul_zero])

theorem w295724 {k : Type} [Field k] {f : Fin 2 → w704041 k 2} (h : ∀ i, w042895 (f i)) :
    (w707046 f).IsHomogeneous ((f 0).totalDegree - 1 + ((f 1).totalDegree - 1)) :=
  ((h 0).2.pderiv.mul (h 1).2.pderiv).sub (add_comm ((f 1).totalDegree - 1) _ ▸ (h 1).2.pderiv.mul (h 0).2.pderiv)

def Core (m : ℕ → ℕ) (ι : ℕ → Fin 3 → w704041 w687479 1) : Prop :=
  ∀ (B : Type) [Fintype B] (f : B → Fin 2 → w704041 Q 2), (∀ β i, w042895 (f β i)) →
    ∀ᶠ n in w769829, ∃ S : Finset w687479, S.card ≤ 7 * m n ∧ ∀ P, ((w117276 (ι n 0)).eval P ≠ 0 → ∃ β,
      eval (fun i => (w117276 (ι n i)).eval P) (v387518 n (w707046 (f β))) ≠ 0 ∧
        (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (fun i => w117276 (ι n i)) (v387518 n (f β 0 * f β 1))) → P ∈ S

variable (w448229 : w157879) {m : ℕ → ℕ} {ι : ℕ → Fin 3 → w704041 w687479 1} {q : ℕ → w704041 w687479 2}
  (hp : ∀ n, w682678 (m n) (ι n) (q n)) (hm : Tendsto m w769829 atTop)
include w448229 hp hm

theorem nz {F : w704041 Q 2} (h : w042895 F) : ∀ᶠ n in w769829, aeval (fun i => w117276 (ι n i)) (v387518 n F) ≠ 0 := by
  filter_upwards [w477376 h, w696765 F, hm.eventually_gt_atTop F.totalDegree] with n h1 h2 h3
  rw [← comp_aeval]
  refine w349139 (h1.2.aeval _ (hp n).hom.1) fun e => h3.not_ge ?_
  rw [← h2, ← (hp n).hom.2.totalDegree (hp n).prime.ne_zero]
  exact totalDegree_le_of_dvd_of_isDomain (((w448229 w687479 _ _ _ (hp n)).1 _ h1).1 e) h1.1

end
end w901613.w091329
