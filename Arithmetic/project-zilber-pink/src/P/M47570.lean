import P.M13139
import P.M41213

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace w175273.M
open MvPolynomial w581521 w175273.T w175273.L w892357
open Finsupp (degree mapDomain)
open w810138 (w478944 w300491)
open w810138.F (v556251 w704162 w357546)
open w228282 (Over v109832 w701656 w172925 w979088 w397363 co)
open w228282.C (w807427 w028185 w097175 w678438 v034202 w875545)
variable {g r M : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r}
theorem _root_.w740358.w236052 {w568087 : ℕ} (a : w481439) : w740358.w282578 w568087 := fun _ _ _ _ _ D _ _ _ _ _ _ b =>
  ⟨(w228768 _ _ _ _ _ _ _ _ _ _ D.model b.model).1, fun x u z v => ⟨fun p =>
    let ⟨p1, p2⟩ := w643348 p (w016688 (D.model.ne _ v.1) (b.model.ne _ v.2))
    let ⟨γ, c, T, t, e⟩ := (D.sep _ u.1 _ v.1).1 p1
    let ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    ⟨γ, c, δ, d, (T, x.2), (w306829 a D.symm u).2 ⟨t, rfl⟩, Prod.ext e e'⟩, fun ⟨γ, c, δ, d, y, t, e⟩ =>
    w390009 ((D.sep _ u.1 _ v.1).2 ⟨γ, c, y.1, t.1, congrArg Prod.fst e⟩) ((b.sep _ u.2 _ v.2).2
      ⟨δ, d, (congrArg Prod.snd e).trans (congrArg (v089970 δ) ((w306829 a D.symm u).1 t).2)⟩)⟩⟩
theorem _root_.w740358.w709586 {w568087 : ℕ} (lb : w740358.w084172 w568087) (a : w481439) (x : w037870) : w740358.w918180 w568087 := fun g => w056784.w054713.mono (lb.good g) fun M _ ⟨c, 𝒮, hg⟩ r 𝔲 D _ B κ _ θ 𝒯 b => by
  have w841755 := a.b.w860498 g r M c 𝒮 hg
  obtain ⟨_, m⟩ := (a.b.w409611 g r M c 𝒮 hg).1
  obtain ⟨N, hN⟩ := w228282.C.w995024 D
  have mm : ∀ {γ δ}, w228282.w419489 γ → δ ∈ B.D.w499190 3 → ∀ p ∈ B.X r, v481252 γ δ p ∈ B.X r := fun u v p h =>
    ⟨w228282.w893910 a.G a.l u h.1, v568754.w893910 x.lv v h.2⟩
  have fwd : ∀ {γ δ}, w228282.w419489 γ → δ ∈ B.D.w499190 3 → ∀ f ∈ w357546 (w892357.w228768 D.θ θ), ∃ f' ∈ w357546 (w892357.w228768 D.θ θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (v481252 γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨c, ι, h⟩ := mono a w841755 D u
    obtain ⟨G, g1, g2⟩ := v957874 x b (v568754.w648609 x.lv (v568754.v905798 x.lv v))
    refine ⟨_, ⟨_, bind₁ (fun i => C (c i.1) * rename (ι i.1, ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    refine (w248185 hP (w390009 (h _ w.1) (g2 _ w.2))).symm.trans (Eq.congr_left ((w979088 _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, w504903, mul_assoc]
    exact congrArg _ ((w660582 (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  refine ⟨(w228768 _ _ _ _ _ _ _ _ _ _ m b.model).1, fun K => ⟨fun W => ⟨fun h => ⟨w683317 (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2)
    (φ' := fun p => D.θ p.1) (ψ' := fun p => θ p.2) (fun i => monomial (D.α i) 1) .X (fun _ => w028185 K _) (w701656 K)
      (fun p w => ⟨⟨w875545 w841755 w.1, b.model.ne _ w.2⟩, fun t t0 => ⟨?_, w194280 _ t0⟩⟩) h, fun p w z u => ?_⟩, fun ⟨h, st⟩ =>
      v467982 a D Prod.fst (ψ := fun p => θ p.2) (fun p w => ⟨w.1, b.model.ne _ w.2⟩) (fun p w T u =>
        ⟨(T, p.2), st p w ((w306829 a D.symm ((w131579.1 h).1 w)).2 ⟨u, rfl⟩), rfl, rfl⟩) h⟩, fun p w => ?_⟩, fun γ u δ v =>
    ⟨fun p z h => ⟨h.1, h.2 ▸ mm u v p h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, mm (w228282.w208700 a.l u) (inv_mem v) p h, by
      simpa only [inv_inv] using (w764554 a (w228282.w208700 a.l u) δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y =>
        ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩, fun f h => (fwd (w228282.w208700 a.l u) (inv_mem v) f h).imp fun f' y =>
        ⟨y.1, fun p z h => by rw [h.2, y.2 _ (mm u v p h.1), w764554 a u δ h.1]⟩⟩⟩
  · simp only [w678438, one_mul]
    exact w228282.C.w225183 hN ⟨t, t0, rfl⟩
  · obtain ⟨s, h⟩ := w131579.1 h
    obtain ⟨u1, w780697⟩ := (w306829 a D.symm (s w)).1 u
    exact h z ⟨u1.1, w780697 ▸ (s w).2⟩ fun f y e => (w228282.w858241 y (w390009 ((D.sep _ (s w).1 _ u1.1).2 (w228282.w884074 _ u1))
      ⟨1, one_ne_zero, by rw [w780697, one_smul]⟩)).2 (e p w)
  · have e1 : w228282.v857391 K (w892357.w228768 D.θ θ p) = _ := w425295 a.k.hRK (D.model.ne _ w.1) (b.model.ne _ w.2)
    have e2 : w228282.v857391 K (w892357.w228768 (co M) θ p) = _ := w425295 a.k.hRK (w875545 w841755 w.1) (b.model.ne _ w.2)
    obtain ⟨w087246, w105579, -, w862949⟩ := ((a.b.w946606 g r M c 𝒮 hg 𝔲 D).2.1 (w397363 K (θ p.2))).2.2 _ w.1
    rw [e1, e2, add_assoc]
    refine ⟨Nat.add_le_add_left w087246 _, Nat.add_le_add_left w105579 _, fun s => congrArg _ (w862949 fun T u => ⟨u.1, ?_⟩)⟩
    rintro _ ⟨n, P, hP, o, rfl⟩
    exact w535258 (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2) (q := (T, p.2)) (s ((w306829 a D.symm w).2 ⟨u, rfl⟩)) rfl
      (w016688 (w875545 w841755 u.1) (b.model.ne _ w.2)) hP o
end w175273.M
end
