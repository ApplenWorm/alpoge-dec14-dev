import P.M60748
import P.M15673
import P.M13361
import P.M36673
import P.M26085

set_option autoImplicit false
noncomputable section
namespace w175273.M
open MvPolynomial w581521 w175273.T w175273.L w892357
open Finsupp (degree mapDomain)
open w810138 (w478944 w300491)
open w810138.F (v556251 w704162 w357546)
open w228282 (Over v109832 w701656 w172925 w979088 w397363 co)
open w228282.C (w807427 w028185 w097175 w678438 v034202 w875545)
variable {g r M : ℕ} {B : w892357 g} {𝔲 : w228282.Sub r}

theorem w306829 (a : w481439) (w419095 : ∀ S ∈ 𝔲, S.IsSymm) {x z : B.P r} (h : x ∈ B.X r) :
    z ∈ v460018 (w228282.v482476 g 𝔲, ⊥) x ↔ z.1 ∈ w228282.v460018 (w228282.v482476 g 𝔲) x.1 ∧ z.2 = x.2 := and_congr_right fun w => by
  obtain ⟨S, -, e⟩ := (w228282.C.w251867 a.l w419095 h.1).le w
  have w694113 : w228282.v918804 z.1 = w228282.v918804 x.1 := by rw [e]; ext i j; simp [w228282.v918804, w228282.v394629]
  refine ⟨fun u => funext fun i => ?_, fun e => ?_⟩
  · exact (w682564 i).symm.trans ((congrFun (sub_eq_zero.1 (w058938.le u.2)) _).trans (w682564 i))
  · rw [show B.v687841 z = B.v687841 x from congrArg₂ (w234091.v780494 B.e) (congrArg B.π w694113) e]; exact ⟨w105584 h, by simp⟩
theorem w236052 (a : w481439) : w282578 := fun _ => ⟨1, one_pos, fun _ _ _ _ _ D _ _ _ _ _ _ b =>
  ⟨(w228768 _ _ _ _ _ _ _ _ _ _ D.model b.model).1, fun x u z v => ⟨fun p =>
    let ⟨p1, p2⟩ := w643348 p (w016688 (D.model.ne _ v.1) (b.model.ne _ v.2))
    let ⟨γ, c, T, t, e⟩ := (D.sep _ u.1 _ v.1).1 p1
    let ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    ⟨γ, c, δ, d, (T, x.2), (w306829 a D.symm u).2 ⟨t, rfl⟩, Prod.ext e e'⟩, fun ⟨γ, c, δ, d, y, t, e⟩ =>
    w390009 ((D.sep _ u.1 _ v.1).2 ⟨γ, c, y.1, t.1, congrArg Prod.fst e⟩) ((b.sep _ u.2 _ v.2).2
      ⟨δ, d, (congrArg Prod.snd e).trans (congrArg (v089970 δ) ((w306829 a D.symm u).1 t).2)⟩)⟩⟩⟩

theorem v467982 {A ι : Type} {X W : Set A} {K : Subfield ℂ} (a : w481439) (D : w228282.v974137 g r M 𝔲) (t : A → w300491 (g + r)) {ψ : A → ι → ℂ}
    (ht : ∀ p ∈ X, t p ∈ w228282.w982834 g r ∧ ψ p ≠ 0) (st : ∀ p ∈ W, ∀ T ∈ w228282.v460018 (w228282.v482476 g 𝔲) (t p), ∃ q ∈ W, t q = T ∧ ψ q = ψ p)
    (c : v556251 X (w704162 (fun p => w504903 (co M (t p)) (ψ p)) K) W) :
    v556251 X (w704162 (fun p => w504903 (D.θ (t p)) (ψ p)) K) W := by
  classical
  obtain ⟨s, c⟩ := w131579.1 c
  refine v291750 (fun p m => ⟨D.model.ne _ (ht p m).1, (ht p m).2⟩) s fun p m u v u0 v0 h => c p m ?_
  rintro _ ⟨n, P, hP, o, rfl⟩ z
  refine (w967485 _ _).trans ((Finset.sum_fiberwise_of_maps_to (fun d => Finset.mem_image_of_mem fun d =>
    v034202 𝔲 (mapDomain Prod.fst d)) _).symm.trans (Finset.sum_eq_zero fun f w187845 => ?_))
  obtain ⟨δ, e, n0, hj⟩ := D.gen _ (ht p m).1 ((P.support.filter fun d => v034202 𝔲 (mapDomain Prod.fst d) = f).image (mapDomain Prod.fst)) (by
    simp only [Finset.forall_mem_image, Finset.mem_filter]
    exact fun d u d' u' => w228282.C.w437471 (by rw [w504205, w504205, w655513 hP u.1, w655513 hP u'.1]) (u.2.trans u'.2.symm))
  have : Nonempty (Fin D.n) := (Function.ne_iff.1 (D.model.ne _ (ht p m).1)).nonempty
  choose! j hj using hj
  have e1 : ∀ q (u v : ℂ), eval (Sum.elim (u • D.θ (t q)) (v • ψ q)) (∑ d ∈ P.support with v034202 𝔲 (mapDomain Prod.fst d) = f,
      C (P.coeff d) * (∏ i, .X (.inl (j (mapDomain Prod.fst d) i))) * rename Sum.inr (monomial (mapDomain Prod.snd d) 1)) =
      u ^ e * v ^ n * w097175 (co M (t q)) δ * ∑ d ∈ P.support with v034202 𝔲 (mapDomain Prod.fst d) = f,
        P.coeff d * w097175 (w504903 (co M (t q)) (ψ q)) d := fun q u v => by
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d w => ?_
    have : ∏ i, D.θ (t q) (j (mapDomain Prod.fst d) i) = w097175 (co M (t q)) (mapDomain Prod.fst d) * w097175 (co M (t q)) δ := by
      rw [← w228282.C.w127881, hj _ (Finset.mem_image_of_mem _ w), w228282.C.w017025]; rfl
    rw [map_mul, map_mul, eval_C, map_prod, eval_rename, w678438, Sum.elim_comp_inr, w228282.C.w430333, w504205,
      w655513 hP (Finset.mem_filter.1 w).1, w327021]
    simp only [eval_X, Sum.elim_inl, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const, this]
    ring
  refine (mul_eq_zero.1 ((e1 p u v).symm.trans (h _ (w961292 fun d _ => ((w172925 (o d)).mul (w229980 fun _ _ => w701656 _ _)).mul
    (w807427 (w028185 K _) _)) fun q w u v _ _ => (e1 q u v).trans (mul_eq_zero_of_right _ (w228282.C.w348061 _ _ _ (fun S => ?_) f w187845))))).resolve_left
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ u0) (pow_ne_zero _ v0)) (w228282.C.w646339.2 n0))
  have m := (ht q (s w)).1
  obtain ⟨q', w', e1, e2⟩ := st q w _ ((w228282.C.w251867 a.l D.symm m).ge ⟨_, S.toAdd.2, rfl⟩)
  refine .trans ?_ ((w967485 _ _).symm.trans (z q' w'))
  beta_reduce
  rw [e1, e2]
  exact Finset.sum_congr rfl fun d _ => by
    rw [w327021, w327021, w228282.C.w494767 a.l a.b.hB1 m (w228282.C.w173464 D.symm S.toAdd.2), mul_assoc, mul_assoc (w810138.ex _), mul_comm (_ * _)]; rfl

theorem v957874 (x : w037870) {D : w063846} {κ : Type} [Fintype κ] {θ : w295602 D.n ℝ → κ → ℂ} {𝒯} (b : D.Base M θ 𝒯) {δ : w473129 D.n} (d : δ ∈ D.w499190 1) :
    ∃ G : κ → MvPolynomial κ ℂ, (∀ j, (G j).IsHomogeneous 1) ∧ ∀ y ∈ D.X, w478944 (θ y) fun j => eval (θ (v089970 δ y)) (G j) := by
  obtain ⟨k, -, w338389⟩ := b.full
  choose G g1 g2 using fun j => (w338389 1 _).1 (((w964983.P.w042690 x.cone x.w589918 x.lv D).2.2 _ _ _ (v568754.v905798 x.lv (inv_mem d))).2.1 M
    ((w338389 1 fun y => θ y j).2 ⟨.X j, isHomogeneous_X ℂ j, fun _ _ => (eval_X j).symm⟩))
  exact ⟨G, g1, fun y u => ⟨_, inv_ne_zero (pow_ne_zero (k * 1) (((v568754.v952775 x.lv x.cone x.w405855 D).2 _ le_rfl).w833129 ⟨_, inv_mem d⟩
    (v568754.w893910 x.lv d u))), funext fun j => by rw [← g2 j _ (v568754.w893910 x.lv d u), w964983.v276258, v568754.w303234]; exact div_eq_inv_mul _ _⟩⟩
theorem mono (a : w481439) {𝒯} (b : w228282.w521616 g r M 𝒯) (D : w228282.v974137 g r M 𝔲) {γ : w810138.w467740 (g + r)} (h : w228282.w419489 γ) :
    ∃ (c : Fin D.n → ℂ) (ι : Fin D.n → Fin D.n), ∀ T ∈ w228282.w982834 g r, w478944 (D.θ T) fun i => c i * D.θ (w810138.v089970 γ.1 T) (ι i) := by
  obtain ⟨N, hN⟩ := w228282.C.w995024 D
  obtain ⟨e, e0, m⟩ := b.mono
  obtain ⟨π, ζ, h1, h2, h3⟩ := m γ h
  choose ι hι using D.perm (π none)
  refine ⟨fun i => (w097175 ζ (D.α i))⁻¹, ι, fun T hT => ?_⟩
  obtain ⟨s, -, hs⟩ := h3 T hT
  refine ⟨s ^ N, pow_ne_zero _ fun z => w875545 b (w228282.w893910 a.G a.l h hT) (funext fun i => by
    simpa [z] using hs (i.1, (π i.1).symm i.2)), funext fun i => ?_⟩
  rw [inv_mul_eq_iff_eq_mul₀ (w228282.C.w646339.2 fun k _ z => by simpa [z, e0.ne'] using h1 k)]
  change w097175 _ _ = _ * (_ * w097175 _ _)
  rw [hι, w228282.C.w154265, ← hN i, ← w228282.C.w430333, ← w228282.C.w568339]
  congr 1
  funext k
  rw [← h2 k.1]
  exact (hs k).trans (by rw [Pi.smul_apply, smul_eq_mul]; ring)

theorem w709586 (a : w481439) (x : w037870) : w918180 := fun g => w228282.w143928.mono (a.b.w043067 g) fun M _ ⟨c, 𝒮, hg⟩ r 𝔲 D _ B κ _ θ 𝒯 b => by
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
