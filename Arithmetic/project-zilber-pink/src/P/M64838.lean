import P.M23222

set_option autoImplicit false
noncomputable section
namespace w581521.w240050.S
open Matrix Complex Filter Topology MvPolynomial
open w964983 (v930430)
open w964983.P (E w902096 w171605 w667821 w611667 w893910 w350410)
variable {D : w063846} (K : w151962 D) {x y : w295602 D.n ℝ} {f : w585939 D} {k m r : ℕ} {S : Set (w295602 D.n ℝ)} {s : ℂ}

theorem w812335 (ch : N.w722121) (w109143 : N.w781405) (cn : w964983.w731612) (it : w291498) (w393737 : w950512) (w419095 : w777587) (rk : w094337) : w682469 := by
  intro D K k r θ bs y hy j
  obtain ⟨⟨𝒢, -, g1, g2⟩, s2⟩ := w419095 D K k r θ bs
  obtain ⟨⟨m, G⟩, w731638, d⟩ := g2 y hy
  obtain ⟨ho, Q, hQ⟩ := w333840 K ch w109143 it w393737 w419095 bs (g1 _ w731638)
  obtain ⟨R, hR⟩ := v500975 K w393737 Q k m
  have c := hR (.id ℂ) 1 θ G _ 1 det_one w889667 ho (fun q h => ⟨_, hQ q h⟩) 1 one_ne_zero y hy d
  simp only [w397363] at c
  have hU : ∀ j, w161820 K.V (1, K.cd y) (v761038 K k m θ G 1) (v761038 K k m θ G 1 j) := fun j => ⟨(c j).1, fun z => ⟨_, (c j).2 z⟩⟩
  have w962180 := w791361 K w889667 hy one_ne_zero
  have mt : ∀ i, K.hat k (θ · i) ∈ w231743 (1, K.cd y) (v761038 K k m θ G 1) := fun i => w231743.v910903 (U := v761038 K k m θ G 1) (.inl i)
  have w456816 : ∀ s, ∀ x ∈ D.X, (fun i => K.hat k (θ · i) (s, K.cd x)) = s ^ k • θ x := fun s x h => funext fun i => w553587 K (f := (θ · i)) h
  refine ⟨fun f hf => ?_, fun G' h' a b => v662648 hU ?_⟩
  · obtain ⟨j₁, f₁, 𝒪, P, P', _, a1, a2, -, a3, -, -, w560602⟩ := (rk D K k r θ bs).2 Unit (fun _ => j) (fun _ => f) (fun _ => hf) y hy
    have e : ∀ q ∈ w915899 K D.X, (P.map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) = 0 ∧
        K.hat (k * j) f q * (P.derivative.map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) =
          ((P' ()).map (eval fun i => K.hat k (θ · i) q)).eval (K.hat (k * j₁) f₁ q) := by
      rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩
      rw [w456816 s x hx, w553587 K hx, w553587 K hx, pow_mul, pow_mul]
      refine ⟨?_, ((w560602 _ x hx).2 ()).2⟩
      rw [(w560602 _ x hx).1, Polynomial.eval_prod]
      refine Finset.prod_eq_zero a2 ?_
      rw [w964983.v276258, w964983.P.v834731, show v930430 D 1 = 1 from L.w533388, w964983.P.w827375 cn hx]
      simp
    obtain ⟨U, u1, w780697⟩ := v485831 hU mt (w151830 K hy ((it D _).1.1 a1.1.1 y hy)) P (P' ()) (Eventually.mono w962180 e) (v717013 a3 (by
      simpa only [w456816 1 y hy, one_pow, one_mul] using (w560602 1 y hy).1) (e _ (mem_of_mem_nhds w962180)).1)
    exact v662648 u1 w780697
  choose P p1 p2 using fun l => ((((s2 m G (g1 _ w731638)).2.2 a).2 l b).2.2 j G' h' :)
  refine w231743.congr (mul_mem (w231743.v910903 (.inr (.inr ()))) (w496204 (fun l => w231743.v910903 (.inr (.inl (a, l)))) fun l => w053718 mt (P l))) ?_
  have w464246 : AnalyticAt ℂ (fun q => (of fun i j => K.hat (k * m) (G · i j) q).det) (1, K.cd y) :=
    (w605494 (𝓡 := w252624 _) (F := fun q => of fun i j => K.hat (k * m) (G · i j) q) fun i j => w151830 K hy ((ho y hy).2 i j)).1
  filter_upwards [w962180, w464246.continuousAt.eventually_ne (by rwa [w753946 K hy, one_pow, one_smul])]
  rintro ⟨s, _⟩ ⟨-, x, hx, rfl⟩ n
  simp only [Pi.mul_apply, w002935, Sum.elim_inr, Sum.elim_inl, w753946 K hx, w456816 s x hx, w387345 (p1 _), ← p2 _ x hx] at n ⊢
  simp only [w553587 K hx]
  exact w042391 n _ a b

end w581521.w240050.S
