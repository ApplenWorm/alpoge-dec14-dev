import P.M13139
import P.M95478

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace w175273.w030224
open w581521 MvPolynomial Finset
theorem _root_.w740358.w722492 {w568087 : ℕ} (lb : w740358.w084172 w568087) (a : w481439) (x : w037870) (wp : w234091.w446559) (wz : w234091.w150221) (st : w810138.w468293) (w367541 : w810138.w468798.w153466) (w871141 : w810138.w468798.w964836) (w357546 : w174642.w846000) :
    w740358.w523886 w568087 := fun g M ⟨m0, l⟩ r 𝔲 𝒟 w894543 B κ _ θ 𝒯 b W c => by
  classical
  obtain ⟨_, _, G⟩ := lb.good g M ⟨m0, l⟩
  obtain ⟨Λ, k, n, H, t, ht, H0, w⟩ := w234091.w236753.w627614 a.G.f.w524808 st a.G.f.w782597 w367541 w871141 w357546 x.w405855 x.lv B.w979631 w894543 G.w441847
  obtain ⟨k', w'⟩ := w234091.w330145.w564314 x.loc b m0 w894543
  obtain ⟨_, w⟩ := wp _ _ _ _ B.w938532 _ _ _ _ _ _ _ _ _ w w'
  obtain ⟨T, s, e⟩ := wz _ _ _ _ _ _ w W ⟨c.1, Set.Subset.antisymm (fun _ ⟨γ, u, v⟩ => c.2.le ⟨γ, ((x.lv _ 3).1 γ).2 ((((x.lv _ M).1 γ).1 u).imp_right
    fun o i j => (Int.natCast_dvd_natCast.2 w894543).trans (o i j)), v⟩)
    fun z u => ⟨1, one_mem _, z, u, by simp [v089970]⟩⟩
  have X : ∀ q ∈ B.X r, B.π (w228282.v918804 q.1) ∈ B.w878712.X := fun q u => B.w979631.2.2.2.2.1.1 u.1.2
  refine ⟨{f ∈ _ | ∀ q ∈ B.X r, B.v687841 q ∈ W → f q = 0}, Set.sep_subset _ _, Set.ext fun p => and_congr_right fun u =>
    ⟨fun v f o => o.2 p u v, fun v => e.ge ⟨(B.w938532.2.1 _ _).2 ⟨X p u, u.2⟩, fun f o => ?_⟩⟩⟩
  obtain ⟨d, P, hP, -, rfl⟩ := s o
  obtain ⟨γ, m, w586492, g1⟩ := 𝒟.gen p.1 u.1 (univ.image fun c => Finsupp.single (none, c) 1) (by
    simp [w228282.w843587, w228282.v821038])
  choose j hj using fun c => g1 _ (mem_image_of_mem _ (mem_univ c))
  obtain ⟨i₀, i0⟩ := Function.ne_iff.1 (b.model.ne _ u.2)
  obtain ⟨a₀, a0⟩ := Function.ne_iff.1 (𝒟.model.ne _ u.1)
  have w456038 : ∀ q ∈ B.X r, ∀ c, ∏ l, 𝒟.θ q.1 (j c l) = w810138.w814753 M (w228282.v918804 q.1) c * γ.prod fun k e => w228282.co M q.1 k ^ e := fun q u c => by
    rw [← (((a.b.hB1 g r).1 _ u.1).2.2.2 M (none, c)).2]
    exact (Finsupp.prod_finsetSum_index (fun _ => pow_zero _) fun _ => pow_add _).trans (by
      rw [← hj, Finsupp.prod_add_index' (fun _ => pow_zero _) fun _ => pow_add _]; simp)
  have w475049 : ∀ q ∈ B.X r, (H (B.π (w228282.v918804 q.1)) ^ k') ^ d * eval (w892357.w228768 𝒟.θ θ q) (aeval (fun I : (Fin k' → Fin n → _) × (Fin k → κ) =>
      ((∏ i, ∏ l, ∏ o, .X (j (I.1 i l) o, i₀)) * ∏ i, .X (a₀, I.2 i) : MvPolynomial _ ℂ)) P) =
      ((((γ.prod fun k e => w228282.co M q.1 k ^ e) * θ q.2 i₀ ^ m) ^ n) ^ k' * 𝒟.θ q.1 a₀ ^ k) ^ d * eval (w234091.w228768 B.e (fun x (I : Fin k' → Fin n → _) =>
        ∏ i, H x * ∏ l : Fin n, w810138.w814753 M (t x) (I i l)) (fun x (I : Fin k → κ) => ∏ i, θ x (I i)) (B.v687841 q)) P := fun q u => by
    rw [show ∀ x G, eval x (aeval G P) = eval (fun I => eval x (G I)) P from fun _ _ => eval₂Hom_bind₁ _ _ _ _, ← w387345 hP, ← w387345 hP]
    refine congrArg (eval · P) (funext fun I => ?_)
    simp [w892357.w228768, w234091.w228768, w892357.v687841, w234091.v780494, prod_mul_distrib, w456038 q u, show (t fun i => B.π (w228282.v918804 q.1) i) = w228282.v918804 q.1 from ht _ u.1.2]
    ring
  generalize hQ : (aeval _ P : MvPolynomial (Fin 𝒟.n × κ) ℂ) = Q at w475049
  have q0 : eval (w892357.w228768 𝒟.θ θ p) Q = 0 := v (fun q => eval (w892357.w228768 𝒟.θ θ q) Q) ⟨⟨_, Q, hQ ▸ hP.aeval _ fun I => (v005014 fun _ => v005014 fun _ =>
    v005014 fun _ => isHomogeneous_X _ _).mul (v005014 fun _ => isHomogeneous_X _ _), fun _ => trivial, rfl⟩, fun q u z => (mul_eq_zero.1
      ((w475049 q u).trans (mul_eq_zero_of_right _ ((e.le z).2 _ o)))).resolve_left (pow_ne_zero _ (pow_ne_zero _ (H0 _ (X q u))))⟩
  exact (mul_eq_zero.1 ((w475049 p u).symm.trans (mul_eq_zero_of_right _ q0))).resolve_left (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _
    (pow_ne_zero _ (mul_ne_zero (prod_ne_zero_iff.2 fun k v => pow_ne_zero _ (w586492 k v)) (pow_ne_zero _ i0)))) (pow_ne_zero _ a0)))
end w175273.w030224
end
