import P.M93804
import P.M95768

set_option autoImplicit false
noncomputable section
namespace w581521.w355979
open Matrix Set w581521.L w581521.w234091

theorem top : w424917 := fun em w408590 hu w292208 w691979 ne h => ⟨ne, fun S D ℓ _ y m => by
  obtain ⟨g1, g2, w731638⟩ := (h S).1 D ℓ y m
  refine ⟨(g2 1 one_pos).imp fun s d σ f => ?_, fun s => ?_⟩
  · obtain ⟨u, a, -⟩ := d σ f
    obtain ⟨⟨g, b, -⟩, c⟩ := g1 σ u a
    refine ⟨g, ⟨u, a, b⟩, fun g' ⟨u', a', b'⟩ => ?_⟩
    have := v999886 (A := 1) (B := 1) b b' fun N q => by rw [mul_one, one_mul]; exact w125699 (c u' a' N q)
    rwa [w460459, mul_one, one_mul] at this
  obtain ⟨H, e, p⟩ := w731638 s
  obtain ⟨j, i⟩ := em ℓ
  have pa := (h S).2 D ℓ y m j i s
  rw [show {b : w295602 D.n ℚ | ad D.L ℝ y *ᵥ w729349 b = 0} = D.w481399 (D.v804134 y) from Set.ext fun _ => (w234091.w566471.w154488 m).symm]
  rw [e] at pa ⊢
  choose 𝔥 h1 h2 using fun g : {g ∈ H | w385141 ℓ 2 (g - 1)} => hu _ D.L (g.1.map j)
    ⟨(p _ g.2.1).1.1.map j.mapMatrix, w883293 j (p _ g.2.1).1.2⟩ (w408590 ℓ j _ _ g.2.2)
  have st : ∀ W, v240138 (⋃ g, 𝔥 g) W ↔ v240138 ((·.map j) '' {g ∈ H | w385141 ℓ 2 (g - 1)}) W := fun W =>
    ⟨fun a => forall_mem_image.2 fun g u => (h2 ⟨g, u⟩ W).1 (fun x t => a x (mem_iUnion.2 ⟨_, t⟩)) _ rfl,
      fun a x t => (mem_iUnion.1 t).elim fun g t => (h2 g W).2 (fun _ o => a _ ⟨g, g.2, o.symm⟩) x t⟩
  have fx : ∀ a : w295602 D.n ℚ_[ℓ], (∀ g ∈ H, g *ᵥ a = a) → ∀ x ∈ ⋃ g, 𝔥 g, x *ᵥ (j ∘ a) = 0 := fun a f x t => (mem_iUnion.1 t).elim fun g t =>
    (h1 g x t).2 _ ((w101144 j _ a).symm.trans (congrArg _ (f _ g.2.1)))
  have hd := fun b (u : b ∈ D.w481399 (D.v804134 y)) g w => (p g w).2.2.2 b ((w234091.w566471.w154488 m).1 u)
  have w684624 : (fun x : w295602 D.n ℚ => v337716 (w729349 x)) = fun x i => (x i : ℂ) := funext fun x => funext fun i => Complex.ofReal_ratCast (x i)
  obtain ⟨w456038, w475049⟩ := w292208 D y m (⋃ g, 𝔥 g) (fun x t => ⟨(mem_iUnion.1 t).elim fun g t => (h1 g x t).1,
    (Submodule.span_le (p := LinearMap.ker x.mulVecLin)).2 (forall_mem_image.2 fun b u => (congrArg (x *ᵥ ·)
      ((congrFun w684624 b).trans (funext fun i => (map_ratCast j (b i)).symm))).trans (fx _ (hd b u) x t))⟩) fun T P a f =>
    pa T P a fun g u d => a.w392085.2 (fun k => (st _).1 (a.w392085.1 f k)) _ ⟨g, ⟨u, d⟩, rfl⟩
  refine ⟨fun a => ⟨fun f => w395428.2 fun ψ => ?_, fun u g w => (Submodule.span_le (p := LinearMap.eqLocus g.mulVecLin .id)).2
    (forall_mem_image.2 fun b t => hd b t g w) u⟩, w691979 ℓ j _ H (fun g w => ⟨(p g w).2.1, (p g w).2.2.1⟩) fun W a =>
      (w475049 W ((st W).2 a)).imp fun W' b => ⟨b.1, (st W').1 b.2⟩⟩
  obtain ⟨r, t⟩ := j.toRatAlgHom.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 j.injective)
  have := w456038 _ (fx a f)
  rw [v015092, w684624] at this
  exact (congrArg (· ∈ _) (funext fun i => congrArg ψ (LinearMap.congr_fun t (a i)))).mp (w395428.1 this (ψ ∘ₗ r))⟩

end w581521.w355979
