import P.M26325
import P.M91714
set_option autoImplicit false

open MvPolynomial w341306 w341306.w776185

namespace w675311.w776185

theorem w118672 (o : w042025) : w334738 fun _ J _ _ _ D => w490007 J D.ϑ := by
  intro σ J J' _ _ D hD p U G G' P hc G₂ P₂ hc₂ w942729 y hy j v
  have h := fun t ht => hD (G' t) (o.w803503 _ _ _ _ 0 0 J' U G' hc.top t ht)
  obtain ⟨pj, h1, h2⟩ := h y hy
  obtain ⟨b, -, ι, -, -, e⟩ := h1 _ rfl
  choose μ hμ using fun i => (o.w864864.2 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top
    (fun t ht => (h t ht).1) y hy (v i)).1
  have q : D.Ω (G' y) (P₂ y) = D.Ω (G' y) (P y) := _root_.funext fun x => by
    obtain ⟨a, ha⟩ := (pj.w499379 _).1 ((D.Z (G' y)).w499379 x) x (mem_chart_source _ x)
    have u := ha.2.self_of_nhds
    have on := (o.w453604 _ _ (G' y) _).1.2 u.2.1
    obtain ⟨β, hβ⟩ := ((hc.patch y hy).w715738 ℂ (RingHom.id ℂ) _ on).1
    obtain ⟨β', hβ'⟩ := ((hc₂.patch y hy).w715738 ℂ (RingHom.id ℂ) _ on).1
    have t := (((h2 (G₂ y) (P₂ y) (hc₂.patch y hy)).1.2 _ a x β' ((D.Z (G' y)).w499379 x) ha hβ').trans
      (w942729 y hy ℂ (RingHom.id ℂ) _ on β β' hβ hβ' _ fun i => ((o.w453604 _ _ (G' y) _).2.1 u.2.1 _).2
        ((u.2.2.2 _).2 ⟨0, Pi.single (finProdFinEquiv i) 1, by rw [zero_smul, zero_add]; rfl⟩))).trans
      ((h2 (G y) (P y) (hc.patch y hy)).1.2 _ a x β ((D.Z (G' y)).w499379 x) ha hβ).symm
    rwa [w229792, w229792, ((o.D1 _ _).2.1 x).1, w447439.w774517, Matrix.det_one, one_mul, one_mul,
      OpenPartialHomeomorph.left_inv _ (mem_chart_source _ x)] at t
  rw [v858917, v858917, e (P y) j _ μ hμ, e (P₂ y) j _ μ hμ, q]

end w675311.w776185

namespace w675311
open w776185

theorem w291978 : w352521 := by
  have R := w863243
  have o := w717685
  have w617143 := R.w970999 o
  have w020316 := R.w749787 o w617143
  have w574720 := R.w700015 o (R.w322304 o R.w752523) (R.w685948 o R.w752523)
  have w513169 := R.w999878 o R.w752523
  have q : w248145 := ⟨o, R.w752523, w617143, w020316, w574720, R.w284653 o w574720, R.w276141 o, R.w027281 o R.w752523, R.w038967 o w617143 w020316, R.w966159 o w513169 (R.w621919 o w513169)⟩
  intro N n d
  obtain ⟨u, u', hl⟩ := R.w413045 q N n d
  refine ⟨u, u', fun σ J J' _ _ hN hn hd => ?_⟩
  obtain ⟨D, hD⟩ := R.w778720 o w617143 w020316 σ J J'
  obtain ⟨κ, hκ⟩ := w064937 (σ.r * σ.n) σ.N' σ.d' J' D.θ ⟨D.m, D.𝒢, D.Z, D.ε, D.K, fun G' hG => ⟨(hD G' hG).1,
    fun k hk => let ⟨b, ι, _, h1, h2, _⟩ := (hD G' hG).2.1 k hk; ⟨b, ι, h1, h2⟩⟩⟩ 0 0
  have a := R.w341589 q σ J J' D hD
  have b := R.w222120 q σ J J' D hD
  have e := R.w444335 q σ J J' D hD
  exact ⟨κ, D.θ, D.ϑ, D.ν, hκ, ⟨a.1, e.1, a.2.1, a.2.2, b.1, b.2, e.2, hl σ J J' D hD hN hn hd, R.w387822 q σ J J' D hD,
    R.w980207 q σ J J' D hD⟩, w118672 o σ J J' D hD⟩

end w675311
