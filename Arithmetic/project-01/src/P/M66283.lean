import P.M39739
import P.M39838

open MvPolynomial

namespace w675311.w776185

theorem w197286 : w042025 → w496235 → w656071 := fun o pa σ J J' _ p U G G' P w321856 ⟨b⟩ => by
  have pa := pa σ J J' p U G G' P w321856
  obtain ⟨d, A, h1, h2⟩ := w027281.v044035 (n := σ.r * σ.n) G' U (fun β q => eval q.1 ((P q.2).h β)) b (fun β x t ht => (pa t ht x β).1.continuousAt)
    (fun β x t ht a ha h => (((pa t ht x β).2.1 a ha).1).trans_ne (mul_ne_zero (pow_ne_zero _ ha) h))
    (fun t ht x hx a ha => (((o.w453604 _ _ (G' t) x).2.2.2.2 _ (w321856.top.form t ht) hx).2 a ha).1) fun t ht x hx => by
      obtain ⟨Ω, D, O, l, L, Q, g, a, b, c, e⟩ := o.w468464 _ _ _ _ _ _ J' U G' w321856.top t ht x hx
      obtain ⟨β, hβ⟩ := ((w321856.patch t ht).w715738 ℂ (RingHom.id ℂ) x ((o.w453604 _ _ (G' t) x).1.2 hx)).1
      exact ⟨⟨Ω, D, O, l, L, Q, β, g, c⟩, a, b, e, hβ⟩
  exact ⟨fun i => (d i).Q, fun i => (d i).β, A, fun i => ⟨(h1 i).1, ⟨_, _, _, _, _, (d i).w779923, (d i).sub, (h1 i).2.1⟩, (h1 i).2.2⟩, h2⟩

end w675311.w776185
