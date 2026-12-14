import P.M28501
import P.M77266
import P.M78564
set_option autoImplicit false

open w439130 w675311.B MvPolynomial
namespace w675311.D
open w664026
theorem w821883 : v119115 → w733592.w807599 → w733592.w112945 → w034347 := by
  intro _ w613781 w057762 K _ _ fg
  obtain ⟨q, t, θ, P, W, Q, h, j, tb, top, w717005, w370917, w880167, mQ, w926911, h0, w117276, ja, ex⟩ := v383748 K fg
  choose co hc using ex
  refine ⟨P.natDegree.factorial, q, t, tb, fun κ _ C => ?_⟩
  obtain ⟨e, he⟩ := w375114 w341306.w680390 P.natDegree mQ C
  refine ((w057762 q (κ × Fin P.natDegree) h e h0).image fun c i => ∑ k, j (c (i, k)) * θ ^ k.1).subset fun σ hσ => ⟨fun z => co (σ z.1) z.2, fun a b t₀ w085426 n z => ?_, funext fun i => (hc (σ i)).symm⟩
  rw [map_mul, mul_ne_zero_iff] at n
  have s := v709014 w117276 _ n.1
  refine he t₀ _ s (w717005.natDegree_map _) ((Polynomial.map_dvd _ w926911).trans (dvd_of_eq ?_)) (fun k => eval _ (a (z.1, k)) / eval _ b) (fun M _ _ η l r => ?_) z.2
  · rw [Polynomial.map_map, Polynomial.map_map]
    exact congrArg (Q.map ·) (ringHom_ext (fun _ => by simp) fun _ => by simp)
  obtain ⟨π, pl, m, rfl, ht⟩ := w613781 K M q t θ P _ η tb.1 top w717005 w370917 w880167 r (s.aeval_derivative_ne_zero r)
  have ev : ∀ u : π.A, π.val u = π.φ u := fun u => dif_pos u.2
  have w := fun i => val (a := fun k => a (i, k)) (c := fun k => j (co (σ i) k)) ev pl ht m n.2 (fun k => by rw [← ja, ← ja, ← map_mul]; exact congrArg j (w085426 (i, k))) (hc (σ i))
  have := hσ M { π.A with algebraMap_mem' := v343061 ev pl } π.val l ⟨π.φ, ev⟩ (fun _ g _ => pl g) (fun i => (ht i).1) (fun i => (w i).1) z.1
  simpa only [fun i => (w i).2, fun i => (ht i).2, Rat.cast_intCast] using this
end w675311.D
