import P.M39739
set_option autoImplicit false

noncomputable section
open Filter Topology
open w341306 w341306.w776185
namespace w675311.w776185

theorem w806637 : w042025 → w281085 → w507662 → w125679 := by
  intro o tm nm σ J J' _ _ D hD p U G G' P hc s hs
  have pj : ∀ t ∈ U, v547096 σ.d' (G' t) (D.Z (G' t)) (D.ε (G' t)) := fun t ht =>
    (hD (G' t) (o.w803503 _ _ _ _ 0 0 J' U G' hc.top t ht)).1
  obtain ⟨O, w232236, w968591, w182991, Φ, w785338, mv⟩ := o.w916073 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj s hs
  obtain ⟨μ', h1, h2, h3⟩ := o.w249953 _ _ _ _ 0 0 J' U G' (fun t => D.Z (G' t)) (fun t => D.ε (G' t)) hc.top pj s O Φ w968591 w232236 w182991 mv
  refine ⟨O, w232236, w182991, Φ, μ', ⟨w968591, fun x t ht => ?_, h2, ?_⟩, h3,
    nm σ J J' D hD p U G G' P hc s O w232236 Φ w182991 w785338 fun x => mv x s w232236⟩
  · obtain ⟨A, c₀, c, φ, Q, m, x0, xA⟩ := mv x t ht
    obtain ⟨A', w657810, w498118, sub, hF⟩ := tm σ J J' D hD p U G G' P hc s O Φ A c₀ c φ Q w182991 m _ xA
    have l := h1 A' c₀ c φ Q ⟨w657810, sub.trans m.sub, m.w069869, m.w499379, m.smooth.mono sub, fun q a => m.holo q (sub a),
      fun q a => m.det q (sub a), fun t y a => m.eq t y (sub a)⟩
    refine ⟨A', c₀, c, φ, ⟨l.isOpen, l.sub, l.w069869, l.w499379, l.smooth, l.holo, l.det, l.eq, l.metric, l.w219778, ?_⟩, x0, w498118⟩
    rintro _ rfl
    exact hF
  · rintro _ rfl t ht
    exact ((hD (G' t) (o.w803503 _ _ _ _ 0 0 J' U G' hc.top t (w182991 ht))).2.2 (G t) (P t) (hc.patch t (w182991 ht))).1.1

end w675311.w776185
