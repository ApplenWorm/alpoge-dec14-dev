import P.M20449
import P.M32434
set_option autoImplicit false

noncomputable section
open Filter Topology
open scoped ContDiff Classical
open w341306 w341306.w776185
namespace w675311.w776185

open w928675 in
theorem w981004 : w240972 → w100290 := by
  intro o n N k d a b J _ U G Z ε w002935 pj s O Φ w968591 w232236 w182991 mv
  have fl := o.w214124
  have pt := o.w778853
  have co := o.w544509
  have w161593 := o.w864864
  have cl := o.w358809
  have hs := w182991 w232236
  have vr := w161593.2 n N k d a b J U G Z ε w002935 pj
  have w015032 := fun D c₀ c φ P (m : w678736 G O Z ε s Φ D c₀ c φ P) (t : O) v y (hy : (y, t.1) ∈ D) => w996675 m t v hy ((vr t (w182991 t.2) v).2 (c t) P _ (m.w499379 t) (m.eq t y hy).2.1
    (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.1) (by rw [(m.eq t y hy).1]; exact (m.eq t y hy).2.2.2.2.1))
  have ex : ∀ t v, ∃ μ' : (Z t).M → E n →L[ℝ] E n, ∀ h : t ∈ O, (∀ c W p Y x, w063846 (G t) (w219778 d G t v) (ε t) (w321856 ε Φ ⟨t, h⟩ v) c W p Y x → v113175 μ' c W x) ∧
      ∀ μ, w473805 (n := n) d (G t) (w219778 d G t v) (ε t) μ → w148085 (μ' - μ) := fun t v => by
    by_cases h : t ∈ O
    · obtain ⟨μ₀, h₀⟩ := (vr t (w182991 h) v).1
      obtain ⟨μ', u, w⟩ := v569708 fl pt co (w321856 ε Φ ⟨t, h⟩ v) h₀
      refine ⟨μ', fun _ => ⟨u, w fun x => ?_⟩⟩
      obtain ⟨x, rfl⟩ := (Φ ⟨t, h⟩).surjective x
      obtain ⟨D, c₀, c, φ, P, m, x0, w600782⟩ := mv x t h
      obtain ⟨W, e, -⟩ := w015032 D c₀ c φ P m ⟨t, h⟩ v _ w600782
      rw [c₀.left_inv x0] at e
      exact ⟨_, W, _, _, e⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose μ' hμ using ex
  refine ⟨μ', ⟨w968591, fun x t h => ?_, fun t => cl n N d J _ _ _ _ _ _ _ 1 (pj s hs) (pj t (w182991 t.2)) fun x => ?_, fun _ h => h.elim⟩, fun t h v => (hμ t v h).2⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, w600782⟩ := mv x t h
    refine ⟨D, c₀, c, φ, ⟨m.isOpen, m.sub, m.w069869, m.w499379, m.smooth, m.holo, m.det, fun t y a => ⟨(m.eq t y a).2.1.1, (m.eq t y a).1⟩,
      ⟨fun q => Matrix.of fun j l => w815918 (P (φ q, q.2)) (fderiv ℂ P (φ q, q.2) (Pi.single j 1, 0)) (fderiv ℂ P (φ q, q.2) (Pi.single l 1, 0)), ?_, fun t y a => ?_⟩,
      fun t y v a => ?_, fun _ h => h.elim⟩, x0, w600782⟩
    · exact continuousOn_pi.2 fun j => continuousOn_pi.2 fun l => w138151 m.smooth (fun q a => ⟨(m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.1,
        (m.eq ⟨q.2, (m.sub a).2⟩ q.1 a).2.2.2.2.1.self_of_nhds.1⟩) w815918 (fun _ _ _ => rfl) _ _
    · have := ((pj t (w182991 t.2)).metric _ _ _ (m.w499379 t) (m.eq t y a).2.1).eq_of_nhds
      rw [(m.eq t y a).1] at this
      rw [this]
      simp only [v208596, v078156, v477196 (m.eq t y a).2.2.2.1]
    · obtain ⟨W, e, f⟩ := w015032 D c₀ c φ P m t v y a
      have := ((hμ t v t.2).1 _ _ _ _ _ e).2.2.self_of_nhds.2
      rw [(m.eq t y a).1] at this
      exact ⟨_, this.symm, f⟩
  · obtain ⟨D, c₀, c, φ, P, m, x0, w600782⟩ := mv x t t.2
    have q := m.eq t _ w600782
    rw [c₀.left_inv x0] at q
    refine ⟨c₀, c t, _, _, m.w069869, m.w499379 t, q.2.2.1, q.2.1, ?_, (w130823 m.isOpen w600782).mono fun y a => w347583 m.isOpen m.smooth a fun y a => (m.eq t y a).1⟩
    rw [Matrix.one_mulVec, q.1]
    exact q.2.2.2.2.2
end w675311.w776185
