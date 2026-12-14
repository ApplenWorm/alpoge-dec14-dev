import P.M39739
import P.M81546
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology w341306
open Matrix hiding vec
namespace w675311.w776185

theorem w802411 : w042025 → w496235 → w507662 := by
  intro o pa σ J J' _ _ D ok p U G G' P w321856 s O hs Φ sub hΦ mv
  refine w685948.v233583 (Z := fun t => D.Z (G' t)) hs hΦ mv (fun t => D.e (G' t) (P t)) (fun a b h => ?_) fun x hx => ?_
  · have a0 : a ≠ 0 := by
      rintro rfl
      simp [w530770] at h
    have w277002 : b ≠ 0 := by
      rintro rfl
      simp [w530770] at h
    exact (((o.w453604 σ.N J (G s) a).2.2.2.1 a0).2.2 b w277002).2.2 h
  · obtain ⟨⟨β, hβ⟩, on⟩ := (w321856.patch s (sub hs)).w715738 ℂ (RingHom.id ℂ) x ((o.w453604 _ _ (G' s) x).1.2 hx)
    have hβ' : eval x ((P s).h β) ≠ 0 := hβ
    obtain ⟨a1, -, a2⟩ := pa σ J J' p U G G' P w321856 s (sub hs) x β
    refine ⟨fun i q => (P q.2).v749107 (RingHom.id ℂ) β q.1 i, fun i => ⟨((a2 hβ').1 i).continuousAt, ?_⟩, ?_⟩
    · exact ((o.w453604 σ.N J (G s) _).2.2.2.1 ((o.w453604 _ _ (G s) _).1.1 ((on β hβ).1 i)).1).2.1
    · filter_upwards [a1.continuousAt.eventually_ne hβ'] with q hq m c z i e
      have h := ((ok (G' q.2) (o.w803503 _ _ _ _ _ _ _ U G' w321856.top q.2 (sub m))).2.2 (G q.2) (P q.2)
        (w321856.patch q.2 (sub m))).2.1 q.1 c β z i hq e
      rwa [one_mulVec] at h

end w675311.w776185
