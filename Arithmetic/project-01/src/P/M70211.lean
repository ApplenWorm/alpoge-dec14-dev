import P.M20449
import P.M87753

set_option autoImplicit false
open Filter Topology
namespace w675311.w776185
namespace w569026
variable {n a : ℕ} {Z Y : w990568 n} {Γ : Z.M → ℂ} {π : Y.M → Z.M} {Ω : Y.M → ℂ} {c : w289150 n Z.M}

theorem w783438 (pl : w871099) (h : w145366 a Z Γ) (hc : w660551 c) {x : Z.M} (m : x ∈ c.source) : (v511422 (toP c (c x))).det ≠ 0 :=
  (pow_ne_zero_iff h.1.ne').1 (left_ne_zero_of_mul ((pl n a Z Γ h).1 c x hc m).2.1)

theorem v046139 (pl : w871099) (cl : w875126) (h : v372544 a Z Γ Y π Ω) (hc : w660551 c) {y : Y.M} (m : π y ∈ c.source) :
    ContinuousAt (fun w => (v511422 (toP c (c (π w)))).det * Ω w) y := by
  obtain ⟨-, -, k₁, k₂, -⟩ := cl n a Z Γ Y π Ω h
  obtain ⟨c', m', u⟩ := k₁ c y m
  obtain ⟨h', k, -⟩ := k₂ c' c u
  have e : ∀ d : w289150 n Y.M, w377796 1 Ω d = w229792 Ω d := fun d => funext fun z => by rw [w377796, w229792, pow_one]
  have p : w145366 1 Y Ω := ⟨one_pos, fun w => ⟨(pow_ne_zero_iff h.w258717.1.ne').1 ((h.pow w).trans_ne (h.w258717.2 _).1),
    (h.top w).imp fun d l => ⟨l.1, l.2.1, (e d).symm ▸ l.2.2⟩⟩⟩
  have q : DifferentiableAt ℂ (w377796 1 Ω c') (c' y) := Filter.Eventually.self_of_nhds ((pl n 1 Y Ω p).1 c' y (h' hc) m').1
  refine (q.continuousAt.comp (c'.continuousAt m')).congr ?_
  filter_upwards [c'.open_source.mem_nhds m'] with w l
  rw [Function.comp_apply, w377796, pow_one, c'.left_inv l, (k _ (c'.map_source l)).2.2.1, (u w l).2]
end w569026

theorem w220211 : v285448 → w871099 → w875126 → w369701 := by
  intro _ pl cl n a Z Γ Y π Ω h Z₀ Γ₀ Y₀ π₀ Ω₀ Φ h₀ ⟨ρ, r⟩
  have k₀ := (cl n a Z₀ Γ₀ Y₀ π₀ Ω₀ h₀).1
  refine w569026.lift Φ k₀ (cl n a Z Γ Y π Ω h).1 h₀.pow h.pow h₀.bij h.bij (fun x => (r x).1)
    (fun x => (pow_ne_zero_iff h.w258717.1.ne').1 (left_ne_zero_of_mul ((r x).1.trans_ne (h.w258717.2 _).1))) fun y => ?_
  obtain ⟨c₀, c, a₀, a₁, m₀, m, k⟩ := (r (π₀ y)).2
  refine ⟨fun x => (v511422 (toP c (c x))).det, w569026.w783438 pl h.w258717 a₁ m, fun w e => w569026.v046139 pl cl h a₁ (e.symm ▸ m),
    ((k.comp k₀.continuousAt).mul (w569026.v046139 pl cl h₀ a₀ m₀)).congr ?_⟩
  filter_upwards [k₀.continuousAt.preimage_mem_nhds (c₀.open_source.mem_nhds m₀)] with w l
  have d := w569026.w783438 pl h₀.w258717 a₀ l
  simp only [Function.comp_apply, Pi.mul_apply]
  field_simp

end w675311.w776185
