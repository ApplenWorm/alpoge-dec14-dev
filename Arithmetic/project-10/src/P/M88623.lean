module
public import P.M49419

@[expose] public section

noncomputable section
namespace w439130.v262029.w487073.w836271
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061 w439130.w966260.v542217 w439130.V.v801307
open w439130.V (w021680)

theorem w227917 : w789996 := by
  intro hSA w858106 w253493 w695223 d N n k a a' κ E hn
  obtain ⟨c₀, hc₀⟩ := hSA d N n k a a' κ E hn
  refine ⟨c₀, fun G => ?_⟩
  obtain ⟨k₀, hk₀⟩ := hc₀ G
  refine ⟨k₀, fun k' hk' γ α β σ μ _ _ _ _ den num e u mon τ γ' t s w142515 F _ _ c x p _ ϕ w728137 w795580 w295639 hrange hτ hs
    w225853 h0 hj w532567 => ?_⟩
  have w990265 : (fun q : (β ⊕ Bool ⊕ μ × μ) × Fin d => eval₂ ((WittVector.map C).comp (ϕ q.2))
      (fun l => w317477 p (fun _ : v409706 α β μ × Fin d => n) (w080701.w702044 p) (l, q.2))
      (w101214 (specialize c den) (fun l => specialize c (num l)) e u a E mon q.1)) =
      fun q => eval₂ (WittVector.map C)
        (fun l => w317477 p (fun _ : v409706 α β μ × Fin d => n) (w080701.w702044 p) (l, q.2))
        (w101214 (specialize (ϕ q.2 ∘ c) den) (fun l => specialize (ϕ q.2 ∘ c) (num l)) e u a E mon q.1) := by
    funext q
    rw [← MvPolynomial.eval₂_map, w253493.1, w253493.2, funext fun l => w253493.2 _ _ _ _ (ϕ q.2) c (num l)]
  rw [w990265] at w532567
  obtain ⟨i, hi⟩ := hk₀ k' hk' p (w080701.w702044 p) α β σ μ (fun i => specialize (ϕ i ∘ c) den)
    (fun i l => specialize (ϕ i ∘ c) (num l)) e u mon τ γ' t s w142515 w795580 w295639 hrange hτ hs w225853 h0 hj
    (fun q => ϕ q.2 (x q.1)) w532567
  by_contra w392499
  refine w858106 F d p ϕ _ w728137 w392499 i ?_
  rw [map_mul, map_mul, map_mul, RingHom.map_det, ← w695223]
  exact hi

end w439130.v262029.w487073.w836271
