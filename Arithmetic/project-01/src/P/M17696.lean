import P.M49028

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w735106.v105787
open w357961 w357961.w560388.w846893 MvPolynomial

namespace w405588

theorem w579604 (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : w271546 p dep K ω γ ≤ w271546 p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h

end w405588

theorem w496967 (h₁ : w704695) (h₂ : w181620) (h₃ : w848554) (h₄ : w491026)
    (h₅ : w838964) (h₆ : w272497) (h₇ : w384853) : w444034 := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := w385978 (w080701.w702044 p) n (Sum.inl : ι → w203952 ι s) with hψ
  have w058584 : k ≤ k' := by omega
  have hd : (w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k).map ψ.toLinearMap ≤
      w271546 p (fun _ : w203952 ι s => n) (w080701.w702044 p) 1 k := by
    have := (h₂ p (w080701.w702044 p) ι (w203952 ι s) n Sum.inl 1 1 1 k zero_le_one (fun _ => by simp)).1
    simpa using this
  have hd' : (w271546 p (fun _ : ι => n) (w080701.w702044 p) 1 k).map ψ.toLinearMap ≤
      w271546 p (fun _ : w203952 ι s => n) (w080701.w702044 p) 1 k' :=
    hd.trans (w405588.w579604 p _ _ _ (by exact_mod_cast w058584))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C) (w317477 p (fun _ : w203952 ι s => n) (w080701.w702044 p))
      (w170455 ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ i)) := fun i =>
    h₇ p ι (w203952 ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (w080701.w702044 p) ι (w203952 ι s) κ (w464163 κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (w317477 p (fun _ : ι => n) (w080701.w702044 p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (w317477 p (fun _ : w203952 ι s => n) (w080701.w702044 p)) (w170455 ρ u m i))
    w058584 hr
  have w428092 := h₁ p (w080701.w702044 p) ι (w203952 ι s) κ (w464163 κ s) Unit n k k' s ψ _ _ τ (w418742 τ) γ
    (fun j => γ j / 2) (fun j _ => w199037 p _ _ (X (u j)) ^ g j)
    (fun j _ => w199037 p _ _ (X (w903972 u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ w793878 p n k' (w170455 ρ u m) (w903972 u s) g (w418742 τ) (fun j => γ j / 2) s :=
      w428092 (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (w080701.w702044 p) ι (w203952 ι s) n Sum.inl τ (w418742 τ) (1 / 2) (γ j) (by norm_num)
      (fun l => by simp [w418742]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (w199037 p _ _ (X (u j)) ^ g j) = w199037 p (fun _ : w203952 ι s => n) (w080701.w702044 p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : w903972 u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [w903972, hj]
    rw [hb]
    refine h₄ p (w203952 ι s) (w464163 κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩) (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [w170455]

end w439130.w906888.w735106.v105787
