import P.M86866
import P.M64413
import P.M61981

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

theorem w935149 : w161555 := by
  intro cl w733344 pf sc nm sp w144888 g k d N e C C' a y hg hd hM hb hy
  obtain ⟨hN, r, hr, hc, hC', Φ, hΦ, hiso⟩ := hM
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hO : IsOpen (ball (0 : ℂ) r \ {0}) := isOpen_ball.sdiff isClosed_singleton
  have w000881 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s ∈ ball (0 : ℂ) r \ {0} := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds 0 hr), self_mem_nhdsWithin] with s h₁ h₂
    exact ⟨h₁, h₂⟩
  obtain ⟨s₀, hs₀⟩ := w000881.exists
  have hμ : ∀ n : ℤ, ContinuousOn (fun s : ℂ => s ^ n) (ball 0 r \ {0}) := fun n =>
    continuousOn_id.zpow₀ n fun s hs => Or.inl hs.2
  have hI : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∃ μ : ℂˣ, μ = s ^ e ∧ (C (s ^ N)).v463352 (C' s) μ (Φ s) := fun s hs =>
    ⟨_, Units.val_zpow_eq_zpow_val _ e, hiso (Units.mk0 s hs.2) (mem_ball_zero_iff.1 hs.1)⟩
  have hyp : ∀ s, w867960 (C s) a 0 (y s) := fun s φ f hφ hf => (hy s).2.2 φ f hφ (hf.trans (w535229 _ _))
  have hκ : ∀ s ∈ ball (0 : ℂ) r \ {0}, s ^ (-e) ≠ 0 := fun s hs => zpow_ne_zero _ hs.2
  have line := w240938 pf hk hg' hd hO ⟨s₀, hs₀⟩ (C := C') (G := (C' 0).w658876)
    (fun s hs => (hC' s hs.1).symm) (fun j w => (hc j w).continuousOn.mono sdiff_subset)
    (w485436 (C := fun s => C (s ^ N)) hΦ (hμ e) a)
    (w485436 (C := fun s => C (s ^ N)) hΦ (hμ e) (0 : Fin (k + 1) → ℂ))
  have start : ∀ s ∈ ball (0 : ℂ) r \ {0}, ∀ v : w209440 k d, w867960 (C' s)
      (w943695 (Φ s) (s ^ e) k (shift (C (s ^ N)) k a))
      (w943695 (Φ s) (s ^ e) (k + 1) (shift (C (s ^ N)) (k + 1) 0)) v →
        v.v563462 (s ^ (-e)) = y (s ^ N) ∧ (v730958 v.2).Separable := fun s hs v w573381 => by
    obtain ⟨μ, hμ, hI⟩ := hI s hs
    have h := w867960.w332440 cl sc (hy _).1 (hC' s hs.1).2 hI hk hg' (hμ ▸ w573381)
    have h₁ : v.v563462 (s ^ (-e)) = y (s ^ N) := by
      rw [zpow_neg, ← hμ]
      exact w867960.v633342 cl pf (hy _).1 hk hg' hd h (hyp _)
    refine ⟨h₁, (sc k d _ v (hκ s hs) hk).1.1 ?_⟩
    rw [h₁]
    exact (hy _).2.1.2
  obtain ⟨v₀, hv₀⟩ := line a
  have h₀ := (hv₀ s₀ hs₀ 0).2
  simp only [sub_zero, one_smul, zero_smul, add_zero] at h₀
  obtain ⟨b, u, hu, hcusp, w974735, hsep⟩ :=
    w152339 cl w733344 pf sp w144888 hg hd hr hc hC' hb hs₀.1 h₀ (start s₀ hs₀ _ h₀).2
  obtain ⟨v, w573381⟩ := line b
  refine ⟨u, ⟨hN, hu, fun p => (v p).v563462 (p.1 ^ (-e)), ?_⟩, hcusp,
    (w974735 0 (mem_ball_self hr)).v032252 cl w733344 nm (hC' 0 (mem_ball_self hr)).2 hk hg'⟩
  filter_upwards [w000881, hsep] with s hs hsep
  have w107972 := (hC' s hs.1).2
  have hn : IsIntegrallyClosed (C' s).ring := (w482479 (hI s hs).choose_spec.2).1
    (((hyp _).v032252 cl w733344 nm (hy _).1 hk hg').1 (hy _).2.1.1)
  have hnorm : ∀ l, ((v (s, l)).v563462 (s ^ (-e))).v645707 := fun l =>
    (sc k d _ _ (hκ s hs) hk).2.1.2 (((w573381 s hs l).2.v032252 cl w733344 nm w107972 hk hg').2 hn)
  have h₀ := (w573381 s hs 0).2
  have h₁ := (w573381 s hs 1).2
  simp only [sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add] at h₀ h₁
  refine ⟨fun l => ⟨w266398 ?_ (w573381 s hs l).1, hnorm l⟩, ?_, (start s hs _ h₀).1, ?_,
    ((w974735 s hs.1).v032252 cl w733344 nm w107972 hk hg').2 hn, hsep⟩
  · exact ((hμ (-e)).continuousAt (hO.mem_nhds hs)).comp_of_eq continuousAt_fst rfl
  · refine (w057333 cl pf w107972 hk hg' hd (fun l => (w573381 s hs l).2) (start s hs _ h₀).2).subset ?_
    exact fun l hl h => hl ⟨hnorm l, (sc k d _ _ (hκ s hs) hk).1.2 h⟩
  · rw [w867960.v633342 cl pf w107972 hk hg' hd h₁ (w974735 s hs.1)]

end w439130.w705092.w742786
