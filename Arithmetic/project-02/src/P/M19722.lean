import P.M80310
import P.M06217

namespace w439130.w902588

open scoped Classical

theorem w709061 (ad : w900823) : w418154 := by
  intro L Ω F _ _ _ _ _ _ t ht X
  obtain ⟨S, hx, hS⟩ := w647378.w930325.w950172 Ω F X.x
  obtain ⟨s, hs⟩ := w647378.w930325.w214856 Ω F S hS
  have lv := (ad.mean L Ω t ht).level ⟨⊥, inferInstance⟩
  obtain ⟨N, -, hN, -⟩ := lv s
  choose j w630743 w367541 using fun γ : Ω ≃ₐ[N.1] Ω => hs γ.toRingEquiv fun c hc => γ.commutes ⟨c, hN c hc⟩
  have fin : ∀ f : F, ∃ u : Finset Ω, ∀ a a' : F ≃+* F, (∀ z ∈ S, a z = a' z) →
      (∀ c ∈ u, a (algebraMap Ω F c) = a' (algebraMap Ω F c)) → a f = a' f := fun f => by
    induction (hS ▸ IntermediateField.mem_top : f ∈ _) using IntermediateField.adjoin_induction with
    | mem z hz => exact ⟨∅, fun _ _ h _ => h z hz⟩
    | algebraMap c => exact ⟨{c}, fun _ _ _ h => h c (by simp)⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, w573381⟩ := hy
      exact ⟨u ∪ v, fun a a' h h' => by
        rw [map_add, map_add, hu a a' h fun c hc => h' c (by simp [hc]), w573381 a a' h fun c hc => h' c (by simp [hc])]⟩
    | inv x _ hx => exact hx.imp fun u hu a a' h h' => by rw [map_inv₀, map_inv₀, hu a a' h h']
    | mul x y _ _ hx hy =>
      obtain ⟨u, hu⟩ := hx
      obtain ⟨v, w573381⟩ := hy
      exact ⟨u ∪ v, fun a a' h h' => by
        rw [map_mul, map_mul, hu a a' h fun c hc => h' c (by simp [hc]), w573381 a a' h fun c hc => h' c (by simp [hc])]⟩
  choose u hu using fin
  refine ⟨⟨N, X, MonoidHom.mk' j fun γ γ' => RingEquiv.ext fun f => hu f _ _ (fun z hz => ?_) fun c _ => ?_, w630743,
    fun γ => w367541 γ _ hx, fun f => ?_⟩, rfl⟩
  · rw [RingAut.mul_apply, w367541 _ z hz, w367541 _ z hz, w367541 _ z hz]
  · rw [RingAut.mul_apply, w630743, w630743, w630743]
    rfl
  · obtain ⟨N', -, h, -⟩ := lv (u f)
    exact ⟨N', fun γ hγ => hu f (j γ) 1 (w367541 γ) fun c hc => (w630743 γ c).trans (congrArg _ (hγ c (h c hc)))⟩

theorem w693592 (h : w418154) (s : w014104) (c : v381901) : w270799 := by
  intro L Ω F _ _ _ _ _ _ t ht hg X b
  obtain ⟨C, rfl⟩ := h L Ω F t ht X
  obtain ⟨S, M, hM, hB, -⟩ := s L Ω F t ht hg C b
  exact ⟨S, M, hM, hB, c L Ω F t ht hg C.X b S M hM⟩

end w439130.w902588
