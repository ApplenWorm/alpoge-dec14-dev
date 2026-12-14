import P.M83250
import P.M83881
set_option autoImplicit false

open w217432 w239205.T w242173.K w123946 w892023 Matrix w249175 w249175.P.v658437 in
theorem w249175.P.v777704 (w131841 : w249175.w549248) (alg : w249175.w655437) (w159225 : w249175.w628073) (w051849 : w249175.w826379) : w249175.w226838 := by
  intro K _ A m c s T _ x τ ρ w715738
  have B := s.emb.base
  have sg := s.emb.tr.sg
  have w432980 := s.w457948.sg
  have hπ : ∀ a, (w443008 s.X.Ω (v382633 a), s.π a) ∈ s.u := fun a => (s.emb.w779923.2 _ _).2 (s.w464246 a).symm
  have hΛ : ∀ a, w443008 s.X.Ω a ∈ s.Λ → a ∈ w433119 A.dim := fun a h => s.emb.tr.ker.1 ((s.emb.w779923.1 a).1 h)
  obtain ⟨H, ϑ, t0, -, t1, t2, w823203, w748634⟩ := s.emb.w456816
  obtain ⟨P', hP'⟩ := v132842 w432980
  have w020667 : ∀ z, ∃ b, w443008 s.W b = z := fun z => ⟨P'.symm z, (hP' _).trans (P'.apply_symm_apply z)⟩
  have ex : ∀ ψ : w779333 A.dim (8 * A.dim), ∃ F : w207321 A →+ T, ψ ∈ s.Hom → w249175.v658437 s ρ ψ F ∧ w799124 s.y (x ∘ F) := fun ψ => by
    by_cases h : ψ ∈ s.Hom
    · obtain ⟨N, hN⟩ := h.1
      obtain ⟨F, a, b⟩ := v537254 w131841 alg w159225 B sg w432980 w715738 hπ hΛ t0 t1 t2 w823203 w748634 hN h.2
      exact ⟨F, fun _ => ⟨fun N' hN' z p v w e => a z p v w (e.trans (w145165 sg (fun r => (hN' r).symm.trans (hN r)) z)), b⟩⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose F hF using ex
  refine ⟨F, fun ψ h => ?_⟩
  obtain ⟨N, hN⟩ := h.1
  have u := (hF ψ h).1 N hN
  refine ⟨(hF ψ h).1, (hF ψ h).2, fun a => w715738.inj ((u _ _ _ (hπ a) (hN a)).trans (w715738.tor _).symm), fun k => inj B sg w432980 hπ hΛ hN k u,
    fun ψ' h' => AddMonoidHom.ext fun p => w715738.inj ?_, fun f a w187845 ha hf p => w715738.inj ?_⟩
  · obtain ⟨N', hN'⟩ := h'.1
    have e : ∀ a, w443008 s.W (v382633 ((ψ - ψ') a)) = (N - N') *ᵥ w443008 s.X.Ω (v382633 a) := fun a => by
      rw [sub_mulVec, ← hN, ← hN', hP', hP', hP', ← map_sub]
      exact congrArg P' ((w072722 _).map_sub _ _)
    obtain ⟨z, w⟩ := B.w069986 p
    obtain ⟨b, hb⟩ := w020667 (N *ᵥ z)
    obtain ⟨b', hb'⟩ := w020667 (N' *ᵥ z)
    rw [AddMonoidHom.sub_apply, map_sub, u z p b w hb, (hF ψ' h').1 N' hN' z p b' w hb',
      (hF _ ⟨⟨_, e⟩, fun a k => sub_mem (h.2 a k) (h'.2 a k)⟩).1 _ e z p (b - b') w (by rw [sub_mulVec, ← hb, ← hb', hP', hP', hP', map_sub]),
      QuotientAddGroup.mk_sub]
  · obtain ⟨M, hM⟩ := (w051849 K A m c s f w187845).2.2.2
    have e := v224196 B sg hπ hΛ (M := M) (a := a) fun b => by rw [← hf]; exact hM _ _ (hπ b)
    obtain ⟨z, w⟩ := B.w069986 p
    obtain ⟨b, hb⟩ := w020667 (N *ᵥ (M *ᵥ z))
    rw [u _ _ b (hM z p w) hb]
    exact (hF _ ha).1 (N * M) (fun r => by rw [← mulVec_mulVec, ← e]; exact hN _) z p b w (by rw [← mulVec_mulVec, hb])
