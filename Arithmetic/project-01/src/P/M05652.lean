import P.M83250
import P.M08050
set_option autoImplicit false

open CategoryTheory w249175.P.v893965

theorem w249175.P.gen (w074208 : w249175.w974965) (hul : w249175.w488032) (w582664 : w249175.w456900) (w051849 : w249175.w826379) : w249175.w802107 := by
  intro K _ A m c s S ⟨n₀, n0, den⟩ p n pp w153357 P hP
  obtain ⟨H, ϑ, t1, -, t2, w823203, w748634, -⟩ := s.emb.w456816
  have b := s.emb.base
  choose ad eqv w163050 N hN using fun f : {f : w707904 A // IsMonHom f} => w051849 K A m c s f.1 f.2
  let φ : {f : w707904 A // IsMonHom f} → w207321 A →+ w207321 A := fun f => .mk' (push f.1) (ad f)
  have hN' : ∀ f z P, (z, P) ∈ s.u → ((N f).mulVecLin z, φ f P) ∈ s.u := hN
  obtain ⟨U, n₁, n1, u1, w780697⟩ := hul _ _ s.e s.Λ s.u b _ H s.y (AddSubgroup.closure (up A '' S)) ⟨ϑ, t1, t2, w823203⟩
  have s1 := v121055 (fun f => (N f).mulVecLin) φ U b.ker.1 hN'
  have s2 := w395834 (fun f => (N f).mulVecLin) U u1
  have top := w582664 _ _ s.e s.Λ s.u b _ H ϑ s.y _ (n₁ * n₀) t1 t2 w823203 w748634 (mul_ne_zero n1 n0) (fun z hz => Submodule.span_mono s1 (s2 z hz)) fun a e q hq =>
    ((w074208 K A m c).2.2 s.y s.emb.w074208).2.2.2.2 {Q | n₀ • Q ∈ w249175.module S} den a e q (by
      rintro _ ⟨Q, hQ, rfl⟩
      refine hq _ (w305471 (fun f => (N f).mulVecLin) φ U b.ker.1 hN' b.w069986 (up A '' S) n₁ (fun z a ha h => (w780697 z a h).2 (AddSubgroup.subset_closure ha)) n₀ _ ?_)
      rw [← map_nsmul]
      refine AddSubgroup.mem_comap.1 ((AddSubgroup.closure_le ((AddSubgroup.closure {b | ∃ f, ∃ c ∈ up A '' S, b = φ f c}).comap (up A))).2 ?_ hQ)
      rintro _ ⟨R, hR, f, hf, rfl⟩
      exact AddSubgroup.mem_comap.2 (AddSubgroup.subset_closure ⟨⟨f, hf⟩, _, ⟨R, hR, rfl⟩, w163050 ⟨f, hf⟩ R⟩))
  obtain ⟨z, hz⟩ := b.w069986 P
  have hl : n • z ∈ s.Λ := (b.ker.1 _).1 (by
    have h := nsmul_mem hz n
    rwa [Prod.smul_mk, hP] at h)
  obtain ⟨k, w450000, hk⟩ := v609327 s.Λ b.w502884.1 b.w502884.2 _ (fun w hw => (s1 hw).2) _ hl (s2 _ (top.ge Submodule.mem_top))
  refine v761359 (fun f => (N f).mulVecLin) φ U b.ker.1 hN' b.ker.2 b.tor _ pp w153357 (fun f z a n' h1 h2 h3 h4 => ?_) hz hP w450000 hk
  apply AddSubgroup.subset_closure
  exact ⟨f.1, a, n', f.2, (w780697 z a h2).1 h1, h3, h4, rfl⟩
