import P.M21129
set_option autoImplicit false

noncomputable section
open MvPolynomial Filter Topology w341306
open Matrix hiding vec
namespace w675311.w776185.w685948
variable {n N N' k r : ℕ} {J : Type}

theorem v749107 {G : E k → J → w704041 N'} {O : Set (E k)} {Z : E k → w990568 n} {ε : ∀ t, (Z t).M → w427199 N'} {s : E k}
    {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} {A c₀ c φ Q} (m : w678736 G O Z ε s Φ A c₀ c φ Q) (t : O) {x : (Z s).M}
    (hx : x ∈ c₀.source) (h : (c₀ x, t.1) ∈ A) :
    Q (φ (c₀ x, t), t) ∈ v439092 (G t) ∧ ε t (Φ t x) = w314679 (Q (φ (c₀ x, t), t)) := by
  obtain ⟨e, p, -⟩ := m.eq t _ h
  rw [c₀.left_inv hx] at e p
  obtain ⟨-, a, b, -⟩ := p.2.self_of_nhds
  rw [(c t).left_inv p.1, e] at b
  rw [e] at a
  exact ⟨a, b.symm⟩

theorem v233583 {G : E k → J → w704041 N'} {O : Set (E k)} {Z : E k → w990568 n} {ε : ∀ t, (Z t).M → w427199 N'} {s : E k}
    {Φ : ∀ t : O, (Z s).M ≃ₜ (Z t).M} (hs : s ∈ O) (hΦ : Φ ⟨s, hs⟩ = Homeomorph.refl _)
    (mv : ∀ x, ∃ A c₀ c φ Q, w678736 G O Z ε s Φ A c₀ c φ Q ∧ x ∈ c₀.source ∧ (c₀ x, s) ∈ A)
    (e : ∀ t, Fin r → (Z t).M → w427199 N) (tr : ∀ a b : E N, w530770 a b ≠ 0 → trace (w314679 a * w314679 b) ≠ 0)
    (H : ∀ x ∈ v439092 (G s), ∃ T : Fin r → E N' × E k → E N,
      (∀ i, ContinuousAt (T i) (x, s) ∧ w530770 (T i (x, s)) (T i (x, s)) ≠ 0) ∧ ∀ᶠ q in 𝓝 (x, s), q.2 ∈ O →
        q.1 ∈ v439092 (G q.2) → ∀ z i, ε q.2 z = w314679 q.1 → e q.2 i z = w314679 (T i q)) :
    ∀ᶠ t in 𝓝 s, ∀ (ht : t ∈ O) i x, trace (e s i x * e t i (Φ ⟨t, ht⟩ x)) ≠ 0 := by
  refine ((isCompact_univ (X := (Z s).M)).eventually_forall_of_forall_eventually (x₀ := s)
    (P := fun t x => ∀ (ht : t ∈ O) i, trace (e s i x * e t i (Φ ⟨t, ht⟩ x)) ≠ 0) fun x _ => ?_).mono
      fun t h ht i x => h x trivial ht i
  obtain ⟨A, c₀, c, φ, Q, m, hx, hA⟩ := mv x
  obtain ⟨T, hT, ev⟩ := H _ (v749107 m ⟨s, hs⟩ hx hA).1
  have w162877 : ContinuousAt φ (c₀ x, s) := m.smooth.continuousOn.continuousAt (m.isOpen.mem_nhds hA)
  have w430135 : ContinuousAt Q (φ (c₀ x, s), s) := (m.eq ⟨s, hs⟩ _ hA).2.2.2.1.continuousAt
  have w229224 : Tendsto (fun q : E n × E k => (Q (φ q, q.2), q.2)) (𝓝 (c₀ x, s)) (𝓝 (Q (φ (c₀ x, s), s), s)) :=
    (w430135.tendsto.comp (w162877.tendsto.prodMk_nhds continuousAt_snd.tendsto)).prodMk_nhds continuousAt_snd.tendsto
  have w450000 : Tendsto (fun z : E k × (Z s).M => c₀ z.2) (𝓝 (s, x)) (𝓝 (c₀ x)) :=
    (c₀.continuousAt hx).tendsto.comp continuousAt_snd.tendsto
  have w456038 : Tendsto (fun z : E k × (Z s).M => (c₀ z.2, z.1)) (𝓝 (s, x)) (𝓝 (c₀ x, s)) :=
    w450000.prodMk_nhds continuousAt_fst.tendsto
  have w475049 : Tendsto (fun z : E k × (Z s).M => (c₀ z.2, s)) (𝓝 (s, x)) (𝓝 (c₀ x, s)) :=
    w450000.prodMk_nhds tendsto_const_nhds
  have ci : Continuous fun q : E N × E N => w530770 q.1 q.2 := by
    unfold w530770
    fun_prop
  have w303567 : ∀ᶠ z : E k × (Z s).M in 𝓝 (s, x), ∀ i,
      w530770 (T i (Q (φ (c₀ z.2, s), s), s)) (T i (Q (φ (c₀ z.2, z.1), z.1), z.1)) ≠ 0 :=
    eventually_all.2 fun i => ((ci.tendsto _).comp (((hT i).1.tendsto.comp (w229224.comp w475049)).prodMk_nhds
      ((hT i).1.tendsto.comp (w229224.comp w456038)))).eventually_ne (hT i).2
  filter_upwards [w303567, (w229224.comp w456038).eventually ev, (w229224.comp w475049).eventually ev, w456038.eventually (m.isOpen.mem_nhds hA),
    w475049.eventually (m.isOpen.mem_nhds hA), continuousAt_snd.tendsto.eventually (c₀.open_source.mem_nhds hx)]
    with z a w747348 w583709 d1 d2 hz ht i
  obtain ⟨p1, w087246⟩ := v749107 m ⟨z.1, ht⟩ hz d1
  obtain ⟨p2, w105579⟩ := v749107 m ⟨s, hs⟩ hz d2
  rw [hΦ] at w105579
  have f1 : e z.1 i (Φ ⟨z.1, ht⟩ z.2) = _ := w747348 ht p1 _ i w087246
  have f2 : e s i z.2 = _ := w583709 hs p2 _ i w105579
  rw [f1, f2]
  exact tr _ _ (a i)

end w675311.w776185.w685948
