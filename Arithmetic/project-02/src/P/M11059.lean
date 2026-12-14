import P.M19701

noncomputable section

namespace w439130.w893729.v024315.w386538

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

theorem w262559 : w880216 := by
  intro o L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE z n d hz hd hG
  obtain ⟨k, hA, hC, hP, hY, hH⟩ : w032377 ∧ w789697 ∧ w975222 ∧ w379938 ∧ w113691 ∧ w181940 :=
    ⟨o.k, o.w929870, o.w914355, o.w262378, o.w251863, o.w574403⟩
  have w544947 := k.w453110 hb
  have := hb.v951725
  obtain ⟨b₀⟩ := k.w551985 hb
  obtain ⟨⟨w702372, -⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨s0, -⟩, ⟨w586492, -⟩, hR⟩ := hh n d hd
  obtain ⟨⟨N₀, hN₀⟩, w333658⟩ := hz
  obtain ⟨N, j, hN, hj⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  choose lv hlv using hj.cont
  obtain ⟨N', h0, h1, h2, -⟩ := w247468 w544947 (d.biUnion fun i => Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}) lv N
    (d.biUnion fun i => insert i.c (Finset.univ.image i.e))
  have fix : ∀ γ : Ω ≃ₐ[N'.1] Ω, ∀ i ∈ d, w702225.v481252 (j (v388482 h0 γ)) i = i := fun γ i hi => by
    have e1 : ∀ f ∈ Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}, (j (v388482 h0 γ)).σ f = f := fun f hf => by
      rw [hlv f _ 1 fun a ha => γ.commutes ⟨a, h1 f (Finset.mem_biUnion.2 ⟨i, hi, hf⟩) ha⟩, hj.one]
    have e2 : ∀ a ∈ insert i.c (Finset.univ.image i.e), (j (v388482 h0 γ)).τ a = a := fun a ha => by
      rw [hj.base]
      exact γ.commutes ⟨a, h2 a (Finset.mem_biUnion.2 ⟨i, hi, ha⟩)⟩
    obtain ⟨⟨w, σ⟩, s, e, c, φ⟩ := i
    simp only [w702225.v481252, w702225.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨funext fun m => e1 _ (by simp), e1 _ (by simp)⟩, e1 _ (by simp), funext fun m => e2 _ (by simp),
      e2 _ (by simp), e1 _ (by simp)⟩
  obtain ⟨s, hs⟩ := w544947.finite N' _ (w544947.both _ _ w333658 (hP L Ω F t hb hg ρ r E η ξ hE n d hd))
  choose z' μ 𝒱 hpr hc using hG
  have main : ∀ (ι : Type) [Fintype ι] (u : ι → F) (m : ℤ) (ζ : w267866 L t → ℝ), u ≠ 0 → (∀ i, u i ∈ E.X.R m 0) →
      (∀ (γ : Ω ≃ₐ[N'.1] Ω) i, (j (v388482 h0 γ)).σ (u i) = u i) → (∀ b, z b = 0 → ζ b = 0) →
      (∀ b b', w267866.w694117 N' b b' → ζ b = ζ b') → (∀ b, ∀ q ∈ E.X.R m 0, q ≠ 0 →
        (∀ V ∈ 𝒱 b, V.valuation q = Finset.univ.sup fun i => V.valuation (u i)) → w218967 E.X (μ b) m q ≤ ζ b) →
      w953472 L Ω u (w133511 L t E d m ζ) := by
    intro ι _ u m ζ u0 hu hfix w065344 w650935 hw
    obtain ⟨Z, w512847, hl⟩ := (hY L Ω F ι u).2 u0 (s.biUnion 𝒱) fun V hV => by
      obtain ⟨b, -, hV⟩ := Finset.mem_biUnion.1 hV
      exact w200391 ((hc b).w765667 V hV)
    refine ⟨Z, w512847, fun l hl' b => ?_⟩
    obtain ⟨q0, hq⟩ := hl l hl'
    rcases hs b with ⟨e, -, -, -, h, -⟩ | ⟨b', hb', e⟩
    · exact ⟨0, h.depth, by simp [w218967, w065344 b e]⟩
    obtain ⟨γ, hm⟩ := w544947.conj N' b b' e
    have hf := hj.fixed (v388482 h0 γ)
    obtain ⟨μ', w218542, p1, p2⟩ := hC L Ω F t hb hg ρ r E η ξ hE _ hf b b' n d _ _ _
      (fun a => by rw [hj.base, w409377, hm a]) (hc b')
    rw [Finset.image_congr (g := id) (fix γ), Finset.image_id] at p1
    have w694113 : (j (v388482 h0 γ)).σ (∑ i, w220534 Ω (l i) * u i) = ∑ i, w220534 Ω (l i) * u i := by
      simp only [map_sum, map_mul, hfix, w220534, w205338.comm, hf.const]
    refine ⟨μ', p1.depth, ?_⟩
    rw [← w694113, p2 _ _ q0, w650935 b b' e]
    refine hw b' _ (Submodule.sum_mem _ fun i _ => ?_) q0 fun V hV => hq V (Finset.mem_biUnion.2 ⟨b', hb', hV⟩)
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hu i)
  refine ⟨main _ _ _ z w586492 (fun i => (hR i.1 i.2).2) (fun γ i => congrArg (·.g.2) (fix γ i.1 i.2)) (fun _ => id)
    (fun b b' e => hN₀ b b' fun a ha => e a (h0 (hN ha))) fun b q hq q0 h => ?_,
    main _ _ _ 0 s0 (fun i => (hR i.1 i.2).1) (fun γ i => congrArg (·.s) (fix γ i.1 i.2)) (fun _ _ => rfl)
      (fun _ _ _ => rfl) fun b q hq q0 h => ?_,
    main _ _ _ 0 w702372 (fun i => ((hE.can b₀).1 i.1 i.2).1) (fun γ i => (hj.fixed _).l i.1 i.2) (fun _ _ => rfl)
      (fun _ _ _ => rfl) fun b q hq q0 h => ?_⟩
  · exact ((hc b).top q hq q0 fun V hV => (h V hV).trans (Finset.sup_attach d fun i => V.valuation i.g.2)).trans
      (hpr b)
  · exact (hc b).twist q hq q0 fun V hV => (h V hV).trans (Finset.sup_attach d fun i => V.valuation i.s)
  · exact (hc b).can q hq q0 fun V hV => (h V hV).trans (Finset.sup_attach E.l V.valuation)

theorem w241519 : w692673 := by
  intro o hL hO hF L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE φ ε hφ hc hε
  obtain ⟨k, hT, hA, hP⟩ : w032377 ∧ v001272 ∧ w789697 ∧ w982565 := ⟨o.k, o.twist, o.w929870, o.w312279⟩
  have w544947 := k.w453110 hb
  obtain ⟨a, ha0, ha⟩ := w544947.both _ _ hφ.2 (hP L Ω F t hb hg ρ r E η ξ hE).2
  have hi : v114827 fun b : w267866 L t => if w553964 (b.1 a) = 0 then (0 : ℝ) else 1 :=
    w544947.map₂ (fun u _ => if u = 0 then (0 : ℝ) else 1) _ _ (by simp) (w544947.product a ha0).1 hφ
  set χ : w267866 L t → ℝ := fun b => if w553964 (b.1 a) = 0 then (0 : ℝ) else 1 with hχ
  have hm : 0 ≤ v463997 χ := w544947.w327158.nonneg χ hi fun b => by
    simp only [hχ, Pi.zero_apply]
    split_ifs <;> norm_num
  have he : 0 < ε / (v463997 χ + 1) := by positivity
  have hs : v114827 ((ε / (v463997 χ + 1)) • χ) := w544947.map₂ (fun u _ => (ε / (v463997 χ + 1)) * u) _ _ (by simp) hi hi
  have hy : v114827 (φ + (ε / (v463997 χ + 1)) • χ) := w544947.map₂ (fun u v => u + v) _ _ (by simp) hφ hs
  set y := φ + (ε / (v463997 χ + 1)) • χ with w590547
  have good : ∀ b : w267866 L t, b.1 a = 1 → ∀ n ≥ 3, ∃ d d', w767388 L t E (n * n) n b.1 d d' (y b) := fun b h n hn => by
    obtain ⟨h0, S, M, hM, hS, hc⟩ := ha b h
    obtain ⟨G, hG⟩ := (hT L Ω F t hb hg E.X b S M hM.model ∅ hM).2.2 hS n hn
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M ∅ 0 n G 1 _ hM (by omega) hG
      ⟨fun _ => rfl, fun _ => ⟨le_rfl, show 1 ≤ n by omega⟩, by simp⟩
      (by simpa [w590547, hχ, h0, h, w094607, w353121, v024315.w353121, w036506, w717762] using hc)
  have all : ∀ b : w267866 L t, ∃ n₀ > 0, ∀ n > 0, n₀ ∣ n → ∃ d d', w767388 L t E (n * n) n b.1 d d' (y b) := fun b => by
    by_cases h : b.1 a = 1
    · exact ⟨3, by norm_num, fun n h0 hn => good b h n (Nat.le_of_dvd h0 hn)⟩
    obtain ⟨S, M, P, ω, hM, hω, hc⟩ := hc b _ he
    obtain ⟨n₁, h₁, hn₁⟩ := hL L Ω F t hb hg E.X b S M hM.model P hM ω hω
    obtain ⟨n₀, hn₀⟩ := (hT L Ω F t hb hg E.X b S M hM.model P hM).2.1
    refine ⟨(n₀ + 1) * n₁, by positivity, fun n h0 hn => ?_⟩
    obtain ⟨G, hG⟩ := hn₀ n ((Nat.le_succ _).trans (Nat.le_of_dvd h0 ((dvd_mul_right _ _).trans hn)))
    obtain ⟨k', hk'⟩ := hn₁ n h0 ((dvd_mul_left _ _).trans hn)
    have h' : w553964 (b.1 a) ≠ 0 := fun e => h <| by
      have h0 : b.1 a ≠ 0 := by simpa using ha0
      exact le_antisymm ((w240364 one_ne_zero h0).1 (by rw [w094607, e]))
        ((w240364 h0 one_ne_zero).1 (by rw [w094607, e]))
    exact hO L Ω F t hb hg ρ r E η ξ hE b S M P ω n G k' _ hM h0 hG hk' (by simpa [w590547, hχ, h', w353121] using hc)
  choose n₀ h₀ hn₀ using all
  obtain ⟨N₀, hN₀⟩ := hy.1
  obtain ⟨N, j, hN, hj⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  obtain ⟨s, hs'⟩ := w544947.finite N (fun b => b.1 a = 1) ⟨a, ha0, fun _ h => h⟩
  have hp : 0 < 3 * ∏ b ∈ s, n₀ b := mul_pos (by norm_num) (Finset.prod_pos fun b _ => h₀ b)
  refine ⟨y, (3 * ∏ b ∈ s, n₀ b) * (3 * ∏ b ∈ s, n₀ b), _, hp, hy, ?_, fun b => ?_⟩
  · rw [w590547, w544947.w327158.add _ _ hφ hs, w544947.w327158.smul _ _ hi, add_le_add_iff_left, div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    nlinarith
  rcases hs' b with h | ⟨b', hb', h⟩
  · exact good b h _ (Nat.le_of_dvd hp (dvd_mul_right _ _))
  obtain ⟨γ, hm⟩ := w544947.conj N b b' h
  obtain ⟨d, d', h1⟩ := hn₀ b' _ hp ((Finset.dvd_prod_of_mem _ hb').mul_left 3)
  have hm' : b.w492574 (j γ).τ b' := fun a => by rw [hj.base, hm a]
  have e : y b = y b' := hN₀ b b' fun a ha' => h a (hN ha')
  exact ⟨_, _, e ▸ hF L Ω F t hb hg ρ r E η ξ hE _ (hj.fixed γ) b b' _ _ d d' _ hm' h1⟩

theorem w983087 : w248943 := by
  intro o hF hM hS hP hB L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE y n N w595136 hy hex
  have w544947 := o.k.w453110 hb
  obtain ⟨⟨N₀, hN₀⟩, hy0⟩ := hy
  obtain ⟨T, j, hN, ha⟩ := o.w929870 L Ω F t hb hg ρ r E η ξ hE N₀
  have l1 : ∀ (f : w702225 Ω F ρ → w702225 Ω F ρ) (d : Finset (w702225 Ω F ρ ⊕ w702225 Ω F ρ)),
      (d.image (Sum.map f f)).toLeft = d.toLeft.image f ∧ (d.image (Sum.map f f)).toRight = d.toRight.image f :=
    fun f d => ⟨by ext; simp, by ext; simp⟩
  have w130284 : ∀ i : w702225 Ω F ρ, ∃ N' : v752461 L t, ∀ γ γ', (∀ a ∈ N'.1, γ a = γ' a) → i.v481252 (j γ) = i.v481252 (j γ') := by
    intro i
    choose lv hlv using ha.cont
    obtain ⟨N', -, h1, h2, -⟩ := w247468 w544947 (Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}) lv T
      (insert i.c (Finset.univ.image i.e))
    refine ⟨N', fun γ γ' h => ?_⟩
    have e1 : ∀ f ∈ Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}, (j γ).σ f = (j γ').σ f :=
      fun f hf => hlv f γ γ' fun a ha' => h a (h1 f hf ha')
    have e2 : ∀ a ∈ insert i.c (Finset.univ.image i.e), (j γ).τ a = (j γ').τ a :=
      fun a ha' => by rw [ha.base, ha.base, h a (h2 a ha')]
    simp only [w702225.v481252, w702225.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨funext fun m => e1 _ (by simp), e1 _ (by simp)⟩, e1 _ (by simp), funext fun m => e2 _ (by simp),
      e2 _ (by simp), e1 _ (by simp)⟩
  refine (o.glue L Ω t hb (w702225 Ω F ρ ⊕ w702225 Ω F ρ) T (fun c => Sum.map (w702225.w942729 c) (w702225.w942729 c))
    (fun γ => Sum.map (w702225.v481252 (j γ)) (w702225.v481252 (j γ))) (fun b d => w767388 L t E n N b.1 d.toLeft d.toRight (y b))
    (fun b d => Sum.elim (v441415 b.1 d.toLeft) (w720548 b.1 d.toRight)) (fun i => ?_) (fun γ b b' d hm h => ?_)
    (fun b => ?_) (fun b d h => ?_) (fun b d d' h hs hd => ?_) (fun b d c hc h => ?_)
    fun b₀ b₁ d d' h h' => ?_).elim fun d hd => ⟨_, _, hd⟩
  · rcases i with i | i <;> exact (w130284 i).imp fun _ h γ γ' e => by simp [h γ γ' e]
  · have e : y b = y b' := hN₀ b b' fun a ha' => by
      rw [hm a]
      exact congrArg b.1 (γ.commutes ⟨a, hN ha'⟩).symm
    have := hF L Ω F t hb hg ρ r E η ξ hE _ (ha.fixed γ) b b' n N _ _ _ (fun a => by rw [ha.base, hm a]) h
    rw [← (l1 _ d).1, ← (l1 _ d).2, ← e] at this
    convert this
  · obtain ⟨d, d', h⟩ := hex b
    exact ⟨d.disjSum d', by simpa using h⟩
  · refine w633383 (w544947.both _ _ hy0 (w544947.both _ _ (hP L Ω F t hb hg ρ r E η ξ hE b n N _ _ w595136 h.1)
      (o.w262378 L Ω F t hb hg ρ r E η ξ hE n _ h.1.adm))) fun b' ⟨h0, h1, _, h2, _, h3, _⟩ => ?_
    exact ⟨h1.1, 0, 0, ∅, h0 ▸ h2, by rwa [mul_zero]⟩
  · refine hM L Ω F t hb hg ρ r E η ξ hE b n N _ _ _ _ _ h (Finset.toLeft_subset_toLeft hs)
      (Finset.toRight_subset_toRight hs) (fun i hi => by simpa using hd (.inl i) (by simpa using hi)) fun i hi => ?_
    rcases hd (.inr i) (by simpa using hi) with h1 | h1
    · exact fun V _ => Submodule.subset_span (Finset.mem_image_of_mem w702225.g (by simpa using h1))
    · exact h1
  · have := hS L Ω F t hb hg ρ r E η ξ hE b n N _ _ _ c hc h
    rw [← (l1 _ d).1, ← (l1 _ d).2] at this
    convert this
  · obtain ⟨b₂, -, h2⟩ := w386809 o.k hb (hP L Ω F t hb hg ρ r E η ξ hE b₀ n N _ _ w595136 h.1)
    obtain ⟨A, hA⟩ := o.bounded L Ω F t hb hg ρ r E η ξ hE b₂ n _ _ h2 h'.1.adm
    obtain ⟨A', hA'⟩ := hB L Ω F t hb hg ρ r E η ξ hE b₀ b₁ n N _ _ _ _ h.1 h'.1
    refine ⟨A ∪ A', fun b c c' hc h1 h2 i hi => ?_⟩
    rcases i with i | i
    · have := hA b c c' hc h1 (fun a ha => h2 a (by simp [ha])) i (by simpa using hi)
      rw [← (l1 _ d).1] at this
      simp only [Sum.map_inl, Sum.elim_inl]
      convert this
    · have := hA' b c c' hc h1 (fun a ha => h2 a (by simp [ha])) i (by simpa using hi)
      rw [← (l1 _ d).2] at this
      simp only [Sum.map_inr, Sum.elim_inr]
      convert this

end w439130.w893729.v024315.w386538
