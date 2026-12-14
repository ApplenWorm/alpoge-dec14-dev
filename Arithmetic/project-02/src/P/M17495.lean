import P.M98742
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

namespace w198344

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem v798554 (k : w032377) (hb : v696127 L t) (N : v752461 L t) (b₀ : w267866 L t) (s : ℝ≥0) : ∃ c : Ω, c ≠ 0 ∧
    ∀ b, (w267866.w694117 N b b₀ → s ≤ b.1 c) ∧ (¬w267866.w694117 N b b₀ → b.1 c ≤ 1) := by
  obtain ⟨hc, π, -, h1, h2, -⟩ := (k.w453110 hb).w683356 N
  obtain ⟨Q, hQ⟩ := @exists_ne _ (@Infinite.instNontrivial _ (k.w482450.w807625 L N.1)) (π b₀)
  obtain ⟨f, f1, f2⟩ := k.w482450.w803016 L N.1 {Q} (π b₀) (fun _ => Q.v901826) (fun _ => 2) (by simpa using hQ.symm)
  have w087246 := Q.w768506 k.w482450.w477299
  have w268104 : Q.v121985 f = 1 := by
    rcases f1 Q (by simp) with h | h
    · rw [sub_eq_zero.1 h, w087246]
    · rw [← add_sub_cancel Q.v901826 f, Q.w762136 k.w482450 (Q.w211839 k.w482450.w477299) (by omega), w087246]
  have w085608 : f ≠ 0 := fun h => by simp [h, w877358.v511322] at w268104
  have reg : ∀ P, P ≠ π b₀ → P.v494659 0 f := fun P hP => by
    by_cases h : P = Q
    · exact .inr (by rw [h, w268104]; norm_num)
    · exact f2 P (by simpa using h) hP
  have neg : (π b₀).v121985 f < 0 := not_le.1 fun h => by
    obtain ⟨c, rfl⟩ := k.w482450.w596665 L N.1 f fun P => (em (P = π b₀)).elim (fun e => .inr (e ▸ h)) (reg P)
    rw [k.w482450.w041664 L N.1 Q c (by simpa using w085608)] at w268104
    omega
  have v0 : ∀ b : w267866 L t, b.1 (f : Ω) ≠ 0 := fun b => by simpa using w085608
  have w641148 : 1 < b₀.1 (f : Ω) := not_le.1 fun h => by
    have := (w240364 one_ne_zero (v0 b₀)).2 h
    rw [w094607, h2] at this
    exact absurd (mul_neg_of_neg_of_pos (by exact_mod_cast neg) ((k.w453110 hb).w405995 N b₀).1) this.not_gt
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt s w641148
  refine ⟨(f : Ω) ^ m, pow_ne_zero _ (by simpa using w085608), fun b => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [map_pow, h _ f.2]
    exact hm.le
  · rw [map_pow]
    refine pow_le_one₀ zero_le ((w240364 one_ne_zero (v0 b)).1 ?_)
    rw [w094607, h2]
    exact mul_nonneg (by exact_mod_cast ((π b).w428718 w085608).1 (reg _ (mt (h1 b b₀).1 h))) ((k.w453110 hb).w405995 N b).1.le

end w198344

theorem w046060 : w171228 := by
  intro k L Ω _ _ _ t hb I N w942729 mv p dom hc hm hex hg hmono hs w700477
  have w544947 := k.w453110 hb
  choose D hD using hex
  choose lv hlv using hc
  obtain ⟨b₀⟩ := k.w551985 hb
  obtain ⟨a, a0, ha⟩ := hg b₀ _ (hD b₀)
  obtain ⟨s, hs₁⟩ := w544947.finite N (fun b => b.1 a = 1) ⟨a, a0, fun _ h => h⟩
  obtain ⟨N₁, n1, w570428, w074350, w809400⟩ := w247468 w544947 (s.biUnion D) lv N {a}
  have step : ∀ b : w267866 L t, ∃ d, (b.1 a = 1 → d = D b₀) ∧ ∀ b', w267866.w694117 N₁ b' b → p b' d := fun b => by
    by_cases h : b.1 a = 1
    · exact ⟨_, fun _ => rfl, fun b' e => ha b' ((e a (w074350 a (by simp))).trans h)⟩
    obtain ⟨b₁, hb₁, e⟩ := (hs₁ b).resolve_left h
    obtain ⟨γ, hγ⟩ := w544947.conj N b b₁ e
    refine ⟨(D b₁).image (mv γ), fun h' => (h h').elim, fun b' e' => ?_⟩
    obtain ⟨δ, hδ⟩ := w544947.conj N₁ b' b e'
    have := hm (γ.trans (v388482 n1 δ)) b' b₁ _ (fun c => by rw [hγ c, hδ]; rfl) (hD b₁)
    rwa [Finset.image_congr (g := mv γ) fun i hi => hlv i _ _ fun c hc => ?_] at this
    have hc' : c ∈ N₁.1 := w570428 i (Finset.mem_biUnion.2 ⟨b₁, hb₁, hi⟩) hc
    have e2 := ((γ.restrictScalars L⟮t⟯).restrictNormal_commutes N₁.1 ⟨c, hc'⟩).symm
    have : γ c ∈ N₁.1 := by
      rw [show γ c = _ from e2]
      exact SetLike.coe_mem _
    exact δ.commutes ⟨γ c, this⟩
  choose D' hD1 w750152 using step
  obtain ⟨s₁, hs₂⟩ := w544947.finite N₁ (fun b => b.1 a = 1) ⟨a, a0, fun _ h => h⟩
  set T : Finset (Finset I) := insert (D b₀) (s₁.image D') with hT
  have w337249 : ∀ d ∈ T, ∃ b, p b d := fun d hd => by
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact ⟨_, hD b₀⟩
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hd
      exact ⟨b, w750152 b b fun _ _ => rfl⟩
  have hA : ∀ d d' : T, ∃ A : Finset Ω, ∀ b c c', c ≠ 0 → b.1 c' ≤ b.1 c → (∀ a ∈ A, b.1 (c' * a) ≤ b.1 c) →
      ∀ i ∈ d'.1, dom b (d.1.image (w942729 c)) (w942729 c' i) := fun d d' =>
    let ⟨b, h⟩ := w337249 d.1 d.2
    let ⟨b', h'⟩ := w337249 d'.1 d'.2
    w700477 b b' _ _ h h'
  choose A hA using hA
  set A₀ : Finset Ω := insert 1 (Finset.univ.biUnion fun q : T × T => A q.1 q.2) with hA₀
  obtain ⟨N₂, m1, w066881, -⟩ := w544947.level N₁ A₀
  obtain ⟨hc₂, π, hπ, hπ', -⟩ := w544947.w683356 N₂
  obtain ⟨s₂, hs₃⟩ := w544947.finite N₂ _ (w544947.both _ _ ⟨a, a0, fun _ h => h⟩ (w441816 w544947 A₀))
  choose rep hrep using hπ
  have pick : ∀ b : w267866 L t, ∃ d : T, ∀ b', w267866.w694117 N₂ b' b → p b' d.1 := fun b => by
    rcases hs₂ b with h | ⟨b₁, hb₁, e⟩
    · exact ⟨⟨_, Finset.mem_insert_self _ _⟩, fun b' e => ha b' ((e a (m1 (w074350 a (by simp)))).trans h)⟩
    · exact ⟨⟨_, Finset.mem_insert_of_mem (Finset.mem_image_of_mem D' hb₁)⟩,
        fun b' e' => w750152 b₁ b' fun c hc => (e' c (m1 hc)).trans (e c hc)⟩
  choose U hU using pick
  choose c c0 hc using fun b : w267866 L t => w198344.v798554 k hb N₂ b (A₀.sup b.1)
  have one : (1 : Ω) ∈ A₀ := Finset.mem_insert_self _ _
  have sub : ∀ d d', ∀ a ∈ A d d', a ∈ A₀ := fun d d' a ha =>
    Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨(d, d'), Finset.mem_univ _, ha⟩)
  have key : ∀ (b : w267866 L t) (d d' : T) e e', e ≠ 0 → (∀ a ∈ A₀, b.1 a ≤ b.1 e) → b.1 e' ≤ 1 →
      ∀ i ∈ d'.1.image (w942729 e'), dom b (d.1.image (w942729 e)) i := fun b d d' e e' e0 h1 h2 i hi => by
    obtain ⟨i, hi', rfl⟩ := Finset.mem_image.1 hi
    refine hA d d' b e e' e0 (h2.trans (by simpa using h1 1 one)) (fun a ha => ?_) i hi'
    rw [map_mul]
    exact (mul_le_of_le_one_left' h2).trans (h1 a (sub d d' a ha))
  refine ⟨(D b₀).image (w942729 1) ∪ (s₂.image π).biUnion fun P => (U (rep P)).1.image (w942729 (c (rep P))), fun b => ?_⟩
  have w278090 : ∀ P, P ≠ π b → b.1 (c (rep P)) ≤ 1 := fun P hP =>
    (hc _ b).2 fun e => hP ((hrep P).symm.trans ((hπ' _ _).2 e).symm)
  by_cases h : π b ∈ s₂.image π
  · have e : w267866.w694117 N₂ b (rep (π b)) := (hπ' _ _).1 (hrep _).symm
    have w641148 : ∀ a ∈ A₀, b.1 a ≤ b.1 (c (rep (π b))) := fun a ha =>
      ((e a (w066881 a ha)).le.trans (Finset.le_sup (f := (rep (π b)).1) ha)).trans ((hc _ b).1 e)
    refine hmono b _ _ (hs b _ _ (c0 (rep (π b))) (hU _ b e))
      (fun i hi => Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, h, hi⟩)) fun i hi => ?_
    rcases Finset.mem_union.1 hi with hi | hi
    · exact .inr (key b _ ⟨_, Finset.mem_insert_self _ _⟩ _ 1 (c0 _) w641148 (by simp) i hi)
    obtain ⟨P, -, hi⟩ := Finset.mem_biUnion.1 hi
    by_cases hP : P = π b
    · exact .inl (hP ▸ hi)
    · exact .inr (key b _ _ _ _ (c0 _) w641148 (w278090 P hP) i hi)
  · obtain ⟨g1, g2⟩ := (hs₃ b).resolve_right fun ⟨b', hb', e⟩ => h (Finset.mem_image.2 ⟨b', hb', ((hπ' _ _).2 e).symm⟩)
    refine hmono b _ _ (hs b _ 1 one_ne_zero (ha b g1)) Finset.subset_union_left fun i hi => ?_
    refine (Finset.mem_union.1 hi).imp id fun hi => ?_
    obtain ⟨P, hP, hi⟩ := Finset.mem_biUnion.1 hi
    exact key b ⟨_, Finset.mem_insert_self _ _⟩ _ 1 _ one_ne_zero (fun a ha => by simpa using (g2 a ha).1)
      (w278090 P fun e => h (e ▸ hP)) i hi

end w439130.w893729.v024315
