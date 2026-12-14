import P.M82316

noncomputable section

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w462726 : w727392 := by
  intro hC w686387 hCe w008207 hNO w932139 w948087 w713856
  intro L Ω F _ _ _ _ _ _ b S V hb hV f hN
  have hf := hN.full
  have hCK : V.w549041 b f := w686387 L Ω F b S V hb hV f hf
  obtain ⟨l, hN'⟩ := w948087 L Ω F b S V hb hV f hN
  obtain ⟨hf', w015760, -⟩ := w008207 L Ω F b S V hb hV f l hf
  obtain ⟨u, hu⟩ : ∃ u : Ω, u = algebraMap L Ω l := ⟨_, rfl⟩
  have hcst : w220534 Ω l = algebraMap Ω F u := by rw [hu]
  set g : F := (f - w220534 Ω l)⁻¹ with hg
  have w323261 : V.w549041 b g := w686387 L Ω F b S V hb hV g hf'
  have hbu : b u ≤ 1 := by
    rw [hu]
    exact hb.v159485 l
  have w029106 : f ≠ 0 := fun h => hCK.w063401 0 (by simp [h])
  have w370639 : f - algebraMap Ω F u ≠ 0 := fun h => hCK.w063401 u (sub_eq_zero.1 h)
  have w640756 : g * (f - algebraMap Ω F u) = 1 := by rw [hg, hcst, inv_mul_cancel₀ w370639]
  have w762248 : ∀ β, β ∉ S.v259673 → S.w224517 β = β := by
    intro β hβ
    by_contra h
    apply hβ
    unfold w753444.v259673
    rw [Set.Finite.mem_toFinset]
    exact h
  have w066773 : ∀ {h : F}, V.w984841 b h → ∀ β, V.w799124 h β → V.w993481 Ω h β (S.w224517 β) := by
    intro h w807147 β hr
    by_cases hβ : β ∈ S.v259673
    · exact w807147.glue β hβ
    · rw [w762248 β hβ]
      exact w890668 V hr
  have hr1 : ∀ x : w877358 Ω F, x.v494659 0 f → b (x.val f) ≤ 1 → x.v494659 0 g → 1 ≤ b (x.val g) := by
    intro x hx1 hx2 hx3
    have hfr : x.v494659 0 (f - algebraMap Ω F u) :=
      x.w305260 hC.w633397 hC.w252861 hx1 (x.w133803 hC.w041664 u)
    have hv1 : x.val (f - algebraMap Ω F u) = x.val f - u := by
      apply x.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526
      have e : f - algebraMap Ω F u - algebraMap Ω F (x.val f - u) = f - algebraMap Ω F (x.val f) := by
        rw [map_sub]
        ring
      rw [e]
      exact x.w086193 hC.w701526 hx1
    have w291978 : x.val g * (x.val f - u) = 1 := by
      rw [← hv1, ← x.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 hx3 hfr, w640756,
        ← map_one (algebraMap Ω F), x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]
    have w677075 : b (x.val g) * b (x.val f - u) = 1 := by rw [← map_mul, w291978, map_one]
    have w085552 : b (x.val f - u) ≤ 1 := b.map_sub_le hx2 hbu
    by_contra h
    rw [not_le] at h
    have h5 : b (x.val g) * b (x.val f - u) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left w085552 (by positivity)) (by rwa [mul_one])
    rw [w677075] at h5
    exact lt_irrefl _ h5
  have w367731 : ∀ x : w877358 Ω F, ¬(x.v494659 0 f ∧ b (x.val f) ≤ 1) → x.v494659 0 g ∧ b (x.val g) < 1 := by
    intro x hx
    by_cases hx1 : x.v494659 0 f
    · have hx2 : 1 < b (x.val f) := not_le.1 (fun h => hx ⟨hx1, h⟩)
      have hvu : b (x.val f - u) = b (x.val f) := b.map_sub_eq_of_lt_left (lt_of_le_of_lt hbu hx2)
      have hv1 : x.val (f - algebraMap Ω F u) = x.val f - u := by
        apply x.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526
        have e : f - algebraMap Ω F u - algebraMap Ω F (x.val f - u) = f - algebraMap Ω F (x.val f) := by
          rw [map_sub]
          ring
        rw [e]
        exact x.w086193 hC.w701526 hx1
      have w433075 : x.val f - u ≠ 0 := by
        intro h
        rw [h, map_zero] at hvu
        rw [← hvu] at hx2
        exact absurd hx2 (not_lt.2 zero_le_one)
      have hfr : x.v494659 0 (f - algebraMap Ω F u) :=
        x.w305260 hC.w633397 hC.w252861 hx1 (x.w133803 hC.w041664 u)
      have w472461 : x.v121985 (f - algebraMap Ω F u) = 0 := by
        rcases hfr with h | h
        · exact absurd h w370639
        · by_contra w713276
          have h1 : x.v494659 1 (f - algebraMap Ω F u - algebraMap Ω F 0) := by
            rw [map_zero, sub_zero]
            right
            omega
          exact w433075 (hv1 ▸ x.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 h1)
      have hgr : x.v494659 0 g := by
        right
        rw [hg, hcst, x.w926864 hC.w633397 w370639, w472461]
        omega
      refine ⟨hgr, ?_⟩
      have w291978 : x.val g * (x.val f - u) = 1 := by
        rw [← hv1, ← x.v939105 hC.w633397 hC.w252861 hC.w041664 hC.w701526 hgr hfr, w640756,
          ← map_one (algebraMap Ω F), x.w154774 hC.w633397 hC.w252861 hC.w041664 hC.w701526]
      have w677075 : b (x.val g) * b (x.val f) = 1 := by rw [← hvu, ← map_mul, w291978, map_one]
      by_contra h
      rw [not_lt] at h
      have h5 : b (x.val f) ≤ b (x.val g) * b (x.val f) := le_mul_of_one_le_left (by positivity) h
      rw [w677075] at h5
      exact absurd hx2 (not_lt.2 h5)
    · have w132172 := not_or.1 hx1
      have hneg : x.v121985 f < 0 := by
        have h := w132172.2
        omega
      have w472461 : x.v121985 (f - algebraMap Ω F u) = x.v121985 f := by
        have h1 : x.v494659 (x.v121985 f) (f - algebraMap Ω F u) :=
          x.w305260 hC.w633397 hC.w252861 (Or.inr le_rfl) (x.w826404 hneg.le (x.w133803 hC.w041664 u))
        rcases h1 with h | h
        · exact absurd h w370639
        · refine le_antisymm ?_ h
          by_contra hlt
          rw [not_le] at hlt
          have h2 : x.v494659 (x.v121985 f + 1) ((f - algebraMap Ω F u) + algebraMap Ω F u) :=
            hC.w252861 Ω F x _ _ _ (Or.inr (by omega)) (x.w826404 (by omega) (x.w133803 hC.w041664 u))
          rw [sub_add_cancel] at h2
          rcases h2 with h2 | h2
          · exact w029106 h2
          · omega
      have hgp : 1 ≤ x.v121985 g := by
        rw [hg, hcst, x.w926864 hC.w633397 w370639, w472461]
        omega
      refine ⟨Or.inr (by omega), ?_⟩
      have w573381 : x.val g = 0 := x.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526
        (by rw [map_zero, sub_zero]; exact Or.inr hgp)
      rw [w573381, map_zero]
      exact zero_lt_one
  haveI : Nonempty S.w931005 := by
    obtain ⟨i⟩ := S.pos
    haveI := hC.w807625 L (S.K i)
    obtain ⟨P⟩ := (inferInstance : Nonempty (w877358 L (S.K i)))
    exact ⟨⟨i, P⟩⟩
  obtain ⟨sp, w828002⟩ : ∃ sp : w877358 Ω F → S.w931005, ∀ x, sp x = if x.v494659 0 f ∧ b (x.val f) ≤ 1 then
      Classical.epsilon (fun β => V.w056596 b f β x) else Classical.epsilon (fun β => V.w056596 b g β x) :=
    ⟨_, fun _ => rfl⟩
  have w196682 := hCe L Ω F b S V hb hV f hf
  have w382819 := hCe L Ω F b S V hb hV g hf'
  have w265388 : ∀ x, x.v494659 0 f → b (x.val f) ≤ 1 → V.w056596 b f (sp x) x := by
    intro x h1 h2
    rw [w828002, if_pos ⟨h1, h2⟩]
    exact Classical.epsilon_spec (w196682.1 x h1 h2)
  have w194475 : ∀ x, ¬(x.v494659 0 f ∧ b (x.val f) ≤ 1) → V.w056596 b g (sp x) x := by
    intro x h
    rw [w828002, if_neg h]
    obtain ⟨h1, h2⟩ := w367731 x h
    exact Classical.epsilon_spec (w382819.1 x h1 h2.le)
  have w215382 : ∀ γ x, ¬(x.v494659 0 f ∧ b (x.val f) ≤ 1) → V.w056596 b g γ x → V.ev γ g = 0 := by
    intro γ x hx hc
    have h1 := hc.2.2 g w323261.self
    have h2 : b (x.val g - algebraMap L Ω 0) < 1 := by
      rw [map_zero, sub_zero]
      exact (w367731 x hx).2
    exact hb.w517104 h1 h2
  obtain ⟨-, -, w676016⟩ := hNO L Ω F b S V hb hV f hN
  obtain ⟨-, -, w176450⟩ := hNO L Ω F b S V hb hV g hN'
  have hA1 : ∀ β, V.w799124 f β → ∀ x, (sp x = β ∨ sp x = S.w224517 β) ↔ V.w056596 b f β x := by
    intro β hr x
    constructor
    · intro hs
      by_cases hx : x.v494659 0 f ∧ b (x.val f) ≤ 1
      · have hc := w265388 x hx.1 hx.2
        rcases hs with h | h
        · rw [h] at hc
          exact hc
        · rw [h] at hc
          exact (hCK.w844588 _ _ x hc).2 (w399714 (w066773 hN β hr))
      · exfalso
        have hc := w194475 x hx
        have w840286 : V.w799124 f (sp x) := by
          rcases hs with h | h
          · rw [h]
            exact hr
          · rw [h]
            exact (w066773 hN β hr).2.1
        exact ((w015760 (sp x)).2.2 ⟨hc.1, w215382 _ x hx hc⟩) w840286
    · intro hc
      have hx1 : x.v494659 0 f := hc.2.1
      have hx2 : b (x.val f) ≤ 1 := hb.w105734 (hc.2.2 f hCK.self)
      exact (w676016 β (sp x) hr).1 ((hCK.w844588 β (sp x) x hc).1 (w265388 x hx1 hx2))
  have hA2 : ∀ β, ¬V.w799124 f β → ∀ x, (sp x = β ∨ sp x = S.w224517 β) ↔ V.w056596 b g β x := by
    intro β hr x
    have hr' : V.w799124 g β := ((w015760 β).2.1 hr).1
    have w000881 : V.ev β g = 0 := ((w015760 β).2.1 hr).2
    constructor
    · intro hs
      by_cases hx : x.v494659 0 f ∧ b (x.val f) ≤ 1
      · exfalso
        have hc := w265388 x hx.1 hx.2
        rcases hs with h | h
        · rw [h] at hc
          exact hr hc.1
        · rw [h] at hc
          have h2 := (w066773 hN _ hc.1).2.1
          rw [S.w460929] at h2
          exact hr h2
      · have hc := w194475 x hx
        rcases hs with h | h
        · rw [h] at hc
          exact hc
        · rw [h] at hc
          exact (w323261.w844588 _ _ x hc).2 (w399714 (w066773 hN' β hr'))
    · intro hc
      have hx : ¬(x.v494659 0 f ∧ b (x.val f) ≤ 1) := by
        rintro ⟨h1, h2⟩
        have h3 := hr1 x h1 h2 hc.2.1
        have h4 := hc.2.2 g w323261.self
        rw [w000881, map_zero, sub_zero] at h4
        exact absurd h3 (not_le.2 h4)
      exact (w176450 β (sp x) hr').1 ((w323261.w844588 β (sp x) x hc).1 (w194475 x hx))
  have w400209 : ∀ β, V.w799124 f β → (fun x => sp x = β ∨ sp x = S.w224517 β) = V.w056596 b f β :=
    fun β hr => funext fun x => propext (hA1 β hr x)
  have w238992 : ∀ β, ¬V.w799124 f β → (fun x => sp x = β ∨ sp x = S.w224517 β) = V.w056596 b g β :=
    fun β hr => funext fun x => propext (hA2 β hr x)
  refine ⟨sp, fun β => ?_, fun β hβ x => hA1 β (hN.glue β hβ).1 x, fun w hw => ?_⟩
  · by_cases hr : V.w799124 f β
    · rw [w400209 β hr]
      exact w932139 L Ω F b S V hb hV f β hN hr
    · rw [w238992 β hr]
      exact w932139 L Ω F b S V hb hV g β hN' ((w015760 β).2.1 hr).1
  · by_cases hwf : w f ≤ 1
    · obtain ⟨β, hr, -, hloc⟩ := w713856 L Ω F b S V hb hV f w hN hw hwf
      exact ⟨β, by rw [w400209 β hr]; exact hloc⟩
    · have hwu : w (algebraMap Ω F u) ≤ 1 := by
        rw [hw]
        exact hbu
      have w895392 : 1 < w f := not_le.1 hwf
      have w316762 : w g < 1 := by
        rw [hg, hcst, map_inv₀, w.map_sub_eq_of_lt_left (lt_of_le_of_lt hwu w895392)]
        exact inv_lt_one_of_one_lt₀ w895392
      obtain ⟨β, hr, w000881, hloc⟩ := w713856 L Ω F b S V hb hV g w hN' hw w316762.le
      have hnr : ¬V.w799124 f β := (w015760 β).2.2 ⟨hr, w000881 w316762⟩
      exact ⟨β, by rw [w238992 β hnr]; exact hloc⟩

end w439130.w902588.w984841
