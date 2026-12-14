import P.M28213

noncomputable section

open Set Filter Topology Polynomial

namespace w439130.w705092.w494574.w561867
open w823593

variable {k D : ℕ}

private lemma w301692 (u : w209440 k D) (T Y : ℂ) : (u.F T).eval Y =
    Y ^ k - T ^ (k + 1) + ∑ p : v167553 k, u.1 p * T ^ (p.1.1 : ℕ) * Y ^ (p.1.2 : ℕ) := by
  simp [w209440.F, eval_finsetSum]

private lemma w627818 : Continuous fun w : w209440 k D × ℂ × ℂ => (w.1.F w.2.1).eval w.2.2 := by
  simp only [w301692]
  fun_prop

private lemma w846597 (hp : w734492) (hk : 0 < k) (u₀ : w209440 k D) (x δ : ℝ)
    (h : ∀ T : ℂ, |T.re - x| ≤ δ → (u₀.F T).Separable) :
    ∀ᶠ u in 𝓝 u₀, ∀ T : ℂ, |T.re - x| ≤ δ → (u.F T).Separable := by
  obtain ⟨-, hopen, hu⟩ := hp k D hk
  obtain ⟨-, -, ⟨ρ, hρ⟩, -⟩ := hu u₀
  have hK : IsCompact ({T : ℂ | |T.re - x| ≤ δ} ∩ Metric.closedBall 0 ρ) :=
    Metric.isCompact_of_isClosed_isBounded
      ((isClosed_le (by fun_prop) continuous_const).inter Metric.isClosed_closedBall)
      (Metric.isBounded_closedBall.subset inter_subset_right)
  have w752278 := hK.eventually_forall_of_forall_eventually (x₀ := u₀)
    (P := fun (u : w209440 k D) (T : ℂ) => (u.F T).Separable) fun T hT => hopen.mem_nhds (h T hT.1)
  filter_upwards [hρ, w752278] with u h1 h2 T hT
  by_cases hT' : ρ < ‖T‖
  · exact h1 T hT'
  · exact h2 T ⟨hT, by simpa using not_lt.1 hT'⟩

private lemma w593351 (hc : w348369) (hk : 0 < k) (S : Frame k D) (u : w209440 k D) (a b h : ℝ)
    (hadm : w668408 u a b h) (hreg : ∀ x ∈ Icc a b, ∀ t, w799124 u x t) : S.M u a b h = 1 := by
  obtain ⟨h₀, w800715, hle⟩ := ((S.low u).and (eventually_le_atBot h)).exists
  have w628973 : w668408 u a b h₀ := ⟨hadm.1, hadm.2.1, fun x hx => hreg x hx h₀⟩
  rw [(hc k D S u a b h₀ hk w628973).2.1 h hle fun x hx t _ => hreg x hx t]
  exact w800715 a b w628973

private lemma w383444 {u₀ : w209440 k D} {L : ℕ} {a : ℕ → ℝ} {β : ℕ → ℂ}
    (w469651 : v916798 u₀ L a β) {t : ℕ} (ht : t < L) (hsep : (u₀.F (β t)).Separable) :
    ∃ δ > 0, ∀ T : ℂ, |T.re - (β t).re| ≤ δ → (u₀.F T).Separable := by
  obtain ⟨hmono, w660186, w217862⟩ := w469651
  obtain ⟨h1, h2⟩ := w660186 t ht
  refine ⟨min ((β t).re - a t) (a (t + 1) - (β t).re) / 2,
    half_pos (lt_min (by linarith) (by linarith)), fun T hT => ?_⟩
  by_contra hns
  obtain ⟨t', ht', rfl⟩ := w217862 T (Or.inl hns)
  have hT := abs_le.1 hT
  have hm1 := min_le_left ((β t).re - a t) (a (t + 1) - (β t).re)
  have w304552 := min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)
  obtain ⟨w860464, h2'⟩ := w660186 t' ht'
  rcases lt_trichotomy t' t with hlt | rfl | hgt
  · have : a (t' + 1) ≤ a t := hmono.monotone (by omega)
    linarith
  · exact hns hsep
  · have : a (t + 1) ≤ a t' := hmono.monotone (by omega)
    linarith

private lemma w869369 (w573381 : w437155) (hc : w348369) (hk : 0 < k) (S : Frame k D)
    (u₀ : w209440 k D) (z₀ : ℂ × ℂ) (hz₀ : z₀ ∈ u₀.w482450 univ) (δ : ℝ) (hδ : 0 < δ)
    (hreg : ∀ᶠ u in 𝓝 u₀, ∀ T : ℂ, |T.re - z₀.1.re| ≤ δ → (u.F T).Separable) :
    ∃ v₀, ∀ᶠ w in 𝓝 (u₀, z₀), w.2 ∈ w.1.w482450 univ → ∀ v, w176398 S w.1 w.2 v → v = v₀ := by
  obtain ⟨⟨v₀, hv₀, -⟩, w451795⟩ := w573381 k D S u₀ hk z₀ hz₀
  obtain ⟨b, hb, w577920⟩ :=
    ((w451795 v₀ hv₀).and (Ioo_mem_nhdsGT (by linarith : z₀.1.re < z₀.1.re + δ))).exists
  refine ⟨v₀, ?_⟩
  have hI : Ioo (z₀.1.re - δ) b ∈ 𝓝 z₀.1.re := isOpen_Ioo.mem_nhds ⟨by linarith, w577920.1⟩
  have w795422 : ∀ᶠ w : w209440 k D × ℂ × ℂ in 𝓝 (u₀, z₀), w.2.1.re ∈ Ioo (z₀.1.re - δ) b :=
    ((Complex.continuous_re.comp (continuous_fst.comp continuous_snd)).tendsto (u₀, z₀)).eventually hI
  filter_upwards [hb, w795422, (continuous_fst.tendsto (u₀, z₀)).eventually hreg] with w hw w620797 w490113 hwc v hvx
  obtain ⟨b', ⟨hadm, hM⟩, hb'⟩ := ((hw hwc v hvx).and (Ioo_mem_nhdsGT w620797.2)).exists
  have w313712 : S.M w.1 b' b w.2.1.im = 1 := w593351 hc hk S w.1 b' b _ hadm fun x hx t => w490113 ⟨x, t⟩ (by
    show |x - z₀.1.re| ≤ δ
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hb'.1, w620797.1, w577920.2])
  rw [w313712] at hM
  simpa using hM

theorem w026143 : w156950 := by
  intro w265778 w513649 k d n Q u₀ L a β w469651
  have hk := Q.pos
  have w062250 : ∀ i i', ∀ᶠ x in 𝓝 u₀, (u₀.1.F (u₀.2 i).1).Separable → u₀.2 i = u₀.2 i' →
      x.2 i ∈ x.1.w482450 univ → x.2 i' ∈ x.1.w482450 univ → ∀ v v', w176398 Q.S x.1 (x.2 i) v →
        w176398 Q.S x.1 (x.2 i') v' → v = v' := by
    intro i i'
    by_cases hs : (u₀.1.F (u₀.2 i).1).Separable
    swap
    · exact Eventually.of_forall fun _ h => absurd h hs
    by_cases he : u₀.2 i = u₀.2 i'
    swap
    · exact Eventually.of_forall fun _ _ h => absurd h he
    have hci : Continuous fun x : w490443 k (d + 2) n => (x.1, x.2 i) := by fun_prop
    have w725074 : Continuous fun x : w490443 k (d + 2) n => (x.1, x.2 i') := by fun_prop
    by_cases hr : (u₀.1.F (u₀.2 i).1).IsRoot (u₀.2 i).2
    · obtain ⟨t, ht, hβ⟩ := w469651.2 i
      obtain ⟨δ, hδ, w237077⟩ := w383444 w469651.1 ht (hβ ▸ hs)
      rw [← hβ] at w237077
      obtain ⟨v₀, hv₀⟩ := w869369 w513649 w265778.w677087 hk Q.S u₀.1 (u₀.2 i)
        ⟨mem_univ _, hs, hr⟩ δ hδ (w846597 w265778.w972456 hk u₀.1 _ δ w237077)
      have w537308 : Tendsto (fun x : w490443 k (d + 2) n => (x.1, x.2 i')) (𝓝 u₀) (𝓝 (u₀.1, u₀.2 i)) := by
        rw [he]
        exact w725074.tendsto u₀
      filter_upwards [(hci.tendsto u₀).eventually hv₀, w537308.eventually hv₀] with x hx hx' _ _ hc hc' v v' w573381 hv'
      rw [hx hc v w573381, hx' hc' v' hv']
    · have hcont : Continuous fun x : w490443 k (d + 2) n => (x.1.F (x.2 i).1).eval (x.2 i).2 :=
        w627818.comp hci
      filter_upwards [(isOpen_ne_fun hcont continuous_const).mem_nhds hr] with x hx _ _ hc
      exact absurd hc.2.2 hx
  obtain ⟨O, hO, w483739⟩ := (eventually_all.2 fun i => eventually_all.2 fun i' => w062250 i i').exists_mem
  refine ⟨O, hO, fun u hu i i' hs he => ?_⟩
  obtain ⟨v, w573381, hε⟩ := (Q.point u i).2
  obtain ⟨v', hv', hε'⟩ := (Q.point u i').2
  rw [hε, hε', w483739 u.1 hu i i' hs he (u.2.2.1 i) (u.2.2.1 i') v v' w573381 hv']

end w439130.w705092.w494574.w561867
