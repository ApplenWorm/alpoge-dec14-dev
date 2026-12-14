import P.M96740
import P.M53359
import P.M23776
import P.M32978
import P.M51793

noncomputable section

open Set Filter Topology Metric Polynomial Equiv

namespace w439130.w705092.w823593
open _root_.w439130.w705092.Order v256363 Complex

theorem w780915 : w767123 := by
  intro w246779 w130481 w972456 w677087 w629565 w005401 w387973 k d Q u L a β t b hu w469651 ht
    hframe w450980
  have hk : 0 < k := Q.pos
  have w933219 : (β t).re ∈ Ioo (a t) (a (t + 1)) := w469651.2.1 t ht
  have w509122 : ∀ T : ℂ, T.re ∈ Icc (a t) (a (t + 1)) → T ≠ β t →
      ((u 0).F T).Separable ∧ (v730958 (u 0).2).eval T ≠ 0 := by
    intro T hT w703352
    by_contra w373821
    have w574403 : ¬((u 0).F T).Separable ∨ (v730958 (u 0).2).IsRoot T := by
      by_cases hs : ((u 0).F T).Separable
      · exact Or.inr (by simpa [IsRoot] using fun h => w373821 ⟨hs, h⟩)
      · exact Or.inl hs
    obtain ⟨t', ht', rfl⟩ := w469651.2.2 T w574403
    have h1 := w469651.2.1 t' ht'
    rcases lt_trichotomy t' t with hlt | heq | hgt
    · have : a (t' + 1) ≤ a t := w469651.1.monotone (by omega)
      linarith [h1.2, hT.1]
    · exact w703352 (heq ▸ rfl)
    · have : a (t + 1) ≤ a t' := w469651.1.monotone (by omega)
      linarith [h1.1, hT.2]
  set ρ₀ := min ((β t).re - a t) (a (t + 1) - (β t).re) with w389695
  have w150613 : 0 < ρ₀ := lt_min (by linarith [w933219.1]) (by linarith [w933219.2])
  have hiso : ∀ T ∈ closedBall (β t) ρ₀, T ≠ β t → ((u 0).F T).Separable ∧ (v730958 (u 0).2).eval T ≠ 0 := by
    intro T hT w703352
    refine w509122 T ?_ w703352
    have w795422 : |T.re - (β t).re| ≤ ρ₀ := by
      have := Complex.abs_re_le_norm (T - β t)
      rw [mem_closedBall, dist_eq_norm] at hT
      simpa using this.trans hT
    rw [abs_le] at w795422
    constructor <;> linarith [min_le_left ((β t).re - a t) (a (t + 1) - (β t).re),
      min_le_right ((β t).re - a t) (a (t + 1) - (β t).re)]
  set O : Set ℂ := {T | T.re ∈ Ioo (a t) (a (t + 1))} with w838685
  have hO : IsOpen O := isOpen_Ioo.preimage Complex.continuous_re
  obtain ⟨ρ, hρ, C, hC, -, hbound⟩ :=
    w679609.w076798 w972456 w387973 u (β t) b hk hu hframe ρ₀ w150613 hiso O hO w933219
  set h' : ℝ := (β t).im + 1 with w386867
  have hh' : (β t).im < h' := by linarith
  have hroots := w303579.w812823 w130481 Q u L a β t hu w469651 h' hh'
  have hA : a t ≤ a (t + 1) := w469651.1.monotone (Nat.le_succ t)
  have hadm : w668408 (u 0) (a t) (a (t + 1)) h' := by
    refine ⟨hA, fun y => ⟨(w509122 _ ⟨le_rfl, hA⟩ ?_).1, (w509122 _ ⟨hA, le_rfl⟩ ?_).1⟩, fun x hx =>
      (w509122 _ hx ?_).1⟩
    · intro h; have := congrArg Complex.re h; simp at this; linarith [w933219.1]
    · intro h; have := congrArg Complex.re h; simp at this; linarith [w933219.2]
    · intro h; have := congrArg Complex.im h; simp at this; linarith
  have w168253 := hu.eventually (w677087 k (d + 2) Q.S (u 0) (a t) (a (t + 1)) h' hk hadm).2.2
  obtain ⟨χ, -, -, hfr⟩ := hframe
  have w548378 := hfr.self_of_nhds
  have hb₀ : ∀ z ∈ (u 0).w482450 univ, ContinuousAt (fun z => b (0, z)) z := fun z hz =>
    (w548378.1 z hz).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)
  refine ⟨1 / C, by positivity, ?_⟩
  refine w756849.w075322 w972456 w629565 Q.S (u 0) (a t) (a (t + 1)) (β t) (fun z => b (0, z)) hk
    w933219 (fun T hT w703352 => (w509122 T hT w703352).1) hb₀ h' hh' (1 / C) ρ hρ ?_
  intro x y hx hxB hxy j j' hnot
  have w820244 : ∀ y', w799124 (u 0) x y' := fun y' => (w509122 ⟨x, y'⟩ (Ioo_subset_Icc_self hx)
    (fun h => hxB (by rw [← h]))).1
  obtain ⟨-, hcont, w752278⟩ := Q.S.line (u 0) x y w820244
  have w689599 : Tendsto (fun s => (u s, x)) (𝓝 0) (𝓝 (u 0, x)) := hu.prodMk_nhds tendsto_const_nhds
  have w488086 : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ y', w799124 (u s) x y' := w689599.eventually w752278
  have hY : ∀ i, Tendsto (fun s => Q.S.Y i (u s, x, y)) (𝓝 0) (𝓝 (Q.S.Y i (u 0, x, y))) := fun i =>
    (hcont i).tendsto.comp (hu.prodMk_nhds tendsto_const_nhds)
  have w489349 : ∀ i, ((⟨x, y⟩ : ℂ), Q.S.Y i (u 0, x, y)) ∈ (u 0).w482450 univ := by
    intro i
    have hi := (Q.S.line (u 0) x y w820244).1.mapsTo (mem_univ i)
    rw [mem_rootSet] at hi
    exact ⟨mem_univ _, w820244 y, by simpa [IsRoot, aeval_def] using hi.2⟩
  have hlim : Tendsto (fun s => C * ‖b (s, (⟨x, y⟩, Q.S.Y j' (u s, x, y))) - b (s, (⟨x, y⟩, Q.S.Y j (u s, x, y)))‖)
      (𝓝 0) (𝓝 (C * ‖b (0, (⟨x, y⟩, Q.S.Y j' (u 0, x, y))) - b (0, (⟨x, y⟩, Q.S.Y j (u 0, x, y)))‖)) := by
    have hb : ∀ i, Tendsto (fun s => b (s, (⟨x, y⟩, Q.S.Y i (u s, x, y)))) (𝓝 0)
        (𝓝 (b (0, (⟨x, y⟩, Q.S.Y i (u 0, x, y))))) := fun i =>
      (w548378.1 _ (w489349 i)).continuousAt.tendsto.comp
        (tendsto_id.prodMk_nhds (tendsto_const_nhds.prodMk_nhds (hY i)))
    exact ((hb j').sub (hb j)).norm.const_mul C
  have w778929 : ∃ᶠ s in 𝓝 (0 : ℂ), C * ‖b (s, (⟨x, y⟩, Q.S.Y j' (u s, x, y))) -
      b (s, (⟨x, y⟩, Q.S.Y j (u s, x, y)))‖ ∈ Ici 1 := by
    refine (w450980.and_eventually (hbound.and (hroots.and (w168253.and w488086)))).mono ?_
    rintro s ⟨⟨w, col, hw, hcol, w168412⟩, w700477, hat, ⟨w514966, hM⟩, hreg⟩
    rw [← hw] at w700477 w514966 hM hreg ⊢
    obtain ⟨e, he₁, he₂⟩ := w648576.w452316 w246779 w005401 Q w L a col t h' w469651.1 hcol w168412
      (hat w col hw hcol) w514966 j
    have hmem : ∀ i, ((⟨x, y⟩ : ℂ), Q.S.Y i (w.1, x, y)) ∈ w.1.w482450 (ball (β t) ρ) := by
      intro i
      have hi := (Q.S.line w.1 x y hreg).1.mapsTo (mem_univ i)
      rw [mem_rootSet] at hi
      exact ⟨hxy, hreg y, by simpa [IsRoot, aeval_def] using hi.2⟩
    have w977828 := he₂ x hx hreg y j
    have w235585 := he₂ x hx hreg y j'
    rw [hM] at w977828 w235585
    simp only [Equiv.Perm.SameCycle.refl, ite_true] at w977828
    simp only [hnot, ite_false] at w235585
    have := w700477 e w.2 he₁ _ (hmem j) _ (hmem j') rfl
    rw [w977828, w235585] at this
    simpa using this
  have h1 := isClosed_Ici.mem_of_frequently_of_tendsto w778929 hlim
  rw [mem_Ici] at h1
  rw [div_le_iff₀ hC]
  linarith [h1]

end w439130.w705092.w823593
