module
public import P.M76756

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580
open w357961 w357961.w080701 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense]
variable {I₀ : Finset v642603} {G : Subgroup w328301} [Fintype G] {s : OnePoint (ZMod p)} {t : ℝ≥0} {w : w250134 p W.M}

theorem w792357 (hG : ∀ g ∈ G, w205776 g (w886509 I₀) = w886509 I₀) {η : ℝ} {u u' : W.M.F} (hu : w445844 I₀ η u)
    (hu' : w445844 I₀ η u') (θ : ℝ≥0) :
    (w933820 I₀ G s t w θ u + w933820 I₀ G s t w θ u') / 2 ≤
      w933820 I₀ G s t w θ (mid u u') + 2 * η * (t * w225675 w) := by
  have hfix : ∀ x : W.M.F, v050344 (w886509 I₀) (w831599 (w886509 I₀) x) := fun x =>
    (w304560 (w140289 (w886509 I₀)).1 (w140289 (w886509 I₀)).2 x).1
  set v := w831599 (w886509 I₀) u with w826706
  set v' := w831599 (w886509 I₀) u' with w509176
  have w573381 : v050344 (w886509 I₀) v := hfix u
  have hv' : v050344 (w886509 I₀) v' := hfix u'
  have hm : v050344 (w886509 I₀) (mid v v') :=
    (w848504.w014900 (w140289 (w886509 I₀)).1 (w140289 (w886509 I₀)).2).convex v w573381 v' hv' (1 / 2)
      ⟨by norm_num, by norm_num⟩
  have hmid : mid v v' ⊞₂ θ • w457746 W I₀ = mid (v ⊞₂ θ • w457746 W I₀) (v' ⊞₂ θ • w457746 W I₀) := by
    have := w840603 (W := W) (hG 1 G.one_mem) w573381 hv' θ
    simpa only [one_smul] using this
  have hc := w576881 (G := G) (s := s) (t := t) (w := w) (v ⊞₂ θ • w457746 W I₀)
    (v' ⊞₂ θ • w457746 W I₀) (1 / 2) ⟨by norm_num, by norm_num⟩
  have h3 : (w933820 I₀ G s t w θ v + w933820 I₀ G s t w θ v') / 2 ≤
      w933820 I₀ G s t w θ (mid v v') := by
    rw [w661448 hG w573381 θ, w661448 hG hv' θ, w661448 hG hm θ, hmid]
    have e : mid (v ⊞₂ θ • w457746 W I₀) (v' ⊞₂ θ • w457746 W I₀) =
        w281695 (v ⊞₂ θ • w457746 W I₀) (v' ⊞₂ θ • w457746 W I₀) (1 / 2) := rfl
    rw [e]
    linarith
  have h1 := w356782 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ u v
  have h2 := w356782 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ u' v'
  have h4 := w356782 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) θ (mid v v') (mid u u')
  have h5 : dist (mid v v') (mid u u') ≤ (dist u v + dist u' v') / 2 := by
    rw [w903466.w275544, w903466.w275544, w903466.v039638]
    have hb := w903466.w933315 v v' u u'
    rw [dist_comm v u, dist_comm v' u'] at hb
    have : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
    rw [this]
    linarith
  have hL : 0 ≤ (t : ℝ) * w225675 w := mul_nonneg t.2 (w603083 w)
  have hη : 0 ≤ η := le_trans dist_nonneg hu
  have w456038 := mul_le_mul_of_nonneg_left (show dist u v ≤ η from hu) hL
  have w475049 := mul_le_mul_of_nonneg_left (show dist u' v' ≤ η from hu') hL
  have hu0 : dist u v ≤ η := hu
  have w752010 : dist u' v' ≤ η := hu'
  have w303567 : (t : ℝ) * w225675 w * dist (mid v v') (mid u u') ≤ (t : ℝ) * w225675 w * η := by
    apply mul_le_mul_of_nonneg_left _ hL
    linarith
  nlinarith

theorem w923131 (hG : ∀ g ∈ G, w205776 g (w886509 I₀) = w886509 I₀) {η : ℝ} {u : W.M.F} (hu : w445844 I₀ η u)
    (e : ℝ≥0) :
    w933820 I₀ G s t w (1 / 2 + e) (u ⊞₂ (1 / 2 : ℝ≥0) • w851296 W (w886509 I₀)) ≤
      w933820 I₀ G s t w e u + 2 * η * (t * w225675 w) := by
  have hfix : ∀ x : W.M.F, v050344 (w886509 I₀) (w831599 (w886509 I₀) x) := fun x =>
    (w304560 (w140289 (w886509 I₀)).1 (w140289 (w886509 I₀)).2 x).1
  set v := w831599 (w886509 I₀) u with w826706
  have w573381 : v050344 (w886509 I₀) v := hfix u
  have e1 : w933820 I₀ G s t w (1 / 2 + e) (v ⊞₂ (1 / 2 : ℝ≥0) • w851296 W (w886509 I₀)) =
      w933820 I₀ G s t w e v := by
    unfold w933820
    refine Finset.expect_congr rfl fun g _ => ?_
    rw [w560430 (hG g g.2) w573381 e]
  have h1 := w356782 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) (1 / 2 + e)
    (u ⊞₂ (1 / 2 : ℝ≥0) • w851296 W (w886509 I₀)) (v ⊞₂ (1 / 2 : ℝ≥0) • w851296 W (w886509 I₀))
  have h2 := w356782 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) e v u
  have hd : dist (u ⊞₂ (1 / 2 : ℝ≥0) • w851296 W (w886509 I₀)) (v ⊞₂ (1 / 2 : ℝ≥0) • w851296 W (w886509 I₀)) ≤ dist u v := by
    have := w903466.w933315 u ((1 / 2 : ℝ≥0) • w851296 W (w886509 I₀)) v ((1 / 2 : ℝ≥0) • w851296 W (w886509 I₀))
    simpa using this
  have hL : 0 ≤ (t : ℝ) * w225675 w := mul_nonneg t.2 (w603083 w)
  have w456038 := mul_le_mul_of_nonneg_left (le_trans hd hu) hL
  have w475049 := mul_le_mul_of_nonneg_left (show dist v u ≤ η by rw [dist_comm]; exact hu) hL
  rw [e1] at h1
  nlinarith

theorem w197832 (hG : ∀ g ∈ G, w205776 g (w886509 I₀) = w886509 I₀) {η : ℝ} {u : W.M.F} (hu : w406324 u)
    (hη : w445844 I₀ η u) (e : ℝ≥0) (hx : w445844 I₀ η (w357961.w080701.v036057 W e u))
    (hpr : dist (Lift.w123375 G (w831599 (w886509 I₀) u ⊞₂ e • w457746 W I₀)) (w831599 (w886509 I₀) (w831599 (w886509 I₀) u ⊞₂ e • w457746 W I₀)) ≤ η) :
    w933820 I₀ G s t w e u ≤ w628217.v748064 (v343061 (K := w702044 p) p s) (t • w357961.w080701.v036057 W e u) w + 5 * η * (t * w225675 w) := by
  have hfix : ∀ x : W.M.F, v050344 (w886509 I₀) (w831599 (w886509 I₀) x) := fun x =>
    (w304560 (w140289 (w886509 I₀)).1 (w140289 (w886509 I₀)).2 x).1
  set v := w831599 (w886509 I₀) u with w826706
  have w573381 : v050344 (w886509 I₀) v := hfix u
  have hB : (w036615.v114596 I₀).Is (w886509 I₀) := w063112.w420725.2 (w787874 I₀)
  have w469651 : w357961.w080701.v036057 W e v = w831599 (w886509 I₀) (v ⊞₂ e • w457746 W I₀) := by
    rw [w705388 hB w573381 e]
    simp [w036615.v480196, w036615.v114596]
  have hcf : v050344 (w886509 I₀) (w357961.w080701.v036057 W e v) := w250583 (w063112.w977788 I₀) w573381 e
  have h5 : w651981 G s t w (w831599 (w886509 I₀) (v ⊞₂ e • w457746 W I₀)) =
      w628217.v748064 (v343061 (K := w702044 p) p s) (t • w357961.w080701.v036057 W e v) w := by
    rw [← w469651]
    unfold w651981
    have hg : ∀ g : G, (g : w328301) • w357961.w080701.v036057 W e v = w357961.w080701.v036057 W e v :=
      fun g => hcf g (hG g g.2)
    simp only [hg]
    exact Finset.expect_const ⟨⟨1, G.one_mem⟩, Finset.mem_univ _⟩ _
  have h1 := w356782 (I₀ := I₀) (G := G) (s := s) (t := t) (w := w) e u v
  have h2 := w661448 (s := s) (t := t) (w := w) hG w573381 e
  have h3 := w058867 (G := G) (s := s) (t := t) (w := w) (v ⊞₂ e • w457746 W I₀)
  have h4 := w608434 (G := G) (s := s) (t := t) (w := w) (Lift.w123375 G (v ⊞₂ e • w457746 W I₀))
    (w831599 (w886509 I₀) (v ⊞₂ e • w457746 W I₀))
  have w911673 := w628217.w887848 (ξ := w) (s := v343061 (K := w702044 p) p s) (z := t • w357961.w080701.v036057 W e v)
    (z' := t • w357961.w080701.v036057 W e u)
  rw [w903466.v039638] at w911673
  have w376869 : dist (w357961.w080701.v036057 W e v) (w357961.w080701.v036057 W e u) ≤ dist v u :=
    w538842 (v050344.w982659 w573381 (w063112.w977788 I₀)) hu e
  have hL : 0 ≤ (t : ℝ) * w225675 w := mul_nonneg t.2 (w603083 w)
  have huv : dist u v ≤ η := hη
  have w458178 : 0 ≤ η := le_trans dist_nonneg huv
  have hvu : dist v u ≤ η := by rw [dist_comm]; exact huv
  have w456038 := mul_le_mul_of_nonneg_left huv hL
  have w475049 := mul_le_mul_of_nonneg_left hpr hL
  have w303567 : (t : ℝ) * dist (w357961.w080701.v036057 W e v) (w357961.w080701.v036057 W e u) * w225675 w ≤
      (t : ℝ) * w225675 w * η := by
    have := mul_le_mul_of_nonneg_left (le_trans w376869 hvu) hL
    nlinarith [w603083 w, t.2, dist_nonneg (x := w357961.w080701.v036057 W e v) (y := w357961.w080701.v036057 W e u)]
  nlinarith

end w883580
