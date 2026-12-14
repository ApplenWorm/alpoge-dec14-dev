import P.M97857
import P.M04593

noncomputable section

namespace w439130.w893729.v999155

open Module w902588 IntermediateField v425721 v234420 Filter w848704 Val
open scoped Classical NNReal

theorem w285045 {k : Type} [Field k] {r : ℕ} {M : Fin r → Fin r → k} (h : ∀ i j, M i j = if i = j then 1 else 0) :
    (Matrix.of M).det ≠ 0 := by
  have : Matrix.of M = 1 := by
    ext i j
    rw [Matrix.of_apply, h, Matrix.one_apply]
  rw [this, Matrix.det_one]
  exact one_ne_zero

theorem w994697 : w046369 := by
  intro cl sp w097175 I U k₀ F₀ k F _ _ _ _ _ _ _ _ φ Φ hl g n₀ n₁ N L z s b X e hf
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.mp (hf.mono fun _ h => h.x)
  obtain ⟨⟨l, l'⟩, hle, hx⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic (N, N))).mp
    (hj.mono fun i h => by
      obtain ⟨l, l', h1, h2, h3⟩ := h
      exact (⟨(l, l'), ⟨h1, h2⟩, h3⟩ : ∃ x ∈ Set.Iic (N, N), (X i).x = x.2 + (Φ i (z j) - x.1)⁻¹))
  have hX' : ∀ᶠ i in U, (X i).x = Φ i (l' + (z j - l)⁻¹) := by
    filter_upwards [hx, w284150 hl (z j) l l'] with i h1 h2
    rw [h1, h2]
  obtain ⟨D, hD⟩ := cl.w348956 k₀ F₀ (l' + (z j - l)⁻¹) fun c hc => by
    obtain ⟨i, h1, h2⟩ := (hX'.and (hl.comm c)).exists
    exact w255467 (X i) _ (by rw [h1, hc, h2])
  let X₀ : Frame k₀ F₀ := ⟨_, D, hD⟩
  have hX : ∀ᶠ i in U, (X i).x = Φ i X₀.x := hX'
  obtain ⟨σ, hσ⟩ := sp.w683356 I U k₀ F₀ k F φ Φ hl
  obtain ⟨i₀, a1, a2, a3, w560602, w531508⟩ := (hf.and <| (sp.canon I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.2.and <|
    (sp.w064923 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ s b).1.and <| (w083750 sp hl hX).and hl.const.v665726).exists
  have hg : w236986 k₀ F₀ = g := a2.symm.trans a1.w236986
  have hb : v782116 X₀ b := a3.mp a1.branch
  have mm := (sp.w084097 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ).2.1 z
  have key (w : ℕ) : ∃ e₀ : Fin (dim g w) → F₀, w ∈ v673867 n₀ n₁ → (v359387 X₀ w e₀ ∧
      ∃ J : Fin (dim g w) → ℕ × ℕ × ℕ, (∀ j, J j ≤ (N, N, N) ∧ ((J j).1 : k₀) ∉ Set.range b) ∧
        ∀ i j, w664351 X₀ z (J j) (e₀ i) = if i = j then 1 else 0) ∧ ∀ᶠ i in U, ∀ j, e i w j = Φ i (e₀ j) := by
    by_cases hw : w ∈ v673867 n₀ n₁
    swap
    · exact ⟨0, fun h => absurd h hw⟩
    have h2 := (w073174 a1.low.2.1 a1.low.2.2 hw).1
    have w590779 := sp.w382262 I U k₀ F₀ k F φ Φ hl X₀ X σ hX hσ w
    obtain ⟨J, w513829, hJ'⟩ := (Ultrafilter.eventually_exists_mem_iff
      (Set.finite_Iic fun _ : Fin (dim g w) => (N, N, N))).mp (hf.mono fun i h => by
        obtain ⟨J, h1, h2⟩ := (h.basis w hw).2
        exact (⟨J, fun j => (h1 j).1, fun j => (h1 j).2, h2⟩ : ∃ J ∈ Set.Iic fun _ : Fin (dim g w) => (N, N, N),
          (∀ j, ((J j).1 : k) ∉ Set.range fun j => φ i (b j)) ∧
            ∀ a j, w664351 (X i) (fun j => Φ i (z j)) (J j) (e i w a) = if a = j then 1 else 0))
    have hm := (hf.and hJ').mono fun i h => (w097175 k (F i) (X i) s _ h.1.branch (fun j => Φ i (z j)) w _ (e i w)
      (h.1.basis w hw).1).2 J h.2.1 (w285045 h.2.2)
    obtain ⟨f, hf₀⟩ := (v059528 sp X₀ hg a1.low.1).2 w h2
    obtain ⟨i₁, w747348, w583709, w462446, w810668, w623347, w355749, w331617⟩ := (hJ'.and <| hm.and <|
      (eventually_all.mpr fun j => w815267 hl.const b (J j).1).and <|
      (w590779.2 (hg ▸ a1.low.1) (by omega) _ _ hf₀).and <| hl.const.v665726.and <|
      (hl.const.det (Matrix.of fun i j => w664351 X₀ z (J j) (f i))).and
      (eventually_all.mpr fun a => eventually_all.mpr fun j => mm (J j) (f a))).exists
    have hoff (j) := (w462446 j).mp (w747348.1 j)
    obtain ⟨⟨e₀, c1, c2⟩, -⟩ := (w097175 k₀ F₀ X₀ s b hb z w _ f hf₀).2 J hoff fun h0 => w583709.2.1 _ w810668 (by
      rw [h0, w623347] at w355749
      simp only [w331617]
      exact w355749.symm)
    refine ⟨e₀, fun _ => ⟨⟨c1, J, fun j => ⟨w513829 j, hoff j⟩, c2⟩, ?_⟩⟩
    filter_upwards [hf, hJ', hm, w572941 hl.const, eventually_all.mpr fun a => w590779.1 _ (v359387.v509008 c1 a),
      eventually_all.mpr fun a => eventually_all.mpr fun j => mm (J j) (e₀ a)] with i d1 d2 d3 w485701 w531433 w644158 a
    exact d3.2.2 _ (v359387.v509008 (d1.basis w hw).1 a) _ (w531433 a) fun j => by rw [d2.2, w644158, c2, w485701]
  choose e₀ he using key
  refine ⟨X₀, e₀, ⟨a1.low, hg, ⟨j, l, l', hle.1, hle.2, rfl⟩, hb, fun i h => a1.ne i (by rw [h, w531508]), ⟨?_, a1.w253013.2⟩,
    fun w hw => (he w hw).1⟩, hX.and ((eventually_all_finset _).mpr fun w hw => (he w hw).2)⟩
  have := a1.w253013.1
  rwa [w514595, w560602] at this

end w439130.w893729.v999155
