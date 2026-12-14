module
public import P.M26888
public import P.M91243
public import P.M37104
public import P.M71675
public import P.M68006
public import P.M02702
public import P.M26059
public import P.M30602
public import P.M21887
public import P.M73699

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w883580.Field.v690086.w993584

open w357961 w357961.w080701 w903466 w904492 w883580 w883580.Field w883580.Field.v690086 w883580.Field.v690086.w993584.w323032

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : w178017 L} {c cF : ℕ} {sc : w816080} {g : w566519} {w465045 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : v921748 L} {κ : Type}
  [Fintype κ] [DecidableEq κ] {K : w446630 w c cF sc g w465045 σ p κ} {ν : Type} [Fintype ν] [DecidableEq ν]
  {w340002 : ν → ℕ} [∀ γ, NeZero (w340002 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {w257478 : ℝ} {Λ : w.w889322 sc ν w340002 a w257478}
  {X : ∀ γ, w131897 → w778835 w.D (w340002 γ)} {x y : ν} {lo hi : ℝ} {pos : κ → ν} {α₀ : κ} {lo' hi' : ℝ}
  {I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi'} {w788604 : L ≃ₐ[ℚ] L} in
theorem w022412.w442188 (w488775 : w022412 I w788604)
    (w024472 : ∀ q, 2 * w346046 sc g ≤ q →
      (w.res p).v166931 w488775.E.cur.D.v565840 OnePoint.infty q ≤ w488775.E.w624312 (6 * w488775.E.w165681 * √sc.T)) :
    ∃ S : w529625 w sc g c (w130799 x y) (w378841 w w340002 x y) (w778835 w.D (w340002 y)) (w340002 x) (w510497 w340002 x y) w488775.C p,
      S.D = w488775.D ∧ S.E = w488775.E ∧ S.w465045 = w465045 ∧ S.xs = w488775.v756376 ∧ S.us = w488775.v184954 ∧ S.u' = w488775.u' := by
  obtain ⟨B, w554734, w227202, hB, hBX, w166854, w050235, negY, w068201, w658236, w676389, w729782, w382700⟩ := w488775.w968328
  obtain ⟨-, w784002, hXD, w009598, -, w227441, -, -⟩ := w488775.hD
  obtain ⟨-, -, hXE, w852097, -, hYE, -, -⟩ := w488775.hE
  have hT : (0 : ℝ) < w465045 := lt_of_lt_of_le (by norm_num) K.w509209
  refine ⟨{
      D := w488775.D
      E := w488775.E
      X_eq := hXE.trans hXD.symm
      w800080 := hYE.trans w227441.symm
      w826658 := w852097.trans w009598.symm
      w691220 := w488775.w691220
      w849215 := w488775.w849215
      w309587 := w784002
      w465045 := w465045
      w509209 := K.w509209
      T_eq := K.T_eq
      B := B
      hB := hB
      w554734 := w554734
      hBX := hBX
      w227202 := w227202
      w166854 := w166854
      xs := w488775.v756376
      w265822 := w488775.w818345
      us := w488775.v184954
      w713545 := w488775.w453755
      u' := w488775.u'
      w919740 := w488775.w685760
      w632920 := w488775.w632920
      w977304 := w488775.w977304
      w360990 := w488775.w360990
      w024251 := w488775.w024251
      w558046 := w488775.w558046
      w691713 := w488775.w691713
      w257478 := w465045 ^ (-145 : ℤ)
      w677612 := by positivity
      w884194 := le_rfl
      w975431 := w488775.w975431
      w120621 := w488775.w120621
      w421748 := w488775.w421748
      w973076 := w488775.w973076
      w958783 := w488775.w958783
      w050235 := w050235
      negY := negY
      w068201 := w068201
      w658236 := w658236
      w676389 := w676389
      w729782 := w729782
      w382700 := w382700
      w645752 := w488775.w645752
      w150620 := w488775.w150620
      w655958 := w488775.w655958
      w024472 := w024472 }, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem w597779 (hH : w416668 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478), w257478 ≤ (sc.T ^ 5)⁻¹ →
      ∀ w398159 : K.w702867 w340002 a, (Fintype.card ν : ℝ) ≤ w465045 ^ 4 →
    ∀ X : ∀ γ, w131897 → w778835 w.D (w340002 γ), w369767 (fun o γ => X γ o) → w225675 (Λ.v749107 X) ^ 2 ≤ w465045 ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * w465045 ^ 2 →
      K.v886155 (w340002 x) → K.v886155 (w340002 y) → (w340002 y : ℝ) * K.Γ ≤ w340002 x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.v886155 (w340002 (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (w564402 g (K.iA α₀) (w998438 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      w440013 (g := g) a x y σ lo hi → hi ≤ Real.exp (-g.η) * lo' → hi' ≤ hi * w998438 p →
      hi * w998438 p ≤ (w147085 p : ℝ) ^ w852458 p * lo / 2 →
    ∃ (σ₀ : Type) (_ : Fintype σ₀) (_ : DecidableEq σ₀) (w743383 : Type) (_ : Fintype w743383) (_ : DecidableEq w743383)
      (w700772 : Type) (_ : Fintype w700772) (_ : DecidableEq w700772) (N : ℕ) (_ : NeZero N) (w740071 : σ₀ ⊕ Unit → ℕ)
      (_ : ∀ γ, NeZero (w740071 γ)) (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (S : w529625 w sc g c σ₀ w743383 w700772 N w740071 C p),
      S.w465045 = w465045 ∧ Fintype.card C = (w147085 p) ^ w852458 p ∧
      S.Φ S.D.c₀ = w.w420401 p (Λ.v749107 X) ∧
      S.u S.D.c₀ = w.w420401 p (K.U.w978769 (fun α => w340002 (pos α)) (K.w858108 fun α => w398159.2 (pos α))
        fun α => X (pos α)) ∧
      w.w420401 p S.u' = w.w420401 p (K.U.w978769 (fun α => w340002 (Function.update pos α₀ y α))
        (K.w858108 fun α => w398159.2 _) fun α => X (Function.update pos α₀ y α)) ∧
      S.D.w696289.τ = σ ∧ S.E.w696289.τ = σ ∧ S.D.lo = lo ∧ S.D.hi = hi ∧ S.E.w696289.w056814 = lo ∧
      S.E.lo = Real.exp g.η * hi ∧ S.E.hi = hi' := by
  obtain ⟨c₁, hc₁, hC⟩ := w165722 hH
  obtain ⟨c₂, -, hO⟩ := w022412.w024472 hH
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
  intro c hc cF hcF w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ w585771 w398159 hcard X hX w167635 x y lo hi hxy hσ hlo w475534 hhi
    w268958 w047883 hQ pos hpos w910240 α₀ hα₀ hy lo' hi' w054873 w313416 h1 h2 h3
  have I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi' :=
    ⟨w585771, w398159, hcard, hX, w167635, hxy, hσ, hlo, w475534, hhi, w268958, w047883, hQ, hpos, w910240, hα₀, hy, w054873⟩
  obtain ⟨w488775, w797468, w096345, w836071, w710680⟩ :=
    hC c (le_of_max_le_left hc) cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi' I w313416 h1 h2 h3
  obtain ⟨S, w886503, hSE, hST, w007225, w670086, w453640⟩ := w488775.w442188
    (hO c (le_of_max_le_right hc) cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi' I _ w488775)
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance, _, inferInstance, inferInstance, _,
    inferInstance, _, inferInstance, w488775.C, inferInstance, inferInstance, S, hST, w488775.w888517, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ⟩
  · simp only [w529625.Φ, w007225, w886503, w488775.w010023]
  · simp only [w529625.u, w670086, w886503, w488775.w902029]
  · rw [w453640, w488775.w554238]
  · rw [w886503]; exact w488775.hD.1
  · rw [hSE]; exact w488775.hE.1
  · rw [w886503]; exact w797468
  · rw [w886503]; exact w096345
  · rw [hSE]; exact w488775.hE.2.1
  · rw [hSE]; exact w836071
  · rw [hSE]; exact w710680

theorem w454157 (hH : w416668 L) :
    ∃ c₀ : ℕ, 1000 ≤ c₀ ∧ ∀ c : ℕ, c₀ ≤ c → ∀ cF : ℕ, c ≤ cF →
    ∀ (w : w178017 L) (sc : w816080) (g : w566519) (w465045 : ℝ) (σ : L ≃ₐ[ℚ] L) (p : v921748 L) (κ : Type) [Fintype κ]
      [DecidableEq κ] (K : w446630 w c cF sc g w465045 σ p κ),
    ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (w340002 : ν → ℕ) [∀ γ, NeZero (w340002 γ)]
      (a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0) (w257478 : ℝ) (Λ : w.w889322 sc ν w340002 a w257478), w257478 ≤ (sc.T ^ 5)⁻¹ →
      ∀ w398159 : K.w702867 w340002 a, (Fintype.card ν : ℝ) ≤ w465045 ^ 4 →
    ∀ X : ∀ γ, w131897 → w778835 w.D (w340002 γ), w369767 (fun o γ => X γ o) → w225675 (Λ.v749107 X) ^ 2 ≤ w465045 ^ 6 →
    ∀ (x y : ν) (lo hi : ℝ), x ≠ y → σ ≠ 1 → g.β ≤ lo → lo ≤ hi → hi ≤ g.β * w465045 ^ 2 →
      K.v886155 (w340002 x) → K.v886155 (w340002 y) → (w340002 y : ℝ) * K.Γ ≤ w340002 x →
    ∀ (pos : κ → ν), Function.Injective pos → (∀ α, K.v886155 (w340002 (pos α))) → ∀ α₀ : κ, pos α₀ = x →
      y ∉ Set.range pos →
    ∀ (lo' hi' : ℝ), (∀ m μ, (w564402 g (K.iA α₀) (w998438 p) m μ : ℝ) ≠ 0 → lo' ≤ μ ∧ μ ≤ hi') →
      w440013 (g := g) a x y 1 lo hi → lo ≤ lo' → w998438 p * hi ≤ (w147085 p : ℝ) ^ w852458 p * lo / 2 →
      hi' ≤ Real.exp (-g.η) * lo * w998438 p →
    ∃ (σ₀ : Type) (_ : Fintype σ₀) (_ : DecidableEq σ₀) (w743383 : Type) (_ : Fintype w743383) (_ : DecidableEq w743383)
      (w700772 : Type) (_ : Fintype w700772) (_ : DecidableEq w700772) (N : ℕ) (_ : NeZero N) (w740071 : σ₀ ⊕ Unit → ℕ)
      (_ : ∀ γ, NeZero (w740071 γ)) (C : Type) (_ : Fintype C) (_ : DecidableEq C)
      (S : w529625 w sc g c σ₀ w743383 w700772 N w740071 C p),
      S.w465045 = w465045 ∧ Fintype.card C = (w147085 p) ^ w852458 p ∧
      S.Φ S.D.c₀ = w.w420401 p (Λ.v749107 X) ∧
      S.u S.D.c₀ = w.w420401 p (K.U.w978769 (fun α => w340002 (pos α)) (K.w858108 fun α => w398159.2 (pos α))
        fun α => X (pos α)) ∧
      w.w420401 p S.u' = w.w420401 p (K.U.w978769 (fun α => w340002 (Function.update pos α₀ y α))
        (K.w858108 fun α => w398159.2 _) fun α => X (Function.update pos α₀ y α)) ∧
      S.D.w696289.τ = 1 ∧ S.E.w696289.τ = σ ∧ S.D.lo = lo ∧ S.D.hi = hi ∧ S.E.w696289.w056814 = lo ∧ S.E.lo = lo' ∧
      S.E.hi = hi' ∧ ∀ a : 𝓞 L, p.1.ι (S.E.w696289.τ • a) ^ ((p.1.P : ℕ) ^ (w852458 p - 1)) = p.1.ι a := by
  obtain ⟨c₁, hc₁, hC⟩ := w690574 hH
  obtain ⟨c₂, -, hO⟩ := w022412.w024472 hH
  refine ⟨max c₁ c₂, le_max_of_le_left hc₁, ?_⟩
  intro c hc cF hcF w sc g w465045 σ p κ _ _ K ν _ _ w340002 _ a w257478 Λ w585771 w398159 hcard X hX w167635 x y lo hi hxy hσ hlo w475534 hhi
    w268958 w047883 hQ pos hpos w910240 α₀ hα₀ hy lo' hi' w054873 w313416 h1 h2 h3
  have I : w413662 K w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi' :=
    ⟨w585771, w398159, hcard, hX, w167635, hxy, hσ, hlo, w475534, hhi, w268958, w047883, hQ, hpos, w910240, hα₀, hy, w054873⟩
  obtain ⟨w488775, w797468, w096345, w836071, w710680⟩ :=
    hC c (le_of_max_le_left hc) cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi' I w313416 h1 h2 h3
  obtain ⟨S, w886503, hSE, hST, w007225, w670086, w453640⟩ := w488775.w442188
    (hO c (le_of_max_le_right hc) cF hcF w sc g w465045 σ p κ K ν w340002 a w257478 Λ X x y lo hi pos α₀ lo' hi' I _ w488775)
  refine ⟨_, inferInstance, inferInstance, _, inferInstance, inferInstance, _, inferInstance, inferInstance, _,
    inferInstance, _, inferInstance, w488775.C, inferInstance, inferInstance, S, hST, w488775.w888517, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_⟩
  · simp only [w529625.Φ, w007225, w886503, w488775.w010023]
  · simp only [w529625.u, w670086, w886503, w488775.w902029]
  · rw [w453640, w488775.w554238]
  · rw [w886503]; exact w488775.hD.1
  · rw [hSE]; exact w488775.hE.1
  · rw [w886503]; exact w797468
  · rw [w886503]; exact w096345
  · rw [hSE]; exact w488775.hE.2.1
  · rw [hSE]; exact w836071
  · rw [hSE]; exact w710680
  · intro b
    rw [hSE, w488775.hE.1]
    exact (w120744 p K.frob b).symm

end w883580.Field.v690086.w993584
