import Mathlib
import P.M22227

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w211692.GL.w311419

noncomputable section

open Filter Topology w211692.F w211692.GL

theorem w218367 {α : Type} {T : ℕ → ℝ} {S : w211555 α} (hT : w355979 T) (hB : w524132 T S) :
    ∀ᶠ m in w947202, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  refine h.mono fun m hm => ?_
  have h1 : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [hT.2 m]) η
  have h2 : (0 : ℝ) < ((S m).card : ℝ) := lt_of_lt_of_le h1 hm
  exact Finset.card_pos.mp (by exact_mod_cast h2)

theorem w397668 {α : Type} {S₁ S₂ S₃ : w211555 α} (h₁ : w538744 S₁ S₂) (h₂ : w538744 S₂ S₃) :
    w538744 S₁ S₃ :=
  fun m => (h₁ m).trans (h₂ m)

theorem w287709 {D : w704127} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S S' : v623521 D.n 0} {g : w282877 D.n}
    (h : w167928 D T N S g) (hs : w538744 S' S) : w167928 D T N S' g :=
  w758804 h hs

theorem w002001 {n δ : ℕ} {S S' : v623521 n 0} {g : w282877 n} {J : Finset (w932335 n)}
    (h : w933225 δ S g J) (hs : w538744 S' S) : w933225 δ S' g J :=
  h.mono fun m ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3, fun x hx => h4 x (hs m hx)⟩

theorem w568332 {n δ δ' : ℕ} {S : v623521 n 0} {g : w282877 n} {J : Finset (w932335 n)}
    (h : w933225 δ S g J) (hd : δ ≤ δ') : w933225 δ' S g J :=
  h.mono fun _ ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3.trans hd, h4⟩

theorem w173467 {n : ℕ} {S S' : v623521 n 0} {g : w282877 n} {J : Finset (w932335 n)}
    (h : w523437 S g J) (hs : w538744 S' S) : w523437 S' g J := by
  obtain ⟨δ, hδ⟩ := h
  exact ⟨δ, w002001 hδ hs⟩

theorem w170490 {n k : ℕ} {S S' : v623521 n 0} {g : w282877 n} (h : w956560 S g k)
    (hs : w538744 S' S) : w956560 S' g k := by
  obtain ⟨δ, hδ, w513829⟩ := h
  exact ⟨δ, hδ, fun J w380577 => w002001 (w513829 J w380577) hs⟩

theorem w230613 {n : ℕ} {S S' : v623521 n 0} {g : w282877 n}
    {Pm : w932335 n → ℕ → MvPolynomial (w932335 n) ℂ} {w847787 : Finset (w932335 n)} (h : w448496 S g Pm w847787)
    (hs : w538744 S' S) : w448496 S' g Pm w847787 :=
  fun j hj => (h j hj).mono fun m hm => ⟨hm.1, fun x hx => hm.2 x (hs m hx)⟩

theorem w034549 {D : w704127} {T : ℕ → ℝ} {S S' : v623521 D.n 0} {g : w282877 D.n} {I : Finset (Fin D.n)}
    {w141433 w396367 : ℕ → Fin D.n → ℤ} (h : w262278 D T S g I w141433 w396367) (hs : w538744 S' S) :
    w262278 D T S' g I w141433 w396367 :=
  ⟨h.1, h.2.1, w758804 h.2.2 hs⟩

theorem w900230 {n : ℕ} {T : ℕ → ℝ} {S : v623521 n 0} {g : w282877 n} (hT : w355979 T) (hB : w524132 T S)
    (h : w523437 S g ∅) : False := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨m, ⟨G, w736210, w405861, -, w137131⟩, ⟨x, hx⟩⟩ := (hδ.and (w218367 hT hB)).exists
  have hC : G = MvPolynomial.C (G.coeff 0) :=
    MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp w405861)
  have hz := w137131 x hx
  rw [hC, MvPolynomial.eval_C] at hz
  apply w736210
  rw [hC, hz, map_zero]

theorem w284948 : w211692.GL.w864944 := by
  intro w731930 w120277 pf pc w604141 w803248 w717189 w860057 n1 w074350 w731638 w781953 w558845 w969539 w164330 w799038 w152096 w695633 w715925 D T N S g k w847787 hT hR hB hK hk
  subst hk
  classical
  obtain ⟨S1, hs1, hB1, hc1⟩ := w152096 pf D T N S g w847787.card w847787 hT hR hB hK rfl
  have hR1 := w287709 hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, w795580, w307406, hlc⟩
  · refine ⟨S1, hs1, hB1, ?_, Or.inl hrel⟩
    rcases Nat.eq_zero_or_pos w847787.card with h0 | h0
    · exfalso
      rw [Finset.card_eq_zero] at h0
      subst h0
      exact w900230 hT hB1 hrel
    · exact h0
  obtain ⟨w649985, Ti, w344415, w347809, hTi, w680566⟩ := w803248 pf D T N S1 g hT hR1 hB1
  have w043364 := w287709 hR1 w344415
  have w009678 := w717189 D T N w649985 g Ti hT w043364 hTi w680566
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin D.n), ∀ i, i ∈ I ↔ D.a i ∈ Ti :=
    ⟨Finset.univ.filter (fun i => D.a i ∈ Ti), fun i => by simp⟩
  have hI2 : w662836 w649985 (fun m x => ∀ i ∈ I,
      g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) :=
    w251443 w009678 fun m x hx i hi => (hx i).1 ((hI i).mp hi)
  obtain ⟨w831177, w141433, w396367, w874173, w789047, w623324⟩ := w860057 pf pc w604141 D T N w649985 g I hT w043364 w347809 hI2
  have w870891 := w287709 w043364 w874173
  have w272294 : w262278 D T w831177 g I w141433 w396367 := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hI, hI, D.w824370 i]
    · rw [Finset.disjoint_left]
      intro i w894497 w203848
      have w941877 : D.a i ∈ w744651 D := hTi ((hI i).mp w894497)
      obtain ⟨m, hm, ⟨x, hx⟩⟩ := (w043364.and (w218367 hT w347809)).exists
      have hz := (hm x hx).1.2.2.2 i
      have hai : D.a i = i := (hz.2.2.2.2.2 w203848).1
      have hn := (Finset.mem_filter.mp w941877).2.2
      rw [hai] at hn
      exact hn w203848
    · refine ((w758804 w009678 w874173).and w623324).mono fun m hm x hx i => ⟨fun hi => ?_, fun hi => ?_⟩
      · exact ⟨((hm.1 x hx i).1 ((hI i).mp hi)).1, (hm.2 x hx i hi).1, (hm.2 x hx i hi).2⟩
      · exact (hm.1 x hx i).2 (fun h => hi ((hI i).mpr h))
  obtain ⟨w005260, w122819, w503436, w627551⟩ := n1 D.n T w831177 w789047
  have w840424 := w287709 w870891 w122819
  obtain ⟨w672972, w696009, w349498, w327293⟩ := w074350 pf D T N w005260 g hT w840424 w503436 w627551
  have w804568 := w287709 w840424 w696009
  have w685679 : w486910 T w672972 := w926529 w627551 w696009 w349498
  have w124548 : Loc T w672972 = Loc T w005260 := w627551 w672972 w696009 w349498
  have w777241 := w034549 w272294 (w397668 w696009 w122819)
  have w917261 : w538744 w672972 S1 := w397668 w696009 (w397668 w122819 (w397668 w874173 w344415))
  obtain ⟨w736679, w196953, w940935, w515378, hF⟩ := w731638 pf pc D T N w672972 g I w141433 w396367 hT w804568 w349498 w777241
    (fun j hj => w327293 j (by rwa [w124548] at hj)) Pm δ w795580 (fun e => w758804 (w307406 e) w917261)
  have w540849 := w287709 w804568 w940935
  have w994249 : w538744 w736679 S1 := w397668 w940935 w917261
  have w815049 : w538744 w736679 S := w397668 w994249 hs1
  let w759249 : Fin w847787.card → w932335 D.n := fun i => ((w847787.equivFin.symm i : w847787) : w932335 D.n)
  have hJi : Function.Injective w759249 := Subtype.val_injective.comp w847787.equivFin.symm.injective
  have w583350 : Finset.univ.image w759249 = w847787 := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (w847787.equivFin.symm i).2
    · intro he
      exact ⟨w847787.equivFin ⟨e, he⟩, by simp [w759249]⟩
  have w986086 : w448496 w736679 g Pm (Finset.univ.image w759249) := by
    rw [w583350]
    exact w230613 hlc w994249
  obtain ⟨w434634, hInt, w275348⟩ := w781953 D T N w736679 g (Loc T w672972) Pm w196953 hT hF
  obtain ⟨S', hs', hB', hex⟩ := w731930 w196953.w417231 w196953.ℓ w196953.w173738 w196953.w342662 w847787.card T hT.1 (w196953.w715144 w736679) (w434634 w515378)
    hF.base w196953.f hF.w261823 hF.w206765 w196953.h hF.w834649 (w196953.eg ∘ w759249) (hF.w298176.comp hJi)
    (hInt w847787.card w759249)
  obtain ⟨hps, w386718⟩ := w275348 S' hs' hB'
  have hpS : w538744 (w196953.pull w736679 S') S := w397668 hps w815049
  have hmax : ∀ v, v ∈ Loc T (w196953.pull w736679 S') → v ∉ Loc T w672972 → False := by
    intro v w573381 w865778
    rw [w685679 _ (w397668 hps w940935) w386718] at w573381
    exact w865778 w573381
  rcases hex with hw | ⟨w578897, hrel⟩ | ⟨w308160, w239942, w005232⟩ | h4 | ⟨w578897, h5⟩
  ·
    obtain ⟨v, w865778, w573381⟩ := w558845 D T N w736679 g (Loc T w672972) Pm w196953 hT hF S' hs' hw
    exact (hmax v w573381 w865778).elim
  ·
    refine ⟨w196953.pull w736679 S', hpS, w386718, w578897, Or.inl ?_⟩
    have h2 := w695633 D T N w736679 g (Loc T w672972) Pm w196953 hT hF w847787.card w759249 hJi S' hs' hrel
    rwa [w583350] at h2
  ·
    obtain ⟨v, w865778, w573381⟩ := w715925 D T N w736679 g (Loc T w672972) Pm w196953 hT hF w239942.symm w308160 S' hs' w005232
    exact (hmax v w573381 w865778).elim
  ·
    exact (w164330 w969539 D T N w736679 g (Loc T w672972) Pm w196953 w847787.card w759249 hT w540849 hF w986086 S' hs' hB' h4).elim
  ·
    obtain ⟨S'', g', hs'', w975661, hR'', hC''⟩ := w799038 w120277 w969539 pf D T N w736679 g (Loc T w672972) Pm w196953 w847787.card
      w759249 δ w578897 hJi hT w540849 hF w986086 hδ w795580 S' hs' hB' h5
    exact ⟨S'', w397668 hs'' hpS, w975661, w578897, Or.inr ⟨g', hR'', hC''⟩⟩

theorem w617615 : w211692.GL.w864944 := w284948

theorem w890549 : w211692.GL.w129794 := by
  intro hL D T N S g hT hR hB
  classical
  have h0 : ∀ (S : v623521 D.n 0) (g : w282877 D.n), w167928 D T N S g → w524132 T S → w956560 S g 0 → False := by
    intro S g hR hB hK
    obtain ⟨_, _, _, h1, _⟩ := hL D T N S g 0 ∅ hT hR hB hK Finset.card_empty
    omega
  have key : ∀ (k : ℕ) (S : v623521 D.n 0) (g : w282877 D.n), w167928 D T N S g → w524132 T S →
      w956560 S g k → False := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro S g hR hB hK
      have step : ∀ 𝒥 : Finset (Finset (w932335 D.n)), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : v623521 D.n 0) (δ : ℕ), w538744 S' S ∧ w524132 T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, w933225 δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, w192889 S, hB, le_rfl, by simp⟩
        · intro J w864376 _ ih2 hc
          obtain ⟨S1, w930011, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨w649985, w344415, w347809, -, w574403⟩ := hL D T N S1 g (k + 1) J hT (w287709 hR hs1) hB1
            (w170490 hK hs1) (hc J (Finset.mem_insert_self J w864376))
          rcases w574403 with ⟨w196474, hrel⟩ | ⟨g', hR', hC'⟩
          · refine ⟨w649985, max w930011 w196474, w397668 w344415 hs1, w347809, le_max_of_le_left hδ1, ?_⟩
            intro J' hJ'
            rcases Finset.mem_insert.mp hJ' with rfl | hJ'
            · exact w568332 hrel (le_max_right _ _)
            · exact w568332 (w002001 (hr1 J' hJ') w344415) (le_max_left _ _)
          · exact (h0 w649985 g' hR' w347809 (w070385 _ w649985 g' hC')).elim
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J w513829 => (Finset.mem_powersetCard.mp w513829).2)
      exact ih S' g (w287709 hR hs') hB'
        ⟨δ, hδ, fun J w513829 => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, w513829⟩)⟩
  exact key (4 * D.n) S g hR hB (w981683 S g)

end

end w211692.GL.w311419
