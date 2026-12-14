import P.M91998

noncomputable section

namespace w439130.w893729.w657597

open Module w902588 IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

set_option linter.unusedSectionVars false

theorem w132927 : w147169 := by
  intro ⟨hC, hA⟩ w649543 L Ω K _ _ _ _ _ t x ht hx B hB F _ _ _ _ _ y hy E l hL N u hN hu
  have := hx.closed
  have hm := hA.mean L Ω t ht
  obtain ⟨S, T, hS, hT, hST⟩ := hN.1
  have hu' : ∀ c, u ≠ algebraMap Ω F c := hu u (by simp)
  have h1 : (1 : F) ≠ u := fun h => hu' 1 (by simp [← h])
  have h0 : u ≠ 0 := by simpa using hu' 0
  obtain ⟨Q, w087246, w105579⟩ := (hB.w482450 F y hy _ _ (w556082 u).v164908).w688782 _ _ hS.v164908
  obtain ⟨Q', w255098, w344523⟩ := (hB.w482450 F y hy _ _ (w556082 u).v164908).w688782 _ _ hT.v164908
  let i₀ : ({1, u} : Finset F) := ⟨1, by simp⟩
  let i₁ : ({1, u} : Finset F) := ⟨u, by simp⟩
  have hi : (Finset.univ : Finset ({1, u} : Finset F)) = {i₀, i₁} := by
    ext ⟨s, hs⟩
    simpa only [i₀, i₁, Finset.mem_univ, true_iff, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq] using hs
  have w713276 : i₀ ≠ i₁ := fun h => h1 (congrArg Subtype.val h)
  refine ((((Q ∪ Q').image fun z => z i₁ / z i₀).finite_toSet).union
    (((w649543 Ω F).2.2 u hu).1.preimage (algebraMap L Ω).injective.injOn)).subset fun c hc => by_contra fun hn => hc ?_
  rw [Set.mem_union, not_or] at hn
  let w : ({1, u} : Finset F) → L := fun s => if s = i₀ then -c else 1
  have hw : ∀ z ∈ Q ∪ Q', w ⬝ᵥ z ≠ 0 := fun z hz h => by
    rw [dotProduct, hi, Finset.sum_pair w713276] at h
    simp only [w, if_pos, if_neg w713276.symm] at h
    refine hn.1 (Finset.mem_image.2 ⟨z, hz, div_eq_of_eq_mul (fun h' => ?_) (by linear_combination h)⟩)
    have : z = 0 := funext fun s => by
      rcases Finset.mem_insert.1 (hi ▸ Finset.mem_univ s) with rfl | hs
      · exact h'
      · rw [Finset.mem_singleton.1 hs]
        simpa [h'] using h
    simp [this, w087246, w255098] at hz
  have e : u - w220534 Ω c = ∑ s : ({1, u} : Finset F), w220534 Ω (w s) * (s : F) := by
    rw [hi, Finset.sum_pair w713276]
    simp only [w, if_pos, if_neg w713276.symm, i₀, i₁, w220534, map_neg, map_one]
    ring
  obtain ⟨a0, a1, a2⟩ := w105579 w (fun z hz => hw z (Finset.mem_union_left _ hz)) _ e
  obtain ⟨-, -, a3⟩ := w344523 w (fun z hz => hw z (Finset.mem_union_right _ hz)) _ e
  obtain ⟨s1, -, s2⟩ := (w649543 Ω F).1 _ (w556082 u)
  have key : ∀ P ∈ (v964276 Ω (u - w220534 Ω c) + w269440 Ω {1, u}).support, P.v121985 (u - w220534 Ω c) = 1 ∧ w269440 Ω {1, u} P = 0 := by
    intro P hP
    rw [Finsupp.mem_support_iff, Finsupp.add_apply, v432712 hC.w907986 a0] at hP
    have w802905 := (P.w428718 one_ne_zero).1 ((hC.w335429 Ω F _ _).1 (s1 1 (by simp)) P)
    have w538570 := (P.w428718 h0).1 ((hC.w335429 Ω F _ _).1 (s1 u (by simp)) P)
    have w179563 : w269440 Ω {1, u} P = 0 ∨ P.v121985 u = -w269440 Ω {1, u} P := by
      obtain ⟨s, hs, -, h⟩ := (s2 P).2
      rcases Finset.mem_insert.1 hs with rfl | hs
      · exact Or.inl (by simpa [P.v976526 hC.w633397] using h)
      · exact Or.inr (Finset.mem_singleton.1 hs ▸ h)
    have w413218 : ¬2 ≤ P.v121985 (u - w220534 Ω c) := fun h => hn.2 ⟨P, h⟩
    rw [P.v976526 hC.w633397] at w802905
    rcases lt_or_ge (P.v121985 u) 0 with h | h
    · have : P.v121985 (u - w220534 Ω c) = P.v121985 u := by
        rcases eq_or_ne (algebraMap L Ω c) 0 with h' | h'
        · simp [w220534, h']
        · rw [sub_eq_add_neg, P.w762136 hC h0 (by rwa [P.v755959 hC.w633397, hC.w041664 Ω F P _ h'])]
      omega
    · have := (P.w428718 a0).1 (P.w305260 hC.w633397 hC.w252861 (Or.inr h) (P.w133803 hC.w041664 _))
      omega
  have e1 : v964276 Ω (u - w220534 Ω c) + w269440 Ω {1, u} = ∑ P ∈ (v964276 Ω (u - w220534 Ω c) + w269440 Ω {1, u}).support, Finsupp.single P 1 :=
    (Finsupp.sum_single _).symm.trans (Finset.sum_congr rfl fun P hP => by
      simp [v432712 hC.w907986 a0, key P hP])
  generalize (v964276 Ω (u - w220534 Ω c) + w269440 Ω {1, u}).support = Z at key e1
  refine ⟨Z, ⟨a0, ⟨w, e⟩, e1⟩, fun P hP => ⟨(key P hP).1, (key P hP).2, fun b => ?_⟩, ?_⟩
  · have w802905 := (s2 P).1
    rw [(key P hP).2, eq_comm, neg_eq_zero] at w802905
    rw [(hL.cl _ (w556082 u)).2, v807956, hi, w802905]
    simpa [i₀, i₁, P.v511997 hC, P.v994837 hC.w633397 hC.w252861 hC.w041664 hC.w701526 (Or.inr (key P hP).1.ge)]
      using b.v179990 c
  rw [show w574403 Ω (fun s : ({1, u} : Finset F) => (s : F)) = w269440 Ω {1, u} from rfl, e1, v287062.w765930] at a2 a3
  obtain ⟨d1, d2⟩ := hL.add _ _ (v510590 K S) hN.1 (w673287 hT) fun V hV => by
    rw [w962835, hST V hV, w247293, div_mul_cancel₀ _ (w781220 _ _)]
  have w573381 := (Inter.w053154.v665726 hm).le hm ⟨a1, rfl⟩ fun b => by
    rcases eq_or_ne (w162444 (fun s : ({1, u} : Finset F) => (s : F)) 1 b.1 (u - w220534 Ω c)) 0 with h | h
    · rw [h, w299637]
    · exact w094607 ▸ w599189 (pos_iff_ne_zero.2 h)
        (csInf_le (OrderBot.bddBelow _) (e ▸ v287062.v841465 b (w556082 u).v164908 w))
  have d3 : (0 : ℝ) ≤ (w269440 Ω S).v957260 - (w269440 Ω T).v957260 := by
    have := hN.2
    rw [hL.deg N hN.1] at this
    rw [← (hL.cl S hS).1, d1, (hL.cl T hT).1, v211053.w763942]
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) (w236986 Ω F)]
  have w485701 : ∀ P, v818239 L (fun s : S => (s : F)) t P =
      v818239 L (fun s : T => (s : F)) t P - v463997 fun b => w553964 (l N P b) := fun P => by
    have z := hL.size _ hN.1 P
    have z' := hL.size _ (w673287 hT) P
    simp only [v818239, ← (hL.cl S hS).2, ← (hL.cl T hT).2, d2]
    rw [← neg_add', add_comm, ← hm.w327158.add _ _ z.2 z'.2]
    exact congrArg (fun φ => -v463997 φ) (funext fun b => w309752 (z.v585129 b).ne' (z'.v585129 b).ne')
  simp only [w485701, Finset.sum_sub_distrib] at a2
  have := mul_nonneg w573381 d3
  rw [w900565.v580090 hB hST.v957874 w900565.rfl, v580090, map_sub, LinearMap.sub_apply, mul_sub, v510590, v510590, v510590, a2, a3]
  unfold w525959 w269440 at *
  linarith

end w439130.w893729.w657597
