module

public import P.M40097
public import P.M03198
public import P.M37909
public import P.M77573
public import P.M44628
public import P.M33908
public import P.M68773

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w983074
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w550373 (hH : v690086.w416668 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : w541013 L, E.v364617 c →
    ∀ (m r₁ r₂ : ℕ) (F F' : ℕ → w263970 L) (n Q : ℕ) [NeZero Q], w192698 E m r₁ r₂ F F' → (∃ e, Q = E.P ^ e) →
      E.v886155 m (r₁ + r₂) Q → E.v886155 m (r₁ + r₂) (Q * E.Υ ^ 2) → E.v886155 m (r₁ + r₂) (Q * E.Υ ^ 4) →
      w668408 E.w E.sc m Q → w668408 E.w E.sc m (Q * E.Υ ^ 2) → ((n + r₂ + 1 : ℕ) : ℝ) ≤ E.Z ^ κ →
      ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (X : ∀ _ : ι, w131897 → w778835 E.w.D Q), Fintype.card ι = n →
        E.w295295 X → E.w039934 F F' (fun _ => (r₁, r₂)) (fun _ => Q) X ≤
          4 * n * (r₁ + 1) * (r₂ + 1) ^ 2 * (3 * (E.Z ^ k)⁻¹) := by
  intro κ k
  obtain ⟨w929975, hA⟩ := w376039 hH κ k
  obtain ⟨w229224, hR⟩ := w555427 hH κ k
  obtain ⟨w930378, hD⟩ := w815037 hH κ k
  obtain ⟨cS, hS⟩ := w920300.w541013.swap hH κ k
  obtain ⟨w010438, hB⟩ := bound hH κ
  refine ⟨max (max w929975 w229224) (max (max w930378 cS) w010438), fun E hE => ?_⟩
  have w129952 : E.v364617 w929975 := w920300.w541013.v364617.mono (le_trans (le_max_left w929975 w229224) (le_max_left _ _)) hE
  have w120792 : E.v364617 w229224 := w920300.w541013.v364617.mono (le_trans (le_max_right w929975 w229224) (le_max_left _ _)) hE
  have w193190 : E.v364617 w930378 :=
    w920300.w541013.v364617.mono (le_trans (le_trans (le_max_left w930378 cS) (le_max_left _ w010438)) (le_max_right _ _)) hE
  have w695223 : E.v364617 cS :=
    w920300.w541013.v364617.mono (le_trans (le_trans (le_max_right w930378 cS) (le_max_left _ w010438)) (le_max_right _ _)) hE
  have w374189 : E.v364617 w010438 := w920300.w541013.v364617.mono (le_trans (le_max_right _ w010438) (le_max_right _ _)) hE
  intro m r₁ r₂ F F' n Q _ w978939 hQ w181020 w225472 w228177 w769255 w269167 hN ι _ _ X hcard hX
  obtain ⟨hm1, w677183, hmn, w347094, w821773, w221389, w146135⟩ := id w978939
  have w522544 : 0 ≤ (E.Z ^ k)⁻¹ := inv_nonneg.mpr (pow_nonneg (by linarith [E.w472339]) k)
  have w088895 : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ),
      Multiset.card (∑ z, ({t z} : Multiset (ℕ × ℕ))) = Fintype.card ν := by
    intro ν _ t
    classical
    have key : ∀ s : Finset ν, Multiset.card (∑ z ∈ s, ({t z} : Multiset (ℕ × ℕ))) = s.card := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp
      · intro a s ha ih
        rw [Finset.sum_insert ha, Multiset.card_add, ih, Finset.card_insert_of_notMem ha, Multiset.card_singleton]
        ring
    rw [key, Finset.card_univ]
  have w163745 : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (z : ν), t z ∈ ∑ z', ({t z'} : Multiset (ℕ × ℕ)) :=
    fun ν _ t z => Multiset.mem_sum.mpr ⟨z, Finset.mem_univ _, Multiset.mem_singleton_self _⟩
  have hPl : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (M : Multiset (ℕ × ℕ)),
      (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M → w920300.w591655.w077896 r₁ r₂ (n + r₂ + 1) M →
        w262670 E m r₁ r₂ t (fun _ => Q) := by
    intro ν _ t M hs hF
    refine ⟨fun z => hF.1 _ ?_, fun _ => w181020, fun _ => w769255⟩
    rw [← hs]
    exact w163745 ν t z
  have w955368 : ∀ (ν : Type) [Fintype ν] (t : ν → ℕ × ℕ) (M : Multiset (ℕ × ℕ)),
      (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M → w920300.w591655.w077896 r₁ r₂ (n + r₂ + 1) M →
        (Fintype.card ν : ℝ) ≤ E.Z ^ κ := by
    intro ν _ t M hs hF
    have h1 : Fintype.card ν ≤ n + r₂ + 1 := by rw [← w088895 ν t, hs]; exact hF.2
    calc (Fintype.card ν : ℝ) ≤ ((n + r₂ + 1 : ℕ) : ℝ) := by exact_mod_cast h1
      _ ≤ E.Z ^ κ := hN
  have w218671 : ∀ (ν : Type) [Fintype ν] [DecidableEq ν] (f : ν → ℕ × ℕ) (a : ν) (b : ℕ × ℕ),
      (∑ z, ({Function.update f a b z} : Multiset (ℕ × ℕ))) + {f a} = (∑ z, ({f z} : Multiset (ℕ × ℕ))) + {b} := by
    intro ν _ _ f a b
    rw [Fintype.sum_eq_add_sum_subtype_ne (fun z => ({Function.update f a b z} : Multiset (ℕ × ℕ))) a,
      Fintype.sum_eq_add_sum_subtype_ne (fun z => ({f z} : Multiset (ℕ × ℕ))) a]
    have hr : (∑ z : {z // z ≠ a}, ({Function.update f a b z.1} : Multiset (ℕ × ℕ))) =
        ∑ z : {z // z ≠ a}, ({f z.1} : Multiset (ℕ × ℕ)) :=
      Finset.sum_congr rfl fun z _ => by rw [Function.update_of_ne z.2]
    simp only [Function.update_self]
    rw [hr]
    abel
  let Val : Multiset (ℕ × ℕ) → Set ℝ := fun M => {v | ∃ (ν : Type) (_ : Fintype ν) (_ : DecidableEq ν)
    (t : ν → ℕ × ℕ) (Y : ∀ _ : ν, w131897 → w778835 E.w.D Q), (∑ z, ({t z} : Multiset (ℕ × ℕ))) = M ∧ E.w295295 Y ∧
      v = E.w039934 F F' t (fun _ => Q) Y}
  have hNe : ∀ M, (Val M).Nonempty := by
    intro M
    refine Multiset.induction_on M ?_ ?_
    · exact ⟨_, Empty, inferInstance, inferInstance, fun z => z.elim, fun z => z.elim, by simp,
        w922328 E _ _, rfl⟩
    · intro a M ih
      obtain ⟨v, ν, _, _, t, Y, hs, hY, -⟩ := ih
      obtain ⟨Y', hY', -⟩ := w599980 E (fun _ => Q) Y hY
      refine ⟨_, Option ν, inferInstance, inferInstance, fun z => Option.elim z a t, Y', ?_, hY', rfl⟩
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, hs, Multiset.singleton_add]
  obtain ⟨C, hC⟩ := hB E w374189 m r₁ r₂ F F' w978939
  have w259668 : ∀ M, w920300.w591655.w077896 r₁ r₂ (n + r₂ + 1) M → BddAbove (Val M) := by
    intro M hF
    refine ⟨C, ?_⟩
    rintro v ⟨ν, _, _, t, Y, hs, hY, rfl⟩
    exact hC t (fun _ => Q) Y (w955368 ν t M hs hF) (hPl ν t M hs hF) hY
  let φ : Multiset (ℕ × ℕ) → ℝ := fun M => sSup (Val M) - sSup (Val 0)
  have hcmp : ∀ A B : Multiset (ℕ × ℕ), w920300.w591655.w077896 r₁ r₂ (n + r₂ + 1) B → ∀ ε : ℝ,
      (∀ v ∈ Val A, ∃ w ∈ Val B, v ≤ w + ε) → φ A ≤ φ B + ε := by
    intro A B w768197 ε h
    have h' : sSup (Val A) ≤ sSup (Val B) + ε := csSup_le (hNe A) fun v w573381 => by
      obtain ⟨w, hw, hvw⟩ := h v w573381
      linarith [le_csSup (w259668 B w768197) hw]
    show sSup (Val A) - sSup (Val 0) ≤ sSup (Val B) - sSup (Val 0) + ε
    linarith
  have w408334 : ∀ (t : ℕ × ℕ) (M : Multiset (ℕ × ℕ)), w920300.w591655.w077896 r₁ r₂ (n + r₂ + 1) (t ::ₘ M) →
      w920300.w591655.w077896 r₁ r₂ (n + r₂ + 1) M := fun t M hF =>
    ⟨fun s hs => hF.1 s (Multiset.mem_cons_of_mem hs), by have := hF.2; rw [Multiset.card_cons] at this; omega⟩
  have w081924 : ∀ M t, w920300.w591655.w077896 r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → φ M ≤ φ (t ::ₘ M) + 3 * (E.Z ^ k)⁻¹ := by
    intro M t hF
    apply hcmp M (t ::ₘ M) hF
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨Y', hY', w855606⟩ := w599980 E (fun _ => Q) Y hY
    have hs' : (∑ z, ({Option.elim z t tt} : Multiset (ℕ × ℕ))) = t ::ₘ M := by
      rw [Fintype.sum_option]
      simp only [Option.elim_none, Option.elim_some, hs, Multiset.singleton_add]
    refine ⟨_, ⟨Option ν, inferInstance, inferInstance, fun z => Option.elim z t tt, Y', hs', hY', rfl⟩, ?_⟩
    have w294601 : (fun z => Y' (some z)) = Y := funext w855606
    subst w294601
    have h : E.w039934 F F' tt (fun _ => Q) (fun z => Y' (some z)) ≤
        E.w039934 F F' (fun z => Option.elim z t tt) (fun _ => Q) Y' + (E.Z ^ k)⁻¹ :=
      hA E w129952 m r₁ r₂ F F' (fun z => Option.elim z t tt) (fun _ => Q) Y'
        (w955368 (Option ν) _ _ hs' hF) w978939 (hPl (Option ν) _ _ hs' hF) hY'
    linarith
  have w035530 : ∀ M t, w920300.w591655.w077896 r₁ r₂ (n + r₂ + 1) (t ::ₘ M) → (t.1 = 0 ∨ t.2 = 0) →
      φ (t ::ₘ M) ≤ φ M + 3 * (E.Z ^ k)⁻¹ := by
    intro M t hF h0
    apply hcmp (t ::ₘ M) M (w408334 t M hF)
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨x, -, hx⟩ := Multiset.mem_sum.mp
      (show t ∈ ∑ z, ({tt z} : Multiset (ℕ × ℕ)) by rw [hs]; exact Multiset.mem_cons_self t M)
    rw [Multiset.mem_singleton] at hx
    have hs' : (∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ))) = M := by
      have h2 := Fintype.sum_eq_add_sum_subtype_ne (fun z => ({tt z} : Multiset (ℕ × ℕ))) x
      rw [hs, ← hx, ← Multiset.singleton_add] at h2
      exact (add_left_cancel h2).symm
    refine ⟨_, ⟨{z // z ≠ x}, inferInstance, inferInstance, fun z => tt z.1, fun z => Y z.1, hs',
      w775027 E (fun _ => Q) Y hY x, rfl⟩, ?_⟩
    have h : E.w039934 F F' tt (fun _ => Q) Y ≤
        E.w039934 F F' (fun z : {z // z ≠ x} => tt z.1) (fun _ => Q) (fun z => Y z.1) + (E.Z ^ k)⁻¹ :=
      hR E w120792 m r₁ r₂ F F' tt (fun _ => Q) Y x (w955368 ν tt _ hs hF) w978939 (hPl ν tt _ hs hF) hY
        (by rw [← hx]; exact h0)
    linarith
  have w053036 : E.Υ ≠ 0 := by
    unfold w920300.w541013.Υ
    exact pow_ne_zero _ (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le (by norm_num) E.w982104))
  have w376242 : Q * E.Υ ^ 2 ≠ 0 := mul_ne_zero (NeZero.ne Q) (pow_ne_zero _ w053036)
  have hswap : ∀ M i j, w920300.w591655.w077896 r₁ r₂ (n + r₂ + 1) ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) →
      φ ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) ≤ φ ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) + 3 * (E.Z ^ k)⁻¹ := by
    intro M i j hF
    have ha := hF.1 _ (Multiset.mem_cons_self _ _)
    have w768197 : w920300.w591655.w077896 r₁ r₂ (n + r₂ + 1) ((i + 1, j) ::ₘ (i, j + 1) ::ₘ M) := by
      have w350689 : i + 1 ≤ r₁ := ha.1
      have w158765 : j + 1 ≤ r₂ := ha.2
      refine ⟨fun s hs => ?_, by have := hF.2; simp only [Multiset.card_cons] at this ⊢; omega⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact ⟨w350689, by show j ≤ r₂; omega⟩
      rcases Multiset.mem_cons.mp hs with rfl | hs
      · exact ⟨by show i ≤ r₁; omega, w158765⟩
      · exact hF.1 s (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs))
    apply hcmp _ _ w768197
    rintro v ⟨ν, _, _, tt, Y, hs, hY, rfl⟩
    obtain ⟨x, -, hx⟩ := Multiset.mem_sum.mp
      (show (i + 1, j + 1) ∈ ∑ z, ({tt z} : Multiset (ℕ × ℕ)) by rw [hs]; exact Multiset.mem_cons_self _ _)
    rw [Multiset.mem_singleton] at hx
    have w220781 : (∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ))) = (i, j) ::ₘ M := by
      have h2 := Fintype.sum_eq_add_sum_subtype_ne (fun z => ({tt z} : Multiset (ℕ × ℕ))) x
      rw [hs, ← hx, ← Multiset.singleton_add] at h2
      exact (add_left_cancel h2).symm
    obtain ⟨⟨y, hyx⟩, -, hy⟩ := Multiset.mem_sum.mp
      (show (i, j) ∈ ∑ z : {z // z ≠ x}, ({tt z.1} : Multiset (ℕ × ℕ)) by rw [w220781]; exact Multiset.mem_cons_self _ _)
    rw [Multiset.mem_singleton] at hy
    have hy' : tt y = (i, j) := hy.symm
    have hxy : x ≠ y := fun h => hyx h.symm
    obtain ⟨q₁, hq₁⟩ : ∃ q₁ : ν → ℕ, q₁ = Function.update (fun _ => Q) x (Q * E.Υ ^ 2) := ⟨_, rfl⟩
    have w383687 : q₁ x = Q * E.Υ ^ 2 := by rw [hq₁, Function.update_self]
    have w009731 : ∀ z, z ≠ x → q₁ z = Q := fun z hz => by rw [hq₁, Function.update_of_ne hz]
    haveI : ∀ z, NeZero (q₁ z) := fun z => ⟨by
      by_cases h : z = x
      · rw [h, w383687]; exact w376242
      · rw [w009731 z h]; exact NeZero.ne Q⟩
    have w989790 := hPl ν tt _ hs hF
    have w016330 : ∀ z, E.v886155 m (r₁ + r₂) (q₁ z) := fun z => by
      by_cases h : z = x
      · rw [h, w383687]; exact w225472
      · rw [w009731 z h]; exact w181020
    have w219736 : ∀ z, w668408 E.w E.sc m (q₁ z) := fun z => by
      by_cases h : z = x
      · rw [h, w383687]; exact w269167
      · rw [w009731 z h]; exact w769255
    have w747167 : w262670 E m r₁ r₂ tt q₁ := ⟨w989790.1, w016330, w219736⟩
    have w856366 := w955368 ν tt _ hs hF
    obtain ⟨Y₁, w019538, h1⟩ := hD E w193190 m r₁ r₂ F F' tt (fun _ => Q) q₁ Y w856366 w978939 w989790 w747167 hY
    obtain ⟨t₂, ht₂⟩ : ∃ t₂ : ν → ℕ × ℕ, t₂ = Function.update (Function.update tt x (i + 1, j)) y (i, j + 1) :=
      ⟨_, rfl⟩
    have h2 := hS E w695223 m r₁ r₂ F F' tt x y i j Q q₁ Y₁ w856366 hm1 w677183 hmn w347094 w821773 w221389 w146135 hxy hx.symm hy'
      w989790.1 hQ w181020 w225472 w228177 w383687 w009731 w219736 w019538
    rw [← ht₂] at h2
    have w662413 : (∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) = (i + 1, j) ::ₘ (i, j + 1) ::ₘ M := by
      have e1 := w218671 ν tt x (i + 1, j)
      have e2 := w218671 ν (Function.update tt x (i + 1, j)) y (i, j + 1)
      rw [Function.update_of_ne hxy.symm, hy', ← ht₂] at e2
      rw [← hx, hs] at e1
      apply add_right_cancel (b := ({(i, j)} : Multiset (ℕ × ℕ)) + {(i + 1, j + 1)})
      calc (∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) + ({(i, j)} + {(i + 1, j + 1)})
          = ((∑ z, ({t₂ z} : Multiset (ℕ × ℕ))) + {(i, j)}) + {(i + 1, j + 1)} := (add_assoc _ _ _).symm
        _ = (∑ z, ({Function.update tt x (i + 1, j) z} : Multiset (ℕ × ℕ))) + {(i, j + 1)} + {(i + 1, j + 1)} := by
          rw [e2]
        _ = ((∑ z, ({Function.update tt x (i + 1, j) z} : Multiset (ℕ × ℕ))) + {(i + 1, j + 1)}) + {(i, j + 1)} :=
          add_right_comm _ _ _
        _ = ((i + 1, j + 1) ::ₘ (i, j) ::ₘ M) + {(i + 1, j)} + {(i, j + 1)} := by rw [e1]
        _ = (i + 1, j) ::ₘ (i, j + 1) ::ₘ M + ({(i, j)} + {(i + 1, j + 1)}) := by
          simp only [← Multiset.singleton_add]
          abel
    have w646323 : w262670 E m r₁ r₂ t₂ (fun _ => Q) := hPl ν t₂ _ w662413 w768197
    have w083136 : w262670 E m r₁ r₂ t₂ q₁ := ⟨w646323.1, w016330, w219736⟩
    obtain ⟨Y₂, w049951, h3⟩ := hD E w193190 m r₁ r₂ F F' t₂ q₁ (fun _ => Q) Y₁ w856366 w978939 w083136 w646323 w019538
    refine ⟨_, ⟨ν, inferInstance, inferInstance, t₂, Y₂, w662413, w049951, rfl⟩, ?_⟩
    linarith
  have w018247 : φ 0 = 0 := sub_self _
  have w890153 := w920300.w591655.w327835 r₁ r₂ n (3 * (E.Z ^ k)⁻¹) (by positivity) φ w018247 w081924 w035530 hswap
  have w022392 : (∑ _z : ι, ({(r₁, r₂)} : Multiset (ℕ × ℕ))) = n • {(r₁, r₂)} := by
    rw [Finset.sum_const, Finset.card_univ, hcard]
  have hFn : w920300.w591655.w077896 r₁ r₂ (n + r₂ + 1) (n • {(r₁, r₂)}) := by
    refine ⟨fun s hs => ?_, ?_⟩
    · rw [← w022392] at hs
      obtain ⟨_, -, hs⟩ := Multiset.mem_sum.mp hs
      rw [Multiset.mem_singleton] at hs
      subst hs
      exact ⟨le_rfl, le_rfl⟩
    · rw [Multiset.card_nsmul, Multiset.card_singleton]
      omega
  have hmem : E.w039934 F F' (fun _ => (r₁, r₂)) (fun _ => Q) X ∈ Val (n • {(r₁, r₂)}) :=
    ⟨ι, inferInstance, inferInstance, _, X, w022392, hX, rfl⟩
  have hle := le_csSup (w259668 _ hFn) hmem
  have w614514 : sSup (Val 0) ≤ 0 := by
    refine csSup_le (hNe 0) ?_
    rintro v ⟨ν, _, _, t, Y, hs, -, rfl⟩
    have h0 : Fintype.card ν = 0 := by rw [← w088895 ν t, hs, Multiset.card_zero]
    haveI : IsEmpty ν := Fintype.card_eq_zero_iff.mp h0
    rw [w077601]
  have w487160 : φ (n • {(r₁, r₂)}) = sSup (Val (n • {(r₁, r₂)})) - sSup (Val 0) := rfl
  linarith

end w920300.w541013.w983074

end
