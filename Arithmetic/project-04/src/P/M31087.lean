import P.M61470
import P.M93820
import P.M23539

set_option autoImplicit false
noncomputable section
namespace w258468.w840271.C
open IntermediateField Set Submodule w740347.w196953.J w803620.w897272 w803620.w449964
open w803620 (w387038 v021549 w588642 w927134 Box w345090 v775441 ht v163401 w684624 w398686)
open w258468.C (v844034 w608293 w751243 w380270 w049370 pull w526082)
open w848704 (w687479)
theorem w370779 (w363700 : w803620.w148903) (w297448 : w258468.C.w364420) (w993186 : w258468.C.w867926) (w489854 : w258468.C.w032523) (w676138 : w803620.w846000) (w072722 : w803620.w243048) (w102785 : w803620.w866873) {k K M F σ β κ : Type} [Field k] [CharZero k] [Field K] [Field M] [Field F]
    [Algebra k K] [Algebra K M] [Algebra k M] [IsScalarTower k K M] [Algebra k F] [Algebra F M] [IsScalarTower k F M] [Algebra w687479 k] [Algebra w687479 F] [IsScalarTower w687479 k F]
    [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] {z : σ → K} {D : σ → Derivation k K K} {y : M} {E : Option σ → Derivation k M M} (f : w387038 z D)
    (top : adjoin K {y} = ⊤) (w864189 : w387038 (Option.elim · y (algebraMap K M ∘ z)) E) (w331580 : v021549 w687479 k) (ge : v775441 k K) {μ : ValuationSubring K → ℕ} (w379032 : w049370 k μ) {n N : ℕ}
    (w279451 : Box k F (v844034 D μ y n : Set M) N) {s : β → F} {v : κ → M} {w385141 : κ → Derivation F M M} (w684822 : IsTranscendenceBasis w687479 s) (w600593 : w387038 v w385141) :
    ∃ (S τ : Type) (_ : Field S) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Algebra M S) (_ : Algebra F S) (_ : Algebra w687479 S) (_ : IsScalarTower F M S) (_ : IsScalarTower w687479 F S)
      (ξ : τ → S) (Δ : β ⊕ τ ⊕ κ → Derivation w687479 S S) (a c : M), w387038 (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap M S ∘ v))) Δ ∧ a ≠ 0 ∧ (y ^ 2)⁻¹ * c ≠ 0 ∧
      (∀ O, w927134 F O → ∀ m g, w588642 E O m g 1 → w588642 w385141 O m (g * c ^ m) 1) ∧ ∀ p (x : Fin p → M), ∃ Ψ : ℕ → ℕ → Submodule F S,
        w751243 Δ (algebraMap M S ((y ^ 2)⁻¹ * c)) (algebraMap M S ∘ x) Ψ ∧ w345090 (Ψ n 0) (algebraMap M S a) ξ N ∧ (∀ w, ∀ g ∈ v844034 D μ y w, algebraMap M S g ∈ Ψ w 0) ∧
        (IsEmpty κ → ∀ w, (∀ i, ξ i ∈ Ψ w 0) → Algebra.IsAlgebraic (adjoin k (v844034 D μ y w : Set M)) M) ∧
        ∀ w, ∀ q ∈ v844034 D μ y w, (∀ i, q * x i ∈ v844034 D μ y w) → ∀ w' d g, algebraMap M S g ∈ Ψ w' d → q ^ d * g ∈ span F (v844034 D μ y (w' + w * d) : Set M) := by
  obtain ⟨Ω, L, S, τ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, O, φ, t, z', ξ, w005195, j, a, fr, w317680, hξ, w690286, tt, w553883, un, w592866, lo, hc, hs, hx, hj, hF, w465623, hV, a0, hγ⟩ :=
    w363700 k F M w331580 w864189.fg (w281695 f.tb ge top w864189.tb) _ N w279451 β κ s v w684822 w600593.tb
  have := w684624 k Ω
  obtain ⟨w760503, w269027, -⟩ := (w676138 w687479 L w690286 _ _ w553883.1).1
  obtain ⟨c, E', c0, g', tr, tg⟩ := w657628 w676138 w072722 w864189 w317680 w600593 fr tt hξ w269027
  obtain ⟨K', j', fr', w852822, hj', top'⟩ := v121055 j f.tb top fr.1 (g'.tb.1.comp some (Option.some_injective σ))
  obtain ⟨D', f', -⟩ := (w676138 Ω K' (w953822 j' f.fg fr'.1) _ _ w852822).1
  obtain ⟨𝒱, I, w571971, w455039, mU⟩ := w993186 Ω K' L σ _ D' (j y) E' f' top' (by rw [opt j j' hj' y z]; exact g') (pull μ j'.toRingHom)
  have R : ∀ w, v844034 D' (pull μ j'.toRingHom) (j y) w = span Ω (j '' v844034 D μ y w) := v439092 j hj' (fun m => (w297448 k Ω K' K j' ge fr' σ z D D' f f').1 μ m w379032) y
  simp only [R] at mU
  have w774703 : (y ^ 2)⁻¹ * c ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 2 (w864189.tb.1.ne_zero none))) c0
  have hY : ∀ i, ∃ h, φ ⟨Sum.elim ξ (j ∘ v) i, h⟩ = Sum.elim w005195 (algebraMap M S ∘ v) i := by
    rintro (i | i)
    exacts [hx i, hj _]
  obtain ⟨w225328, w861788⟩ := w410939 w102785 w690286 w553883 w592866 lo hc (s := algebraMap F S ∘ s) hs hY
  obtain ⟨Δ, w373924, -⟩ := (w676138 w687479 S w225328 _ _ w861788).1
  refine ⟨S, τ, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, w005195, Δ, a, c, w373924, a0, w774703, tr, fun p x => ?_⟩
  obtain ⟨ε, hε⟩ := w072485 (u := algebraMap Ω L ∘ t) (s := algebraMap F S ∘ s) hs hY
  have gj : ∀ g, (j g, algebraMap M S g) ∈ w779923 φ := fun g => w357954.2 (hj g)
  obtain ⟨hΘ, w872913⟩ : ∃ h, φ ⟨algebraMap Ω L (t none) * ((algebraMap Ω L (t none))⁻¹ * j ((y ^ 2)⁻¹ * c)), h⟩ = algebraMap M S ((y ^ 2)⁻¹ * c) :=
    w357954.1 (by rw [mul_inv_cancel_left₀ un.1]; exact gj _)
  obtain ⟨Ψ, w085426, hΨ⟩ := w489854 L S (Option β ⊕ τ ⊕ κ) (β ⊕ τ ⊕ κ) O φ (Sum.elim (algebraMap Ω L ∘ t) (Sum.elim ξ (j ∘ v))) (Sum.inl none) w760503 ε _ Δ w592866 lo hc w269027 w553883 un hε w373924 𝒱 I ((algebraMap Ω L (t none))⁻¹ * j ((y ^ 2)⁻¹ * c)) (j y) hΘ F (Fin p)
    (fun i => ⟨j (x i), (hj (x i)).1⟩) (fun U m => ⟨w803620.w927134.v105279 (w571971 U m).1, tg U y _ (tt.1.ne_zero none) (w571971 U m).1 (w571971 U m).2⟩) w455039 (w872913.trans_ne ((map_ne_zero _).2 w774703))
    (hF.le.trans (image_mono fun g q U m => by
      obtain ⟨r, q⟩ := q
      rw [← q]
      exact (w571971 U m).1.2 r))
  have ex : (φ ∘ fun i => (⟨j (x i), (hj (x i)).1⟩ : O)) = algebraMap M S ∘ x := funext fun i => (hj (x i)).2
  replace w085426 : w751243 Δ (algebraMap M S ((y ^ 2)⁻¹ * c)) (algebraMap M S ∘ x) Ψ := by rw [← ex, ← w872913]; exact w085426
  have w256935 : ∀ w d b, b ∈ Ψ w d ↔ ∃ g, ((∀ U ∈ 𝒱, U.valuation g ≤ ht (j ∘ x) U ^ d) ∧ I.valuation g ≤ I.valuation (j y) ^ w * ht (j ∘ x) I ^ d) ∧ (g, b) ∈ w779923 φ := fun w d b => by
    rw [← SetLike.mem_coe, hΨ, w764423]
    rfl
  have m0 : ∀ w b, b ∈ Ψ w 0 ↔ ∃ g ∈ span Ω (j '' v844034 D μ y w), (g, b) ∈ w779923 φ := fun w b => by
    simp only [w256935, pow_zero, mul_one, mU, ValuationSubring.valuation_le_one_iff]
  refine ⟨Ψ, w085426, ⟨(map_ne_zero _).2 a0, fun γ l => (m0 _ _).2 (w764423.1 (hγ γ l))⟩, fun w g m => (m0 _ _).2 ⟨j g, subset_span ⟨g, m, rfl⟩, gj g⟩, fun _ w h => ?_, fun w q w087246 w105579 w' d g h => ?_⟩
  · choose G m e' using fun i => (m0 _ _).1 (h i)
    refine w917691 j _ (w398686 w317680 w600593.tb) (up (φ := φ) (E := M) (fun c b h => ?_) e' w465623) (fun i => w342267 (m i)) (by simp)
    obtain ⟨d, rfl⟩ := hF.ge (w764423.2 ⟨_, ⟨c, rfl⟩, h⟩)
    exact ⟨_, (IsScalarTower.algebraMap_apply F M S d).symm⟩
  · obtain ⟨G, ⟨w747348, w583709⟩, e'⟩ := (w256935 _ _ _).1 h
    have p1 := (mU w _).1 (subset_span ⟨q, w087246, rfl⟩)
    have p2 := fun i => (mU w (j q * (j ∘ x) i)).1 (subset_span ⟨_, w105579 i, map_mul _ _ _⟩)
    refine v467982 w465623 (hV _ (w764423.2 ⟨j q ^ d * G, (mU _ _).2 ⟨fun U m => (U.valuation_le_one_iff _).1 ?_, ?_⟩, ?_⟩))
    · exact (w825663 ((U.valuation_le_one_iff _).2 (p1.1 U m)) (fun i => (U.valuation_le_one_iff _).2 ((p2 i).1 U m)) ((w747348 U m).trans_eq (one_mul _).symm)).trans_eq (by rw [one_pow, one_mul])
    · rw [pow_add, pow_mul]
      exact w825663 p1.2 (fun i => (p2 i).2) w583709
    · rw [map_mul, ← map_pow]
      exact mul_mem (gj (q ^ d)) e'
theorem w847778 (w363700 : w803620.w148903) (w297448 : w258468.C.w364420) (w993186 : w258468.C.w867926) (w489854 : w258468.C.w032523) (w072863 : w258468.C.w981201) (w562521 : w258468.C.w786125) (w270796 : w258468.C.w692986) (w907786 : w258468.C.w329354) (w676138 : w803620.w846000) (w072722 : w803620.w243048)
    (w102785 : w803620.w866873) : w258468.C.w280370 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f top w864189 _ μ l F _ _ _ _ w331580 ge _ w379032 lw lam W w492572 w279451
  classical
  have := w684624 k F
  let _ : Algebra w687479 F := ((algebraMap k F).comp (algebraMap w687479 k)).toAlgebra
  have : IsScalarTower w687479 k F := .of_algebraMap_eq fun _ => rfl
  have w461042 : v021549 k F := by
    obtain ⟨_, _, _, _, _, _, _, _, T, -⟩ := w279451
    exact T.fg
  have w524152 := w803620.v021549.top F w864189.fg
  obtain ⟨β, _, s, w684822⟩ := w803620.w897264.w163539 (w331580.trans w461042)
  have := Fintype.ofFinite β
  refine ⟨fun w592866 => ?_, fun ι κ _ _ b g w m m0 hb hh => ?_⟩
  · let v : Empty → M := Empty.elim
    have : Algebra.IsAlgebraic (Algebra.adjoin F (range v)) M := ⟨fun a => by
      obtain ⟨c, rfl⟩ := w592866 a
      exact isAlgebraic_algebraMap (algebraMap F (Algebra.adjoin F (range v)) c)⟩
    obtain ⟨w385141, w600593, -⟩ := (w676138 F M w524152 _ _ (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F v (by simp))).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, c, w373924, a0, w774703, -, H⟩ := w370779 w363700 w297448 w993186 w489854 w676138 w072722 w102785 f top w864189 w331580 ge w379032 w279451 w684822 w600593
    obtain ⟨Ψ, w085426, w959335, -, H, -⟩ := H 0 Fin.elim0
    refine H inferInstance _ fun i => ?_
    obtain ⟨g, w087246, w105579, w358612, w862949⟩ := w023841 rfl w373924 w592866 w774703 w492572 w959335.1 w959335.2 i
    exact w862949 _ (w085426.ext _ 1 g W 1 lam (lam * W) 0 w087246 w492572 rfl 0 (by simp) (by rwa [mul_comm W lam, mul_zero]) w358612)
  · obtain ⟨κ', _, v, w514042⟩ := w803620.w897264.w163539 w524152
    have := Fintype.ofFinite κ'
    obtain ⟨w385141, w600593, -⟩ := (w676138 F M w524152 _ _ w514042).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, c, w373924, a0, w774703, tr, H⟩ := w370779 w363700 w297448 w993186 w489854 w676138 w072722 w102785 f top w864189 w331580 ge w379032 w279451 w684822 w600593
    obtain ⟨N, x, w089329⟩ := w270796 F M w524152 κ' v w385141 w600593 ι κ _ b g m (w562521 F M w524152 κ' v w385141 w600593 ι κ _ b g m m0 w774703 fun O d j h => ⟨fun π u => by
      rw [mul_pow, ← mul_assoc, mul_right_comm]
      exact tr O d _ _ ((hh O d j h).1 π u), fun q => by
      rw [mul_pow, ← mul_assoc]
      exact tr O d _ _ ((hh O d j h).2 q)⟩)
    obtain ⟨Ψ, w085426, w959335, mem, -, H⟩ := H N x
    obtain ⟨d, hd⟩ := w072863 F M S β τ κ' s ξ v w385141 Δ w684822 w600593 w373924 N x Ψ ι κ _ a b g m w lam W w085426 w774703 w089329 (fun i => mem _ _ (hb i)) ⟨w959335.1, fun γ h => w959335.2 γ fun i => (h i).trans (by omega)⟩
    obtain ⟨v1, J₀, -, v2, -⟩ := w907786 k K M σ z D y E f top w864189 μ l w379032 lw
    obtain ⟨w₀, q, q0, w087246, w105579⟩ := den (U := v844034 D μ y) (subset_span ⟨0, le_rfl, 1, subset_span fun O _ π _ => w803620.w622566.2 (by simp), by simp⟩) (fun c c' => (v1 c c').2) v2 x Finset.univ
    refine ⟨w₀ * d, fun J => ⟨q ^ d * a ^ (m * J), mul_ne_zero (pow_ne_zero _ q0) (pow_ne_zero _ a0), fun u h => ?_⟩⟩
    rw [mul_assoc (q ^ d)]
    exact H w₀ q w087246 (fun i => w105579 i (Finset.mem_univ i)) _ d _ (hd J u h)
end w258468.w840271.C
