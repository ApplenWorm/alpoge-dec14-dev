import P.M43977
import P.M87254

set_option autoImplicit false
noncomputable section
namespace w803620.w449964
open IntermediateField GT w955610 w740347.w196953.J Submodule Set Module w803620.w897272
open w848704 (w687479)
theorem w764423 {L S : Type} [Field L] [Field S] {O : ValuationSubring L} {φ : O →+* S} {G : Set L} {b : S} : b ∈ v163401 φ G ↔ ∃ g ∈ G, (g, b) ∈ w779923 φ :=
  ⟨fun ⟨g, m, e⟩ => ⟨g.1, m, w357954.2 ⟨g.2, e⟩⟩, fun ⟨g, m, e⟩ => (w357954.1 e).elim fun h e => ⟨⟨g, h⟩, m, e⟩⟩

theorem w370779 (w676138 : w846000) (w102785 : w866873) (w641148 : w710439) (w790521 : w992987) (w761743 : w942037) (psi : w600981) (w363700 : w148903) {k F K σ β κ : Type} [Field k] [CharZero k] [Field F] [Field K] [Algebra k F]
    [Algebra F K] [Algebra k K] [IsScalarTower k F K] [Algebra w687479 k] [Algebra w687479 F] [IsScalarTower w687479 k F] (w331580 : v021549 w687479 k) (ge : v775441 k K) [Fintype σ] [DecidableEq σ]
    {z : σ → K} {D : σ → Derivation k K K} (f : w387038 z D) {n N : ℕ} (w279451 : Box k F (w392597 D n : Set K) N) [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] {s : β → F} {y : κ → K}
    (w684822 : IsTranscendenceBasis w687479 s) (ty : IsTranscendenceBasis F y) :
    ∃ (S τ : Type) (_ : Field S) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Algebra K S) (_ : Algebra F S) (_ : Algebra w687479 S) (_ : IsScalarTower F K S) (_ : IsScalarTower w687479 F S)
      (ξ : τ → S) (Δ : β ⊕ τ ⊕ κ → Derivation w687479 S S) (a : K), w387038 (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap K S ∘ y))) Δ ∧ a ≠ 0 ∧ ∀ M (x : Fin M → K),
      ∃ Ψ : ℕ → ℕ → Submodule F S, Ab (algebraMap F S ∘ s) Δ (algebraMap K S ∘ x) Ψ ∧ w345090 (Ψ n 0) (algebraMap K S a) ξ N ∧
        (IsEmpty κ → ∀ w, 1 ∈ Ψ w 0 → (∀ i, ξ i ∈ Ψ w 0) → v080436 k K w) ∧
        (w909576 k K → ∃ m, ∀ w c, ∃ θ ≠ 0, ∀ g, algebraMap K S g ∈ Ψ w c → θ * g ∈ span F (w392597 D (w + c * m) : Set K)) := by
  obtain ⟨Ω, L, S, τ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, O, φ, t, z', ξ, w005195, j, a, fr, w317680, hξ, w690286, tt, w553883, un, w592866, lo, hc, hs, hx, hj, hF, w465623, hV, a0, hγ⟩ :=
    w363700 k F K w331580 f.fg ge _ N w279451 β κ s y w684822 ty
  have := w684624 k Ω
  have w963134 : IsTranscendenceBasis Ω (Sum.elim ξ (j ∘ y)) := w580646 w553883.1 tt.isAlgebraic_field (by
    rintro _ ⟨i | i, rfl⟩
    exacts [Subalgebra.algebraMap_mem _ _, Algebra.subset_adjoin ⟨i, rfl⟩]) (by rw [Fintype.card_sum (α := Option β), add_comm])
  obtain ⟨w764856, fL, -⟩ := (w676138 Ω L (v021549.top Ω w690286) _ _ w963134).1
  obtain ⟨D', f', -⟩ := (w676138 k K f.fg _ _ (w398686 w317680 ty)).1
  obtain ⟨c, c0, hc0⟩ := (w761743 k K f.fg σ z D f 0).2.2.1 _ _ D' f'
  have R := rel w790521 ge fr f' fL (by
    rintro (i | i)
    exacts [hξ i, ⟨1, one_ne_zero, 0, by simp⟩])
  have hY : ∀ i, ∃ h, φ ⟨Sum.elim ξ (j ∘ y) i, h⟩ = Sum.elim w005195 (algebraMap K S ∘ y) i := by
    rintro (i | i)
    exacts [hx i, hj _]
  obtain ⟨w225328, w861788⟩ := w410939 w102785 w690286 w553883 w592866 lo hc (s := algebraMap F S ∘ s) hs hY
  obtain ⟨Δ, w373924, -⟩ := (w676138 w687479 S w225328 _ _ w861788).1
  refine ⟨S, τ, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, w005195, Δ, c ^ n * a, w373924, mul_ne_zero (pow_ne_zero _ c0) a0, fun M x => ?_⟩
  obtain ⟨Ψ, w085426, hΨ⟩ := psi Ω L S β (τ ⊕ κ) O φ t _ w764856 (algebraMap F S ∘ s) _ Δ w690286 tt fL w553883 un w592866 lo hc hs hY w373924 F (Fin M) (fun i => ⟨j (x i), (hj (x i)).1⟩) hF.le
  have ex : (φ ∘ fun i => (⟨j (x i), (hj (x i)).1⟩ : O)) = algebraMap K S ∘ x := funext fun i => (hj (x i)).2
  rw [ex] at w085426
  have w256935 : ∀ w c b, b ∈ Ψ w c ↔ ∃ g, w161820 w764856 w (fun O' => ht (j ∘ x) O' ^ c) g ∧ (g, b) ∈ w779923 φ := fun w c b => by
    rw [← SetLike.mem_coe, hΨ, w764423]
    rfl
  have m0 : ∀ w b, b ∈ Ψ w 0 ↔ ∃ g ∈ span Ω (j '' w392597 D' w), (g, b) ∈ w779923 φ := fun w b => by
    simp only [w256935, pow_zero, ← R, w602523]
  have gj : ∀ g, (j g, algebraMap K S g) ∈ w779923 φ := fun g => w357954.2 (hj g)
  refine ⟨Ψ, w085426, ⟨(map_ne_zero _).2 (mul_ne_zero (pow_ne_zero _ c0) a0), fun γ l => ?_⟩, fun _ w h1 h2 => ?_, fun gt => ?_⟩
  · obtain ⟨G, m, e⟩ := w764423.1 (hγ γ l)
    refine (m0 _ _).2 ⟨j (c ^ n) * G, w890713 _ ?_ m, ?_⟩
    · rintro _ ⟨g, p, rfl⟩
      exact subset_span ⟨_, (hc0 n g).1 p, map_mul _ _ _⟩
    · rw [map_mul, mul_assoc]
      exact mul_mem (gj (c ^ n)) e
  · obtain ⟨G, m, e⟩ := (m0 _ _).1 h1
    choose G' m' e' using fun i => (m0 _ _).1 (h2 i)
    have ne : w392597 D' w ≠ ⊥ := fun q => by
      have : G = 0 := by simpa [q] using m
      exact one_ne_zero (w804298 (this ▸ e))
    refine (w761743 k K f.fg _ _ D' f' w).2.2.2.1.2 ⟨ne, w917691 j _ f'.tb (up (φ := φ) (E := K) (fun c b h => ?_) (r' := w005195) (fun i => ?_) w465623) (fun i => v455516 j ne (m' i) m) (by simp)⟩
    · obtain ⟨d, rfl⟩ := hF.ge (w764423.2 ⟨_, ⟨c, rfl⟩, h⟩)
      exact ⟨_, (IsScalarTower.algebraMap_apply F K S d).symm⟩
    · simpa using mul_mem (e' i) (w570629 e one_ne_zero)
  · obtain ⟨m, -, g, w586492, hg⟩ := (w641148 k K f.fg _ _ D' f' _ x).1 gt
    have hg' : w161820 w764856 m (fun O => (ht (j ∘ x) O)⁻¹) (j g) := v798554.2 fun o => by
      rw [R]
      refine subset_span ⟨_, v798554.1 hg o, ?_⟩
      cases o <;> simp
    refine ⟨m, fun w c' => ⟨(c ^ (w + c' * m))⁻¹ * g ^ c', mul_ne_zero (inv_ne_zero (pow_ne_zero _ c0)) (pow_ne_zero _ w586492), fun u p => ?_⟩⟩
    obtain ⟨G, q, e⟩ := (w256935 _ _ _).1 p
    have r := v407508 hg' q
    rw [R] at r
    have e' : (j g ^ c' * G, algebraMap K S (g ^ c' * u)) ∈ w779923 φ := by
      rw [map_mul, ← map_pow]
      exact mul_mem (gj (g ^ c')) e
    rw [mul_assoc]
    refine w890713 _ (fun v p => subset_span ((hc0 _ _).2 ?_)) (v467982 w465623 (hV _ (w764423.2 ⟨_, r, e'⟩)))
    rwa [mul_inv_cancel_left₀ (pow_ne_zero _ c0)]

theorem w440571 : w803620.w041965 := by
  intro w676138 w102785 _ w641148 _ w790521 w761743 psi w059068 w912079 w156433 w363700 k F K _ _ _ _ _ _ _ _ _ _ _ w331580 fg ge σ _ _ z D lam W f w492572 w279451
  classical
  have := w684624 k F
  have w461042 : v021549 k F := by
    obtain ⟨_, _, _, _, _, _, _, _, T, -⟩ := w279451
    exact T.fg
  obtain ⟨β, _, s, w684822⟩ := w897264.w163539 (w331580.trans w461042)
  have := Fintype.ofFinite β
  refine ⟨fun w592866 => ?_, fun gt m m0 d lv w627172 => ?_⟩
  · let y : Empty → K := Empty.elim
    have : Algebra.IsAlgebraic (Algebra.adjoin F (range y)) K := ⟨fun a => by
      obtain ⟨c, rfl⟩ := w592866 a
      exact isAlgebraic_algebraMap (algebraMap F (Algebra.adjoin F (range y)) c)⟩
    have ty : IsTranscendenceBasis F y := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F y (by simp)
    obtain ⟨w157196, w971534, -⟩ := (w676138 F K (v021549.top F fg) _ _ ty).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, w373924, a0, H⟩ := w370779 w676138 w102785 w641148 w790521 w761743 psi w363700 w331580 ge f w279451 w684822 ty
    obtain ⟨Ψ, w085426, w959335, H, -⟩ := H 2 ![1, a]
    have sc : ∀ (u : K) w b, b ∈ Ψ w 0 → algebraMap K S u * b ∈ Ψ w 0 := fun u w b p => by
      obtain ⟨c, rfl⟩ := w592866 u
      rw [← IsScalarTower.algebraMap_apply, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ p
    have sc' : ∀ (u : K) w b, algebraMap K S u * b ∈ Ψ w 0 → u ≠ 0 → b ∈ Ψ w 0 := fun u w b p n => by
      have := sc u⁻¹ _ _ p
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ n, map_one, one_mul] at this
    have w630743 : w707046 w157196 y = 1 := Matrix.det_isEmpty
    have st := w059068 F K S β τ Empty s ξ y w157196 Δ w684822 w971534 w373924 2 ![1, a] Ψ a 1 1 (fun _ => a) y (fun _ => 1) lam W 1 0 0 0 w085426 (by
        rintro _ (rfl | ⟨i, -⟩)
        exacts [⟨0, rfl⟩, i.elim]) (top_le_iff.1 fun u _ => (w592866 u).elim fun c e => e ▸ IntermediateField.algebraMap_mem _ c)
      ⟨⟨one_ne_zero, fun _ => a0⟩, ⟨⟨0, rfl⟩, fun _ => ⟨1, by simp⟩⟩, ⟨by simp, fun i => i.elim⟩⟩ (w630743.trans_ne one_ne_zero) w492572 w959335
      (fun v _ => by simpa using sc v _ _ w085426.one.1)
    have st' : ∀ γ : τ → ℕ, (∀ i, γ i ≤ 1) → ∏ i, ξ i ^ γ i ∈ Ψ (lam + 1) 0 := fun γ l => by
      have := sc' _ _ _ (st γ l 1 (by simp)) (by simp [w553964, w630743, a0, zpow_ne_zero])
      rwa [zero_add] at this
    refine H inferInstance _ (by simpa using st' 0 fun _ => Nat.zero_le _) fun i => ?_
    have := st' (Pi.single i 1) fun j => by rw [Pi.single_apply]; split_ifs <;> simp
    rwa [Finset.prod_eq_single i (fun j _ n => by simp [n]) (by simp), Pi.single_eq_same, pow_one] at this
  · obtain ⟨κ, _, _, y, w157196, w971534, g, w586492, hg⟩ := lv
    obtain rfl : Fintype.card κ = d := by
      rw [← w971534.tb.cardinalMk_eq_trdeg, Cardinal.mk_fintype] at w627172
      exact_mod_cast w627172
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, w373924, a0, H⟩ := w370779 w676138 w102785 w641148 w790521 w761743 psi w363700 w331580 ge f w279451 w684822 w971534.tb
    let e := (Fintype.equivFin (Option κ)).symm
    obtain ⟨M, x, w147498⟩ := w912079 F K w971534.fg κ y w157196 w971534 m m0 a a0 _ (fun i => g * (e i).elim 1 y) fun i => v798554.1 hg _
    obtain ⟨Ψ, w085426, w959335, -, H⟩ := H M x
    obtain ⟨c, hc⟩ := w156433 F K S β τ κ s ξ y w157196 Δ w684822 w971534 w373924 M x Ψ a m _ _ lam W w085426 w147498 w492572 w959335
    obtain ⟨m', H⟩ := H gt
    refine ⟨c * m', fun J => ?_⟩
    obtain ⟨θ, t0, H⟩ := H ((lam + 1) * m * W * J) c
    obtain ⟨T, hT⟩ := (w761743 k K fg σ z D f ((lam + 1) * m * W * J + c * m')).1
    refine v655071 w971534.tb.1 w586492 (mul_ne_zero t0 (pow_ne_zero (m * J) a0)) ⟨T, by rw [← hT, span_span_of_tower]⟩ (U := v657442 F fun i => g * (e i).elim 1 y)
      (fun o => subset_span ⟨e.symm o, by simp⟩) fun u p => ?_
    rw [mul_assoc θ]
    exact H _ (hc J u p)

end w803620.w449964
