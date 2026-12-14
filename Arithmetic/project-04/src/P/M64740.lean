import P.M57935
import P.M76575
set_option autoImplicit false

open MvPolynomial Set IntermediateField GT

namespace w803620.w734342

theorem w789048 (w269440 : w803620.w642110) (w102785 : w803620.w866873) (sub : w803620.w456900) (w384715 : w803620.w860388) {k Ω R L ι ν μ : Type} [Field k] [IsAlgClosed k] [CharZero k]
    [Field Ω] [Field R] [Field L] [Finite ι] [Finite ν] [Finite μ] [Algebra k Ω] [Algebra Ω L] [Algebra k L] [IsScalarTower k Ω L]
    [Algebra Ω R] [Algebra R L] [Algebra k R] [IsScalarTower Ω R L] [IsScalarTower k R L] [IsScalarTower k Ω R]
    (c : ι → Ω) (top : adjoin k (range c) = ⊤) (ξ : ν → L) (e : μ → ν) (η : μ → R) (w603930 : adjoin Ω (range η) = ⊤)
    (hη : ∀ m, algebraMap R L (η m) = ξ (e m)) :
    ∃ s : MvPolynomial ι k, aeval c s ≠ 0 ∧ ∀ (c' : ι → k) (L' : Type) [Field L'] [Algebra k L'] (w005195 : ν → L'), aeval c' s ≠ 0 →
      (∀ Q : MvPolynomial (ι ⊕ ν) k, aeval (Sum.elim (algebraMap Ω L ∘ c) ξ) Q = 0 → aeval (Sum.elim (algebraMap k L' ∘ c') w005195) Q = 0) →
      (∀ x : ν → k, (∀ Q : MvPolynomial (ι ⊕ ν) k, aeval (Sum.elim (algebraMap Ω L ∘ c) ξ) Q = 0 → aeval (Sum.elim c' x) Q = 0) →
        ∀ P : MvPolynomial ν k, aeval w005195 P = 0 → aeval x P = 0) → w909576 k (adjoin k (range (w005195 ∘ e))) → w909576 Ω R := by
  classical
  obtain ⟨Y, hY⟩ := w023148.v072991 η w603930
  obtain ⟨Z, w512847⟩ := w023148.v072991 c top
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite Z
  obtain ⟨s, s0, h⟩ := w023148.pre c top ξ e η hη (Subtype.val : Y → μ) hY.1
  refine ⟨s, s0, fun c' L' _ _ w005195 s1 spec w715738 gt => ?_⟩
  obtain ⟨h0, h1, h2⟩ := h c' L' w005195 s1 spec w715738
  by_cases eq : ∀ i, c i = algebraMap k Ω (c' i)
  · obtain ⟨j, hj⟩ := w023148.lift (w005195 ∘ e) η (h1 eq)
    exact sub k Ω R _ j gt (w023148.v704198 w603930) (w023148.v784864 hY _ fun o => subset_adjoin _ _ (hj _))
  obtain ⟨A, a, w427552, w845128, a0, ia, hA⟩ := w023148.v903378 c c' h0 (not_forall.1 eq)
  obtain ⟨w848696, t, i, d₀, w053395, va⟩ := w269440 k Ω (w023148.v704198 top) Z _ A a w512847 w427552 w845128 a0 ia
  obtain ⟨O, lt, hO, N, U⟩ := h2 w848696 (fun x => w053395 (A.algebraMap_mem x)) (hA w848696 w053395 va)
  have d : w220459 k O (Sum.elim (algebraMap Ω R ∘ t) fun j : Y => η j) (.inl i) :=
    ⟨w023148.v042171 d₀.1 hY, lt _ d₀.2.1, U Z t i d₀.2.2⟩
  have w971688 : v021549 k R := w023148.w638629 (w023148.v704198 top) (w023148.v704198 w603930)
  obtain ⟨w726233, w736026, -, -, -, w398963⟩ := w102785 k R w971688 (Z ⊕ Y) O _ _ d
  obtain ⟨S, _, _, φ, w592866, lo, hc, ev⟩ := w023148.v163401 (σ := μ) w726233.2
  obtain ⟨w427920, w014643⟩ := w398963 S φ (fun o => φ ⟨_, w736026 o.1⟩) w592866 lo hc fun o => ⟨_, rfl⟩
  obtain ⟨j, hj⟩ := w023148.lift (w005195 ∘ e) (fun m => φ ⟨η m, hO m⟩) fun P => (ev η hO P).trans (N P)
  refine w384715 k Ω R S Z Y t _ i O φ (fun o => φ ⟨_, w736026 (.inl o.1)⟩) w971688 d₀.1 d w592866 lo hc (fun o => ⟨_, rfl⟩)
    (sub k _ S _ j gt (w023148.w654096 w427920) (w023148.v784864 w014643 _ ?_))
  rintro ⟨o | o, n⟩
  · have m : φ ⟨_, w736026 (.inl o)⟩ ∈ adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, w736026 (.inl o.1)⟩) :=
      subset_adjoin k _ ⟨⟨o, fun z => n (congrArg _ z)⟩, rfl⟩
    exact IntermediateField.algebraMap_mem _ (⟨_, m⟩ : adjoin k (range fun o : {j // j ≠ i} => φ ⟨_, w736026 (.inl o.1)⟩))
  · exact subset_adjoin _ _ (hj o)

theorem w234396 (w269440 : w803620.w642110) (w102785 : w803620.w866873) (sub : w803620.w456900) (w384715 : w803620.w860388) : w803620.w128749 := by
  intro k _ _ _ L ι ν μ _ _ _ _ _ c ξ e
  obtain ⟨_, _, -⟩ := w023148.w731930 (adjoin k (range c)) (adjoin (adjoin k (range c)) (range (ξ ∘ e)))
  obtain ⟨s, s0, h⟩ := w789048 w269440 w102785 sub w384715 (k := k) (L := L) _ (w023148.gen c) ξ e _
    (w023148.gen (k := adjoin k (range c)) (ξ ∘ e)) fun _ => rfl
  have mem : ∀ {σ M : Type} [Field M] [Algebra k M] (y : σ → M) (P : MvPolynomial σ k), P ∈ w955610.w001567 k y ↔ aeval y P = 0 :=
    fun _ _ => RingHom.mem_ker
  refine ⟨s, fun z => s0 ?_, fun c' L' _ _ w005195 s1 spec w715738 gt => h c' L' w005195 (fun z => s1 ((mem _ _).2 z))
    (fun Q z => (mem _ Q).1 (spec ((mem _ Q).2 z)))
    (fun x hx P z => (mem _ P).1 (w715738 x (fun Q m => (mem _ Q).2 (hx Q ((mem _ Q).1 m))) ((mem _ P).2 z))) gt⟩
  rw [← _root_.map_eq_zero (algebraMap (adjoin k (range c)) L), ← aeval_algebraMap_apply]
  exact (mem _ _).1 z

end w803620.w734342
