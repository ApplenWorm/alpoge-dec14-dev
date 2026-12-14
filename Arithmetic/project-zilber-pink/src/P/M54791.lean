import P.M62907
import P.M23407

set_option autoImplicit false
set_option pp.maxSteps 30
noncomputable section
namespace w581521.w476154.w101995
open w581521.w527224.w408519 Filter Topology
section
variable {C : Type} [NormedField C] [IsUltrametricDist C] (K : Subfield C) {p : ℕ} [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] C]
  (hj : ∀ c, algebraMap ℚ_[p] C c ∈ K)
def w702583 : w342987 p where
  Λ := C
  G := w997872 K
  a := ⟨⟨fun g => AlgEquiv.ofRingEquiv (f := g.1) fun c => g.2.2 _ (hj c), rfl⟩, fun _ _ => rfl⟩
  χ := v157470 K p
  𝒪 := v522024 K
theorem w684822 [IsAlgClosed C] [CharZero C] (odd : 2 < p) (lt : ‖(p : C)‖ < 1) (W : Subring C) (hW : ∀ a ∈ W, a ∈ K ∧ ‖a‖ ≤ 1)
    (hK : ∀ a ∈ K, ‖a‖ < 1 → ‖a‖ ≤ ‖(p : C)‖) (res : ∀ a : C, ‖a‖ ≤ 1 → ∃ b ∈ K, ‖a - b‖ < 1)
    (den : ∀ (a : C) (ε : ℝ), 0 < ε → ∃ b, IsAlgebraic K b ∧ ‖a - b‖ < ε)
    (g1 : ∀ σ : C ≃+* C, (∀ a ∈ K, σ a = a) → ∃ τ : w997872 K, ∀ a, IsAlgebraic K a → τ.1 a = σ a)
    (g2 : ∀ z : ℤ_[p]ˣ, ∃ g : w997872 K, ∀ (i : ℕ) (ζ : C), ζ ^ p ^ i = 1 → g.1 ζ = ζ ^ z.1.appr i)
    (w731638 : ∀ (j : ℕ) (ζ : C), ζ ^ p ^ j = 1 → ∀ x ∈ Subfield.closure (insert ζ K), ‖x‖ ≤ 1 → x ∈ Subring.closure (insert ζ W)) :
    ∃ (ζ : ℕ → C) (A : Subalgebra ℚ_[p] C), (w702583 K hj).w611102 ζ A ∧ ∀ x : C, x ∈ A → IsAlgebraic K x := by
  obtain ⟨ζ, hζ⟩ := w719260 C p
  have w488808 : ∀ a ∈ K, a ∈ algebraicClosure K C := fun a h => IntermediateField.algebraMap_mem _ (⟨a, h⟩ : K)
  let A : Subalgebra ℚ_[p] C := ⟨(algebraicClosure K C).toSubsemiring, fun c => w488808 _ (hj c)⟩
  have w845128 : ∀ x : C, x ∈ A ↔ IsAlgebraic K x := fun _ => mem_algebraicClosure_iff
  have w807418 : Dense (A : Set C) := Metric.dense_iff.2 fun a ε e => (den a ε e).imp fun b h =>
    ⟨mem_ball_iff_norm'.2 h.2, (w845128 b).2 h.1⟩
  have w942729 : ∀ y ∈ A, (∀ g : w997872 K, g.1 y ∈ A) ∧ ∃ N ∈ v522024 K, ∀ g ∈ N, g.1 y = y := fun y hy =>
    ⟨fun g => (w845128 _).2 (((w845128 y).1 hy).algHom (w997872.v784864 g).toAlgHom), (w081397 {y} fun a ha => by
      rw [Finset.mem_singleton.1 ha]; exact (w845128 y).1 hy).imp fun N n => ⟨n.1, fun g hg => n.2 g hg y (Finset.mem_singleton_self _)⟩⟩
  refine ⟨ζ, A, ⟨odd, fun g => g.2.1, fun N h => ?_, w688775, ⟨w807418, w942729⟩,
    fun N h => v072991 lt (fun a ha => ⟨hK a ha, fun a1 => ?_⟩)
      (fun σ s a ha => (g1 σ s).elim fun τ t => (congrArg norm (t a ha)).symm.trans (τ.2.1 a)) h,
    ⟨IsPrimitiveRoot.one_right_iff.1 (hζ 0).1, ?_, fun j => ⟨(hζ j).2, ((hζ j).1.isOfFinOrder (pow_pos hp.1.pos j).ne').norm_eq_one.le,
      fun g => w893713 g j _ (hζ j).1.pow_eq_one⟩⟩, fun x hx fx x1 => ?_⟩, fun x => (w845128 x).1⟩
  · obtain ⟨n1, w570428, w074350⟩ := w123564 h
    exact ⟨n1, w570428, w074350, @w477341 p _ _ _ (v157470 K p) (fun z => (g2 z).imp fun g e => w580768 g z e) N n1 w570428⟩
  · obtain ⟨t, rfl⟩ := IsAlgClosed.exists_pow_nat_eq a hp.1.pos
    have t1 : ‖t‖ ≤ 1 := (pow_le_one_iff_of_nonneg (norm_nonneg _) hp.1.ne_zero).1 ((norm_pow t p).symm.trans_le a1)
    obtain ⟨b, w277002, w747348⟩ := res t t1
    have w583709 : ‖b‖ ≤ 1 := by rw [← sub_sub_cancel t b]; exact v796781 t1 w747348.le
    refine ⟨b, w277002, lt_of_le_of_lt ?_ w747348⟩
    simpa using v038025 (Finset.range p) (fun _ => t) (norm_nonneg _) w583709 fun _ => ⟨t1, le_rfl⟩
  · have := (hζ 1).1
    rw [pow_one] at this
    exact this.geom_sum_eq_zero hp.1.one_lt
  · obtain ⟨j, e⟩ := w262413 g1 (fun j => (hζ j).1) ((w845128 x).1 hx) fx
    refine AddSubgroup.closure_mono ?_ (w853476 W _ (w731638 j _ (hζ j).1.pow_eq_one x e x1))
    rintro _ ⟨c, c1, i, rfl⟩
    exact ⟨c, w488808 c (hW c c1).1, j, i, fun g _ => g.2.2 c (hW c c1).1, (hW c c1).2.trans (Nat.one_le_cast.2 hp.1.pos), rfl⟩
end

def w854751 {p : ℕ} [Fact p.Prime] (_ : w245920.w938593 p) : Type := ℂ
section
variable {p : ℕ} [Fact p.Prime] (u : w245920.w938593 p)
instance : NormedField (w854751 u) := u.v.ν.toNormedField
instance : IsUltrametricDist (w854751 u) := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm u.v.w173738
instance : IsAlgClosed (w854751 u) := Complex.isAlgClosed
instance : CharZero (w854751 u) := inferInstanceAs (CharZero ℂ)
instance : NormedAlgebra ℚ_[p] (w854751 u) := { RingHom.toAlgebra (S := w854751 u) u.j with
  norm_smul_le := fun c x => ((map_mul u.v.ν (u.j c) x).trans (congrArg (· * u.v.ν x) (u.hj c).2)).le }
instance : CompleteSpace (w854751 u) := Metric.complete_of_cauchySeq_tendsto fun x hx =>
  (u.w619158 x (((cauchySeq_iff_tendsto_dist_atTop_0.1 hx).comp (((tendsto_add_atTop_nat 1).prod_atTop tendsto_id).comp
    tendsto_atTop_diagonal)).congr fun i => dist_eq_norm (x (i + 1)) (x i))).imp fun _ h => tendsto_iff_norm_sub_tendsto_zero.2 h.1
end

theorem w397363 : w663842 := fun p _ u odd => by
  obtain ⟨g1, g2, w731638⟩ := w670872 p u
  obtain ⟨ζ, A, a, b⟩ := w684822 (C := w854751 u) u.K (fun c => (u.hj c).1) odd (w891295 u) u.W (fun a => (u.hW a).1)
    (fun a ha h => (u.w420516.1 a ha h).trans_eq u.v.hp.2.symm) u.w420516.2 u.den
    (fun σ h => (g1 σ h).elim fun τ t => ⟨⟨τ, t.1.1, t.1.2.1⟩, t.2⟩) (fun z => (g2 z).elim fun τ t => ⟨⟨τ, t.1.1, t.1.2.1⟩, t.2⟩)
    fun j ζ e => (w731638 j ζ e).1
  exact ⟨w702583 (C := w854751 u) u.K fun c => (u.hj c).1, RingEquiv.refl ℂ, (w997872 (C := w854751 u) u.K).subtype, ζ, A,
    ⟨⟨inferInstanceAs (CompleteSpace (w854751 u)), fun _ => rfl, fun _ => rfl⟩, ⟨Subtype.val_injective, Set.ext fun σ =>
      ⟨fun ⟨g, e⟩ => e ▸ ⟨g.2.1, g.2.2, fun _ e => (Finset.notMem_empty _ e).elim⟩, fun h => ⟨⟨σ, h.1, h.2.1⟩, rfl⟩⟩,
      fun g => ⟨w893713 (C := w854751 u) g, fun _ => rfl⟩⟩,
      fun N ⟨c, c1, _, w915672⟩ => ⟨c, c1, fun g => (w915672 g).trans ⟨fun h => ⟨g.2.1, g.2.2, h⟩, fun h => h.2.2⟩⟩,
      fun c c1 => (w081397 (C := w854751 u) c c1).imp fun N n => ⟨n.1, fun g hg => ⟨g.2.1, g.2.2, n.2 g hg⟩⟩⟩, a, b⟩
theorem w072276 : w232696 := fun _ _ => w397363

end w581521.w476154.w101995
