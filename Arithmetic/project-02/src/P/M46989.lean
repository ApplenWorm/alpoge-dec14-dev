import P.M24986
import P.M24346
import P.M46389

namespace w439130.w906888
open scoped InnerProductSpace
open InnerProductSpace Submodule

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private noncomputable def w776752 (v : E) : E →ₗ[ℝ] E where
  toFun x := x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v
  map_add' x y := by simp only [inner_add_right, add_div, add_smul]; abel
  map_smul' r x := by simp only [inner_smul_right, mul_div_assoc, mul_smul, smul_sub, RingHom.id_apply]

private theorem w590768 (v x : E) : w776752 v x = x - (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v := rfl

private theorem w534834 {v : E} (w573381 : v ≠ 0) (x : E) : ⟪v, w776752 v x⟫_ℝ = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [w590768, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ this, sub_self]

private theorem w892308 {v : E} (w573381 : v ≠ 0) : w776752 v v = 0 := by
  have : ‖v‖ ^ 2 ≠ 0 := by positivity
  rw [w590768, real_inner_self_eq_norm_sq, div_self this, one_smul, sub_self]

private theorem w944994 (v x : E) : x - w776752 v x ∈ ℝ ∙ v := by
  rw [w590768, sub_sub_cancel]
  exact mem_span_singleton.2 ⟨_, rfl⟩

private theorem w154606 {v : E} (w573381 : v ≠ 0) (x : E) : ‖w776752 v x‖ ≤ ‖x‖ := by
  have h0 : ⟪w776752 v x, (⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v⟫_ℝ = 0 := by
    rw [inner_smul_right, real_inner_comm v (w776752 v x), w534834 w573381, mul_zero]
  have h2 := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
  rw [w590768, sub_add_cancel, ← w590768] at h2
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, pow_two, pow_two]
  nlinarith [mul_self_nonneg ‖(⟪v, x⟫_ℝ / ‖v‖ ^ 2) • v‖]

theorem w696612 : w604506 := by
  intro E _ _ d
  induction d with
  | zero => intro b hb; exact ⟨b, hb, rfl, fun i => i.elim0⟩
  | succ d ih =>
    intro b hb
    obtain ⟨v, w263956, w961853, w577425⟩ := w799135 b hb d.succ_pos
    have hprim : ∀ t : ℝ, t • v ∈ span ℤ (Set.range b) → ∃ m : ℤ, t = m := by
      intro t ht
      refine ⟨round t, ?_⟩
      have hw : (t - round t) • v ∈ span ℤ (Set.range b) := by
        rw [sub_smul, Int.cast_smul_eq_zsmul]
        exact sub_mem ht (smul_mem _ _ w263956)
      by_contra w713276
      have h1 := w577425 _ hw (smul_ne_zero (sub_ne_zero.2 w713276) w961853)
      rw [norm_smul, Real.norm_eq_abs] at h1
      have h2 := abs_sub_round t
      have h3 : 0 < ‖v‖ := norm_pos_iff.2 w961853
      nlinarith
    obtain ⟨b', hb', w477261, w878976⟩ := w579249 b hb v w263956 hprim
    rw [← w477261] at w263956 w577425 hprim
    have w523707 : LinearIndependent ℝ fun j : Fin d => w776752 v (b' j.succ) := by
      rw [Fintype.linearIndependent_iff] at hb' ⊢
      intro g hg
      have key := hb' (Fin.cons (-∑ j, g j * (⟪v, b' j.succ⟫_ℝ / ‖v‖ ^ 2)) g : Fin (d + 1) → ℝ) ?_
      · intro j; simpa using key j.succ
      rw [Fin.sum_univ_succ, ← hg]
      simp only [Fin.cons_zero, Fin.cons_succ, w878976, w590768, smul_sub, Finset.sum_sub_distrib,
        Finset.sum_smul, mul_smul, neg_smul]
      abel
    obtain ⟨c', w990449, w643742, w943133⟩ := ih _ w523707
    have w193989 : ∀ x ∈ span ℤ (Set.range b'), w776752 v x ∈ span ℤ (Set.range c') := by
      intro x hx
      rw [w643742]
      induction hx using span_induction with
      | mem y hy =>
        obtain ⟨k, rfl⟩ := hy
        cases k using Fin.cases with
        | zero => rw [w878976, w892308 w961853]; exact zero_mem _
        | succ j => exact subset_span ⟨j, rfl⟩
      | zero => rw [map_zero]; exact zero_mem _
      | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
      | smul n y _ hy => rw [map_zsmul]; exact smul_mem _ n hy
    have hlift : ∀ y ∈ span ℤ (Set.range fun j : Fin d => w776752 v (b' j.succ)),
        ∃ l ∈ span ℤ (Set.range b'), w776752 v l = y := by
      intro y hy
      induction hy using span_induction with
      | mem y hy => obtain ⟨k, rfl⟩ := hy; exact ⟨b' k.succ, subset_span ⟨k.succ, rfl⟩, rfl⟩
      | zero => exact ⟨0, zero_mem _, map_zero _⟩
      | add y z _ _ hy hz =>
        obtain ⟨l, hl, rfl⟩ := hy
        obtain ⟨m, hm, rfl⟩ := hz
        exact ⟨l + m, add_mem hl hm, map_add _ _ _⟩
      | smul n y _ hy =>
        obtain ⟨l, hl, rfl⟩ := hy
        exact ⟨n • l, smul_mem _ n hl, map_zsmul _ _ _⟩
    choose l w717807 w796500 using fun j => hlift (c' j) (w643742 ▸ subset_span ⟨j, rfl⟩)
    obtain ⟨B, hB0, hBs⟩ : ∃ B : Fin (d + 1) → E, B 0 = v ∧ ∀ j, B j.succ = l j :=
      ⟨Fin.cons v l, rfl, fun j => rfl⟩
    have w315855 : span ℤ (Set.range B) = span ℤ (Set.range b') := by
      apply le_antisymm
      · rw [span_le]
        rintro _ ⟨k, rfl⟩
        cases k using Fin.cases with
        | zero => rw [hB0]; exact w263956
        | succ j => rw [hBs]; exact w717807 j
      · intro x hx
        obtain ⟨n, hn⟩ := (mem_span_range_iff_exists_fun ℤ).1 (w193989 x hx)
        have hy : x - ∑ j, n j • l j ∈ span ℤ (Set.range b') :=
          sub_mem hx (sum_mem fun j _ => smul_mem _ _ (w717807 j))
        have hy0 : w776752 v (x - ∑ j, n j • l j) = 0 := by
          simp only [map_sub, map_sum, map_zsmul, w796500, hn, sub_self]
        have hyv : x - ∑ j, n j • l j = (⟪v, x - ∑ j, n j • l j⟫_ℝ / ‖v‖ ^ 2) • v :=
          sub_eq_zero.1 (by rw [← w590768]; exact hy0)
        obtain ⟨m, hm⟩ := hprim _ (hyv ▸ hy)
        have hx' : x = (m : ℝ) • B 0 + ∑ j, n j • B j.succ := by
          simp only [hBs]
          rw [hB0, ← hm, ← hyv, sub_add_cancel]
        rw [hx', Int.cast_smul_eq_zsmul]
        exact add_mem (smul_mem _ _ (subset_span ⟨0, rfl⟩))
          (sum_mem fun j _ => smul_mem _ _ (subset_span ⟨j.succ, rfl⟩))
    have w711618 : LinearIndependent ℝ B := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have w424751 := congrArg (w776752 v) hg
      rw [map_sum, Fin.sum_univ_succ, map_zero] at w424751
      simp only [map_smul, hB0, hBs, w892308 w961853, w796500, smul_zero, zero_add] at w424751
      have hs := Fintype.linearIndependent_iff.1 w990449 _ w424751
      rw [Fin.sum_univ_succ] at hg
      simp only [hB0, hs, zero_smul, Finset.sum_const_zero, add_zero] at hg
      intro k
      cases k using Fin.cases with
      | zero => exact (smul_eq_zero.1 hg).resolve_right w961853
      | succ j => exact hs j
    have w741666 : gramSchmidt ℝ B 0 = v := by rw [← hB0]; exact gramSchmidt_bot ℝ B
    have w015247 : ∀ j, gramSchmidt ℝ B j.succ = gramSchmidt ℝ c' j := by
      intro j
      rw [w269397]
      congr 1
      funext k
      rw [hB0, hBs, ← w590768, w796500]
    refine ⟨B, w711618, w315855.trans w477261, fun i x hx hxS y hy => ?_⟩
    rw [w315855] at hx
    cases i using Fin.cases with
    | zero =>
      have hS : B '' Set.Iio 0 = ∅ := by
        ext z
        simp only [Set.mem_image, Set.mem_Iio, Set.mem_empty_iff_false, iff_false]
        rintro ⟨k, hk, _⟩
        exact absurd hk (by simp)
      rw [hS, span_empty, mem_bot] at hxS hy
      rw [w741666, hy, sub_zero]
      exact w577425 x hx hxS
    | succ j =>
      rw [w015247]
      have w651042 : ℝ ∙ v ≤ span ℝ (B '' Set.Iio j.succ) :=
        (span_singleton_le_iff_mem _ _).2 (subset_span ⟨0, Fin.succ_pos j, hB0⟩)
      have w390249 : ∀ z ∈ span ℝ (B '' Set.Iio j.succ), w776752 v z ∈ span ℝ (c' '' Set.Iio j) := by
        intro z hz
        have hz' := mem_map_of_mem (f := w776752 v) hz
        rw [map_span] at hz'
        refine (span_le.2 ?_) hz'
        rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
        cases k using Fin.cases with
        | zero => rw [hB0, w892308 w961853]; exact zero_mem _
        | succ k => rw [hBs, w796500]; exact subset_span ⟨k, Fin.succ_lt_succ_iff.1 hk, rfl⟩
      have hpre : ∀ z, w776752 v z ∈ span ℝ (c' '' Set.Iio j) → z ∈ span ℝ (B '' Set.Iio j.succ) := by
        intro z hz
        have hT : span ℝ (c' '' Set.Iio j) ≤ (span ℝ (B '' Set.Iio j.succ)).map (w776752 v) := by
          rw [span_le]
          rintro _ ⟨k, hk, rfl⟩
          exact ⟨B k.succ, subset_span ⟨k.succ, Fin.succ_lt_succ_iff.2 hk, rfl⟩, by rw [hBs, w796500]⟩
        obtain ⟨s, hs, w240261⟩ := hT hz
        have hz' : z = s - (s - w776752 v s) + (z - w776752 v z) := by rw [w240261]; abel
        rw [hz']
        exact add_mem (sub_mem hs (w651042 (w944994 v s))) (w651042 (w944994 v z))
      calc ‖gramSchmidt ℝ c' j‖ ≤ ‖w776752 v x - w776752 v y‖ :=
            w943133 j _ (w193989 x hx) (fun h => hxS (hpre x h)) _ (w390249 y hy)
        _ = ‖w776752 v (x - y)‖ := by rw [map_sub]
        _ ≤ ‖x - y‖ := w154606 w961853 _

end w439130.w906888
