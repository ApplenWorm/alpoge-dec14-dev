import P.M94889

open w439130.w705092.Order w439130.w705092.v256363

namespace w439130.w705092.w494574.w459383

private lemma w196855 {d : ℕ} (i : Fin d) : gen i * gen i = (1 : Order.v895175 d) :=
  (map_mul (PresentedGroup.mk _) _ _).symm.trans (PresentedGroup.one_of_mem ⟨i, rfl⟩)

private lemma w481939 {d : ℕ} (S : Finset (Fin d)) : v394181 S ∈ v121055 S := by
  unfold v394181 v333374
  refine Subgroup.list_prod_mem _ fun x hx => ?_
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  exact Subgroup.subset_closure ⟨i, by simpa using (List.mem_filter.1 hi).2, rfl⟩

theorem w105716 : w407704 := by
  intro w572563 d V _ _ ε S v hnc
  classical
  have hW := w572563.w631696
  have hC := w572563.chain
  by_contra hno
  have w264725 : ∀ g ∈ v121055 S, ∃ n : ℤ, v809484 ε v g = v809484 ε v (v394181 S ^ n) := by
    intro g hg
    by_contra h
    push Not at h
    exact hno ⟨g, hg, h⟩
  have hinj := ((hC d V ε S v).1 hnc).1
  have hmul : ∀ w g h, v380217 ε w (g * h) = v380217 ε (v380217 ε w g) h ∧
      v809484 ε w (g * h) = v809484 ε w g * v809484 ε (v380217 ε w g) h := fun w g h => ((hW d V ε w).2.2.2.2 g).1 h
  have w313712 : ∀ w, v380217 ε w 1 = w := fun w => (hW d V ε w).2.1
  have w519863 : ∀ w g g', v809484 ε w g = v809484 ε w g' → v380217 ε w g = v380217 ε w g' := by
    intro w g g' h
    rw [← ((hW d V ε w).2.2.2.2 g).2.1, h, ((hW d V ε w).2.2.2.2 g').2.1]
  have w895817 : ∀ w g h (m k : ℤ), v809484 ε w g = v809484 ε w (v394181 S ^ m) →
      v809484 ε (v380217 ε w g) h = v809484 ε (v380217 ε w g) (v394181 S ^ k) →
      v809484 ε w (g * h) = v809484 ε w (v394181 S ^ (m + k)) := by
    intro w g h m k hg hh
    rw [(hmul w g h).2, hg, hh, w519863 w g _ hg, zpow_add, (hmul w _ _).2]
  let O : Finset V := Finset.univ.filter fun w => ∃ a : ℤ, v380217 ε v (v394181 S ^ a) = w
  have hex : ∀ w ∈ O, ∀ g ∈ v121055 S, ∃ m : ℤ, v809484 ε w g = v809484 ε w (v394181 S ^ m) := by
    intro w hw g hg
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    obtain ⟨b, hb⟩ := w264725 (v394181 S ^ a * g) (mul_mem (zpow_mem (w481939 S) a) hg)
    refine ⟨b - a, ?_⟩
    have h2 : v394181 S ^ b = v394181 S ^ a * v394181 S ^ (b - a) := by
      rw [← zpow_add, add_sub_cancel]
    rw [(hmul v _ _).2, h2, (hmul v _ _).2] at hb
    exact mul_left_cancel hb
  have huniq : ∀ w ∈ O, ∀ m k : ℤ, v809484 ε w (v394181 S ^ m) = v809484 ε w (v394181 S ^ k) → m = k := by
    intro w hw m k h
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    have h2 : v809484 ε v (v394181 S ^ (a + m)) = v809484 ε v (v394181 S ^ (a + k)) := by
      rw [zpow_add, zpow_add, (hmul v _ _).2, (hmul v _ _).2, h]
    have h3 : a + m = a + k := hinj h2
    omega
  have hO : ∀ w ∈ O, ∀ g ∈ v121055 S, v380217 ε w g ∈ O := by
    intro w hw g hg
    obtain ⟨m, hm⟩ := hex w hw g hg
    obtain ⟨a, rfl⟩ := (Finset.mem_filter.1 hw).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, a + m, ?_⟩
    rw [w519863 _ g _ hm, zpow_add, (hmul v _ _).1]
  let κ : V → Order.v895175 (d + 2) → ℤ := fun w g =>
    Classical.epsilon fun m : ℤ => v809484 ε w g = v809484 ε w (v394181 S ^ m)
  have hκ : ∀ w ∈ O, ∀ g (m : ℤ), v809484 ε w g = v809484 ε w (v394181 S ^ m) → κ w g = m := by
    intro w hw g m hm
    exact huniq w hw _ _ ((Classical.epsilon_spec (p := fun m : ℤ => v809484 ε w g = v809484 ε w (v394181 S ^ m))
      ⟨m, hm⟩).symm.trans hm)
  have w081924 : ∀ w ∈ O, ∀ g ∈ v121055 S, ∀ h ∈ v121055 S, κ w (g * h) = κ w g + κ (v380217 ε w g) h := by
    intro w hw g hg h hh
    obtain ⟨m, hm⟩ := hex w hw g hg
    obtain ⟨k, hk⟩ := hex _ (hO w hw g hg) h hh
    rw [hκ w hw g m hm, hκ _ (hO w hw g hg) h k hk]
    exact hκ w hw _ _ (w895817 w g h m k hm hk)
  let F : Order.v895175 (d + 2) → ℤ := fun g => ∑ w ∈ O, κ w g
  have w549262 : ∀ g ∈ v121055 S, ∀ h ∈ v121055 S, F (g * h) = F g + F h := by
    intro g hg h hh
    simp only [F]
    rw [Finset.sum_congr rfl fun w hw => w081924 w hw g hg h hh, Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_nbij' (fun w => v380217 ε w g) (fun u => v380217 ε u g⁻¹) (fun w hw => hO w hw g hg)
      (fun u hu => hO u hu g⁻¹ (inv_mem hg))
      (fun w _ => by rw [← (hmul w g g⁻¹).1, mul_inv_cancel, w313712])
      (fun u _ => by rw [← (hmul u g⁻¹ g).1, inv_mul_cancel, w313712]) (fun w _ => rfl)
  have w203289 : F 1 = 0 :=
    Finset.sum_eq_zero fun w hw => hκ w hw 1 0 (by rw [zpow_zero])
  have hF : ∀ g ∈ v121055 S, F g = 0 := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      have hgi : gen i ∈ v121055 S := Subgroup.subset_closure ⟨i, hi, rfl⟩
      have h2 := w549262 _ hgi _ hgi
      rw [w196855, w203289] at h2
      omega
    | one => exact w203289
    | mul x y hx hy ihx ihy => rw [w549262 x hx y hy, ihx, ihy, add_zero]
    | inv x hx ihx =>
      have h2 := w549262 _ (inv_mem hx) _ hx
      rw [inv_mul_cancel, w203289, ihx] at h2
      omega
  have hFc : F (v394181 S) = O.card := by
    simp only [F]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    exact Finset.sum_congr rfl fun w hw => by rw [hκ w hw _ 1 (by rw [zpow_one])]; simp
  have w573381 : v ∈ O := Finset.mem_filter.2 ⟨Finset.mem_univ _, 0, by rw [zpow_zero, w313712]⟩
  have hpos := Finset.card_pos.2 ⟨v, w573381⟩
  rw [hF _ (w481939 S)] at hFc
  omega

end w439130.w705092.w494574.w459383
