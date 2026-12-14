module
public import P.M88359
public import P.M65843

@[expose] public section

noncomputable section
namespace w387988.w897473
open NumberField Module Polynomial IntermediateField w439130.V w439130.V.w618655 w351061 w387988.w233111 Finset
  w075433

theorem w041881 : w788579 := by
  intro hB hV _ G G' w922230 w188411 hMod w648258 F K _ _ _ _ 𝓑 P y g H hS
  classical
  obtain ⟨w864562, hG'⟩ := w922230
  obtain ⟨hlt, -, -, hmono, w252694, w754179, -⟩ := hB G w864562
  have hm : 𝓑.m + 1 ≤ g := by
    have h1 := hS.model.natDegree_eq
    rw [Module.finrank_eq_card_basis 𝓑.ω, Fintype.card_fin] at h1
    rw [← h1]
    exact hS.degree.1
  have hH : 0 ≤ H := by
    have h0 : 0 ≤ v319926 P := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => w552000 _
    exact h0.trans hS.height_le
  have hci : Fintype.card 𝓑.v185394 ≤ g := hS.card_le
  set X := G^[9] g with w836095
  have hGX : ∀ i ≤ 9, G^[i] g ≤ X := fun i hi => hmono i 9 g g hi le_rfl
  have w274140 : 10 ^ 9 ≤ X := (w754179 g).trans (hGX 3 (by norm_num))
  have w494524 : X ^ 10 ≤ G' g :=
    ((w252694 9 g X 10 le_rfl (le_trans (by norm_num) w274140)).2.2.1).trans
      ((hmono 10 99 g g (by norm_num) le_rfl).trans (hG' g))
  have w951172 : G g ≤ X := hGX 1 (by norm_num)
  have w034111 : G (G g) ≤ X := hGX 2 (by norm_num)
  have w536338 : G^[3] g ≤ X := hGX 3 (by norm_num)
  have w626430 : 1 ≤ G^[3] g := le_trans (by norm_num) (w754179 g)
  have w839725 : g < G g := hlt g
  have hX1 : 1 ≤ X := le_trans (by norm_num) w274140
  have w477127 : X ≤ X ^ 10 := Nat.le_self_pow (by norm_num) X
  have w298807 : X ≤ G' g := w477127.trans w494524
  have w375247 : X * (1 + X) ≤ G' g := by
    refine le_trans ?_ w494524
    calc X * (1 + X) ≤ X * (X * X) := Nat.mul_le_mul_left _ (by nlinarith)
      _ = X ^ 3 := by ring
      _ ≤ X ^ 10 := Nat.pow_le_pow_right hX1 (by norm_num)
  have w732275 : (1 : ℝ) ≤ G' g := by exact_mod_cast hX1.trans w298807
  have w121703 : H ≤ G' g * (1 + H) := by nlinarith
  have w341550 : (X : ℝ) * (1 + H) ≤ G' g * (1 + H) := by
    have : (X : ℝ) ≤ G' g := by exact_mod_cast w298807
    nlinarith
  have hM' := hMod F K 𝓑 P y g H hS
  have e1 : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.s a = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * 𝓑.w792852 i := fun a => (hM' a a).1
  have e2 : ∀ a, ∃ c : Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.t ^ 2 * 𝓑.s a =
          ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * 𝓑.w135738 i :=
    fun a => (hM' a a).2.1
  have w694113 : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
      Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.v615937 a b = ∑ l, ∑ i, aeval 𝓑.t (c l i) * 𝓑.ω l * w849192 𝓑.w792852 i :=
    fun a b => (hM' a b).2.2.1
  have w033666 : ∀ a b, ∃ c : Fin (𝓑.m + 1) →
      Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
      (∀ l i, (c l i).natDegree ≤ X ∧ ∀ j, ht ((c l i).coeff j) ≤ X * (1 + H)) ∧
        𝓑.t ^ 6 * 𝓑.v615937 a b =
          ∑ l, ∑ i, aeval 𝓑.t⁻¹ (c l i) * (𝓑.ω l / 𝓑.t ^ 𝓑.d l) * w849192 𝓑.w135738 i :=
    fun a b => (hM' a b).2.2.2
  choose cF hcF using e1
  choose w151872 w906234 using e2
  choose w333408 w673740 using w694113
  choose w751600 w839033 using w033666
  have w846707 : 𝓑.t ≠ 0 := fun h => 𝓑.transcendental (h ▸ isAlgebraic_zero)
  obtain ⟨w428829, w090621⟩ : ∃ f : Option (Fin (𝓑.m + 1)) → K, f = fun i => i.elim 𝓑.t 𝓑.ω := ⟨_, rfl⟩
  obtain ⟨w734278, w942262⟩ : ∃ f : Option (Fin (𝓑.m + 1)) → K,
    f = fun i => i.elim 𝓑.t⁻¹ fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l := ⟨_, rfl⟩
  obtain ⟨w457383, w929725⟩ : ∃ w457383 : Finset K, w457383 = univ.image w428829 ∪ univ.image w734278 := ⟨_, rfl⟩
  obtain ⟨Ξ, w943557⟩ : ∃ Ξ : Finset K, Ξ = (w457383 ∪ w457383.image (· + 1)).filter fun u => 𝓑.D u ≠ 0 := ⟨_, rfl⟩
  have hD1 : ∀ u, 𝓑.D (u + 1) = 𝓑.D u := fun u => by
    rw [map_add, Derivation.map_one_eq_zero, add_zero]
  have w554134 : ∀ u ∈ w457383, 𝓑.D u ≠ 0 → u ∈ Ξ ∧ u + 1 ∈ Ξ := fun u hu hD => by
    subst w943557
    exact ⟨mem_filter.2 ⟨mem_union_left _ hu, hD⟩,
      mem_filter.2 ⟨mem_union_right _ (mem_image_of_mem (· + 1) hu), by rw [hD1]; exact hD⟩⟩
  have w013210 : ∀ i, 𝓑.D (w428829 i) ≠ 0 → w428829 i ∈ Ξ ∧ w428829 i + 1 ∈ Ξ := fun i =>
    w554134 _ (by rw [w929725]; exact mem_union_left _ (mem_image_of_mem w428829 (mem_univ i)))
  have w703215 : ∀ i, 𝓑.D (w734278 i) ≠ 0 → w734278 i ∈ Ξ ∧ w734278 i + 1 ∈ Ξ := fun i =>
    w554134 _ (by rw [w929725]; exact mem_union_right _ (mem_image_of_mem w734278 (mem_univ i)))
  have w608161 : Ξ.card ≤ 4 * (𝓑.m + 2) := by
    have h0 : w457383.card ≤ 2 * (𝓑.m + 2) := by
      rw [w929725]
      refine (card_union_le _ _).trans ?_
      refine (add_le_add card_image_le card_image_le).trans ?_
      simp only [card_univ, Fintype.card_option, Fintype.card_fin]
      omega
    rw [w943557]
    refine (card_filter_le _ _).trans ((card_union_le _ _).trans ?_)
    have := card_image_le (s := w457383) (f := (· + 1))
    omega
  have hg1 : 1 ≤ g := by omega
  have w048693 : g ≤ G g := w839725.le
  have hHG : H ≤ G g * (1 + H) := by
    have : (1 : ℝ) ≤ G g := by exact_mod_cast (show 1 ≤ G g by omega)
    nlinarith
  have w221876 := (w188411 F K P 𝓑.t y 𝓑.D g H hS.model 𝓑.w308399 hS.degree hS.height_le).2
  have hR1 := (w188411 F K P 𝓑.t y 𝓑.D (G g) (G g * (1 + H)) hS.model 𝓑.w308399
    ⟨hS.degree.1.trans w048693, fun i => (hS.degree.2 i).trans w048693⟩ (hS.height_le.trans hHG)).2
  have w022064 : v208099 F 𝓑.t y g H 𝓑.t := w947328 hg1 hH
  have rω : ∀ l, v208099 F 𝓑.t y g H (𝓑.ω l) := fun l => (hS.basis l).1
  have r1 : v208099 F 𝓑.t y (G g) (G g * (1 + H)) 1 := by
    have := (hS.basis 0).1
    rw [𝓑.w692732] at this
    exact w645148 this w048693 hHG
  have w882900 : v208099 F 𝓑.t y g H 𝓑.t⁻¹ := by simpa using w378783 (y := y) w846707 (n := 1) hg1 hH
  have w845738 : ∀ i, v208099 F 𝓑.t y (G g) (G g * (1 + H)) (w428829 i) := by
    subst w090621
    rintro (_ | l)
    · exact w645148 w022064 w048693 hHG
    · exact w645148 (rω l) w048693 hHG
  have hRI : ∀ i, v208099 F 𝓑.t y (G g) (G g * (1 + H)) (w734278 i) := by
    subst w942262
    rintro (_ | l)
    · exact w645148 w882900 w048693 hHG
    · exact (w221876 _ _ (rω l) (w378783 w846707 (hS.w119525 l) hH)).1 _ (.inr (.inl (div_eq_mul_inv _ _)))
  have w362332 : (G (G g) : ℝ) * (1 + G g * (1 + H)) ≤ G' g * (1 + H) := by
    have a1 : (G (G g) : ℝ) ≤ X := by exact_mod_cast w034111
    have a2 : (G g : ℝ) ≤ X := by exact_mod_cast w951172
    have a3 : ((X * (1 + X) : ℕ) : ℝ) ≤ G' g := by exact_mod_cast w375247
    push_cast at a3
    have w966046 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    calc (G (G g) : ℝ) * (1 + G g * (1 + H)) ≤ X * (1 + X * (1 + H)) := by gcongr
      _ ≤ X * (1 + X) * (1 + H) := by nlinarith [mul_nonneg w966046 hH]
      _ ≤ G' g * (1 + H) := by gcongr
  have w865956 : ∀ u ∈ Ξ, 𝓑.D u ≠ 0 ∧ v208099 F 𝓑.t y (G' g) (G' g * (1 + H)) u := by
    intro u hu
    rw [w943557, mem_filter] at hu
    refine ⟨hu.2, ?_⟩
    have hbase : ∀ v ∈ w457383, v208099 F 𝓑.t y (G g) (G g * (1 + H)) v := by
      intro v w573381
      rw [w929725, mem_union, mem_image, mem_image] at w573381
      rcases w573381 with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩
      exacts [w845738 i, hRI i]
    rcases mem_union.1 hu.1 with w573381 | w573381
    · exact w645148 (hbase u w573381) (w951172.trans w298807)
        (by have : (G g : ℝ) ≤ G' g := by exact_mod_cast w951172.trans w298807
            nlinarith)
    · obtain ⟨v, hv', rfl⟩ := mem_image.1 w573381
      exact w645148 ((hR1 v 1 (hbase v hv') r1).1 (v + 1) (.inl rfl)) (w034111.trans w298807) w362332
  obtain ⟨Q, hQ⟩ : ∃ Q : Finset F[X], Q =
      (univ.image fun x : Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1) =>
        𝓑.table x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.v185394 × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) => cF x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.v185394 × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) => w151872 x.1 x.2.1 x.2.2) ∪
      (univ.image fun x : 𝓑.v185394 × 𝓑.v185394 × Fin (𝓑.m + 1) ×
        (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
          w333408 x.1 x.2.1 x.2.2.1 x.2.2.2) ∪
      (univ.image fun x : 𝓑.v185394 × 𝓑.v185394 × Fin (𝓑.m + 1) ×
        (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
          w751600 x.1 x.2.1 x.2.2.1 x.2.2.2) := ⟨_, rfl⟩
  have w869645 : ∀ l l' a, 𝓑.table l l' a ∈ Q := fun l l' a => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inl (.inl ⟨(l, l', a), rfl⟩)))
  have hQF : ∀ a l i, cF a l i ∈ Q := fun a l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inl (.inr ⟨(a, l, i), rfl⟩)))
  have w687786 : ∀ a l i, w151872 a l i ∈ Q := fun a l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inl (.inr ⟨(a, l, i), rfl⟩))
  have hQW : ∀ a b l i, w333408 a b l i ∈ Q := fun a b l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inl (.inr ⟨(a, b, l, i), rfl⟩)
  have w905575 : ∀ a b l i, w751600 a b l i ∈ Q := fun a b l i => by
    rw [hQ]; simp only [mem_union, mem_image, mem_univ, true_and]
    exact .inr ⟨(a, b, l, i), rfl⟩
  have hQp : ∀ p ∈ Q, p.natDegree ≤ X + 2 * g ∧ ∀ j, ht (p.coeff j) ≤ G' g * (1 + H) := by
    intro p hp
    rw [hQ] at hp
    simp only [mem_union, mem_image, mem_univ, true_and] at hp
    rcases hp with (((⟨x, rfl⟩ | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩) | ⟨x, rfl⟩
    · refine ⟨?_, fun j => (hS.table _ _ _ j).trans w121703⟩
      by_cases h0 : 𝓑.table x.1 x.2.1 x.2.2 = 0
      · rw [h0, natDegree_zero]; omega
      · have := 𝓑.w495396 _ _ _ h0
        have := hS.w119525 x.1
        have := hS.w119525 x.2.1
        omega
    · exact ⟨((hcF _).1 _ _).1.trans (by omega), fun j => (((hcF _).1 _ _).2 j).trans w341550⟩
    · exact ⟨((w906234 _).1 _ _).1.trans (by omega), fun j => (((w906234 _).1 _ _).2 j).trans w341550⟩
    · exact ⟨((w673740 _ _).1 _ _).1.trans (by omega), fun j => (((w673740 _ _).1 _ _).2 j).trans w341550⟩
    · exact ⟨((w839033 _ _).1 _ _).1.trans (by omega), fun j => (((w839033 _ _).1 _ _).2 j).trans w341550⟩
  have w290392 : 𝓑.m + 1 + 1 ≤ X := by omega
  have w964511 : 𝓑.m + 1 ≤ X := by omega
  have w562137 : Fintype.card 𝓑.v185394 ≤ X := by omega
  have w940895 : Q.card ≤ 5 * X ^ 6 := by
    have w713293 : X ^ 3 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
    have w567820 : X ^ 4 ≤ X ^ 6 := Nat.pow_le_pow_right hX1 (by norm_num)
    have c1 : (univ.image fun x : Fin (𝓑.m + 1) × Fin (𝓑.m + 1) × Fin (𝓑.m + 1) =>
        𝓑.table x.1 x.2.1 x.2.2).card ≤ X ^ 6 := by
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
      calc (𝓑.m + 1) * ((𝓑.m + 1) * (𝓑.m + 1)) ≤ X * (X * X) := by gcongr
        _ = X ^ 3 := by ring
        _ ≤ X ^ 6 := w713293
    have c2 : ∀ f : 𝓑.v185394 → Fin (𝓑.m + 1) → Option (Fin (𝓑.m + 1)) → F[X],
        (univ.image fun x : 𝓑.v185394 × Fin (𝓑.m + 1) × Option (Fin (𝓑.m + 1)) =>
          f x.1 x.2.1 x.2.2).card ≤ X ^ 6 := by
      intro f
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      calc Fintype.card 𝓑.v185394 * ((𝓑.m + 1) * (𝓑.m + 1 + 1)) ≤ X * (X * X) := by gcongr
        _ = X ^ 3 := by ring
        _ ≤ X ^ 6 := w713293
    have w915672 : ∀ f : 𝓑.v185394 → 𝓑.v185394 → Fin (𝓑.m + 1) →
        Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) → F[X],
        (univ.image fun x : 𝓑.v185394 × 𝓑.v185394 × Fin (𝓑.m + 1) ×
          (Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1)) × Option (Fin (𝓑.m + 1))) =>
            f x.1 x.2.1 x.2.2.1 x.2.2.2).card ≤ X ^ 6 := by
      intro f
      refine card_image_le.trans ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
      calc Fintype.card 𝓑.v185394 * (Fintype.card 𝓑.v185394 * ((𝓑.m + 1) *
            ((𝓑.m + 1 + 1) * ((𝓑.m + 1 + 1) * (𝓑.m + 1 + 1))))) ≤
            X * (X * (X * (X * (X * X)))) := by gcongr
        _ = X ^ 6 := by ring
    rw [hQ]
    have hU : ∀ s t : Finset F[X], (s ∪ t).card ≤ s.card + t.card := fun s t => card_union_le s t
    refine (hU _ _).trans ?_
    refine (Nat.add_le_add_right (hU _ _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (hU _ _) _) _).trans ?_
    refine (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (hU _ _) _) _)
      _).trans ?_
    have := c2 cF
    have := c2 w151872
    have := w915672 w333408
    have := w915672 w751600
    omega
  obtain ⟨S, w677583⟩ : ∃ S : Finset F, S =
      Q.biUnion fun p => ((range (X + 2 * g + 1)).image p.coeff).filter (· ≠ 0) := ⟨_, rfl⟩
  have w279961 : S.card ≤ Q.card * (X + 2 * g + 1) := by
    rw [w677583]
    refine card_biUnion_le.trans ?_
    refine (Finset.sum_le_card_nsmul _ _ (X + 2 * g + 1) fun p _ => ?_).trans (by simp)
    exact (card_filter_le _ _).trans (card_image_le.trans (by simp))
  have hSp : ∀ c ∈ S, c ≠ 0 ∧ ht c ≤ G' g * (1 + H) := by
    intro c hc
    rw [w677583, mem_biUnion] at hc
    obtain ⟨p, hp, hc⟩ := hc
    rw [mem_filter, mem_image] at hc
    obtain ⟨⟨j, -, rfl⟩, hc0⟩ := hc
    exact ⟨hc0, (hQp p hp).2 j⟩
  have w429428 : ∀ (w : AbsoluteValue F ℝ) (ν : ℝ), 0 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∀ p ∈ Q, ∀ j,
      w (p.coeff j) ≤ ν := by
    intro w ν hν w789863 p hp j
    by_cases h0 : p.coeff j = 0
    · rw [h0, map_zero]; exact hν
    by_cases hj : j ≤ X + 2 * g
    · refine w789863 _ ?_
      rw [w677583, mem_biUnion]
      exact ⟨p, hp, mem_filter.2 ⟨mem_image.2 ⟨j, mem_range.2 (by omega), rfl⟩, h0⟩⟩
    · exact absurd (coeff_eq_zero_of_natDegree_lt (by have := (hQp p hp).1; omega)) h0
  have hcard : Ξ.card + S.card ≤ G' g := by
    refine le_trans ?_ w494524
    have h7 : X ≤ X ^ 7 := Nat.le_self_pow (by norm_num) X
    have h3 : 24 ≤ X ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left w274140 3)
    have w128852 : 24 * X ^ 7 ≤ X ^ 3 * X ^ 7 := Nat.mul_le_mul_right _ h3
    have hS' : S.card ≤ 5 * X ^ 6 * (4 * X) :=
      w279961.trans (Nat.mul_le_mul w940895 (by omega))
    have e1 : 5 * X ^ 6 * (4 * X) = 20 * X ^ 7 := by ring
    have e2 : X ^ 10 = X ^ 3 * X ^ 7 := by ring
    rw [e1] at hS'
    rw [e2]
    omega
  refine ⟨Ξ, S, hcard, w865956, hSp, ?_⟩
  intro O H' hP w993585 w
  obtain ⟨w886360, -, w403388⟩ := hP
  have hO : w484265 O := (hV F K).1 O
  have w686547 : 𝓑.t ∈ O.1 := (w403388 _ (.inl rfl)).1
  have w124650 : ∀ l, 𝓑.ω l ∈ O.1 := fun l => (w403388 _ (.inr (.inr (.inl ⟨l, rfl⟩)))).1
  have w924089 : ∀ l, 𝓑.dual l ∈ O.1 := fun l => (w403388 _ (.inr (.inr (.inr ⟨l, rfl⟩)))).1
  have w290170 : ∀ a, 𝓑.s a ∈ O.1 := fun a => mul_mem (pow_mem w686547 _) (w924089 _)
  have w214008 : ∀ a b, 𝓑.v615937 a b ∈ O.1 := fun a b =>
    sub_mem (mul_mem (w290170 a) (w886360 _ (w290170 b))) (mul_mem (w290170 b) (w886360 _ (w290170 a)))
  have w003712 := w648258 F K 𝓑 P y g H hS O w
  have hN : (𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g ≤ G' g := by
    refine le_trans ?_ w494524
    have h5 : 2 ≤ X ^ 5 := le_trans (by norm_num) (Nat.pow_le_pow_left w274140 5)
    calc (𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g
        ≤ X * (X * ((2 * X) * X * 1)) * X := by gcongr; omega
      _ = 2 * X ^ 5 := by ring
      _ ≤ X ^ 5 * X ^ 5 := Nat.mul_le_mul_right _ h5
      _ = X ^ 10 := by ring
  have w354342 : 1 + G^[3] g + G^[3] g ≤ G' g := by
    have w004267 : 3 * X ≤ X ^ 9 * X :=
      Nat.mul_le_mul_right _ (le_trans (by norm_num) (Nat.pow_le_pow_left w274140 9))
    have e : X ^ 10 = X ^ 9 * X := by ring
    omega
  have hsplit : ∀ ν : ℝ, 1 ≤ ν → (∀ c ∈ S, w c ≤ ν) → ∃ gen : Option (Fin (𝓑.m + 1)) → K,
      (∀ i, 𝓑.D (gen i) ≠ 0 → gen i ∈ Ξ ∧ gen i + 1 ∈ Ξ) ∧ ∃ i, 𝓑.D (gen i) ≠ 0 ∧
      (∀ a, w326854 w ((𝓑.m + 1) * ((𝓑.m + 1 + 1) * ((X + 1) * G^[3] g * 1)) * G^[3] g)
        (v080867 O (𝓑.s a)) (ν ^ (1 + G^[3] g + G^[3] g) * w (v080867 O (𝓑.D (gen i) / gen i)))) ∧
      (ν = 1 → IsNonarchimedean w → ∃ u, (u = gen i ∨ u = gen i + 1) ∧ w (v080867 O u) = 1 ∧
        𝓑.D u = 𝓑.D (gen i) ∧ ∀ a b, w (v080867 O (𝓑.s a)) ≤ w (v080867 O (𝓑.D u)) ∧
          w (v080867 O (𝓑.v615937 a b)) ≤ w (v080867 O (𝓑.D u)) ^ 3) := by
    intro ν hν w789863
    have w221587 : (0 : ℝ) ≤ ν := zero_le_one.trans hν
    have w129428 := w429428 w ν w221587 w789863
    have w597861 := w003712 ν hν (fun l l' a j => w129428 _ (w869645 l l' a) j) w686547 w124650
    have w228033 : (1 : ℝ) ≤ ν ^ G^[3] g := one_le_pow₀ hν
    by_cases w038255 : w (v080867 O 𝓑.t) ≤ 1
    · have hDF : ∀ i, 𝓑.D (w428829 i) = 𝓑.w792852 i := by
        subst w090621
        rintro (_ | l)
        · exact 𝓑.w308399
        · rfl
      have hgen : ∀ i, w428829 i ∈ O.1 ∧ 𝓑.D (w428829 i) ∈ O.1 ∧
          w326854 w (G^[3] g) (v080867 O (w428829 i)) (ν ^ G^[3] g) := by
        subst w090621
        rintro (_ | l)
        · refine ⟨w686547, ?_, w957239 w w038255 w626430 w228033⟩
          change 𝓑.D 𝓑.t ∈ O.1
          rw [𝓑.w308399]
          exact one_mem _
        · exact ⟨w124650 l, w886360 _ (w124650 l), w597861.1 w038255 l⟩
      obtain ⟨i, w793388, h1, h2⟩ := w816044 𝓑 hO w hν (n := X) w686547 w038255 (one_mem _)
        (by rw [w958109 hO]; exact one_ne_zero) 𝓑.ω (fun l => ⟨w124650 l, w597861.1 w038255 l⟩) w428829
        𝓑.w792852 hgen
        (fun i => ⟨hDF i ▸ (hgen i).2.1, by rw [w958109 hO, map_one, one_mul, hDF]⟩)
        ⟨none, by rw [hDF]; change v080867 O 1 ≠ 0; rw [w958109 hO]; exact one_ne_zero⟩
        (fun i hD => w993585 _ (w013210 i hD).1) w290170 w214008
        (fun a => ⟨cF a, fun l i => ⟨((hcF a).1 l i).1, w129428 _ (hQF a l i)⟩,
          by rw [one_mul]; exact (hcF a).2⟩)
        (fun a b => ⟨w333408 a b, fun l i => ⟨((w673740 a b).1 l i).1, w129428 _ (hQW a b l i)⟩,
          by rw [one_pow, one_mul]; exact (w673740 a b).2⟩)
      exact ⟨w428829, w013210, i, w793388, h1, h2⟩
    · have w833424 : 1 < w (v080867 O 𝓑.t) := lt_of_not_ge w038255
      have htv : v080867 O 𝓑.t ≠ 0 := fun h => by rw [h, map_zero] at w833424; linarith
      obtain ⟨w962842, w304003⟩ := w196657 hO w686547 htv
      have hxw : w (v080867 O 𝓑.t⁻¹) ≤ 1 := by
        rw [w304003, map_inv₀]
        exact inv_le_one_of_one_le₀ w833424.le
      have w578394 : ∀ l, 𝓑.ω l / 𝓑.t ^ 𝓑.d l ∈ O.1 := fun l => by
        rw [div_eq_mul_inv, ← inv_pow]
        exact mul_mem (w124650 l) (pow_mem w962842 _)
      have w219030 : 𝓑.t ^ 2 * 𝓑.D 𝓑.t⁻¹ = algebraMap F K (-1) := by
        rw [Derivation.leibniz_inv, 𝓑.w308399, smul_eq_mul, mul_one, map_neg, map_one, mul_neg,
          ← mul_pow, mul_inv_cancel₀ w846707, one_pow]
      have w660710 : v080867 O (𝓑.t ^ 2) * v080867 O (𝓑.D 𝓑.t⁻¹) = -1 := by
        rw [← w289981 hO (pow_mem w686547 2) (w886360 _ w962842), w219030, w118507 hO]
      have hgen : ∀ i, w734278 i ∈ O.1 ∧ 𝓑.D (w734278 i) ∈ O.1 ∧
          w326854 w (G^[3] g) (v080867 O (w734278 i)) (ν ^ G^[3] g) := by
        subst w942262
        rintro (_ | l)
        · exact ⟨w962842, w886360 _ w962842, w957239 w hxw w626430 w228033⟩
        · exact ⟨w578394 l, w886360 _ (w578394 l), w597861.2 w833424.le l⟩
      have w573381 : ∀ i, 𝓑.w135738 i ∈ O.1 ∧
          w (v080867 O (𝓑.w135738 i)) = w (v080867 O (𝓑.t ^ 2)) * w (v080867 O (𝓑.D (w734278 i))) := by
        subst w942262
        rintro (_ | l)
        · refine ⟨one_mem _, ?_⟩
          change w (v080867 O 1) = w (v080867 O (𝓑.t ^ 2)) * w (v080867 O (𝓑.D 𝓑.t⁻¹))
          rw [← map_mul, w660710, w958109 hO]
          simp
        · refine ⟨mul_mem (pow_mem w686547 2) (w886360 _ (w578394 l)), ?_⟩
          change w (v080867 O (𝓑.t ^ 2 * 𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l))) =
            w (v080867 O (𝓑.t ^ 2)) * w (v080867 O (𝓑.D (𝓑.ω l / 𝓑.t ^ 𝓑.d l)))
          rw [w289981 hO (pow_mem w686547 2) (w886360 _ (w578394 l)), map_mul]
      have hpos : ∃ i, v080867 O (𝓑.D (w734278 i)) ≠ 0 := ⟨none, by
        subst w942262
        change v080867 O (𝓑.D 𝓑.t⁻¹) ≠ 0
        intro h
        rw [h, mul_zero] at w660710
        norm_num at w660710⟩
      obtain ⟨i, w793388, h1, h2⟩ := w816044 𝓑 hO w hν (n := X) w962842 hxw (pow_mem w686547 2)
        (by rw [w797314 hO w686547]; exact pow_ne_zero _ htv) (fun l => 𝓑.ω l / 𝓑.t ^ 𝓑.d l)
        (fun l => ⟨w578394 l, w597861.2 w833424.le l⟩) w734278 𝓑.w135738 hgen w573381 hpos
        (fun i hD => w993585 _ (w703215 i hD).1) w290170 w214008
        (fun a => ⟨w151872 a, fun l i => ⟨((w906234 a).1 l i).1, w129428 _ (w687786 a l i)⟩, (w906234 a).2⟩)
        (fun a b => ⟨w751600 a b, fun l i => ⟨((w839033 a b).1 l i).1, w129428 _ (w905575 a b l i)⟩,
          by rw [← pow_mul]; exact (w839033 a b).2⟩)
      exact ⟨w734278, w703215, i, w793388, h1, h2⟩
  refine ⟨fun ν hν w789863 => ?_, fun hw hS1 => ?_⟩
  · obtain ⟨gen, hmem, i, w793388, h1, -⟩ := hsplit ν hν w789863
    refine ⟨gen i, (hmem i w793388).1, fun a => w764530 w (h1 a) hN ?_
      (mul_nonneg (pow_nonneg (zero_le_one.trans hν) _) (w.nonneg _))⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hν w354342) (w.nonneg _)
  · obtain ⟨gen, hmem, i, w793388, -, h2⟩ := hsplit 1 le_rfl hS1
    obtain ⟨u, hu, hu1, -, hb⟩ := h2 rfl hw
    refine ⟨u, ?_, hu1, hb⟩
    rcases hu with rfl | rfl
    exacts [(hmem i w793388).1, (hmem i w793388).2]

end w387988.w897473
