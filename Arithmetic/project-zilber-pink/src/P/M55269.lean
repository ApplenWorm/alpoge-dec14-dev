import P.M31208

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem w007641 (hR : w771037) {n : ℕ} {κ : Fin n → ℂ} (h : AlgebraicIndependent ℚ κ) :
    v857391 F.w340002 (fun o : Option (Fin n) => o.elim 1 κ) = n := by
  have w253539 : (fun o : Option (Fin n) => o.elim 1 κ) ≠ 0 := fun e => one_ne_zero (congrFun e none)
  have f := (hR _ _ F.w340002 _ _ w253539 w253539).1 none one_ne_zero
  refine le_antisymm ?_ ((f n).2 ⟨some, ?_⟩)
  · by_contra hn
    obtain ⟨j, hj⟩ := (f (n + 1)).1 (by omega)
    have w674330 : Function.Injective j := fun a b e => hj.injective (by simp only [e])
    obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card j).2 ⟨w674330, by simp⟩).2 none
    exact hj.transcendental i (by simp only [hi, Option.elim, div_one]; exact isAlgebraic_one)
  · have : AlgebraicIndependent F.w340002 κ := h.algebraicClosure
    simpa using this

theorem w880196 (G : w486896) (l : w326116) (k : w582045) (b : w920562) : w303248 := by
  intro g
  refine w143928.mono (b.w043067 g) ?_
  rintro M hM ⟨c, 𝒯, hg⟩ r 𝔲 D n w036708 D' κ hu w456038 K w w475049 w824431 w353047 hw
  choose ρ hρ using w124897 (r := r) (n := n)
  choose ι w842246 ι2 using w782537 (r := r) n
  have tm : ∀ (E : Subfield ℂ), (∀ j, κ j ∈ E) → ∀ (k : ℕ) (o : w570889 (r + n)),
      ∏ j, ex ((v821038 o (Fin.natAdd r j) : ℂ) * (w k j * v821038 o (Fin.natAdd r j)) / 2) ∈ E := fun E hE k o =>
    prod_mem fun j _ => by
      rcases w276701 o (Fin.natAdd r j) with h | h
      · simp [h, ex]
      · simp only [h, Rat.cast_one, one_mul, mul_one, hw]; exact add_mem (hE j) (natCast_mem E k)
  have w382937 : ∀ T ∈ w982834 g r, ∀ w : Fin n → ℂ, v602423 T w ∈ w982834 g (r + n) := fun T hT w =>
    (w949853 l (w234461 l (v597811 r n) hT).1 (isSymm_diagonal _)).1
  refine ⟨fun k => ⟨fun i => (ρ i.1, i.2), _, fun i => tm K w824431 k i.1, fun T hT => ⟨w382937 T hT _, fun i =>
    w889847 l b.hB1 hT (w k) (hρ i.1) i.2⟩⟩, fun T hT => ?_⟩
  let E : Fin n → w599178 (r + n) ℚ := fun j => single (Fin.natAdd r j) (Fin.natAdd r j) 1
  have w544493 : ∀ w : Fin n → ℂ, diagonal (Fin.addCases (fun _ => 0) w) = ∑ j, w j • v708981 (w343542 (E j)) := fun w => by
    ext a a'
    simp only [E, v708981, w343542, Matrix.sum_apply, Matrix.smul_apply, map_apply, single_apply, diagonal_apply, smul_eq_mul]
    induction a using Fin.addCases with
    | left a => simp [(w394704 _ _).symm]
    | right a =>
      rw [Finset.sum_eq_single a (fun j _ h => by simp [h]) (by simp)]
      by_cases h : Fin.natAdd r a = a'
      · subst h; simp
      · simp [h]
  have w864189 : Module.finrank ℚ (Submodule.span ℚ (Set.range E)) = n := by
    rw [finrank_span_eq_card, Fintype.card_fin]
    refine Fintype.linearIndependent_iff.2 fun a e i => ?_
    have := congrFun (congrFun e (Fin.natAdd r i)) (Fin.natAdd r i)
    simpa [E, Matrix.sum_apply, single_apply] using this
  have w392112 : ∀ S ∈ Submodule.span ℚ (Set.range E), S.IsSymm ∧ v597811 r n * S * (v597811 r n)ᵀ = 0 := fun S hS => by
    refine Submodule.span_induction (p := fun S _ => S.IsSymm ∧ v597811 r n * S * (v597811 r n)ᵀ = 0) ?_ (by simp)
      (fun _ _ _ _ x y => ⟨x.1.add y.1, by rw [Matrix.mul_add, Matrix.add_mul, x.2, y.2, add_zero]⟩)
      (fun a _ _ x => ⟨x.1.smul a, by rw [Matrix.mul_smul, Matrix.smul_mul, x.2, smul_zero]⟩) hS
    rintro _ ⟨j, rfl⟩
    refine ⟨transpose_single _ _ _, ?_⟩
    rw [w474470 (w916847 n)]; ext a a'; simp [E, single_apply, (w394704 _ _).symm]
  obtain ⟨p1, p2, w042049, w182631⟩ := w234461 l (v597811 r n) hT
  have w160042 := (((l.w556812 g r).2.2 T hT).2.2.2.2.2 𝔲 D.symm).1
  refine ⟨fun k' => ⟨?_, ?_⟩, ?_⟩
  · have hX := w382937 T hT (w k')
    obtain ⟨c₀, h₀⟩ := ((b.w860498 g r M c 𝒯 hg).off T hT).2 none
    have w253539 : (fun o : Option (Fin n) => o.elim 1 κ) ≠ 0 := fun e => one_ne_zero (congrFun e none)
    have w809595 : ∀ j, κ j ∈ w397363 F.w340002 (D'.θ (v602423 T (w k'))) := fun j => by
      let o : w570889 (r + n) := some ⟨(Fin.natAdd r j, Fin.natAdd r j), le_rfl⟩
      have v1 : ∀ i, v821038 o (Fin.castAdd n i) = v821038 none i := fun i => by simp [o, v821038, w394704]
      have := w694924 D' F.w340002 hX (β := Finsupp.single (o, c₀) 1) (β' := Finsupp.single (none, c₀) 1)
        ⟨by simp, fun S' hS' => by
          obtain ⟨S, -, rfl⟩ := (hu S').1 hS'
          rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), w695911 (w916847 n), w695911 (w916847 n)]
          simp only [v1]; rfl⟩
      simp only [w544947, Finsupp.prod_single_index, pow_zero, pow_one] at this
      rw [w889847 l b.hB1 hT _ v1, w889847 l b.hB1 hT _ (o₁ := none) (fun _ => rfl), mul_div_mul_left _ _ h₀,
        Finset.prod_eq_single j (fun j' _ h => by simp [o, v821038, h, ex]) (by simp)] at this
      have e1 : v821038 o (Fin.natAdd r j) = 1 := by simp [o, v821038]
      simp only [e1, Rat.cast_one, one_mul, mul_one, hw] at this
      simp only [v821038, Option.elim, Rat.cast_zero, zero_mul, zero_div, ex, mul_zero, Complex.exp_zero,
        Finset.prod_const_one, div_one] at this
      simpa using sub_mem this (natCast_mem _ k')
    have w258636 : ∀ E : Subfield ℂ, (∀ j, κ j ∈ E) → ∀ o o' : Option (Fin n), (o.elim 1 κ / o'.elim 1 κ : ℂ) ∈ E :=
      fun E hE o o' => div_mem (by cases o; exacts [one_mem E, hE _]) (by cases o'; exacts [one_mem E, hE _])
    generalize hK₀ : w397363 F.w340002 (fun o : Option (Fin n) => o.elim 1 κ) = K₀
    have w269957 : ∀ j, κ j ∈ K₀ := fun j => by
      have := w589352 F.w340002 (fun o : Option (Fin n) => o.elim 1 κ) none (some j)
      rw [hK₀] at this; simpa using this
    have w692547 : K₀ ≤ K := by
      rw [← hK₀]
      exact sup_le (w374978 K) (Subfield.closure_le.2 (by rintro _ ⟨o, o', rfl⟩; exact w258636 K w824431 _ _))
    have r1 := (k.hRK _ _ F.w340002 _ _ w253539 (D'.v164908 hX)).2.1
    have r2 := (k.hRK _ _ F.w340002 _ _ (D'.v164908 hX) w253539).2.2.1.1 fun o o' => w119619 (w258636 _ w809595 _ _)
    have w080042 : v857391 K₀ (D.θ T) ≤ v857391 K₀ (D'.θ (v602423 T (w k'))) := w604793 k.hRK (D'.v164908 hX) (D.v164908 hT) fun i i' => by
      have := w694924 D' K₀ hX (w269490 (fun x => (ι x.1, x.2)) (fun S' hS' => by
        obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
        exact ⟨S, hS, fun x => by rw [w695911 (w916847 n)]; simp only [w842246]⟩) (D.hom i' i))
      have e : ∀ x : w247873 g r M, co M (v602423 T (w k')) (ι x.1, x.2) = co M T x := fun x => by
        rw [w889847 l b.hB1 hT _ (w842246 x.1)]; simp [ι2, ex]
      simp only [w660983, e] at this
      exact w119619 this
    have w773159 : v857391 K₀ (D'.θ (v602423 T (w k'))) ≤ v857391 K₀ (D.θ T) := w604793 k.hRK (D.v164908 hT) (D'.v164908 hX) fun i i' => by
      have := w694924 D K₀ hT (w269490 (fun x => (ρ x.1, x.2)) (fun S hS =>
        ⟨_, (hu _).2 ⟨S, hS, rfl⟩, fun x => by rw [w695911 (w916847 n)]; simp only [hρ]⟩) (D'.hom i' i))
      have e : co M (v602423 T (w k')) = fun x => co M T (ρ x.1, x.2) * _ := funext fun x => w889847 l b.hB1 hT _ (hρ x.1) x.2
      have w975244 : ∀ β, w544947 (fun x : w247873 g (r + n) M => ∏ j, ex ((v821038 x.1 (Fin.natAdd r j) : ℂ) *
          (w k' j * v821038 x.1 (Fin.natAdd r j)) / 2)) β ∈ w397363 K₀ (D.θ T) := fun β =>
        prod_mem fun x _ => pow_mem ((le_sup_left : _ ≤ w397363 K₀ _) (tm K₀ w269957 k' x.1)) _
      simp only [w660983] at this
      refine w119619 ?_
      change w544947 _ _ / w544947 _ _ ∈ _
      rw [e, w674439, w674439, mul_div_mul_comm]
      exact mul_mem this (div_mem (w975244 _) (w975244 _))
    have w126696 := ((k.hRK _ _ K₀ _ _ (D.v164908 hT) (D.v164908 hT)).2.2.2 K w692547).2 fun t ht =>
      w532189 (Subfield.closure_le.2 (Set.range_subset_iff.2 w269957)) (w353047 t ht)
    have w884570 : D'.w627172 (v602423 T (w k')) = v857391 F.w340002 (D'.θ (v602423 T (w k'))) :=
      (((b.w946606 g (r + n) M c 𝒯 hg w036708 D').2.1 F.w340002).2.2 _ hX).2.2.1 inferInstance
    rw [w007641 k.hRK w456038, hK₀] at r1
    omega
  · obtain ⟨-, w087246, -, -, w105579⟩ := (l.w735422 g r (r + n) (v597811 r n)).1 T hT
    obtain ⟨w358612, -, w862949⟩ := w105579 _ (w160042.w831843 l)
    have w343697 := w862949 ⊥ ((w061898 bot_le).trans le_sup_right) (by simp)
    obtain ⟨-, u1, w780697, w991243⟩ := ((l.w556812 g (r + n)).2.2 _ p1).2.2.2.2.2 _ fun S hS => (w392112 S hS).1
    obtain ⟨s1, s2⟩ := ((l.w077218 g (r + n) _ _ u1).2.2.2.1 _ w358612).2.2.2.2 fun A hA => w182339 l _ (w358612.2.1 A hA)
    have w971503 : w668408 (v482476 g (Submodule.span ℚ (Set.range E)) ⊔ v132842 (v597811 r n) (w240665 𝔲 T)) (pull (v597811 r n) T) :=
      ((l.w556812 g (r + n)).2.2 _ p1).1.up (w087246.le.trans ((w868578 _ le_sup_left).trans le_sup_right)) s1.2.1
    have w643057 : w668408 _ (v602423 T (w k')) := w971503.w784722.1 (w208748 le_sup_left _ (by
      rw [w991243]
      refine ⟨_, ?_, rfl⟩
      rw [w544493]
      exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨E j, Submodule.subset_span ⟨j, rfl⟩, by ext; simp [v708981, w343542]⟩)))
    have m1 := w177861 (sup_le (w643057.w731507 l) (le_trans (fun A hA => by
      obtain ⟨S', hS', rfl⟩ := ((l.w057649 g (r + n)).2.2.1 w036708 A).1 hA
      obtain ⟨S, hS, rfl⟩ := (hu S').1 hS'
      exact LieSubalgebra.subset_lieSpan ⟨0, 0, 0, S, (le_sup_right : _ ≤ w240665 𝔲 T)
        (((l.w057649 g r).2.2.1 𝔲 _).2 ⟨S, hS, rfl⟩), by rw [Matrix.zero_mul]⟩) le_sup_right) :
          w240665 w036708 (v602423 T (w k')) ≤ _) (v602423 T (w k'))
    have w066881 := w971503.w796677 l w643057
    rw [w780697, w864189] at s2
    exact m1.trans (w066881.le.trans (by omega))
  · obtain ⟨k', hk⟩ := w208618 G l p1 D'.symm E (w288368 w456038 hw) fun k => by rw [← w544493]; exact isSymm_diagonal _
    rw [← w544493] at hk
    have hX := w382937 T hT (w k')
    obtain ⟨c1, c2, w915672, w905775⟩ := w949853 l p1 (isSymm_diagonal (Fin.addCases (fun _ => 0) (w k')))
    have back : pull (v597811 r n)ᵀ (v602423 T (w k')) = T := by
      have e1 : w343542 (v597811 r n)ᵀ = (w343542 (v597811 r n))ᵀ := rfl
      have e2 : v708981 (w343542 (v597811 r n))ᵀ = (v708981 (w343542 (v597811 r n)))ᵀ := rfl
      have w694113 : (diagonal (Fin.addCases (fun _ => 0) (w k')) : w300491 (r + n)).submatrix (Fin.castAdd n) (Fin.castAdd n) = 0 := by
        ext a a'; simp [diagonal_apply]
      rw [pull, v602423, c2, w915672, w905775, p2, w042049, w182631, e1, e2, transpose_transpose, Matrix.mul_assoc (w340883 T), w643562 (w237582 n),
        Matrix.mul_one, Matrix.mul_add, Matrix.add_mul, w184195 (w877748 n), w474470 (w877748 n), w694113, add_zero]
      exact ((l.w176739 g r).1 T hT).1
    obtain ⟨-, w087246, -, -, w105579⟩ := (l.w735422 g (r + n) r (v597811 r n)ᵀ).1 _ hX
    have w862949 := (w105579 _ ((((l.w556812 g (r + n)).2.2 _ hX).2.2.2.2.2 w036708 D'.symm).1.w831843 l)).2.2 _ hk fun S hS => (w392112 S hS).2
    rw [back] at w087246 w862949
    have m1 := w177861 (sup_le (w087246.le.trans (w868578 _ le_sup_left)) (fun A hA => by
      obtain ⟨S, hS, rfl⟩ := ((l.w057649 g r).2.2.1 𝔲 A).1 hA
      exact LieSubalgebra.subset_lieSpan ⟨0, 0, 0, _, (le_sup_right : _ ≤ w240665 w036708 _)
        (((l.w057649 g (r + n)).2.2.1 w036708 _).2 ⟨_, (hu _).2 ⟨S, hS, rfl⟩, rfl⟩), by
          rw [Matrix.zero_mul, transpose_transpose, w184195 (w916847 n)]⟩) :
          w240665 𝔲 T ≤ v132842 (v597811 r n)ᵀ (w240665 w036708 (v602423 T (w k')))) T
    rw [w864189] at w862949
    exact ⟨k', (Nat.add_le_add_right m1 n).trans w862949⟩
end w228282
