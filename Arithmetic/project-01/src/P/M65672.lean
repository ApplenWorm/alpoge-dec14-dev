import P.M20782
import P.M20595

noncomputable section

open MvPolynomial w341306
open w341306.w973823 (w488775 w668042 w667821 w061649)

namespace w675311
namespace w973823
variable {k E : Type} [Field k] [Algebra k ℂ] [Field E] [Algebra k E] {s N n d p : ℕ}

theorem w488702 (tb : w416430) {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (F : w572068 s N A) :
    w910061 f (w553143 d F) = w553143 d (map f F) := by
  obtain ⟨⟨e, -, he⟩, -⟩ := tb s N d
  exact _root_.funext fun β => MvPolynomial.ext _ _ fun α => (coeff_map _ _ _).trans (by rw [he, he, coeff_map])

theorem v668078 (w582664 : w800738) (ib : w896426) {a₀ b₀ : ℕ} {c : ℝ} {θ : v821188 N (v167553 s N d)}
    (w656176 : w869881 n d a₀ b₀ c θ) (e : w711835 s N (N - (n + 1)) d) (l : Fin e.t) (A : Subalgebra k E) [Algebra.FiniteType k A]
    (δ : Fin p → Derivation k E E) (δ' : Fin p → Derivation k A A) (hδ : ∀ i (a : A), (δ' i a : E) = δ i a) (G : w572068 s N A)
    (hG : w294144 d G) (w002935 : w128340 n d a₀ b₀ (w553143 d G)) (G₀ : w572068 s N E) (e0 : map (A.val : A →+* E) G = G₀)
    (h0 : w080660 G₀ (e.φ l) ≠ 0) :
    w488775 A (v034202 d θ δ' G) fun O w m => (∀ α, G₀.coeff α ∈ O) → O.valuation (w080660 G₀ (e.φ l)) = 1 →
      ∃ α : Fin p → v973332 s N →₀ ℕ, O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (G₀.coeff (α b))).det ^ m := by
  classical
  obtain ⟨a, a', B, hB⟩ := ib s N n d a₀ b₀ p c θ e w656176
  replace hB := fun φ R => hB k A δ' G φ l R hG w002935
  replace hG : G.support ⊆ w141595 s N d := hG
  generalize w141595 s N d = S at hB hG
  have w573381 : w080660 G₀ (e.φ l) = (w080660 G (e.φ l) : A) := e0 ▸ ((w582664 s N A G).2.2.2.2.2.1 E (A.val : A →+* E)).2.2.2.1 _
  have hc : ∀ α, G₀.coeff α = (G.coeff α : A) := fun α => e0 ▸ coeff_map _ _ _
  obtain ⟨u, u0, u1⟩ : ∃ u : Option S → A, u none = 1 ∧ ∀ α, u (some α) = G.coeff α :=
    ⟨fun o => o.elim 1 fun α => G.coeff α, rfl, fun _ => rfl⟩
  obtain ⟨μ, hμ⟩ : ∃ μ : (Fin p → S) → A, ∀ α, μ α = (Matrix.of fun i j => δ' i (G.coeff (α j).1)).det :=
    ⟨_, fun _ => rfl⟩
  refine ⟨Option S × (Fin p → S), inferInstance, fun x => u x.1 ^ a * μ x.2, w080660 G (e.φ l) ^ a',
    ⟨pow_ne_zero _ fun h => h0 (by rw [w573381, h]; rfl), max B 0, fun φ => ?_⟩, ?_⟩
  · obtain ⟨o, -, ho⟩ := Finset.exists_max_image Finset.univ (fun o => ‖φ (u o)‖) Finset.univ_nonempty
    have h1 := hB φ ‖φ (u o)‖ (by simpa [u0] using ho none (Finset.mem_univ _)) (fun α => by
      by_cases h : α ∈ S
      · have := ho (some ⟨α, h⟩) (Finset.mem_univ _)
        rw [u1] at this
        exact this
      · rw [notMem_support_iff.1 fun h' => h (hG h'), map_zero, norm_zero]
        exact norm_nonneg _)
    rw [mul_assoc] at h1
    refine h1.trans (mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _))
    rw [Fintype.sum_prod_type]
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (f := fun o => ∑ α, ‖φ (u o ^ a * μ α)‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ o))
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← hμ, map_mul, map_pow, norm_mul, norm_pow]
    ring
  · rintro O w m ⟨o, α⟩ h hO h1
    refine ⟨fun b => α b, ?_⟩
    have e1 : (μ α : E) = (Matrix.of fun b a => δ a (G₀.coeff (α b))).det := by
      rw [hμ, ← Matrix.det_transpose (Matrix.of fun b a => δ a (G₀.coeff (α b)))]
      refine (w668042 (A.val : A →+* E) _).trans (congrArg Matrix.det ?_)
      ext i j
      exact (hδ _ _).trans (congrArg (δ i) (hc _).symm)
    have e2 : O.valuation (u o : E) ≤ 1 := (O.valuation_le_one_iff _).2 (by
      cases o with
      | none => rw [u0]; exact O.one_mem
      | some β => rw [u1, ← hc]; exact hO _)
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, map_mul, map_pow] at h
    rw [← w573381, h1, one_pow, one_pow, mul_one, e1] at h
    exact h.trans (pow_le_pow_left' (mul_le_of_le_one_left' (pow_le_one' e2 a)) m)

end w973823

theorem w318231 : w566127 → w629461 → w341306.w752521 → w341306.v240138 → v939668 → w196174 → w896426 → w115538 →
    w341306.w874441 → w217964 → Core := by
  intro w537204 w221971 w015032 st w613781 pi ib w246440 w384715 w169351 s N n d a₀ b₀ c θ 𝒞 w656176 p k E J _ _ _ _ _ τ δ F h hp fg tb hδ hP inj
  classical
  have : CharZero k := (algebraMap k ℂ).charZero
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have w582664 := w537204.w547636
  obtain ⟨e⟩ := w221971 s N (N - (n + 1)) d
  obtain ⟨hF, w002935, -⟩ := 𝒞.basic E F hP
  obtain ⟨w819361, f₇, h₇⟩ := w246440 s N n d a₀ b₀ p c θ k E F w656176 w002935
  obtain ⟨w999275, w040727, h₈⟩ := 𝒞.inj p k E F δ hP fun v Y w573381 => by
    have ap : ∀ x, (∑ a, v a • δ a : Derivation k E E) x = ∑ a, v a * δ a x := fun x => by
      have := map_sum (Derivation.coeFnAddMonoidHom : Derivation k E E →+ E → E) (fun a => v a • δ a) Finset.univ
      exact (congrFun this x).trans (Finset.sum_apply _ _ _)
    funext b
    have := ap (τ b)
    rw [inj _ Y w573381] at this
    simpa [hδ] using this.symm
  obtain ⟨w254427, w486242, h₉⟩ := w537204.w780749 N n d a₀ b₀ E _ _ w002935
  choose T f hT' using fun j => w537204.w780749 N n d a₀ b₀ E _ _ (𝒞.basic E _ (𝒞.move E F (h j) hP)).2.1
  obtain ⟨q, A', ε, D, z, lc, w511153⟩ := w384715 k E p τ w819361 fg tb f₇
  have ex : ∀ (D : Derivation k E E) x, D x = ∑ a, D (τ a) * δ a x := fun D x =>
    (((w015032 k E).2.2 E).2 p τ δ tb hδ D x).trans (Finset.sum_congr rfl fun a _ => mul_comm _ _)
  choose g hg using fun ν => (lc ν).1.1
  obtain ⟨A, w427552, fr, hT, δ', w472162⟩ := st k E (Fin p) ((⋃ ν, (g ν : Set E)) ∪ (Set.range fun ν => (ε ν)⁻¹) ∪
    (Set.range fun x : Fin q × Fin p × Fin p => D x.1 x.2.1 (τ x.2.2)) ∪ Set.range τ ∪ F.coeffs ∪
    (Set.range fun x : J × Fin N × Fin N => (h x.1).val x.2.1 x.2.2) ∪
    (Set.range fun x : J × Fin N × Fin N => ((h x.1)⁻¹).val x.2.1 x.2.2) ∪ w999275 ∪ w254427 ∪ ⋃ j, T j) δ fg
    ((((((((((Set.finite_iUnion fun ν => (g ν).finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_range _)).union F.coeffs.finite_toSet).union (Set.finite_range _)).union (Set.finite_range _)).union
      w040727).union w486242).union (Set.finite_iUnion f))
  simp only [Set.union_subset_iff, Set.range_subset_iff, Set.iUnion_subset_iff] at hT
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨t1, t2⟩, w823203⟩, w748634⟩, w874698⟩, w673434⟩, w105799⟩, t8⟩, t9⟩, t10⟩ := hT
  have : Algebra.FiniteType k A := (Subalgebra.fg_iff_finiteType A).1 w427552
  obtain ⟨F', w772004⟩ := (mem_range_map_iff_coeffs_subset (f := (A.val : A →+* E)) (x := F)).2 fun x hx => ⟨⟨x, w874698 hx⟩, rfl⟩
  have hF' : w294144 d F' := fun α hα => hF (by
    rwa [← w772004, support_map_of_injective F' (f := (A.val : A →+* E)) Subtype.val_injective])
  have w650965 : w128340 n d a₀ b₀ (w553143 d F') := h₉ A (A.val : A →+* E) _ Subtype.val_injective (fun x hx => ⟨⟨x, t9 hx⟩, rfl⟩)
    ((w973823.w488702 w537204.w553143 _ _).trans (congrArg _ w772004))
  choose h' w766643 using fun j => w061649 A (h j) (fun a b => w673434 (j, a, b)) fun a b => w105799 (j, a, b)
  have key : ∀ j : Fin q ⊕ {x : J × Fin e.t // w080660 (w547636 (h x.1).val F) (e.φ x.2) ≠ 0}, w488775 A (v034202 d θ δ' F') (j.elim
      (fun ν O w m => (∀ a ∈ A' ν, a ∈ O) → O.valuation (Matrix.of fun b i => D ν b (z ν i) / z ν i).det = 1 →
        O.valuation w ≤ O.valuation (Matrix.of fun b a => δ a (z ν b) / z ν b).det ^ m)
      fun x O w m => (∀ α, (w547636 (h x.1.1).val F).coeff α ∈ O) → O.valuation (w080660 (w547636 (h x.1.1).val F) (e.φ x.1.2)) = 1 →
        ∃ α : Fin p → v973332 s N →₀ ℕ, O.valuation w ≤
          O.valuation (Matrix.of fun b a => δ a ((w547636 (h x.1.1).val F).coeff (α b))).det ^ m) := by
    rintro (ν | ⟨⟨j, l⟩, hx⟩)
    · obtain ⟨q', y, B, hy, hB⟩ := h₇ (A' ν) A (ε ν) (D ν) δ' (Matrix.of fun b a => ⟨_, w823203 (ν, b, a)⟩) F' (lc ν).1
        (hg ν ▸ Algebra.adjoin_le (t1 ν)) (t2 ν) w772004 fun b x => (ex _ _).trans
          (Finset.sum_congr rfl fun a _ => by rw [w472162]; rfl)
      have w644468 : (Matrix.of fun b i => D ν b (z ν i) / z ν i).det =
          ((Matrix.of fun b a => (⟨_, w823203 (ν, b, a)⟩ : A)).det : A) * (Matrix.of fun b a => δ a (z ν b) / z ν b).det := by
        rw [← Matrix.det_transpose (Matrix.of fun b a => δ a (z ν b) / z ν b)]
        refine Eq.trans ?_ (congrArg (· * _) (w668042 (A.val : A →+* E) _).symm)
        rw [← Matrix.det_mul]
        congr 1
        ext b i
        rw [Matrix.of_apply, ex, Matrix.mul_apply, Finset.sum_div]
        exact Finset.sum_congr rfl fun a _ => mul_div_assoc _ _ _
      have := w667821 A (A' ν) _ _ _ (w644468 ▸ (lc ν).2.2) y B hy hB
      rw [← w644468] at this
      exact this
    · have em : map (A.val : A →+* E) (w547636 (h' j).val F') = w547636 (h j).val F := by
        rw [((w582664 s N A F').2.2.2.2.2.1 E _).1, w766643, w772004]
      have fj : w128340 n d a₀ b₀ (w553143 d (w547636 (h' j).val F')) := hT' j A (A.val : A →+* E) _ Subtype.val_injective
        (fun x hx => ⟨⟨x, t10 j hx⟩, rfl⟩) ((w973823.w488702 w537204.w553143 _ _).trans (congrArg _ em))
      have := w973823.v668078 w582664 ib w656176 e l A δ δ' w472162 (w547636 (h' j).val F') (((w582664 s N A F').2.2.2.1 d hF').1 _) fj _ em hx
      rw [pi s N n d a₀ b₀ p c θ k A δ' F' (h' j) w656176 hF' w650965 fj] at this
      exact this
  choose κ w872919 a b hb hQ using key
  have := Fintype.ofFinite (Fin q ⊕ {x : J × Fin e.t // w080660 (w547636 (h x.1).val F) (e.φ x.2) ≠ 0})
  have w292593 : ∀ i j, δ' i (⟨τ j, w748634 j⟩ : A) = if i = j then 1 else 0 := fun i j => Subtype.ext (by
    rw [w472162, hδ]
    split_ifs <;> rfl)
  obtain ⟨m, t, m0, t0, hs⟩ := w169351 k E _ p A (fun i => ⟨τ i, w748634 i⟩) δ' (v034202 d θ δ' F') κ a b hp w427552 tb w292593
    (fun i => ⟨δ i, w472162 i⟩) (w613781 s N n d a₀ b₀ p c θ k A _ δ' F' w656176 w650965 w292593 (h₈ A F' δ' w427552 t8 w772004 w472162)) hb
  refine ⟨m, t, m0, t0, fun O hO i => ?_⟩
  have w430807 : ((v122109 (fun i => (⟨τ i, w748634 i⟩ : A)) i : A) : E) = v122109 τ i := Fin.cases rfl (fun _ => rfl) i
  have hq := fun j => (hs O hO i j).elim fun β hβ => hQ j O _ m β hβ
  rw [w430807] at hq
  refine ⟨?_, fun j w113447 => ?_⟩
  · obtain ⟨ν, u, v⟩ := w511153 O hO
    exact ⟨z ν, hq (.inl ν) u v⟩
  · obtain ⟨u, l, v⟩ := (e.good E O _ (((w582664 s N E F).2.2.2.1 d hF).1 _)).1 w113447
    exact hq (.inr ⟨(j, l), fun w => by simp [w] at v⟩) u v

end w675311
