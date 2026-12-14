import P.M18148
import P.M95795

noncomputable section

open MvPolynomial w341306

namespace w675311.w230706
variable {E R : Type} [Field E] [Field R] [Algebra E R] {N : ℕ}

theorem w828618 {n d : ℕ} {J : Type} [Fintype J] (o : v119115) {G : J → v288669 N E} {l : Fin N} {S : Fin n → Fin N} {x : Fin N → R} {D} (h : ∀ j, (G j).IsHomogeneous d)
    (P : w884527 G l S x D) : (∀ j, aeval x (G j) = 0) ∧ w662836 (gen G) (algebraMap E R) x :=
  have z : ∀ j, aeval x (G j) = 0 := fun j => (P.w630204.2 _ d (h j)).1 fun _ => ⟨0, by rw [pow_zero, one_mul]; exact Ideal.subset_span ⟨j, rfl⟩⟩
  ⟨z, ((o.gen N E J G).1 R _ x).1.2 ⟨P.w630204.1, z⟩⟩

theorem w755921 [CharZero E] (fr : w770112) (fb : w906854) {n d a b e e' : ℕ} {J : Type} [Fintype J] {G G' : J → v288669 N E} {l l' : Fin N}
    {S S' : Fin n → Fin N} {x x' : Fin N → R} {D D' γ γ'} (a0 : 0 < a) (w277002 : 0 < b) (h : ∀ j, (G j).IsHomogeneous d) (h' : ∀ j, (G' j).IsHomogeneous d)
    (P : w884527 G l S x D) (P' : w884527 G' l' S' x' D') (s : w802996 (N - (n + 1)) G) (c : w487496 n a b e (gen G) γ)
    (c' : w487496 n a b e' (gen G') γ') (j : R) (hj : ∀ O m g, w803620.w588642 D' O m g 1 → w803620.w588642 D O m (g * j ^ m) 1) : ∃ k₀, ∀ t ≥ k₀, ∀ f' : v288669 N E,
      f'.IsHomogeneous (b * t) → ∃ f : v288669 N E, f.IsHomogeneous (b * t) ∧
        aeval x f = aeval x' f' * (j ^ a * aeval x (w868153 γ l S) / aeval x' (w868153 γ' l' S')) ^ t := by
  obtain ⟨k₀, H⟩ := fb N n d E R J G l S x D h P a b e γ a0 w277002 s c
  refine ⟨k₀, fun t ht f' hf => ?_⟩
  obtain ⟨f, h1, h2⟩ := H t ht _ fun O hO => hj O _ _ ((fr N n d E R J G' l' S' x' D' h' P' a b e' γ' c').1 t f' O hf hO.2)
  refine ⟨f, h1, ?_⟩
  rw [h2]
  ring

end w675311.w230706

theorem w675311.w257683 : v119115 → w005902 → w077298 → w770112 → w906854 → v722125 := by
  intro o u cc fr fb s N n d a b k E R _ _ _ _ _ _ F F' l l' S S' x x' D D' δ a0 w277002 g g' P P' z
  letI : Algebra k R := ((algebraMap E R).comp (algebraMap k E)).toAlgebra
  have : IsScalarTower k E R := .of_algebraMap_eq fun _ => rfl
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have : CharZero R := charZero_of_injective_algebraMap (algebraMap E R).injective
  obtain ⟨h, w942729, e, γ, c⟩ := g.nice.1
  obtain ⟨h', w710186, e', γ', c'⟩ := g'.nice.1
  obtain ⟨w617143, w802905⟩ := w230706.w828618 o h P
  obtain ⟨w020316, w538570⟩ := w230706.w828618 o h' P'
  have n1 : aeval x (w868153 γ l S) ≠ 0 := (cc N n a b e d E E R _ _ _ γ l S x D h c w802905 P.one (fun i => (D i).map_algebraMap) P.frame.dual).1
  have w570428 : aeval x' (w868153 γ' l' S') ≠ 0 := (cc N n a b e' d E E R _ _ _ γ' l' S' x' D' h' c' w538570 P'.one (fun i => (D' i).map_algebraMap) P'.frame.dual).1
  obtain ⟨j, w271445, hj, hj'⟩ : ∃ j : R, j ≠ 0 ∧ (∀ O m g, w803620.w588642 D' O m g 1 → w803620.w588642 D O m (g * j ^ m) 1) ∧ ∀ O m g, w803620.w588642 D O m g 1 → w803620.w588642 D' O m (g * j⁻¹ ^ m) 1 := by
    obtain ⟨w271445, hj⟩ := (u.w676138 E R P.frame.fg (Fin n) _ P'.frame.tb).2 _ D P.frame
    exact ⟨_, w271445, fun O m g ⟨w, h1, h2⟩ => ⟨w, h1, w230706.v759039 O (hj D' P'.frame w) h2⟩,
      fun O m g ⟨w, h1, h2⟩ => ⟨w, h1, w230706.v759039 O ((eq_inv_mul_iff_mul_eq₀ w271445).2 (hj D' P'.frame w).symm) h2⟩⟩
  obtain ⟨k₁, H₁⟩ := w230706.w755921 fr fb a0 w277002 h h' P P' w942729 c c' j hj
  obtain ⟨k₂, H₂⟩ := w230706.w755921 fr fb a0 w277002 h' h P' P w710186 c' c j⁻¹ hj'
  obtain ⟨ε, -, hε⟩ := (o.w553143 s N d).1
  have cf : ∀ (F : w572068 s N E) β α, (w553143 d (w814801 δ F) β).coeff α = δ ((w553143 d F β).coeff α) := fun F β α => by
    rw [hε, hε]
    exact w230706.co δ F _
  obtain ⟨D₁, w731726⟩ := ((o.w643805 k R).2.2 E).1 δ
  obtain ⟨D₂, hD, hS⟩ := w230706.v062926 w731726 (x ∘ S) D P.frame.dual
  have hx : (fun i => D₂ (x i)) = 0 := by
    have t : (fun i => D₂ (x i)) ∈ v466447 (gen (w553143 d F)) (algebraMap E R) x := ((((o.gen N E _ (w553143 d F)).1 R _ x).2 w802905).1 _).2 fun β => by
      have := w230706.w107538 hD x (w553143 d F β) 0 fun α => by rw [← cf, z, hε]; simp
      rw [w617143, map_zero, map_zero, zero_add] at this
      exact this.symm
    obtain ⟨w, c₀, -, sp, -, v⟩ := c.2 R _ x w802905.1 w802905.2
    rw [← sp] at t
    refine w230706.w095070 w (Fin.cons l S) (fun q => n1 <| (v l fun _ => Fin.cons l S).trans
      (mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ ⟨0, a0⟩) q))) _ t fun j => Fin.cases ?_ (fun j => hS j) j
    exact (congrArg D₂ P.one).trans D₂.map_one_eq_zero
  obtain ⟨K, hK⟩ : ∃ K, b * (k₁ + k₂ + 2) = K + 2 := ⟨b * (k₁ + k₂ + 2) - 2, by
    have := Nat.le_mul_of_pos_left (k₁ + k₂ + 2) w277002
    omega⟩
  have H₃ := H₁ (k₁ + k₂ + 2) (by omega)
  have H₄ := H₂ (k₁ + k₂ + 2) (by omega)
  rw [hK] at H₃ H₄
  rw [w230706.v308409] at H₄
  obtain ⟨μ, hμ⟩ := w230706.v537254 hD x x' (congrFun hx) K _ H₃ H₄ (pow_ne_zero _ (div_ne_zero (mul_ne_zero (pow_ne_zero _ w271445) n1) w570428))
  choose q hq eq using hμ
  refine o.tangent s N n d a b k E F' δ g' ⟨K + 2, q, hq, fun i m m' => (P'.w630204.2 _ _
    (((isHomogeneous_X_pow m' _).mul (hq i m)).sub ((isHomogeneous_X_pow m _).mul (hq i m')))).2 ?_, fun β m => (P'.w630204.2 _ (K + 2 + d)
      ((IsHomogeneous.sum _ _ _ fun i _ => ?_).sub ((isHomogeneous_X_pow m _).mul (w230706.hom (cf F' β) (h' β))))).2
        (w230706.v761359 hD x' (h' β) (cf F' β) (w020316 β) m _ μ _ fun i => eq i m)⟩
  · simp only [map_sub, map_mul, map_pow, aeval_X, eq]
    ring
  · have := ((h' β).pderiv (i := i)).mul (hq i m)
    rwa [show d - 1 + (K + 2 + 1) = K + 2 + d by have := g'.pos; omega] at this
