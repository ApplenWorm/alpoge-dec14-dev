import P.M85025
import P.M87639
import P.M13361

set_option autoImplicit false
noncomputable section
namespace w837530.w945636
open Matrix w581521 w175273 Set MvPolynomial
open w228282.v542856 (w042137 w418514 w906773 v288850)
open w299695 (w981314 w042895 Le w938564 E)
open w056784.A (w767070 w956071 w699329 w219224 w686899)
open w810138 (w478944)
open w810138.F (w357546)
open w736679 (w666083)
open w399838.B (w942054 w564385 w517247)
open v821721.w391041 (w029846 w764746)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

section
variable {P κ : Type} {X W Y : Set P} {θ : P → κ → ℂ} {ω δ : ℕ}
theorem w425964 (s : W ⊆ X) (h : ∀ p ∈ X, p ∉ W → ∃ Q, w042895 univ δ Q ∧ eval (θ p) Q ≠ 0 ∧ ∀ q ∈ W, eval (θ q) Q = 0) :
    w981314 X θ univ δ W := ⟨{Q | w042895 univ δ Q ∧ ∀ q ∈ W, eval (θ q) Q = 0}, fun _ h => h.1, Set.ext fun p =>
  ⟨fun m => ⟨s m, fun _ u => u.2 p m⟩, fun m => by_contra fun n => let ⟨Q, a, b, c⟩ := h p m.1 n; b (m.2 Q ⟨a, c⟩)⟩⟩
theorem v892529 [Fintype κ] (fx : w299695.w409063) {𝒯} (w457948 : w810138.F.v827334 X θ 𝒯) (hX : w810138.F.w989219 X (w357546 θ) X) (l : Fintype.card κ + 2 ≤ ω)
    (dX : w056784.w992178 θ (w810138.F.dim X (w357546 θ) X) ω X) (c : w981314 X θ univ δ W) (l1 : ω ^ w219224 (Fintype.card κ) + 1 ≤ δ)
    (w079641 : Fintype.card κ + 2 ≤ δ) (s : Y ⊆ W) (t : ∀ z ∈ W, ∃ y ∈ Y, w478944 (θ y) (θ z)) :
    w399838.B.v996760 Y θ (δ ^ w219224 (Fintype.card κ)) := fun U F Q h q => by
  classical
  obtain ⟨-, w570428, w074350, -⟩ := fx.w398042 _ _ _ (fx.w602140 _ _ _ _ _ w457948).1
  have w441057 : w981314 X θ univ δ {z ∈ X | θ z ∈ U} := w425964 (fun _ u => u.1) fun p u n => by
    obtain ⟨f, f1, f2⟩ := not_forall₂.1 fun v => n ⟨u, (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 v⟩
    have ev : ∀ v, eval v (∑ i, C (f fun j => if i = j then 1 else 0) * MvPolynomial.X i) = f v := fun v => by
      rw [LinearMap.pi_apply_eq_sum_univ f v]; simp [mul_comm]
    exact ⟨_, ⟨⟨1, by omega, IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X _ _⟩, fun _ => trivial⟩, (ev _).trans_ne f2,
      fun z v => (ev _).trans ((Submodule.mem_dualAnnihilator f).1 f1 _ v.2)⟩
  have w246706 := w767070 c w441057
  have w686601 : Y ⊆ X := s.trans (w042137 (w666083 c))
  refine ((ncard_coe_finset Q).ge.trans (ncard_le_ncard_of_injOn (fun x => {z ∈ X | w478944 (θ x) (θ z)}) (fun x m => ?_)
    (fun x m x' m' e => (q x m).2.2 x' m' (e.ge ⟨w686601 (q x' m').1, w906773 _⟩).2) (w570428 _ (w666083 w246706)).1)).trans
    (w956071 fx w457948 (w699329 fx w457948 hX l dX) l1 w079641 w246706).1
  have u := w686601 (q x m).1
  have o : x ∈ {z ∈ X | w478944 (θ x) (θ z)} := ⟨u, w906773 _⟩
  have k : ∀ {Z}, w810138.F.v556251 X (w357546 θ) Z → x ∈ Z → {z ∈ X | w478944 (θ x) (θ z)} ⊆ Z := fun z v w i => (w418514 z u i.1 i.2).2 v
  refine ⟨⟨⟨v288850 w457948.ne u, ⟨x, o⟩, fun Z Z' z z' v => (v o).imp (k z) (k z')⟩, k (w666083 w246706) ⟨s (q x m).1, u, (q x m).2.1⟩⟩,
    fun Z z v => ?_⟩
  obtain ⟨_, ⟨y, w223984, rfl⟩, y2⟩ := (w074350 ((fun y => {z ∈ X | w478944 (θ y) (θ z)}) '' {y ∈ (F : Set P) | y ∈ Y})
    ((F.finite_toSet.subset (sep_subset _ _)).image _) (forall_mem_image.2 fun y i => v288850 w457948.ne (w686601 i.2))).2 Z z.1 fun w i => by
      obtain ⟨y, w223984, y2⟩ := t w (z.2 i).1
      obtain ⟨y', a, b, d⟩ := h y w223984 ((w418514 (w666083 w441057) (w686601 w223984) (z.2 i).2.1 y2).1 (z.2 i).2).2
      exact ⟨_, ⟨y', ⟨a, b⟩, rfl⟩, (w418514 (v288850 w457948.ne (w686601 b)) (w686601 w223984) (z.2 i).2.1 y2).2 ⟨w686601 w223984, d⟩⟩
  exact fun w i => (w418514 (v288850 w457948.ne u) (w686601 w223984.2) (y2 i).1 (y2 i).2).2 ((w418514 (v288850 w457948.ne u) (w686601 w223984.2) u (y2 (v o)).2).1 o)
end

theorem w395834 {V ι : Type} [AddCommGroup V] [Module ℚ V] [Fintype ι] {S : Set V} {z : ι → V} {b : ℕ}
    (h : ∀ i, (b.factorial : ℚ) • z i ∈ S) (x : ι → ℚ) : ∑ i, x i • z i ∈ Submodule.span ℚ S := sum_mem fun i _ => by
  rw [← inv_smul_smul₀ (Nat.cast_ne_zero.2 b.factorial_ne_zero : (b.factorial : ℚ) ≠ 0) (z i)]
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span (h i)))
theorem v989340 {V : Type} [AddCommGroup V] [Module ℚ V] {n : ℕ} (φ : w295602 n ℚ →ₗ[ℚ] V) (x : w295602 n ℚ) : φ x = ∑ i, x i • φ (Pi.single i 1) := by
  conv_lhs => rw [pi_eq_sum_univ' x, map_sum]
  simp only [map_smul]

variable {n g r R N : ℕ} {D : w194980 n} {μ₀ : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} {e : v200799 D μ₀ r B 𝔲}
theorem w173465 (w085240 : w399838.K.w061500) (s : w350125 e R) (l : R.factorial * R ≤ N) : w228282.w117227 (e.w573261 ⊤).1 N := ⟨1, fun _ => one_mulVec _, fun A h => by
  obtain ⟨x, rfl⟩ : A ∈ LinearMap.range e.ρ := (LieSubalgebra.lieSpan_le (K := ⟨LinearMap.range e.ρ, by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩; exact ⟨_, (e.w059037 x).2.2 y⟩⟩)).2 (by rintro _ ⟨x, -, rfl⟩; exact ⟨x, rfl⟩) h
  rw [v989340]
  refine w395834 (b := R) (fun i => ?_) x
  obtain ⟨k, hk⟩ := w029846 fun u : _ × _ => w764746 w085240 (s.2.2.2.2.1 i u.1 u.2)
  refine ⟨(e.w573261 ⊤).1.smul_mem _ (LieSubalgebra.subset_lieSpan ⟨_, trivial, rfl⟩), of fun u v => k (u, v),
    fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 l), ?_⟩
  have o : w810138.v886128 (1 : w810138.w467740 (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1⟩
theorem w402292 (a : w481439) (w085240 : w399838.K.w061500) (li : w399838.B.w013658) (s : w350125 e R) : w234091.w591806 (e.w573261 ⊤).2 (E 4 R) := by
  have w595790 : w299695.w524132 R := s.2.2.1.1.1
  have w011638 : g ≤ R := le_self_add.trans s.2.1
  have cd : Fintype.card (w810138.w613553 g × w810138.w613553 g) ≤ E 1 R := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact w938564 w595790 (.mul (.add (.v570375 w011638) (.v570375 w011638)) (.add (.v570375 w011638) (.v570375 w011638)))
  obtain ⟨G, hG, ht⟩ := li _ _ _ (of fun p i => B.ρ (Pi.single i 1) p.1 p.2) (w595790.E 1) cd
    ((Fintype.card_fin _).trans_le (w299695.w718892 1 s.2.2.1.2.1.2.1.1)) fun p j => w942054 (w764746 w085240 (s.2.2.1.2.2.2 j p.1 p.2)) (w299695.w633640 1 R)
  generalize hP : (of fun (p : w810138.w613553 g × w810138.w613553 g) i => B.ρ (Pi.single i 1) p.1 p.2) = P at hG
  have ev : ∀ x u v, B.ρ x u v = (P *ᵥ x) (u, v) := fun x u v => by
    rw [v989340, ← hP]; simp [Matrix.sum_apply, mulVec, dotProduct, mul_comm]
  choose c hc using fun i => (B.w979631.2.1 _).1 (w175273.L.w730766 a (e.w059037 (Pi.single i 1)).1)
  have h : ∀ i j, w399838.w384056 (E 3 R) (w234091.v780494 B.e (c i) (e.α *ᵥ Pi.single i 1) j) := fun i j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp only [w234091.v780494, Function.comp, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    · rw [show c i = G *ᵥ (P *ᵥ c i) from B.w979631.1 (Matrix.ext fun u v => by rw [ev, ev, mulVec_mulVec, mulVec_mulVec, hG])]
      refine w942054 (w517247 (B := E 2 R * R) _ fun p => w564385 (w299695.w579519 1 1 R ▸ ht j p) ?_) (w299695.v791119 (k := 2) w595790 (.pow (.add
        (.mul (.v570375 le_rfl) (.v570375 (w299695.w633640 2 R))) (.mul (.v570375 le_rfl) (.v570375 (w299695.w633640 2 R)))) (.v570375 (w299695.up cd))))
      rw [← ev _ p.1 p.2, hc]
      exact w764746 w085240 (s.2.2.2.2.1 i _ _)
    · simpa using w942054 (w764746 w085240 (s.2.2.2.1 j i)) (w299695.w633640 3 R)
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, -, y, u, rfl⟩
  obtain rfl : y = ∑ i, x i • c i := B.w979631.1 (by
    rw [u, map_sum, v989340 e.ρ x]
    ext p q; simp [hc, w228282.w769232, Matrix.sum_apply])
  rw [show w234091.v780494 B.e (∑ i, x i • c i) (e.α *ᵥ x) = ∑ i, x i • w234091.v780494 B.e (c i) (e.α *ᵥ Pi.single i 1) from funext fun j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp [w234091.v780494, mulVec, dotProduct, mul_comm, Pi.single_apply]]
  refine w395834 (b := E 3 R) (fun i => ?_) x
  obtain ⟨k, hk⟩ := w029846 (h i)
  exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, trivial, _, hc i, rfl⟩), k, funext fun j => (hk j).1.symm,
    fun j => (hk j).2.trans (Nat.cast_le.2 (w299695.v791119 (k := 3) w595790 (.mul (.v576702 (.v570375 le_rfl)) (.v570375 le_rfl))))⟩
end w837530.w945636
