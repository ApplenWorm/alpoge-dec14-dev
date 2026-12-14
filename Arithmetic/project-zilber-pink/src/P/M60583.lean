import P.M24587
import P.M39759
import P.M44305
import P.M83926
import P.M67588

set_option autoImplicit false
noncomputable section
namespace w837530.Q.w678027
open Matrix w581521 w175273
open w299695 (w938564 E)
open w399838.B (w942054 w564385 w517247)
open v821721.w391041 (w029846 w764746)
open w945636 (v989340)
open w399838.K (w601798 o097893 w219439)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {n g r R N : ℕ}
theorem w395834 {V : Type} [AddCommGroup V] [Module ℚ V] {S : Set V} {T : Set (w295602 n ℚ)} (φ : w295602 n ℚ →ₗ[ℚ] V) (b : ℕ)
    (h : ∀ y ∈ T, (b.factorial : ℚ) • φ y ∈ S) {x : w295602 n ℚ} (u : x ∈ Submodule.span ℚ T) : φ x ∈ Submodule.span ℚ S :=
  (Submodule.span_le (p := (Submodule.span ℚ S).comap φ)).2 (fun y v => by
    have := (Submodule.span ℚ S).smul_mem (b.factorial : ℚ)⁻¹ (Submodule.subset_span (h y v))
    rwa [inv_smul_smul₀ (Nat.cast_ne_zero.2 b.factorial_ne_zero)] at this) u
theorem v650697 {k : ℕ} {y z : w295602 n ℚ} (w595790 : w299695.w524132 R) (l : n ≤ R) (h : w384056 R y) (h' : ∀ i, w399838.w384056 (E k R) (z i)) :
    w399838.w384056 (E (k + 1) R) (∑ i, y i * z i) :=
  w942054 (w517247 (B := R * E k R) _ fun i => w564385 (h i) (h' i)) (w299695.v791119 w595790 (.pow (.add (.mul (.v570375 (w299695.w633640 k R)) (.v570375 le_rfl))
    (.mul (.v570375 (w299695.w633640 k R)) (.v570375 le_rfl))) (.v570375 ((Finset.card_fin n).trans_le (w299695.w718892 k l)))))

variable {D : w194980 n} {μ₀ : w295602 n ℂ} {B : w892357 g} {𝔲 : w228282.Sub r} {e : v200799 D μ₀ r B 𝔲} {U : w508236 n}
theorem w173465 (w085240 : w399838.K.w061500) (s : w350125 e R) (lie : ∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) (sp : U ≤ Submodule.span ℚ {x ∈ U | w384056 R x})
    (l : (E 1 R).factorial * E 1 R ≤ N) : w228282.w117227 (e.w573261 U).1 N := ⟨1, fun _ => one_mulVec _, fun A h => by
  obtain ⟨x, u, rfl⟩ : A ∈ U.map e.ρ := (LieSubalgebra.lieSpan_le (K := ⟨U.map e.ρ, by
    rintro _ _ ⟨x, u, rfl⟩ ⟨y, v, rfl⟩; exact ⟨_, lie x u y v, (e.w059037 x).2.2 y⟩⟩)).2 (fun _ v => v) h
  refine w395834 e.ρ (E 1 R) (fun y v => ?_) (sp u)
  obtain ⟨k, hk⟩ := w029846 (f := fun u : _ × _ => e.ρ y u.1 u.2) (b := E 1 R) fun u => by
    have := v650697 (k := 0) s.2.2.1.1.1 s.1.1 v.2 fun i => w764746 w085240 (s.2.2.2.2.1 i u.1 u.2)
    rwa [v989340 e.ρ y, Matrix.sum_apply]
  refine ⟨(e.w573261 U).1.smul_mem _ (LieSubalgebra.subset_lieSpan ⟨_, v.1, rfl⟩), of fun u v => k (u, v),
    fun u v => (hk (u, v)).2.trans (Nat.cast_le.2 l), ?_⟩
  have o : w810138.v886128 (1 : w810138.w467740 (g + r)).1 = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
  rw [inv_one, o, one_mul, mul_one]
  exact Matrix.ext fun u v => (hk (u, v)).1⟩
theorem w402292 (a : w481439) (w085240 : w399838.K.w061500) (li : w399838.B.w013658) (s : w350125 e R) (sp : U ≤ Submodule.span ℚ {x ∈ U | w384056 R x}) :
    w234091.w591806 (e.w573261 U).2 (E 5 R) := by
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
  have w456038 : ∀ x : w295602 n ℚ, B.ρ (∑ i, x i • c i) = w228282.w769232 (e.ρ x) := fun x => by
    rw [map_sum, v989340 e.ρ x]
    ext p q; simp [hc, w228282.w769232, Matrix.sum_apply]
  have w475049 : ∀ x : w295602 n ℚ, Fintype.linearCombination ℚ (fun i => w234091.v780494 B.e (c i) (e.α *ᵥ Pi.single i 1)) x =
      w234091.v780494 B.e (∑ i, x i • c i) (e.α *ᵥ x) := fun x => funext fun j => by
    obtain ⟨j, rfl⟩ := B.e.surjective j
    rcases j with j | j <;> simp [Fintype.linearCombination_apply, w234091.v780494, mulVec, dotProduct, mul_comm, Pi.single_apply]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨x, w, y, u, rfl⟩
  rw [show y = ∑ i, x i • c i from B.w979631.1 (u.trans (w456038 x).symm), ← w475049]
  refine w395834 _ (E 4 R) (fun y v => ?_) (sp w)
  obtain ⟨k, hk⟩ := w029846 fun j => v650697 w595790 s.1.1 v.2 fun i => h i j
  exact ⟨Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, v.1, _, w456038 y, w475049 y⟩), k, funext fun j => by
    rw [Pi.smul_apply, Fintype.linearCombination_apply, Finset.sum_apply]; exact (hk j).1.symm,
    fun j => (hk j).2.trans (Nat.cast_le.2 (w299695.v791119 (k := 4) w595790 (.mul (.v576702 (.v570375 le_rfl)) (.v570375 le_rfl))))⟩

theorem w645297 (a : w481439) (l1 : w436873) (w377185 : w390190) (w085240 : w399838.K.w061500) (li : w399838.B.w013658) (w942729 : w399838.w651187.w349564) {F : ℕ → ℕ} (G : w399838.w265480 F) :
    w335099 (w399838.w733626 F) := by
  rintro n D μ₀ p g r B 𝔲 e R U w302158 lie sp ⟨μ, m⟩
  have w595790 : w399838.w524132 R := w302158.2.2.1.1.1
  have no := (((l1 g r B).2 _ _).1 ((w377185 n D μ₀ p g r B 𝔲 e).2.2.1 U lie μ m).1).1
  have w392112 := w302158.2.2.1.2.2.1
  obtain ⟨c, cl, hc⟩ := w942729 B.E R w595790 ⟨w392112.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (w392112.2.1.2 i j k))⟩
  obtain ⟨N, w966260, N2⟩ := (hc _ _ (w402292 a w085240 li w302158 sp)).1 _ no.2
  have : w219439 (w601798 G w595790) (E 1 R) 1 := ⟨w029068 G (m := 0) w595790 le_rfl⟩
  have : w219439 (w601798 G w595790) (E 5 R) 1 := ⟨w029068 G (m := 0) w595790 le_rfl⟩
  have : w219439 (w601798 G w595790) c 4 := ⟨cl.trans (w399838.K.w349825 G (n := 4) (by norm_num) R)⟩
  exact ⟨w173465 w085240 w302158 lie sp (o097893 (w601798 G w595790) _ 99), N, w966260.trans (o097893 (w601798 G w595790) _ 99), N2⟩
end w837530.Q.w678027
