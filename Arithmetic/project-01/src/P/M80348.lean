import P.M94713
import P.M12139

set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace w675311
namespace v011509
variable {N : ℕ} {A J : Type} [CommRing A] {G : J → v288669 N A}
theorem v509008 (j : J) : G j ∈ gen G := Ideal.subset_span ⟨j, rfl⟩
section
variable {k : Type} [Field k] {φ : A →+* k} {x : Fin N → k}
theorem w660725 : w662836 (gen G) φ x ↔ x ≠ 0 ∧ ∀ j, eval₂ φ x (G j) = 0 := ⟨fun h => ⟨h.1, fun j => h.2 _ (v509008 j)⟩, fun h => ⟨h.1, fun _ hf =>
  (Ideal.span_le.2 (Set.range_subset_iff.2 h.2) : gen G ≤ RingHom.ker (eval₂Hom φ x)) hf⟩⟩
theorem w676961 (o : w662836 (gen G) φ x) (w : Fin N → k) : w ∈ v466447 (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0 := by
  refine ⟨fun h j => h _ (v509008 j), fun h f hf => Submodule.span_induction (p := fun f _ => ∑ i, eval₂ φ x (pderiv i f) * w i = 0) ?_ (by simp) ?_ ?_ hf⟩
  · rintro _ ⟨j, rfl⟩
    exact h j
  · intro f g _ _ a b
    simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
  · intro c f m a
    simp only [smul_eq_mul, Derivation.leibniz, eval₂_add, eval₂_mul, o.2 f m, zero_mul, add_zero, mul_assoc, ← Finset.mul_sum, a, mul_zero]
theorem w830726 {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) :
    eval₂ φ x (v015178 G ι κ) = ((Matrix.of fun j i => eval₂ φ x (pderiv i (G j))).submatrix ι κ).det := (eval₂Hom φ x).map_det _
end
section
variable [Fintype J] {d : J → ℕ} (h : ∀ j, (G j).IsHomogeneous (d j))
include h
theorem comp {f : v288669 N A} (hf : f ∈ gen G) (k : ℕ) :
    ∃ q : J → v288669 N A, (∀ j, (q j).IsHomogeneous (k - d j) ∧ (k < d j → q j = 0)) ∧ homogeneousComponent k f = ∑ j, q j * G j := by
  obtain ⟨q, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hf
  refine ⟨fun j => if d j ≤ k then homogeneousComponent (k - d j) (q j) else 0, fun j => ⟨?_, fun l => if_neg (not_le.2 l)⟩, ?_⟩
  · beta_reduce
    split_ifs
    exacts [homogeneousComponent_isHomogeneous _ _, isHomogeneous_zero _ _ _]
  · rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => v926915 _ (h j) k
theorem v661282 {f : v288669 N A} (hf : f ∈ gen G) (k : ℕ) : homogeneousComponent k f ∈ gen G := by
  obtain ⟨q, -, e⟩ := comp h hf k
  rw [e]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (v509008 j)
theorem w247331 {f : v288669 N A} (hf : f ∈ v609327 (gen G)) (k : ℕ) : homogeneousComponent k f ∈ v609327 (gen G) := fun l => by
  obtain ⟨e, he⟩ := hf l
  have := v661282 h he (k + e)
  rw [mul_comm, v926915 f (isHomogeneous_X_pow l e), if_pos (Nat.le_add_left _ _), Nat.add_sub_cancel, mul_comm] at this
  exact ⟨e, this⟩
end
variable {B : Type} [CommRing B] (ψ : A →+* B)
theorem w862330 : gen (w910061 ψ G) = (gen G).map (map ψ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]
  rfl
theorem w020673 {c : ℕ} (ι : Fin c → J) (κ : Fin c → Fin N) : v015178 (w910061 ψ G) ι κ = map ψ (v015178 G ι κ) := by
  rw [v015178, v015178, RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext fun i j => pderiv_map)
theorem w195787 {k : Type} [Field k] {φ : B →+* k} {x : Fin N → k} : w662836 (gen (w910061 ψ G)) φ x ↔ w662836 (gen G) (φ.comp ψ) x := by
  simp only [w660725, w910061, eval₂_map]
theorem w625687 {c : ℕ} (h : w802996 c G) : w802996 c (w910061 ψ G) := fun k _ φ x o => by
  obtain ⟨ι, κ, u, a, b⟩ := h k _ x ((w195787 ψ).1 o)
  refine ⟨ι, κ, map ψ u, fun j => (w862330 (G := G ∘ ι) ψ).ge ?_, by rwa [w020673, ← map_mul, eval₂_map]⟩
  have := Ideal.mem_map_of_mem (map (σ := Fin N) ψ) (a j)
  rwa [map_mul] at this
end v011509
open v011509 in
theorem w143324 : w274341 := by
  intro N A J _ _ G
  refine ⟨fun k _ φ x => ⟨w660725, fun o => ⟨w676961 o, fun n w fr => ?_⟩⟩, fun d h => ⟨fun f hf => v661282 h hf, fun f hf => w247331 h hf, fun f hf k hk => ?_⟩,
    fun d c h ι κ => w287063 _ fun i j => (h _).pderiv, fun B _ ψ => ⟨w862330 ψ, fun c => w020673 ψ, fun c => ⟨fun h k _ φ x o => ?_, w625687 ψ⟩, ?_⟩⟩
  · have r := v857391 (Matrix.of fun j i => eval₂ φ x (pderiv i (G j))) fr.1 fun v =>
      ((Set.ext_iff.1 fr.2 v).trans (w676961 o v)).trans funext_iff.symm
    rw [Fintype.card_fin] at r
    have r' := Nat.eq_sub_of_add_eq r
    simp only [w830726]
    exact ⟨by omega, w552734 _ r', w005333 _ r'⟩
  · have := comp h hf k
    rwa [homogeneousComponent_eq_self hk] at this
  · obtain ⟨ι, κ, a⟩ := h k _ x ((w195787 ψ).1 o)
    exact ⟨ι, κ, by rwa [w020673, eval₂_map]⟩
  · rintro n d a b ⟨h, s, e, γ, c1, c2⟩
    refine ⟨fun j => (h j).map ψ, w625687 ψ s, e, fun l S => map ψ (γ l S), fun l S => (c1 l S).map ψ, fun k _ φ x x0 hx => ?_⟩
    have o : w662836 (gen (w910061 ψ G)) φ x := ⟨x0, hx⟩
    have o' := (w195787 ψ).1 o
    obtain ⟨w, c, li, sp, c0, v⟩ := c2 k (φ.comp ψ) x x0 o'.2
    refine ⟨w, c, li, sp.trans (Set.ext fun u => ?_), c0, fun l S => (eval₂_map _ _ _ _).trans (v l S)⟩
    rw [w676961 o, w676961 o']
    simp only [w910061, pderiv_map, eval₂_map]
end w675311
