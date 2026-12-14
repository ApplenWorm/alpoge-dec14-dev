import P.M32477

noncomputable section
open MvPolynomial
namespace w675311.K.w926680
variable {N n d : ℕ} {A B J K : Type} [CommRing A] [CommRing B] [Field K]

theorem w656176 (ψ : A →+* B) (G : J → v288669 N A) : gen (w910061 ψ G) = (gen G).map (map ψ) := by
  rw [gen, gen, Ideal.map_span, ← Set.range_comp]; rfl

attribute [local instance] MvPolynomial.algebraMvPolynomial in
theorem w530206 [Algebra A K] [IsFractionRing A K] (I : Ideal (v288669 N A)) : v609327 (I.map (map (algebraMap A K))) ≤ (v609327 I).map (map (algebraMap A K)) := by
  intro f h
  obtain ⟨⟨g, a⟩, e⟩ := IsLocalization.surj ((nonZeroDivisors A).map (C (σ := Fin N))) f
  choose r hr using h
  choose b w747348 w583709 using fun l => (IsLocalization.algebraMap_mem_map_algebraMap_iff ((nonZeroDivisors A).map (C (σ := Fin N))) (v288669 N K) I (X l ^ r l * g)).1 (by
    rw [map_mul, ← e, ← mul_assoc]
    exact Ideal.mul_mem_right _ _ (by simpa using hr l))
  refine (Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units (v288669 N K) a)).1 (e ▸ (IsLocalization.algebraMap_mem_map_algebraMap_iff
    ((nonZeroDivisors A).map (C (σ := Fin N))) (v288669 N K) _ g).2 ⟨∏ l, b l, prod_mem fun l _ => w747348 l, fun l => ⟨r l, ?_⟩⟩)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ l), mul_left_comm, mul_assoc]
  exact I.mul_mem_left _ (w583709 l)

variable [Fintype J] (w582664 : w519771) (gb : w274341) {G : J → v288669 N A} (w942729 : w403748.w755449 n (v609327 (gen G)))
include w582664 w942729
theorem v745273 (ψ : A →+* B) : ∃ γ, w487496 n 0 0 0 (gen (w910061 ψ G)) γ :=
  ⟨_, w656176 ψ G ▸ ((w582664 N A _).2.2.2.2.2.2 B ψ).2.2.1 n 0 0 0 (fun _ _ => 1) (((w582664 N A _).2.2.2.2.2.1 _ _ _ _ _).1 ⟨fun _ _ => by simpa using isHomogeneous_one (Fin N) A,
    fun k _ φ x a b => let ⟨w, q⟩ := w942729.smooth k φ x a b; ⟨w, 1, q.1, q.2, one_ne_zero, by simp⟩⟩)⟩

theorem w844389 (ψ : A →+* K) (e : v609327 (gen (w910061 ψ G)) = (v609327 (gen G)).map (map ψ)) : (v609327 (gen (w910061 ψ G))).IsPrime ∧ ∀ l, X l ∉ v609327 (gen (w910061 ψ G)) := by
  obtain ⟨P, p, q, r⟩ := w942729.integral K ψ
  rw [← e] at q
  obtain rfl : P = _ := (Ideal.ext q : P = v609327 _).trans (w582664 N K _).2.1
  exact ⟨p, fun l m => X_ne_zero l (r _ m (isHomogeneous_X K l))⟩

include gb
theorem v857391 (ψ : A →+* B) (k : Type) [Field k] (φ : B →+* k) (x) (o : w662836 (gen (w910061 ψ G)) φ x) : (∃ (ι : Fin (N - (n + 1)) → J) (κ : _),
    eval₂ φ x (v015178 (w910061 ψ G) ι κ) ≠ 0) ∧ ∀ (ι : Fin (N - (n + 1) + 1) → J) (κ : _), eval₂ φ x (v015178 (w910061 ψ G) ι κ) = 0 :=
  let ⟨_, c⟩ := v745273 w582664 w942729 ψ
  let ⟨w, _, q⟩ := c.2 k φ x o.1 o.2
  ((((gb N B J _).1 k φ x).2 o).2 n w ⟨q.1, q.2.1⟩).2

theorem w002935 [CharZero K] (ge : v129616) (ψ : A →+* K) (e : v609327 (gen (w910061 ψ G)) = (v609327 (gen G)).map (map ψ)) (h : ∀ j, (G j).IsHomogeneous d) :
    w128340 n d 0 0 (w910061 ψ G) := by
  refine ⟨fun j => (h j).map _, ge N _ K J _ (fun L _ φ x o => (v857391 w582664 gb w942729 ψ L φ x o).1) fun ι κ l => ?_, 0, v745273 w582664 w942729 ψ⟩
  obtain ⟨p, r⟩ := w844389 w582664 w942729 ψ e
  obtain ⟨j, z⟩ := (w582664 N K _).2.2.2.2.1 _ (fun L _ φ x o => (v857391 w582664 gb w942729 ψ L φ x o).2 ι κ) l
  exact (p.mem_or_mem (p.mem_of_pow_mem j ((w582664 N K _).1 z))).resolve_left (r l) l

omit w582664 gb w942729 in
theorem w083519 [IsNoetherianRing A] {I : Ideal (v288669 N A)} (h : ∀ f, f ∈ I ↔ v795985 (Ideal.span {g | g ∈ I ∧ g.IsHomogeneous d}) f) :
    ∃ s : Finset (v288669 N A), (∀ j : s, j.1.IsHomogeneous d) ∧ v609327 (gen (Subtype.val : s → _)) = I := by
  obtain ⟨s, u, v⟩ := (Submodule.fg_span_iff_fg_span_finset_subset {g | g ∈ I ∧ g.IsHomogeneous d}).1 (IsNoetherian.noetherian (Ideal.span _))
  refine ⟨s, fun j => (u j.2).2, ?_⟩
  rw [gen, Subtype.range_coe_subtype, Finset.setOf_mem, ← show Ideal.span _ = Ideal.span (s : Set (v288669 N A)) from v]
  exact Ideal.ext fun f => (h f).symm

end w675311.K.w926680
