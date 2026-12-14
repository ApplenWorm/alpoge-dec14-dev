import P.M69025

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace w439130.w705092.w742786
open w541206

variable {g k d : ℕ}

def w867960 (C : w569116 ℂ g) (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ) (u : w209440 k d) : Prop :=
  ∀ φ f : C.ring, φ.1 = shift C k a → f.1 = shift C (k + 1) a' → w486150 φ f u

theorem w535229 {R : Type} [CommRing R] (C : w569116 R g) (k : ℕ) : shift C k 0 = C.f k := by
  simp [shift]

theorem w699099 (b : Fin d → ℂ) : (v730958 b).Separable ↔ (v730958 b).discr ≠ 0 := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h : v730958 b = C 1 := by simp [v730958]
    rw [h, discr_C]
    simp [separable_one]
  · have hm := w714236 b
    have hpos : 0 < (v730958 b).degree := natDegree_pos_iff_degree_pos.1 (by rw [w736458]; exact hd)
    rw [separable_def, ← isUnit_resultant_iff_isCoprime hm, isUnit_iff_ne_zero, natDegree_derivative,
      resultant_deriv hpos, hm.leadingCoeff]
    simp

theorem w325526.w083346 (cl : w325526) {R : Type} [CommRing R] {C : w569116 R g} (hC : C.v225906) (hk : 2 * g ≤ k)
    (a : Fin k → R) : ∃ φ : C.ring, φ.1 = shift C k a ∧ w371391 k φ.1 := by
  obtain ⟨h₁, h₂⟩ := ((cl g R C hC).2.2.2.1 k hk (shift C k a)).2 ⟨a, rfl⟩
  exact ⟨⟨_, h₁⟩, rfl, h₂⟩

theorem w396321.w086469 (pf : w396321) {P : Type} {O : Set P} (hO : O.Nonempty) (S : Subalgebra ℂ (P → ℂ))
    (hS : ∀ F ∈ S, ∀ F', EqOn F F' O → F' ∈ S) {G : Finset ℕ} {C : P → w569116 ℂ g} {a : P → Fin k → ℂ}
    {a' : P → Fin (k + 1) → ℂ} (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    (hC : ∀ p ∈ O, (C p).v225906 ∧ (C p).w658876 = G) (hc : ∀ j w, (fun p => (C p).c j w) ∈ S)
    (ha : ∀ j, (fun p => a p j) ∈ S) (ha' : ∀ j, (fun p => a' p j) ∈ S) :
    ∃ u : P → w209440 k d, (∀ i, (fun p => (u p).1 i) ∈ S) ∧ (∀ i, (fun p => (u p).2 i) ∈ S) ∧
      (fun p => (v730958 (u p).2).discr) ∈ S ∧ ∀ p ∈ O, w867960 (C p) (a p) (a' p) (u p) := by
  classical
  obtain ⟨p₀, hp₀⟩ := hO
  obtain ⟨u, h₁, h₂, h₃, h₄⟩ := pf g k d P S G (fun p => if p ∈ O then C p else C p₀) a a' hk hg hd
    (fun p => by
      by_cases hp : p ∈ O
      · simpa [hp] using hC p hp
      · simpa [hp] using hC p₀ hp₀)
    (fun j w => hS _ (hc j w) _ fun p hp => by simp [hp]) ha ha'
  refine ⟨u, h₁, h₂, h₃, fun p hp => ?_⟩
  have h : w867960 (if p ∈ O then C p else C p₀) (a p) (a' p) (u p) := fun φ f hφ hf => (h₄ p φ f hφ hf _).2 rfl
  simpa only [hp, ↓reduceIte] using h

theorem w867960.v633342 (cl : w325526) (pf : w396321) {C : w569116 ℂ g} (hC : C.v225906) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u v : w209440 k d}
    (hu : w867960 C a a' u) (w573381 : w867960 C a a' v) : u = v := by
  obtain ⟨φ, hφ, -⟩ := cl.w083346 hC hg a
  obtain ⟨f, hf, -⟩ := cl.w083346 hC (hg.trans k.le_succ) a'
  obtain ⟨w, -, -, -, hw⟩ := pf g k d Unit ⊤ C.w658876 (fun _ => C) (fun _ => a) (fun _ => a') hk hg hd
    (fun _ => ⟨hC, rfl⟩) (fun _ _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  rw [(hw () φ f hφ hf u).1 (hu φ f hφ hf), (hw () φ f hφ hf v).1 (w573381 φ f hφ hf)]

def w348564 (k : ℕ) : MvPolynomial (Fin k) ℂ →ₐ[ℂ] (Fin k → ℂ) → ℂ :=
  AlgHom.pi fun a => MvPolynomial.aeval a

theorem w867960.v102669 (cl : w325526) (pf : w396321) {C : w569116 ℂ g} (hC : C.v225906) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) {a : Fin k → ℂ} {a' a'' : Fin (k + 1) → ℂ} {u v : w209440 k d}
    (hu : w867960 C a a' u) (w573381 : w867960 C a a'' v) : u.2 = v.2 := by
  obtain ⟨f, hf, -⟩ := cl.w083346 hC (hg.trans k.le_succ) a'
  have h : w867960 C a a'' (v.1, u.2) := fun φ f' hφ hf' =>
    have h := w573381 φ f' hφ hf'
    ⟨h.1, h.2.1, h.2.2.1, (hu φ f hφ hf).2.2.2⟩
  exact (Prod.ext_iff.1 (h.v633342 cl pf hC hk hg hd w573381)).2

theorem w921915 (cl : w325526) (pf : w396321) {C : w569116 ℂ g} (hC : C.v225906) (hk : 0 < k)
    (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k) : ∃ Q : MvPolynomial (Fin k) ℂ, ∀ (a : Fin k → ℂ) (a' : Fin (k + 1) → ℂ)
      (u : w209440 k d), w867960 C a a' u → ((v730958 u.2).Separable ↔ MvPolynomial.eval a Q ≠ 0) := by
  have hconst : ∀ c : ℂ, (fun _ => c) ∈ (w348564 k).range := fun c =>
    (w348564 k).range.algebraMap_mem c
  have hX : ∀ j, (fun p : Fin k → ℂ => p j) ∈ (w348564 k).range := fun j =>
    (AlgHom.mem_range _).2 ⟨MvPolynomial.X j, funext fun p => MvPolynomial.aeval_X p j⟩
  obtain ⟨w, -, -, hQ, hw⟩ := pf.w086469 (O := univ) ⟨0, trivial⟩ (w348564 k).range
    (fun F hF F' h => (eqOn_univ _ _).1 h ▸ hF) (G := C.w658876)
    (C := fun _ => C) (a := fun p => p) (a' := fun _ => 0) hk hg hd (fun _ _ => ⟨hC, rfl⟩)
    (fun j w => hconst (C.c j w)) hX fun _ => hconst 0
  obtain ⟨Q, hQ⟩ := (AlgHom.mem_range _).1 hQ
  refine ⟨Q, fun a a' u hu => ?_⟩
  have h : MvPolynomial.aeval a Q = (v730958 (w a).2).discr := congrFun hQ a
  rw [hu.v102669 cl pf hC hk hg hd (hw a trivial), w699099, ← h, MvPolynomial.aeval_eq_eval]

theorem w867960.v032252 (cl : w325526) (w733344 : w223670) (nm : w122613) {C : w569116 ℂ g} (hC : C.v225906)
    (hk : 0 < k) (hg : 2 * g ≤ k) {a : Fin k → ℂ} {a' : Fin (k + 1) → ℂ} {u : w209440 k d} (hu : w867960 C a a' u) :
    u.v645707 ↔ IsIntegrallyClosed C.ring := by
  obtain ⟨φ, hφ, -⟩ := cl.w083346 hC hg a
  obtain ⟨f, hf, -⟩ := cl.w083346 hC (hg.trans k.le_succ) a'
  exact (nm C.ring g k d φ f u (w733344.1 g C hC) hk (hu φ f hφ hf)).1

end w439130.w705092.w742786
