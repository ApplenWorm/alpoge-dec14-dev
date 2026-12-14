import P.M71206
set_option autoImplicit false

noncomputable section
open MvPolynomial Topology w341306 MeasureTheory Matrix
open Filter hiding map
open scoped InnerProductSpace
namespace w675311.w476904
variable {k A J J' : Type} [Field k] [CommRing A] {σ : v088177} {p q N : ℕ}

theorem w660725 (G : J → v288669 N A) (φ : A →+* ℂ) (x : Fin N → ℂ) : w662836 (gen G) φ x ↔ x ∈ v439092 (w910061 φ G) :=
  and_congr_right fun _ => ⟨fun h j => (eval_map φ x (G j)).trans (h _ (Ideal.subset_span ⟨j, rfl⟩)), fun h _ m =>
    (Ideal.span_le (I := RingHom.ker (eval₂Hom φ x))).2 (by
      rintro _ ⟨j, rfl⟩
      exact (eval_map φ x (G j)).symm.trans (h j)) m⟩

theorem w676961 {G : J → v288669 N A} {φ : A →+* ℂ} {x : Fin N → ℂ} (h : w662836 (gen G) φ x) (w : Fin N → ℂ) :
    w ∈ v466447 (gen G) φ x ↔ ∀ j, ∑ i, eval₂ φ x (pderiv i (G j)) * w i = 0 := by
  refine ⟨fun e j => e _ (Ideal.subset_span ⟨j, rfl⟩), fun e f m => ?_⟩
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨j, rfl⟩ := m
    exact e j
  | zero => simp
  | add f g _ _ a b => simp only [map_add, eval₂_add, add_mul, Finset.sum_add_distrib, a, b, add_zero]
  | smul c f m a =>
    simp only [smul_eq_mul, pderiv_mul, eval₂_add, eval₂_mul, h.2 f m, mul_zero, zero_add, mul_assoc, ← Finset.mul_sum, a]

theorem w646946 {G : J → v288669 N A} {φ : A →+* ℂ} {x : Fin N → ℂ} (h : w662836 (gen G) φ x) (w : Fin N → ℂ) :
    w ∈ v466447 (gen (w910061 φ G)) (RingHom.id ℂ) x ↔ w ∈ v466447 (gen G) φ x := by
  have h1 := (w660725 G φ x).1 h
  rw [w676961 h, w676961 ((w660725 (w910061 φ G) (RingHom.id ℂ) x).2 ⟨h1.1, fun j => by rw [w910061, MvPolynomial.map_id]; exact h1.2 j⟩)]
  simp only [w910061, pderiv_map, eval₂_map, RingHom.id_comp]

theorem w362726 (P : w689945 σ A) (φ : A →+* ℂ) (β : Fin σ.q) (x : Fin σ.N' → ℂ) (i : Fin σ.r) :
    (P.w910061 φ).v749107 (RingHom.id ℂ) β x i = P.v749107 φ β x i := by
  ext j
  simp only [w689945.v749107, w689945.w910061, eval₂_map, RingHom.id_comp]

theorem w008630 (P : w689945 σ A) (φ : A →+* ℂ) (β : Fin σ.q) (x : Fin σ.N' → ℂ) (w) :
    (P.w910061 φ).v489398 (RingHom.id ℂ) β x w = P.v489398 φ β x w := by
  simp only [w689945.v489398, w689945.w910061, pderiv_map, eval₂_sub, eval₂_mul, eval₂_map, RingHom.id_comp]

variable [Algebra k ℂ] [Algebra k A] [Fintype J] [Fintype J'] {u u' : ℕ} {θ : v821188 σ.N' J'} {ϑ : v512374 σ J'}
  {ν : (J' → w704041 σ.N') → w689945 σ ℂ → ℝ} {G : J → v288669 σ.N A} {G' : J' → v288669 σ.N' A} {P : w689945 σ A}

def w222759 (ϑ : v512374 σ J') (δ : Fin p → Derivation k A A) (G' : J' → v288669 σ.N' A) (P : w689945 σ A) (φ : A →ₐ[k] ℂ) (j : ℕ) :
    MultilinearMap ℂ (fun _ : Fin j => Fin p → ℂ) w807669 := (ϑ (w910061 (φ : A →+* ℂ) G') (P.w910061 (φ : A →+* ℂ)) j).compLinearMap
  fun _ => Fintype.linearCombination ℂ fun a => w910061 (φ : A →+* ℂ) fun j => w106649 (δ a) (G' j)

omit [Fintype J'] in
theorem w031158 (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) {j : ℕ} (v : Fin j → Fin p → ℂ) :
    w222759 ϑ δ G' P φ j v = w737743 ϑ δ G' P φ v := rfl

theorem w793227 (co : w727392) (S : w374004 k u u' θ ϑ ν G G' P) {U : Set (Fin q → ℂ)} {Φ : (Fin q → ℂ) → A →ₐ[k] ℂ}
    (o : IsOpen U) (w464246 : ∀ x, AnalyticOnNhd ℂ (fun w => Φ w x) U) :
    v372544 U (fun w => w910061 (Φ w : A →+* ℂ) G) (fun w => w910061 (Φ w : A →+* ℂ) G') (fun w => P.w910061 (Φ w : A →+* ℂ)) ∧
      ∀ (δ : Fin p → Derivation k A A) w (j : ℕ) (v : Fin j → Fin q → ℂ) (c : Fin j → Fin p → ℂ),
        (∀ i x, fderiv ℂ (fun w' => Φ w' x) w (v i) = ∑ a, c i a * Φ w (δ a x)) →
        v858917 ϑ (fun w => w910061 (Φ w : A →+* ℂ) G') (fun w => P.w910061 (Φ w : A →+* ℂ)) w v = w737743 ϑ δ G' P (Φ w) c :=
  ⟨(co q k A J J' U Φ o w464246).2 σ G G' P S.base S.top S.patch, fun δ w j v c h => congrArg
    (fun t => ϑ (w910061 (Φ w : A →+* ℂ) G') (P.w910061 (Φ w : A →+* ℂ)) j t) (_root_.funext fun i =>
    ((co q k A J' J' U Φ o w464246).1 _ _ _ 0 0 G' S.top).2.2 p δ (c i) w (v i) (h i))⟩

theorem v164908 (co : w727392) (S : w374004 k u u' θ ϑ ν G G' P) (δ : Fin p → Derivation k A A) (φ : A →ₐ[k] ℂ) :
    w737743 ϑ δ G' P φ ![] ≠ 0 := fun z => by
  obtain ⟨c, e⟩ := w793227 (p := p) (q := 0) co S (Φ := fun _ => φ) isOpen_univ fun _ => analyticOnNhd_const
  obtain ⟨x, β, w, h1, h2, h3⟩ := S.ne φ
  exact h3 ((w008630 P _ β x w).symm.trans (S.iter.ne 0 _ _ _ _ c 0 trivial ((e δ 0 0 ![] ![] fun i => i.elim0).trans z) x
    ((w660725 G' _ x).1 h1) β w fun a => (w646946 h1 _).2 (h2 a)))

end w675311.w476904
