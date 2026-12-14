import P.M81446
import P.M68655
import P.M24443
import P.M02876

set_option autoImplicit false
noncomputable section
open MvPolynomial Set w675311.w403748 w675311.w276988
open scoped Matrix

namespace w675311.D.w771673
variable {N n c : ℕ} {k K : Type} [Field k] [Field K]

theorem v569334 (M : Matrix (Fin c) (Fin N) K) (κ : Fin c → Fin N) (h : (M.submatrix id κ).det ≠ 0) :
    ∃ (m : ℕ) (w : Fin m → Fin N → K), c + m ≤ N ∧ ∀ v, M *ᵥ v = 0 → v ∈ Submodule.span K (range w) := by
  have e : M.submatrix id κ = M * Matrix.of fun i j => if i = κ j then (1 : K) else 0 := Matrix.ext fun i j => by simp [Matrix.mul_apply]
  have r := Matrix.rank_of_isUnit _ ((Matrix.isUnit_iff_isUnit_det _).2 h.isUnit)
  have q := M.mulVecLin.finrank_range_add_finrank_ker
  rw [e, Fintype.card_fin] at r
  rw [Module.finrank_fin_fun] at q
  refine ⟨_, (LinearMap.ker M.mulVecLin).subtype ∘ Module.finBasis K _, (Nat.add_le_add_right (r.ge.trans (Matrix.rank_mul_le_left _ _)) _).trans q.le, fun v m => ?_⟩
  rw [range_comp]
  exact Submodule.apply_mem_span_image_of_mem_span (LinearMap.ker M.mulVecLin).subtype ((Module.finBasis K _).mem_span ⟨v, m⟩)

variable [Algebra k K]
theorem v709014 {α : Type} (s : Finset α) (a y : α → K) (h : ∀ π : K →ₗ[k] k, ∑ i ∈ s, algebraMap k K (π (a i)) * y i = 0) : ∑ i ∈ s, a i * y i = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace k K
  have e : ∀ i ∈ s, a i * y i = ∑ β ∈ s.biUnion fun i => (b.repr (a i)).support, b β * (algebraMap k K (b.coord β (a i)) * y i) := fun i m => by
    conv_lhs => rw [← b.linearCombination_repr (a i), Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset _ (Finset.subset_biUnion_of_mem (fun i => (b.repr (a i)).support) m) (fun β c => c • b β) fun _ _ => zero_smul _ _, Finset.sum_mul]
    exact Finset.sum_congr rfl fun β _ => by rw [Algebra.smul_def, mul_assoc, mul_left_comm]; rfl
  rw [Finset.sum_congr rfl e, Finset.sum_comm]
  exact Finset.sum_eq_zero fun β _ => by rw [← Finset.mul_sum, h, mul_zero]

theorem v105279 (fb : w962625) (I : Ideal (v288669 N k)) (x : Fin N → K) (f : v288669 N k) {h : v288669 N K} (h0 : eval x h ≠ 0) (m : h * map (algebraMap k K) f ∈ I.map (map (algebraMap k K))) :
    ∃ g, eval₂ (algebraMap k K) x g ≠ 0 ∧ g * f ∈ I := by
  refine by_contra fun z => h0 ((eval_eq' x h).trans (v709014 (k := k) _ _ _ fun π => ?_))
  obtain ⟨g, a, b⟩ := (fb N k K I).2.2 Unit Unit (fun _ _ => f) (fun _ => h) π fun _ => by rwa [Fintype.sum_unique, mul_comm]
  have b := b ()
  rw [Fintype.sum_unique, mul_comm] at b
  refine Eq.trans ?_ (not_not.1 fun q => z ⟨_, q, b⟩)
  rw [eval₂_eq']
  simp only [← a default]
  exact (Finset.sum_subset (fun α q => mem_support_iff.2 fun t => mem_support_iff.1 q (by rw [a, t, map_zero])) fun α _ q => by
    rw [notMem_support_iff.1 q, map_zero, zero_mul]).symm

theorem v202846 [PerfectField k] (P : Ideal (v288669 N k)) [P.IsPrime] (x : Fin N → K) (D : Fin n → Derivation k K K) (G : Fin c → v288669 N k) (κ : Fin c → Fin N) (hG : ∀ t, G t ∈ P)
    (h0 : v015178 G id κ ∉ P) (cn : N ≤ c + n) (hx : ∀ f ∈ P, aeval x f = 0) (li : LinearIndependent K fun i j => D i (x j)) (f : v288669 N k) (hf : aeval x f = 0) : f ∈ P := by
  obtain ⟨L, _, _, y, top, w253539, le⟩ := w217481 _ (Ideal.Quotient.mkₐ_surjective k P)
  have w253539 : ∀ f, aeval y f = 0 ↔ f ∈ P := fun f => (w253539 f).trans Ideal.Quotient.eq_zero_iff_mem
  obtain ⟨m, w, l, hw⟩ := v569334 (w456837.w874362 (algebraMap k L) y G) κ fun z => h0 ((w253539 _).1 ((w456837.w830726 _ y G id κ).trans z))
  have t := up top w fun δ => hw _ (funext fun t => (w107538 δ y (G t)).symm.trans (by rw [(w253539 _).2 (hG t), map_zero]; rfl))
  obtain ⟨κ, _, a, l', c⟩ := w270753 fun i j => D i (x j)
  have q : Fintype.card (Fin n) ≤ Fintype.card κ := by
    rw [← Module.finrank_fintype_fun_eq_card K (η := κ)]
    refine LinearIndependent.fintype_card_le_finrank (b := fun i l => D i (x (a l))) (Fintype.linearIndependent_iff.2 fun t q => ?_)
    exact Fintype.linearIndependent_iff.1 li t (funext fun j => by simpa using c t (fun l => by simpa using congrFun q l) j)
  rw [Fintype.card_fin] at t q
  obtain ⟨ψ, e⟩ : ∃ ψ : (v288669 N k ⧸ P) →ₐ[k] K, ∀ f, ψ (Ideal.Quotient.mk P f) = aeval x f := ⟨Ideal.Quotient.liftₐ P (aeval x) hx, fun _ => rfl⟩
  refine Ideal.Quotient.eq_zero_iff_mem.1 (inj ψ (fun l => Ideal.Quotient.mk P (X (a l))) ?_ ((le.trans t).trans (Nat.cast_le.2 (by omega))) _ ((e f).trans hf))
  rw [show ψ ∘ (fun l => Ideal.Quotient.mk P (X (a l))) = x ∘ a from funext fun l => (e _).trans (aeval_X x (a l))]
  exact v777704 D l'

theorem v807956 [PerfectField k] (w582664 : w519771) (lp : w504069) (de : w723644) {I : Ideal (v288669 N k)} (s : w755449 n I) (G : Fin (N - (n + 1)) → v288669 N k) (κ) (hG : ∀ t, G t ∈ I)
    {x : Fin N → k} (o : w662836 I (RingHom.id k) x) (h0 : eval x (v015178 G id κ) ≠ 0) (f : v288669 N k) (m : f ∈ I) : ∃ h, eval x h ≠ 0 ∧ h * f ∈ gen G := by
  obtain ⟨s1, -, -, s2, -⟩ := w582664 N k I
  obtain ⟨P, p, e, -⟩ := s.integral k (RingHom.id k)
  rw [show (map (RingHom.id k) : v288669 N k →+* v288669 N k) = RingHom.id _ from RingHom.ext map_id, Ideal.map_id] at e
  rw [show v609327 I = P from (Ideal.ext e).symm] at s1 s2
  have o' := ((s2 k _ x).1.2 o).2
  obtain ⟨Q, w087246, w105579⟩ := lp N _ k G κ x (fun t => o.2 _ (hG t)) h0
  obtain ⟨L, _, _, y, top, w253539, -⟩ := w217481 _ (Ideal.Quotient.mkₐ_surjective k P)
  have w253539 : ∀ f, aeval y f = 0 ↔ f ∈ P := fun f => (w253539 f).trans Ideal.Quotient.eq_zero_iff_mem
  have w981868 : w662836 I (algebraMap k L) y := by
    refine ⟨fun z => o.1 (_root_.funext fun l => ?_), fun f m => (aeval_def y f).symm.trans ((w253539 f).2 (s1 m))⟩
    have := o' (X l) ((w253539 _).1 (by rw [aeval_X, z]; rfl))
    rwa [eval₂_X] at this
  have w733344 : gen G ≤ I := Ideal.span_le.2 (range_subset_iff.2 hG)
  obtain ⟨w, li, sp⟩ := s.smooth L _ y w981868.1 w981868.2
  have tg : ∀ i, w i ∈ v466447 P (algebraMap k L) y := fun i => by
    rw [(s2 L _ y).2 w981868, ← sp]
    exact Submodule.subset_span ⟨i, rfl⟩
  choose D hD using fun i => de N k L y (w i) top fun f z => tg i f ((w253539 f).1 z)
  have le : ∀ f ∈ Q, f ∈ P := fun f m => by
    obtain ⟨h, a, b⟩ := (w105579 f).1 m
    exact (p.mem_or_mem (s1 (w733344 b))).resolve_left fun z => a (o' h z)
  exact (w105579 f).1 (v202846 Q y D G κ (fun t => (w105579 _).2 ⟨1, by simp, by rw [one_mul]; exact Ideal.subset_span ⟨t, rfl⟩⟩) (fun z => h0 (o' _ (le _ z))) (by omega)
    (fun f m => (w253539 f).2 (le f m)) (by simpa only [hD] using li) f ((w253539 f).2 (s1 m)))

theorem v036057 (w582664 : w519771) (gb : w274341) (fb : w962625) (lp : w504069) (de : w723644) (la : W.v602443) {J : Type} [Fintype J] (I : Ideal (v288669 N k)) (G : J → v288669 N k)
    (s : w755449 n I) (hG : ∀ j, G j ∈ I) (hr : v589840 (N - (n + 1)) G) (hz : ∀ (k' : Type) [Field k'] (φ : k →+* k') x, w662836 (gen G) φ x → w662836 I φ x) :
    w802996 (N - (n + 1)) G ∧ v609327 (gen G) = v609327 I := by
  classical
  have le' : ∀ ι : Fin (N - (n + 1)) → J, gen (G ∘ ι) ≤ gen G := fun ι => Ideal.span_mono (range_comp_subset_range ι G)
  have lo : ∀ (k' : Type) [Field k'] (φ : k →+* k') x, w662836 (gen G) φ x → ∃ (ι : Fin (N - (n + 1)) → J) (κ : _),
      eval₂ φ x (v015178 G ι κ) ≠ 0 ∧ ∀ f ∈ I, ∃ h, eval₂ φ x h ≠ 0 ∧ h * f ∈ gen (G ∘ ι) := fun k' _ φ x hx => by
    obtain ⟨ι, κ, h0⟩ := hr k' φ x hx
    obtain ⟨Ω, _, _, ⟨j⟩⟩ : ∃ (Ω : Type) (_ : Field Ω) (_ : PerfectField Ω), Nonempty (k' →+* Ω) := ⟨AlgebraicClosure k', inferInstance, inferInstance, ⟨algebraMap _ _⟩⟩
    let _ := (j.comp φ).toAlgebra
    have e : ∀ g, eval₂ (algebraMap k Ω) (j ∘ x) g = j (eval₂ φ x g) := fun g => (eval₂_comp_left j φ x g).symm
    obtain ⟨w747348, w583709, -⟩ := (gb N k _ (G ∘ ι)).2.2.2 Ω (algebraMap k Ω)
    refine ⟨ι, κ, h0, fun f m => ?_⟩
    obtain ⟨h, a, b⟩ := v807956 w582664 lp de (((la N n k I).2 s).2.1 Ω (algebraMap k Ω)) (w910061 (algebraMap k Ω) (G ∘ ι)) κ (fun t => Ideal.mem_map_of_mem _ (hG _)) (x := j ∘ x)
      ((((w582664 N k I).2.2.2.2.2.2 Ω _).2.1 Ω _ _).1.2 ⟨fun z => hx.1 (_root_.funext fun l => (map_eq_zero j).1 (congrFun z l)),
        fun g q => (e g).trans (by rw [(hz k' φ x hx).2 g q, map_zero])⟩)
      (by rw [w583709, eval_map, e]; exact (map_ne_zero j).2 h0) _ (Ideal.mem_map_of_mem _ m)
    exact (v105279 fb _ _ f a (w747348.le b)).imp fun g q => ⟨(map_ne_zero j).1 ((e g).symm.trans_ne q.1), q.2⟩
  refine ⟨fun k _ φ x hx => ?_, le_antisymm ((w582664 N k _).2.2.1 _ (Ideal.span_le.2 (range_subset_iff.2 hG))) (((w582664 N k I).2.2.1 (v609327 (gen G)) fun f hf l => ?_).trans (w582664 N k _).2.1.le)⟩
  · obtain ⟨ι, κ, h0, h1⟩ := lo k φ x hx
    choose h h2 h3 using fun j => h1 _ (hG j)
    refine ⟨ι, κ, ∏ j, h j, fun j => ?_, ?_⟩
    · rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j), mul_assoc]
      exact Ideal.mul_mem_left _ _ (h3 j)
    · rw [eval₂_mul, eval₂_prod]
      exact mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => h2 j) h0
  · obtain ⟨e, he⟩ := (w582664 N k (Submodule.comap (LinearMap.toSpanSingleton (v288669 N k) (v288669 N k) f) (gen G))).2.2.2.2.1 1
      (fun k _ φ x hx => by
        obtain ⟨ι, κ, -, h1⟩ := lo k φ x ⟨hx.1, fun g hg => hx.2 g (Ideal.mul_mem_right f _ hg)⟩
        obtain ⟨h, h2, h3⟩ := h1 f hf
        exact absurd (hx.2 h (le' ι h3)) h2) l
    rw [mul_one] at he
    exact ⟨e, he⟩
end w675311.D.w771673
