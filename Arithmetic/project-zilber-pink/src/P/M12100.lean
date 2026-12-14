import P.M39409
import P.M72662
import P.M41969
import P.M25418

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace w399838.K.R
open MvPolynomial Matrix Function w060607 P
abbrev w340002 := algebraicClosure ℚ ℂ
variable {R n i j k : ℕ} {α β γ σ τ : Type} [v405338 ℂ α] [v405338 ℂ β] [v405338 ℂ γ]
instance {b : w524132 R} : w439279 w864701 (w975141 b) := w419881.w303121.w975141 b
theorem w617383 (i j R : ℕ) : A i (A j R) = A (j + i) R := add_comm i j ▸ (iterate_add_apply _ i j R).symm
theorem w480044 (j : ℕ) (h : n ≤ R) : n ≤ A j R := h.trans (id_le_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) j R)
theorem w842420 (h : i ≤ j := by omega) : A i R ≤ A j R := monotone_iterate_of_id_le (fun x => (lt_ack_right 6 x).le) h R
instance w691031 {b : w524132 R} [h : w219439 (w975141 b) n j] : w219439 (w975141 b) (A k n) (j + k) := ⟨((ack_mono_right 6).iterate k h.le).trans_eq (w617383 k j R)⟩
theorem v534279 [Fintype σ] (h : Fintype.card σ ≤ n) : v811181 ℂ (σ → ℂ) ≤ n := ((Fintype.card_prod σ Unit).trans (mul_one _)).trans_le h
instance : Countable w340002 := (Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h
theorem w476998 {z : ℂ} (h : w123946 n z) : z ∈ w340002 :=
  let ⟨P, a, _, _, e⟩ := h; mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨P, a, e⟩)
theorem w888700 {Q : MvPolynomial σ w340002} : v071449 n (map (algebraMap w340002 ℂ) Q) ↔ v071449 n Q :=
  and_congr (by rw [totalDegree, support_map_of_injective _ (algebraMap w340002 ℂ).injective]; rfl)
    (forall_congr' fun m => by rw [coeff_map]; exact ⟨w661304 _, w174985 _⟩)
theorem lift {P : MvPolynomial σ ℂ} (h : v071449 n P) : ∃ Q : MvPolynomial σ w340002, v071449 n Q ∧ map (algebraMap w340002 ℂ) Q = P := by
  obtain ⟨Q, rfl⟩ := mem_range_map_iff_coeffs_subset (f := algebraMap w340002 ℂ).2 fun x (m : x ∈ P.coeffs) =>
    let ⟨ν, _, e⟩ := mem_coeffs_iff.1 m; ⟨⟨_, w476998 (h.2 ν)⟩, e.symm⟩
  exact ⟨Q, w888700.1 h, rfl⟩
theorem w807417 {K : Type} [CommRing K] {P : MvPolynomial σ K} {f : σ → τ} (e : Injective f) (h : v071449 n P) : v071449 n (rename f P) :=
  ⟨(totalDegree_rename_le f P).trans h.1, fun m => by
    by_cases z : (rename f P).coeff m = 0
    · exact z ▸ w031921 (w008539 (h.2 0))
    · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero f P m z
      exact coeff_rename_mapDomain f e P u ▸ h.2 u⟩
theorem w595906 {a : α} {c : β} (h : w816339 ℂ n a c) (l : n ≤ R) : w816339 ℂ R a c := fun x => (h x).imp fun _ q => ⟨w172116 q.1 l, q.2⟩
theorem w361913 (a : α) : {c : β | w816339 ℂ n a c}.Countable := by
  have u : ∀ P : MvPolynomial (v405338.ι ℂ (α × ℂ)) ℂ, ∃ p : Polynomial ℂ, ∀ t, p.eval t = ev (a, t) P := fun P => by
    induction P using MvPolynomial.induction_on with
    | C c => exact ⟨.C c, fun t => Polynomial.eval_C.trans (eval_C c).symm⟩
    | add p q x y => exact x.elim fun x e => y.elim fun y e' => ⟨x + y, fun t => by rw [Polynomial.eval_add, e, e']; exact (map_add _ _ _).symm⟩
    | mul_X p l x => exact x.elim fun x e => ⟨x * Sum.elim (fun l => .C (v405338.e a l)) (fun _ => .X) l, fun t => by
        rw [Polynomial.eval_mul, e, ev, ev, map_mul, eval_X]
        exact congrArg _ (l.rec (fun _ => Polynomial.eval_C) fun _ => Polynomial.eval_X)⟩
  choose p e using u
  have : Countable (MvPolynomial (v405338.ι ℂ (α × ℂ)) w340002) := Cardinal.mk_le_aleph0_iff.1 (cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))
  refine ((Set.countable_univ_pi fun _ => Set.countable_iUnion fun Q => ((p (map (algebraMap w340002 ℂ) Q)).rootSet_finite ℂ).countable).preimage
    (v405338.e (K := ℂ) (α := β)).injective).mono fun c h => Set.mem_univ_pi.2 fun x => ?_
  obtain ⟨P, s, z, t, o⟩ := h x
  obtain ⟨Q, -, rfl⟩ := lift s
  exact Set.mem_iUnion.2 ⟨Q, Polynomial.mem_rootSet.2 ⟨fun q => o (by rw [← e, q, Polynomial.eval_zero]), (Polynomial.eval₂_id.trans (e _ _)).trans z⟩⟩
def w765278 (n : ℕ) {B : Type} [CommRing B] [Algebra w340002 B] (a : σ → B) (c : B) : Prop := ∃ p : Polynomial (MvPolynomial σ w340002), p.natDegree ≤ n ∧
  (∀ i, v071449 n (p.coeff i)) ∧ p.eval₂ (aeval a : _ →ₐ[w340002] B) c = 0 ∧ p.map (aeval a : _ →ₐ[w340002] B).toRingHom ≠ 0
variable [Fintype σ] [Fintype τ]
theorem w144515 {P : MvPolynomial σ w340002} (h : v071449 n P) : w704041 ℂ n fun w : σ → ℂ => aeval w P := fun _ =>
  ⟨rename (·, ()) (map (algebraMap w340002 ℂ) P), w807417 (fun _ _ => congrArg Prod.fst) (w888700.2 h), fun w =>
    by rw [ev, eval_rename, eval_map]; rfl⟩
variable (b : w524132 R)
include b
theorem w427540 (j : ℕ) : w524132 (A j R) := w480044 j b
theorem w058606 (s : Fintype.card σ ≤ R) {p : Polynomial (MvPolynomial σ w340002)} (d : p.natDegree ≤ R) (h : ∀ i, v071449 R (p.coeff i)) :
    w704041 ℂ (A 6 R) fun w : (σ → ℂ) × ℂ => p.eval₂ (aeval w.1 : _ →ₐ[w340002] ℂ) w.2 := by
  have : w219439 (w975141 b) _ 0 := ⟨s⟩
  have : w219439 (w975141 b) _ 0 := ⟨d⟩
  have := fun l => (v921748.v376620 (s := w975141 b) (w144515 (h l))).comp
  simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range, RingHom.coe_coe]
  exact v132842 (w975141 b) 6
variable (p : v811181 ℂ α ≤ R) (q : v811181 ℂ β ≤ R)
include p q
theorem w313481 : w671894 (A 9 R) fun x : α × β => w816339 ℂ R x.1 x.2 := by
  have : w219439 (w975141 b) _ 0 := ⟨p⟩
  have : w219439 (w975141 b) _ 0 := ⟨q⟩
  have := fun P : {P : MvPolynomial (v405338.ι ℂ (α × ℂ)) ℂ // v071449 R P} => (v921748.v376620 (s := w975141 b) (show w704041 ℂ R fun x : α × ℂ => ev x P.1 from fun _ => ⟨_, P.2, fun _ => rfl⟩)).comp₂
    (g := fun (a : α) (t : ℂ) => ev (a, t) P.1)
  have := fun l => (v921748.v376620 (s := w975141 b) (co (w393698 (K := ℂ) (α := β) (v224196 b)) l)).comp
  have : w671894 (A 9 R) fun x : α × β => ∀ l, ∃ P : {P : MvPolynomial (v405338.ι ℂ (α × ℂ)) ℂ // v071449 R P}, ev (x.1, v405338.e (K := ℂ) x.2 l) P.1 = 0 ∧ ∃ t : ℂ, ¬ ev (x.1, t) P.1 = 0 :=
    w946645 (w975141 b) 9
  simpa only [Subtype.exists, exists_prop, w816339, ne_eq] using this
theorem w644784 {S : α × β → Prop} (h : w671894 (A j R) S) {a c} (m : S (a, c)) : (∃ c', S (a, c') ∧ w816339 ℂ (A (j + 2) R) a c') ∧
    ({c' | S (a, c')}.Countable → w816339 ℂ (A (j + 2) R) a c ∧ {c' | S (a, c')}.ncard ≤ A (j + 2) R) :=
  w617383 2 j R ▸ w419881.w180934 α β _ (w427540 b j) (w480044 j p) (w480044 j q) _ h () a c m
theorem w948650 {a : α} {c : β} (h : w436018 ℂ (A j R) a) (r : w816339 ℂ (A j R) a c) : w436018 ℂ (A (j + 1) R) c :=
  w617383 1 j R ▸ w891315.w761550.1 α β _ (w427540 b j) (w480044 j p) (w480044 j q) a c h r
omit p in
theorem w139283 {S : β → Prop} (h : w671894 (A j R) S) {c} (m : S c) : (∃ c', S c' ∧ w436018 ℂ (A (j + 5) R) c') ∧
    ({c' | S c'}.Countable → w436018 ℂ (A (j + 5) R) c) := by
  have : w219439 (w975141 b) _ 0 := ⟨q⟩
  have u : v811181 ℂ Unit ≤ R := o097893 (w975141 b) _ 0
  have := (w673381.v376620 (s := w975141 b) h).comp
  have := w644784 b u q (j := j + 2) (S := fun x : Unit × β => S x.2) (w946645 (w975141 b) _) (a := ()) m
  exact ⟨this.1.imp fun _ r => ⟨r.1, w948650 b u q nofun r.2⟩, fun r => w948650 b u q nofun (this.2 r).1⟩
variable (r : v811181 ℂ γ ≤ R) {a : α} {c : β} {d : γ}
include r
theorem w916056 {S : (α × β) × γ → Prop} (h : w671894 (A 12 R) S) (u : w816339 ℂ R a c) (m : S ((a, c), d)) (f : ∀ c', {d' | S ((a, c'), d')}.Countable) :
    w816339 ℂ (A 18 R) a d := by
  have : w219439 (w975141 b) _ 0 := ⟨p⟩
  have : w219439 (w975141 b) _ 0 := ⟨q⟩
  have : w219439 (w975141 b) _ 0 := ⟨r⟩
  have := (w673381.v376620 (s := w975141 b) h).comp _ (fun x : (α × γ) × β => ((x.1.1, x.2), x.1.2)) _ (h' := .mk' (h := .mk'))
  have := (w673381.v376620 (s := w975141 b) (w313481 b p q)).comp₂ (S := fun _ (a : α) (c : β) => w816339 ℂ R a c)
  exact ((w644784 b p r (j := 16) (S := fun x => ∃ c' : β, w816339 ℂ R x.1 c' ∧ S ((x.1, c'), x.2)) (w946645 (w975141 b) 16) ⟨c, u, m⟩).2
    (((w361913 a).biUnion fun c' _ => f c').mono fun _ ⟨c', x, y⟩ => Set.mem_biUnion x y)).1
theorem w236154 (u : w816339 ℂ R a c) (v : w816339 ℂ R (a, c) d) : w816339 ℂ (A 18 R) a d :=
  have : w219439 (w975141 b) _ 0 := ⟨p⟩
  have : w219439 (w975141 b) _ 0 := ⟨q⟩
  w916056 b p q r (w377051 (w313481 (w427540 b 1) (o097893 (w975141 b) _ 1) (w480044 1 r)) ((w617383 9 1 R).trans_le w842420)) u (w595906 v (w480044 1 le_rfl)) fun _ => w361913 _
theorem w787532 {f : α × β → γ} (h : w704041 ℂ (A 8 R) f) (u : w816339 ℂ R a c) : w816339 ℂ (A 18 R) a (f (a, c)) := by
  have : w219439 (w975141 b) _ 0 := ⟨p⟩
  have : w219439 (w975141 b) _ 0 := ⟨q⟩
  have : w219439 (w975141 b) _ 0 := ⟨r⟩
  have := (v921748.v376620 (s := w975141 b) h).comp
  exact w916056 b p q r (S := fun x => x.2 = f x.1) (w946645 (w975141 b) 12) u rfl fun c => Set.countable_singleton (f (a, c))
omit p q r
variable (s : Fintype.card σ ≤ R)
include s
theorem w294307 {a : σ → ℂ} {c : ℂ} (h : w765278 R a c) : w816339 ℂ (A 11 R) a c := by
  obtain ⟨p, d, q, e, o⟩ := h
  have : w219439 (w975141 b) _ 0 := ⟨s⟩
  have := v921748.v376620 (s := w975141 b) (w058606 b s d q)
  exact ((w644784 b (v534279 s) (o097893 (w975141 b) _ 0) (j := 9) (S := fun w => p.eval₂ (aeval w.1 : _ →ₐ[w340002] ℂ) w.2 = 0) (w946645 (w975141 b) _) e).2
    ((Polynomial.finite_setOf_isRoot o).countable.mono fun t z => (Polynomial.eval₂_eq_eval_map _).symm.trans z)).1

end w399838.K.R
